import Std.Tactic.BVDecide

/-!
cuTile's own loop splitter (`cuda/tile/_passes/loop_split.py`, cuTile 1.8.1) on one loop.
The two Tile IR programs come from `uv run loop_split_pair.py off` and `... on`:

  before:  for %i in (0 to %n) iter_values(%acc = init) {
             %r = if (cmpi less_than_or_equal %i, %c, signed) { A } else { B }
             continue %r }

  after:   %s = addi %c, 1
           loop 1 runs A on (0 to mini(%n, %s) signed)
           loop 2 runs B on (maxi(0, %s) signed to %n)

The bodies `A` and `B` stay opaque: the splitter copies them unchanged.
Integers are `BitVec w`, so `addi` wraps, as the spec says it does by default.
-/

variable {w : Nat} {α : Type}

/-- `mini %a, %b signed` -/
def smin (a b : BitVec w) : BitVec w := if a.slt b then a else b

/-- `maxi %a, %b signed` -/
def smax (a b : BitVec w) : BitVec w := if a.slt b then b else a

/-- `for %i in (lb to ub, step 1) iter_values(%acc = init) { body }`:
    a fold over lb, lb+1, …, ub-1, with the bounds read as signed. -/
def forLoop (lb ub : BitVec w) (init : α) (body : BitVec w → α → α) : α :=
  let is := (List.range (ub.toInt - lb.toInt).toNat).map fun k => lb + BitVec.ofNat w k
  is.foldl (fun acc i => body i acc) init

/-- Splitter off: one loop with `if %i <= %c` inside. -/
def before (n c : BitVec w) (A B : BitVec w → α → α) (init : α) : α :=
  forLoop 0 n init fun i acc => if i.sle c then A i acc else B i acc

/-- Splitter on: what cuTile emits. -/
def after (n c : BitVec w) (A B : BitVec w → α → α) (init : α) : α :=
  let s := c + 1
  forLoop (smax 0 s) n (forLoop 0 (smin n s) init A) B

/-! ## 1. Running it

`inc` stands for the `addf` branch and `dec` for the `subf` branch. -/

def inc (_ : BitVec w) (acc : Int) : Int := acc + 1
def dec (_ : BitVec w) (acc : Int) : Int := acc - 1

#eval (before (3 : BitVec 32) 1 inc dec 0, after (3 : BitVec 32) 1 inc dec 0)
-- (1, 1): agree

#eval (before (3 : BitVec 32) (BitVec.intMax 32) inc dec 0,
       after  (3 : BitVec 32) (BitVec.intMax 32) inc dec 0)
-- (3, -3): `c + 1` wraps, so loop 1 is empty and loop 2 runs `dec` every time

/-! ## 2. Every 4-bit input

The bodies record which branch ran at which index, so equal results mean equal traces. -/

def recA (i : BitVec w) (t : List (Int × Bool)) := t ++ [(i.toInt, true)]
def recB (i : BitVec w) (t : List (Int × Bool)) := t ++ [(i.toInt, false)]

def all4 : List (BitVec 4) := (List.range 16).map (BitVec.ofNat 4)

#eval all4.flatMap fun n => all4.filterMap fun c =>
  if before n c recA recB [] == after n c recA recB [] then none else some (n.toInt, c.toInt)
-- [(1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (7, 7)]: only c = 7, the largest value

/-! ## 3. Detection with `bv_decide`, at the full 32 bits

`splitOk` says the split is right at one index, with no loops in it: each index of
the original loop runs in exactly one new loop, loop 1 only gets indices with `i ≤ c`,
and loop 2 only gets the others. It says nothing about `intMax`.

Not proved yet: `splitOk` at every index implies `before = after`. That lemma is about
folds over a split range and is proved once, by induction. -/

def splitOk (n c i : BitVec w) : Bool :=
  let s   := c + 1
  let in0 := (0#w).sle i && i.slt n             -- i is in the original loop
  let in1 := (0#w).sle i && i.slt (smin n s)    -- i is in loop 1
  let in2 := (smax 0 s).sle i && i.slt n        -- i is in loop 2
  (in0 == (in1 || in2)) && !(in1 && in2) && (!in1 || i.sle c) && (!in2 || !i.sle c)

/- Asked to prove the split right for every input, `bv_decide` finds the bug by itself.
   `#guard_msgs` records the error so the file still builds. The counterexample comes
   from the SAT solver, so another Lean version may print a different one. -/
/--
error: The prover found a counterexample, consider the following assignment:
i = 1074395047#32
n = 1074395054#32
c = 2147483647#32
-/
#guard_msgs in
example (n c i : BitVec 32) : splitOk n c i = true := by
  simp only [splitOk, smin, smax]
  bv_decide

/-- With `c ≠ intMax` the split is right. So `c = intMax` is the only bad case. -/
theorem splitOk_of_ne_intMax (n c i : BitVec 32) (h : c ≠ BitVec.intMax 32) :
    splitOk n c i = true := by
  simp only [splitOk, smin, smax, BitVec.intMax] at *
  bv_decide
