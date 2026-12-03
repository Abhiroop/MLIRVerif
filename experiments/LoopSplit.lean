/-
A tiny model of CUDA Tile IR's `loop-split` pass (LoopSplit.cpp).

The source loop is   for iv in [lb, ub) step s { if iv < c then T else E }
A run is summarised by its trace: each induction value, and which branch ran.
The pass is correct if the trace is the same before and after the split.
-/

abbrev W := 4
abbrev I := BitVec W

inductive Pred | lt | le | gt | ge deriving Repr

def less (signed : Bool) (a b : I) : Bool := if signed then a.slt b else a.ult b
def toZ (signed : Bool) (a : I) : Int := if signed then a.toInt else a.toNat

def Pred.eval (signed : Bool) : Pred → I → I → Bool
  | .lt, a, b => less signed a b
  | .le, a, b => !less signed b a
  | .gt, a, b => less signed b a
  | .ge, a, b => !less signed a b

/-- The spec's range: { lb + i*s | lb + i*s < ub }, over unbounded integers. -/
def range (signed : Bool) (lb ub s : I) : List I :=
  let l := toZ signed lb; let u := toZ signed ub; let st := toZ signed s
  if st ≤ 0 then [] else
    (List.range (2 ^ W)).filterMap fun (i : Nat) =>
      let x := l + i * st
      if x < u then some (BitVec.ofInt W x) else none

def ceilDiv (signed : Bool) (a b : I) : I :=
  BitVec.ofInt W (-((-(toZ signed a)).fdiv (toZ signed b)))

def source (sg : Bool) (p : Pred) (lb ub s c : I) : List (I × Bool) :=
  (range sg lb ub s).map fun iv => (iv, p.eval sg iv c)

/-- Mirrors `performLoopSplit`: every operation wraps. -/
def split (sg : Bool) (p : Pred) (lb ub s c : I) : List (I × Bool) :=
  let sp := match p with | .gt | .le => c + 1#W | _ => c
  let sp := if s = 1#W then sp else lb + ceilDiv sg (sp - lb) s * s
  let lo := if less sg sp ub then sp else ub
  let hi := if less sg sp lb then lb else sp
  let secondThen := match p with | .gt | .ge => true | _ => false
  (range sg lb lo s).map (·, !secondThen) ++ (range sg hi ub s).map (·, secondThen)

def all : List I := (List.range (2 ^ W)).map (BitVec.ofNat W)

def search (sg : Bool) (p : Pred) (unitStep : Bool) : Nat × Nat × Option (Int × Int × Int × Int) := Id.run do
  let mut total := 0; let mut bad := 0; let mut first := none
  for s in all do
    if toZ sg s ≤ 0 || (s == 1#W) != unitStep then continue
    for lb in all do for ub in all do for c in all do
      total := total + 1
      if source sg p lb ub s c != split sg p lb ub s c then
        bad := bad + 1
        if first.isNone then first := some (toZ sg lb, toZ sg ub, toZ sg s, toZ sg c)
  return (bad, total, first)

def main : IO Unit := do
  for sg in [true, false] do
    for unit in [true, false] do
      for p in [Pred.lt, .le, .gt, .ge] do
        let (bad, total, first) := search sg p unit
        IO.println s!"{if sg then "signed  " else "unsigned"} step{if unit then "=1" else ">1"} {repr p}: {bad}/{total} wrong, first (lb,ub,step,c) = {first}"
