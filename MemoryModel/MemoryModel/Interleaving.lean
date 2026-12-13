import MemoryModel.Tile

/-!
# Sequential consistency, by interleaving

SC (Lamport, 1979): the blocks' loads and stores run in one order that keeps each block's own
order, and each load returns the last value stored to its location, or 0.
-/

namespace MemoryModel

/-! ## Operations -/

/-- A memory operation, as SC sees it. -/
inductive Access where
  | load (reg : Reg) (loc : Loc)
  | store (loc : Loc) (val : Nat)
  deriving DecidableEq, Repr

/-- An operation: its block, its position among that block's operations, and the access. -/
structure Op where
  blk : Nat
  idx : Nat
  acc : Access
  deriving DecidableEq, Repr

def Op.print (o : Op) : String :=
  match o.acc with
  | .load r l => s!"b{o.blk}: %{r.name} = load %{l.name}"
  | .store l v => s!"b{o.blk}: store %{l.name}, {v}"

namespace Litmus

variable (t : Litmus)

/-- Each block's memory operations, in program order. -/
def ops : List (List Op) :=
  t.blocks.zipIdx.map fun (stmts, b) =>
    (stmts.filterMap fun
      | .load r _ _ _ l _ => some (Access.load r l)
      | .store _ _ _ l v _ => some (Access.store l (valueOf stmts v))
      | _ => none).zipIdx.map fun (a, i) => ⟨b, i, a⟩

/-- Operation `i` of block `b`. -/
def op (b i : Nat) : Op := (t.ops.getD b []).getD i ⟨0, 0, .load .r0 .x⟩

end Litmus

/-- sb's operations: `sbS b` is block `b`'s store, `sbL b` its load. -/
abbrev sbS (b : Nat) : Op := sb.op b 0
abbrev sbL (b : Nat) : Op := sb.op b 1

example : sb.ops = [[sbS 0, sbL 0], [sbS 1, sbL 1]] := by decide
example : (sbS 0).acc = .store .x 1 ∧ (sbL 0).acc = .load .r0 .y := by decide

theorem mp_ops : mp.ops =
    [[⟨0, 0, .store .x 1⟩, ⟨0, 1, .store .y 1⟩],
     [⟨1, 0, .load .r0 .y⟩, ⟨1, 1, .load .r1 .x⟩]] := by decide

/-! ## Interleavings -/

/-- Two lists hold the same elements, in any order. -/
def sameElems {α : Type} [DecidableEq α] (a b : List α) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- Every way to cut `ys` in two: a prefix and the rest. -/
def splits {α : Type} (ys : List α) : List (List α × List α) :=
  (List.range (ys.length + 1)).map fun i => (ys.take i, ys.drop i)

example : splits [3, 4] = [([], [3, 4]), ([3], [4]), ([3, 4], [])] := by decide

/-- Every merge of `xs` and `ys` that keeps the order within `xs` and within `ys`. -/
def interleave {α : Type} (xs ys : List α) : List (List α) :=
  match xs with
  | []  => [ys]
  | x :: xs => List.flatMap (fun (p, s) => List.map (fun y => p ++ x :: y) (interleave xs s)) (splits ys)

#eval interleave [1, 2] [3]
#eval splits [3]

theorem interleave_ex :
    sameElems (interleave [1, 2] [3]) [[1, 2, 3], [1, 3, 2], [3, 1, 2]] = true := by decide

/-- Every interleaving of several blocks: merge the first block into each interleaving of the
rest. -/
def interleavings {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => (interleavings xss).flatMap (interleave xs)

theorem sb_count : (interleavings sb.ops).length = 6 := by decide

/-! ## Running an interleaving -/

/-- The machine: the value at each location, and the value of each register. -/
structure State where
  mem : Loc → Nat
  regs : Reg → Nat

/-- Every location and register holds 0. -/
def State.init : State := ⟨fun _ => 0, fun _ => 0⟩

/-- Run one access. -/
def step (s : State) : Access → State
  | .load r l  => {s with regs := fun r' => if r' == r then (s.mem l) else s.regs r' }
  | .store l v => {s with mem := fun l' => if l' = l then v else s.mem l' }

/-- Run a memory order from the initial state. -/
def run (m : List Op) : State := m.foldl (fun s o => step s o.acc) State.init

/-- The outcome of a run: each of the test's registers with its value. -/
def Litmus.outcomeOf (t : Litmus) (s : State) : List (Reg × Nat) :=
  t.regs.map fun r => (r, s.regs r)

theorem sb_run_a : sb.outcomeOf (run [sbS 0, sbL 0, sbS 1, sbL 1]) = [(.r0, 0), (.r1, 1)]:= by decide


/-

x := 1 store
r0:= y load

y := 1 store
r1 := x load

// tile block 0
%c1 = constant <i32: 1> : tile<i32>
%t0 = make_token : token
%t1 = store_ptr_tko relaxed device %x, %c1 token=%t0
%r0, %t2 = load_ptr_tko relaxed device %y token=%t1

// tile block 1
%c1 = constant <i32: 1> : tile<i32>
%t0 = make_token : token
%t1 = store_ptr_tko relaxed device %y, %c1 token=%t0
%r1, %t2 = load_ptr_tko relaxed device %x token=%t1
 -/


theorem sb_run_b : sb.outcomeOf (run [sbS 0, sbS 1, sbL 1, sbL 0]) = [(.r0, 1), (.r1, 1)] := by decide

/-! ## What SC allows -/

/-- The outcomes SC allows: those of every interleaving, each listed once. -/
def Litmus.scOutcomes (t : Litmus) : List (List (Reg × Nat)) :=
  ((interleavings t.ops).map fun m => t.outcomeOf (run m)).eraseDups


#eval Litmus.scOutcomes sb

theorem sb_sc : sameElems sb.scOutcomes [[(.r0, 0), (.r1, 1)], [(.r0, 1), (.r1, 1)], [(.r0, 1), (.r1, 0)]] = true :=
  by decide

theorem sb_sc_both : ∃ m ∈ interleavings sb.ops, sb.outcomeOf (run m) = [(.r0, 1), (.r1, 1)] :=
  ⟨[sbS 0, sbS 1, sbL 1, sbL 0], by decide, by decide⟩

theorem sb_not_00 : [(.r0, 0), (.r1, 0)] ∉ sb.scOutcomes := by decide

/-- Under SC, mp works: if the flag read returns 1, the data read returns 1. -/
theorem mp_not_10 : [(.r0, 1), (.r1, 0)] ∉ mp.scOutcomes := by decide

/-! ## Why sb never gives 0, 0 -/

/-- `a` comes before `b` in the memory order `m`. -/
def before (m : List Op) (a b : Op) : Bool := m.idxOf a < m.idxOf b

/-- The load-value rule on every interleaving: block 0's load of `%y` returns 1 exactly when
block 1's store to `%y` comes before it. -/
theorem sb_load_value : (interleavings sb.ops).all (fun m =>
    ((sb.outcomeOf (run m)).lookup .r0 == some 1) == before m (sbS 1) (sbL 0)) = true := by decide

/-- In every interleaving, some load comes after the other block's store. -/
theorem sb_some_store_first : (interleavings sb.ops).all (fun m =>
    before m (sbS 1) (sbL 0) || before m (sbS 0) (sbL 1)) = true := by decide

/-! ## Two more tests -/

/-- lb, load buffering (Herding Cats Fig. 7): block 0 reads `x` into `%r0`, then writes
1 to `y`; block 1 reads `y` into `%r1`, then writes 1 to `x`. -/

def lb : Litmus where
  name := "lb"
  locs := [.x, .y]
  blocks := [
    [.constant "c1" 1,
     .makeToken "t0",
     .load .r0 "t1" .relaxed (some .device) .x (some "t0"),
     .store "t2" .relaxed (some .device) .y "c1" (some "t1")],
    [.constant "c1" 1,
     .makeToken "t0",
     .load .r1 "t1" .relaxed (some .device) .y (some "t0"),
     .store "t2" .relaxed (some .device) .x "c1" (some "t1")]]

#eval IO.println lb.print

theorem lb_shape : lb.tokensInOrder = true ∧ lb.allRelaxedDevice = true ∧ lb.locsDeclared = true ∧ lb.regsDistinct = true ∧
    lb.valuesDefined = true := by decide

theorem lb_sc : sameElems lb.scOutcomes
    [[(.r0, 0), (.r1, 0)], [(.r0, 0), (.r1, 1)], [(.r0, 1), (.r1, 0)]] = true := by decide

/-- iriw, independent reads of independent writes (Herding Cats Fig. 20). -/
def iriw : Litmus where
  name := "iriw"
  locs := [.x, .y]
  blocks := [
    [.constant "c1" 1, .makeToken "t0",
     .store "t1" .relaxed (some .device) .x "c1" (some "t0")],
    [.constant "c1" 1, .makeToken "t0",
     .store "t1" .relaxed (some .device) .y "c1" (some "t0")],
    [.makeToken "t0",
     .load .r0 "t1" .relaxed (some .device) .x (some "t0"),
     .load .r1 "t2" .relaxed (some .device) .y (some "t1")],
    [.makeToken "t0",
     .load .r2 "t1" .relaxed (some .device) .y (some "t0"),
     .load .r3 "t2" .relaxed (some .device) .x (some "t1")]]

theorem iriw_count : (interleavings iriw.ops).length = 180 := by decide +kernel

/-- SC forbids the outcome where the readers disagree about which write came first: block 2 sees
`x` written but not yet `y`, and block 3 sees `y` but not yet `x`. -/
theorem iriw_not_disagree : [(.r0, 1), (.r1, 0), (.r2, 1), (.r3, 0)] ∉ iriw.scOutcomes := by decide

end MemoryModel
