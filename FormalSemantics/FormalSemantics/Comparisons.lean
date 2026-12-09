import FormalSemantics.Integers

/-!
# Comparisons and `i1`: `cmpi`, `mini`, `maxi`, `select`, `xori`

`tile<i1>` holds 1-bit values. We model `i1` as `Bool`, with `1` as `true`.

Spec:
* `cmpi`: "The result is `1` if the comparison is true and `0` otherwise."
  Predicates: `equal`, `not_equal`, `less_than`, `less_than_or_equal`, `greater_than`,
  `greater_than_or_equal`. Signedness: `signed` or `unsigned`.
* `mini`: `x` if `x ≤ y`, `y` if `x > y`. `maxi`: `x` if `x ≥ y`, `y` if `x < y`.
* `select`: "chooses values based on the binary conditions supplied as the `cond` operand."
* `xori`: "the element-wise bitwise exclusive or (XOR)".

From cuTile's output, with the splitter on and then off:

    %2 = mini %arg6, %1 signed : tile<i32>
    %3 = maxi %cst_0_i32, %1 signed : tile<i32>

    %2 = cmpi less_than_or_equal %loopIdx, %arg7, signed : tile<i32> -> tile<i1>
-/

namespace TileIR

/-- How an operation reads its operands. -/
inductive Signedness where
  | signed
  | unsigned

/-- The predicates of `cmpi`. -/
inductive CmpPred where
  | equal
  | not_equal
  | less_than
  | less_than_or_equal
  | greater_than
  | greater_than_or_equal

/-- `x < y`, reading both as signed or both as unsigned. -/
def lessThan {w : Nat} (s : Signedness) (x y : BitVec w) : Bool :=
  match s with
  | .signed   => x.slt y
  | .unsigned => x.ult y

/-- `cmpi p %x, %y, s`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-cmpi)) -/
def cmpi {w : Nat} (p : CmpPred) (s : Signedness) (x y : BitVec w) : Bool :=
  match p with
  | .equal => x == y
  | .not_equal => not (x == y)
  | .less_than => lessThan s x y
  | .less_than_or_equal => not (lessThan s y x)
  | .greater_than => lessThan s y x
  | .greater_than_or_equal => not (lessThan s x y)

/-- `select %c, %t, %f`, for values of any type.
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-select)) -/
def select {α : Type} (c : Bool) (t f : α) : α :=
  if c then t else f

/-- `xori %a, %b` on `i1`.
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-xori)) -/
def xori (a b : Bool) : Bool := a ^^ b

/-- `mini %x, %y s`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-mini)) -/
def mini {w : Nat} (s : Signedness) (x y : BitVec w) : BitVec w :=
  if cmpi .less_than_or_equal s x y then x else y

/-- `maxi %x, %y s`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-maxi)) -/
def maxi {w : Nat} (s : Signedness) (x y : BitVec w) : BitVec w :=
  if cmpi .greater_than_or_equal s x y then x else y

/-- The predicate that holds exactly when `p` does not. -/
def CmpPred.negate (p : CmpPred) : CmpPred :=
  match p with
  | .equal => .not_equal
  | .not_equal => .equal
  | .less_than => .greater_than_or_equal
  | .less_than_or_equal => .greater_than
  | .greater_than => .less_than_or_equal
  | .greater_than_or_equal => .less_than

/-! ## Theorems -/

theorem cmpi_signed_unsigned :
    ∃ x y : I32, cmpi .less_than .signed x y ≠ cmpi .less_than .unsigned x y := by
    refine ⟨0xFFFFFFFF#32, ?_⟩
    refine ⟨0#32, ?_⟩
    decide

/-- [Spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-cmpi):
"no difference between "signed" and "unsigned" when performing equality". -/
theorem cmpi_equal_signedness {w : Nat} (s s' : Signedness) (x y : BitVec w) :
    cmpi .equal s x y = cmpi .equal s' x y := by rfl

theorem cmpi_greater_than {w : Nat} (s : Signedness) (x y : BitVec w) :
    cmpi .greater_than s x y = cmpi .less_than s y x := by rfl

theorem select_true {α : Type} (t f : α) : select true t f = t := rfl

theorem xori_false (c : Bool) : xori c false = c := by
  cases c with
  | false => rfl
  | true => rfl

theorem xori_true (c : Bool) : xori c true = !c := by rfl

theorem select_same {α : Type} (c : Bool) (x : α) : select c x x = x := by
  cases c
  . rfl
  . rfl

theorem select_false_true (c : Bool) : select c false true = xori c true := by
  cases c
  . rfl
  . rfl

/-- Negating the condition swaps the branches. -/
theorem select_xori_true {α : Type} (c : Bool) (t f : α) :
    select (xori c true) t f = select c f t := by
  cases c
  . rfl
  . rfl

theorem maxi_self {w : Nat} (s : Signedness) (x : BitVec w) : maxi s x x = x := by
  unfold maxi
  split <;> rfl

theorem mini_self {w : Nat} (s : Signedness) (x : BitVec w) : mini s x x = x := by
  unfold mini
  split
  . rfl
  . rfl

theorem mini_comm_4bit : ∀ x y : BitVec 4, mini .signed x y = mini .signed y x := by decide

/-- MLIR's `arith-expand` pass turns a minimum into a comparison and a `select`. -/
theorem mini_eq_select {w : Nat} (s : Signedness) (x y : BitVec w) :
    mini s x y = select (cmpi .less_than_or_equal s x y) x y := by
  unfold mini
  split
  . rename_i h
    rw [h]
    rfl
  . rename_i h
    simp at h
    rw [h]
    rfl

/-- MLIR's `arith` dialect rewrites `xori (cmpi p x y) true` into `cmpi (negate p) x y`. -/
theorem xori_cmpi_true {w : Nat} (p : CmpPred) (s : Signedness) (x y : BitVec w) :
    xori (cmpi p s x y) true = cmpi p.negate s x y := by
  unfold xori
  simp
  cases p <;> simp [cmpi, CmpPred.negate]

/-- cuTile's loop splitter replaces `i <= c` by `i < c + 1`. At 4 bits that is right
whenever `c` is not the largest value. -/
theorem le_eq_lt_succ_4bit : ∀ i c : BitVec 4, c ≠ BitVec.intMax 4 →
    cmpi .less_than_or_equal .signed i c = cmpi .less_than .signed i (addi c 1) := by
  simp [cmpi, lessThan, addi]
  decide

/-- At 32 bits there are inputs where it is wrong. -/
theorem le_ne_lt_succ : ∃ i c : I32,
    cmpi .less_than_or_equal .signed i c ≠ cmpi .less_than .signed i (addi c 1) := by
      refine ⟨1#32, ?_⟩
      refine ⟨BitVec.intMax 32, ?_⟩
      decide

end TileIR
