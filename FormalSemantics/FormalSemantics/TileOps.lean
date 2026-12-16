import FormalSemantics.Integers
import FormalSemantics.TileRep.ShapedTile

/-!
# Tile operations: `permute`, `reduce`

Spec:
* `permute`: "This operation logically is a change in the indexing of the tile."
  (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-permute)
* `reduce`: "using an associative and commutative function together with an identity value";
  "the exact evaluation order is implementation-defined".
  (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-reduce)

From cuTile's output (`uv run experiments/tile_ops.py`):

    %4 = permute %3 [1, 0] : tile<2x4xi32> -> tile<4x2xi32>
    %reduce = reduce %3 dim=1 identities=[0 : i32] : tile<2x4xi32> -> tile<2xi32>
    (%reduce_lhs: tile<i32>, %reduce_rhs: tile<i32>) {
      %7 = addi %reduce_lhs, %reduce_rhs : tile<i32>
      yield %7 : tile<i32>
    }
-/

namespace TileIR

/-- A 2x4 example: row `i`, column `j` holds `4 * i + j`. -/
def ex : ShapedTile [2, 4] Nat := fun (i, j, ()) => 4 * i.val + j.val

theorem ex_toList : ex.toList = [0, 1, 2, 3, 4, 5, 6, 7] := by rfl

/-! ## `permute` -/

/-- `permute %t [1, 0] : tile<m x n x α> -> tile<n x m x α>`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-permute)) -/
def permute10 {m n : Nat} {α : Type} (t : ShapedTile [m, n] α) : ShapedTile [n, m] α :=
  fun (i, j, ()) => t (j, i, ())

theorem permute10_permute10 {m n : Nat} {α : Type} (t : ShapedTile [m, n] α) :
    permute10 (permute10 t) = t := by rfl

/-- Transposing before or after an elementwise `addi` gives the same tile. -/
theorem permute10_addi {m n w : Nat} (a b : ShapedTile [m, n] (BitVec w)) :
    permute10 (fun i => addi (a i) (b i)) =
      fun i => addi (permute10 a i) (permute10 b i) := by rfl

theorem permute10_constant {m n : Nat} {α : Type} (c : α) :
    permute10 (fun _ => c : ShapedTile [m, n] α) = fun _ => c := by rfl

/-! ## `reduce` -/

/-- All but the first element: `t₁, …, tₙ`. -/
def ShapedTile.tail {n : Nat} {α : Type} (t : ShapedTile [n + 1] α) : ShapedTile [n] α :=
  fun (i, ()) => t (i.succ, ())

/-- Combine the elements with `f`, starting from the identity `e`: `f t₀ (f t₁ (… (f tₙ₋₁ e)))`.
The spec lets an implementation pick any order; this is one of them.
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-reduce)) -/
def reduce {α : Type} (f : α → α → α) (e : α) : {n : Nat} → ShapedTile [n] α → α
  | 0, _ => e
  | _ + 1, t => f (t (0, ())) (reduce f e t.tail)

/-- `reduce %t dim=1`: reduce each row, giving one element per row. -/
def reduceDim1 {m n : Nat} {α : Type} (f : α → α → α) (e : α) (t : ShapedTile [m, n] α) :
    ShapedTile [m] α :=
  fun (i, ()) => reduce f e (fun j => t (i, j))

theorem reduceDim1_ex : (reduceDim1 (· + ·) 0 ex).toList = [6, 22] := by rfl

theorem reduce_one {w : Nat} (t : ShapedTile [1] (BitVec w)) :
    reduce addi 0#w t = t (0, ()) := by
  simp [reduce, addi]

/-- The tail of a constant tile is a constant tile. Lets `rw` see through `ShapedTile.tail`. -/
theorem tail_const {n : Nat} {α : Type} (c : α) :
    ShapedTile.tail (fun _ => c : ShapedTile [n + 1] α) = fun _ => c := by rfl

theorem reduce_zeros {w n : Nat} :
    reduce addi 0#w (fun _ => 0#w : ShapedTile [n] (BitVec w)) = 0#w := by
  induction n
  . simp [reduce]
  . rename_i n ih
    simp [reduce, addi, tail_const]
    apply ih

theorem tail_addi {n w : Nat} (a b : ShapedTile [n + 1] (BitVec w)) :
    ShapedTile.tail (fun i => addi (a i) (b i)) = fun i => addi (a.tail i) (b.tail i) := by rfl

/-- Reducing an elementwise sum gives the sum of the reductions. -/
theorem reduce_addi {w n : Nat} (a b : ShapedTile [n] (BitVec w)) :
    reduce addi 0#w (fun i => addi (a i) (b i)) =
      addi (reduce addi 0#w a) (reduce addi 0#w b) := by
  induction n
  . simp [reduce, addi]
  . rename_i n ih
    simp only [reduce, tail_addi]
    rw [ih]
    simp [addi]
    ac_rfl

/-- The same for `reduce %t dim=1` on a 2-D tile, as in cuTile's output above. -/
theorem reduceDim1_addi {m n w : Nat} (a b : ShapedTile [m, n] (BitVec w)) :
    reduceDim1 addi 0#w (fun i => addi (a i) (b i)) =
      fun i => addi (reduceDim1 addi 0#w a i) (reduceDim1 addi 0#w b i) := by
  funext (i, ())
  exact reduce_addi (fun j => a (i, j)) (fun j => b (i, j))

end TileIR
