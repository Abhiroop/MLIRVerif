import FormalSemantics.Integers

/-!
# Tiles: `constant`, elementwise `addi`, `permute`, `reduce`

A tile `tile<2x4xi32>` has a fixed shape. We model it as a function from positions to
elements: `Fin 2 → Fin 4 → I32`. Only ranks 1 and 2 for now.

Spec:
* `constant`: "the tile is filled with identical values for all elements"
  (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-constant)
* `addi`: "addi(x, y)_i = x_i + y_i"
  (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-addi)
* `permute`: "This operation logically is a change in the indexing of the tile."
  (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-permute)
* `reduce`: "using an associative and commutative function together with an identity value";
  "the exact evaluation order is implementation-defined".
  (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-reduce)

From cuTile's output (`uv run experiments/tile_ops.py`):

    %1 = addi %tile, %tile_19 : tile<2x4xi32>
    %cst_0_i32_21 = constant <i32: 0> : tile<2x4xi32>
    %2 = addi %1, %cst_0_i32_21 : tile<2x4xi32>
    %4 = permute %3 [1, 0] : tile<2x4xi32> -> tile<4x2xi32>
    %reduce = reduce %3 dim=1 identities=[0 : i32] : tile<2x4xi32> -> tile<2xi32>
    (%reduce_lhs: tile<i32>, %reduce_rhs: tile<i32>) {
      %7 = addi %reduce_lhs, %reduce_rhs : tile<i32>
      yield %7 : tile<i32>
    }
-/

namespace TileIR

/-- `tile<n x α>`: the element at each of the positions `0, …, n - 1`. -/
abbrev Tile (n : Nat) (α : Type) := Fin n → α

/-- `tile<m x n x α>`: the element at row `i` and column `j`. -/
abbrev Tile2 (m n : Nat) (α : Type) := Fin m → Fin n → α

/-- The elements in order, so that `#eval` can show a tile. -/
def Tile.toList {n : Nat} {α : Type} (t : Tile n α) : List α := List.ofFn t

/-- The rows in order. -/
def Tile2.toList {m n : Nat} {α : Type} (t : Tile2 m n α) : List (List α) :=
  List.ofFn (fun i => List.ofFn (t i))

/-- A 2x4 example: row `i`, column `j` holds `4 * i + j`. -/
def ex : Tile2 2 4 Nat := fun i j => 4 * i.val + j.val

/-- `constant <c> : tile<m x n x α>`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-constant)) -/
def constant {m n : Nat} {α : Type} (c : α) : Tile2 m n α :=
  fun _ _ => c

/-- `addi %a, %b : tile<n x iw>`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-addi)) -/
def addiT {n w : Nat} (a b : Tile n (BitVec w)) : Tile n (BitVec w) :=
  fun i => a i + b i

/-- `addi %a, %b : tile<m x n x iw>` -/
def addiT2 {m n w : Nat} (a b : Tile2 m n (BitVec w)) : Tile2 m n (BitVec w) :=
  fun i j => a i j + b i j

/-- `permute %t [1, 0] : tile<m x n x α> -> tile<n x m x α>`
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-permute)) -/
def permute10 {m n : Nat} {α : Type} (t : Tile2 m n α) : Tile2 n m α :=
  fun i j => t j i

/-- All but the first element: `t₁, …, tₙ`. -/
def Tile.tail {n : Nat} {α : Type} (t : Tile (n + 1) α) : Tile n α :=
  fun i => t (.succ i)

/-- Combine the elements with `f`, starting from the identity `e`: `f t₀ (f t₁ (… (f tₙ₋₁ e)))`.
The spec lets an implementation pick any order; this is one of them.
([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-reduce)) -/
def reduce {α : Type} (f : α → α → α) (e : α) : {n : Nat} → Tile n α → α
  | 0, _ => e
  | _ + 1, t => f (t 0) (reduce f e t.tail)

/-- `reduce %t dim=1`: reduce each row, giving one element per row. -/
def reduceDim1 {m n : Nat} {α : Type} (f : α → α → α) (e : α) (t : Tile2 m n α) : Tile m α :=
  fun i => reduce f e (t i)

/-! ## Theorems -/

theorem constant_apply {m n : Nat} {α : Type} (c : α) (i : Fin m) (j : Fin n) :
    (constant c : Tile2 m n α) i j = c := by
  simp [constant]

theorem ex_one_two : ex 1 2 = 6 := by decide

/-- `addi` on tiles commutes, because it does at every position. -/
theorem addiT_comm {n w : Nat} (a b : Tile n (BitVec w)) : addiT a b = addiT b a := by
  funext i
  unfold addiT
  exact addi_comm (a i) (b i)

theorem addiT2_comm {m n w : Nat} (a b : Tile2 m n (BitVec w)) :
    addiT2 a b = addiT2 b a := by
  funext i j
  unfold addiT2
  exact addi_comm (a i j) (b i j)

/-- cuTile's output above computes `%2 = addi %1, <zeros>`. This says `%2` is just `%1`. -/
theorem addiT2_zero {m n w : Nat} (t : Tile2 m n (BitVec w)) :
    addiT2 t (constant 0#w) = t := by
  funext i j
  unfold addiT2
  simp [constant]

theorem permute10_permute10 {m n : Nat} {α : Type} (t : Tile2 m n α) :
    permute10 (permute10 t) = t := by
  funext i j
  unfold permute10
  rfl

/-- Transposing before or after an elementwise `addi` gives the same tile. -/
theorem permute10_addiT2 {m n w : Nat} (a b : Tile2 m n (BitVec w)) :
    permute10 (addiT2 a b) = addiT2 (permute10 a) (permute10 b) := by
  funext i j
  simp [permute10, addiT2]

theorem permute10_constant {m n : Nat} {α : Type} (c : α) :
    permute10 (constant c : Tile2 m n α) = constant c := by
  funext i j
  simp [permute10, constant]

/-- The tail of a constant tile is a constant tile. Lets `rw` see through `Tile.tail`. -/
theorem tail_const {n : Nat} {α : Type} (c : α) :
    Tile.tail (fun (_ : Fin (n + 1)) => c) = fun _ => c := rfl

theorem reduceDim1_ex : (reduceDim1 (· + ·) 0 ex).toList = [6, 22] := by
  unfold reduceDim1
  simp [reduce, Tile.tail, Tile.toList, ex]
  decide

theorem reduce_one {w : Nat} (t : Tile 1 (BitVec w)) : reduce addi 0#w t = t 0 := by
  simp [reduce, addi]

theorem reduce_zeros {w n : Nat} : reduce addi 0#w (fun (_ : Fin n) => 0#w) = 0#w := by
  induction n
  . simp [reduce]
  . rename_i n ih
    simp [reduce, addi, tail_const]
    apply ih

theorem tail_addiT {n w : Nat} (a b : Tile (n + 1) (BitVec w)) :
    (addiT a b).tail = addiT a.tail b.tail := by
  funext i
  simp [addiT, Tile.tail]

/-- Reducing an elementwise sum gives the sum of the reductions. -/
theorem reduce_addiT {w n : Nat} (a b : Tile n (BitVec w)) :
    reduce addi 0#w (addiT a b) = addi (reduce addi 0#w a) (reduce addi 0#w b) := by
  induction n
  . simp [reduce, addi]
  . rename_i n ih
    simp [reduce, addi, addiT, tail_addiT]
    rw [ih]
    simp [addi]
    ac_rfl

/-- The same for `reduce %t dim=1` on a 2-D tile, as in cuTile's output above. -/
theorem reduceDim1_addiT2 {m n w : Nat} (a b : Tile2 m n (BitVec w)) :
    reduceDim1 addi 0#w (addiT2 a b) =
      addiT (reduceDim1 addi 0#w a) (reduceDim1 addi 0#w b) := by
  funext i
  have h := reduce_addiT (a i) (b i)
  simp [reduceDim1, addiT]
  exact h

end TileIR
