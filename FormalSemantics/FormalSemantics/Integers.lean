/-!
# Integers: `tile<i32>`, `constant`, `addi`

Spec (CUDA Tile IR 13.5): https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html
Each operation's section is that URL with `#cuda-tile-<op>` appended, e.g. `#cuda-tile-addi`.

`tile<i32>` is a tile with no dimensions: one 32-bit integer.
Spec: "We store all integers in a two's complement representation".
(https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#integer-arithmetic)

`i32` is signless: it fixes the number of bits, not how to read them. An operation
that cares chooses a reading, which in Lean is `toNat` (unsigned) or `toInt` (signed).
`constant <i32: 1> : tile<i32>` is `1#32`.

From cuTile's output (`uv run experiments/loop_split_pair.py on`):

    %cst_1_i32_4 = constant <i32: 1> : tile<i32>
    %1 = addi %arg7, %cst_1_i32_4 : tile<i32>
-/

namespace TileIR

abbrev I32 := BitVec 32

/-- `addi %x, %y`, at any width.
[Spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-addi):
"The default semantics are wrap-around semantics on overflow or underflow." -/
def addi {w : Nat} (x y : BitVec w) : BitVec w := x + y

/-! ## Theorems -/

theorem addi_allOnes_one : addi 0xFFFFFFFF#32 1#32 = 0#32 := by rfl

example : 0xFFFFFFFF#32 + 1#32 = 0#32 := by decide

theorem addi_intMax_one : addi (BitVec.intMax 32) 1 = BitVec.intMin 32 := by rfl

theorem addi_zero_4bit : ∀ x : BitVec 4, addi x 0#4 = x := by decide

theorem addi_comm_4bit : ∀ x y : BitVec 4, addi x y = addi y x := by decide

theorem addi_zero {w : Nat} (x : BitVec w) : addi x 0#w = x := by
  unfold addi
  rw [BitVec.add_zero]

theorem zero_addi {w : Nat} (x : BitVec w) : addi 0#w x = x := by
  unfold addi
  simp only [BitVec.zero_add]

theorem addi_comm {w : Nat} (x y : BitVec w) : addi x y = addi y x := by
  exact BitVec.add_comm x y

/-- MLIR's `arith` dialect folds `addi (addi x c1) c2`, with `c1` and `c2` constant,
into `addi x (c1 + c2)`. -/
theorem addi_addi_const {w : Nat} (x c1 c2 : BitVec w) :
    addi (addi x c1) c2 = addi x (addi c1 c2) := by
  exact BitVec.add_assoc x c1 c2

/-- Read as signed, adding 1 can make a number smaller. `slt` is signed `<`. -/
theorem addi_one_slt : ∃ x : I32, (addi x 1).slt x = true := by
  refine ⟨BitVec.intMax 32, ?_⟩
  rfl

end TileIR
