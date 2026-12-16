import FormalSemantics.TileIR.Semantics

/-!
# cuTile's loop splitter: the bounds it computes

From cuTile's output (`uv run experiments/loop_split_pair.py on`), the loop splitter's bounds:

    %cst_0_i32 = constant <i32: 0> : tile<i32>
    %cst_1_i32_4 = constant <i32: 1> : tile<i32>
    %1 = addi %arg7, %cst_1_i32_4 : tile<i32>
    %2 = mini %arg6, %1 signed : tile<i32>
    %3 = maxi %cst_0_i32, %1 signed : tile<i32>
    %for = for %loopIdx in (%cst_0_i32 to %2, step %cst_1_i32_3) ...
    %for_5 = for %loopIdx in (%3 to %arg6, step %cst_1_i32_3) ...

With the splitter off (`… off`), the one loop it splits:

    %for = for %loopIdx in (%cst_0_i32 to %arg6, step %cst_1_i32_3) : tile<i32>
        iter_values(%iterArg0 = %cst_0_f32) -> (tile<4xf32>) {
      %tile, %result_token = load_view_tko weak %pview[%loopIdx] token = %0 : ...
      %2 = cmpi less_than_or_equal %loopIdx, %arg7, signed : tile<i32> -> tile<i1>
      %3 = if %2 -> (tile<4xf32>) {
        %4 = addf %iterArg0, %tile  : tile<4xf32>
        yield %4 : tile<4xf32>
      } else {
        %4 = subf %iterArg0, %tile  : tile<4xf32>
        yield %4 : tile<4xf32>
      }
      continue %3 : tile<4xf32>
    }
-/

namespace TileIR

/-- The five straight-line statements before the two loops, with the splitter on. -/
def splitBounds : List Stmt := [
  ⟨["cst_0_i32"], .constant i32 0, [], []⟩,
  ⟨["cst_1_i32_4"], .constant i32 1, [], []⟩,
  ⟨["1"], .addi, ["arg7", "cst_1_i32_4"], []⟩,
  ⟨["2"], .mini .signed, ["arg6", "1"], []⟩,
  ⟨["3"], .maxi .signed, ["cst_0_i32", "1"], []⟩
]

/-- The `for` loop with the splitter off. -/
def loopOff : Stmt :=
  ⟨["for"], .for_ false, ["cst_0_i32", "arg6", "cst_1_i32_3", "cst_0_f32"], [
    ⟨["loopIdx", "iterArg0"], [
      ⟨["tile", "result_token"], .load_view_tko, ["pview", "loopIdx", "0"], []⟩,
      ⟨["2"], .cmpi .less_than_or_equal .signed, ["loopIdx", "arg7"], []⟩,
      ⟨["3"], .if_, ["2"], [
        ⟨[], [
          ⟨["4"], .addf, ["iterArg0", "tile"], []⟩,
          ⟨[], .yield, ["4"], []⟩]⟩,
        ⟨[], [
          ⟨["4"], .subf, ["iterArg0", "tile"], []⟩,
          ⟨[], .yield, ["4"], []⟩]⟩]⟩,
      ⟨[], .continue_, ["3"], []⟩]⟩]⟩

theorem splitBounds_sizes : Stmt.sizes splitBounds = 5 := by
  rfl

theorem loopOff_size : loopOff.size = 9 := by
  rfl

theorem loopOff_terminated : loopOff.terminated = true := by
  rfl

/-- An `if` whose then-block is missing its `yield`. -/
def badIf : Stmt :=
  ⟨["3"], .if_, ["2"], [⟨[], [⟨["4"], .addf, ["iterArg0", "tile"], []⟩]⟩]⟩

theorem badIf_not_terminated : badIf.terminated = false := by
  rfl

/-- The kernel arguments that `splitBounds` reads: `%arg6` is the trip count `n` and
`%arg7` is the bound `c` in the source's `if i <= c`. -/
def splitEnv (n c : I32) : Env :=
  (Env.empty.set "arg6" (.scalar 32 n)).set "arg7" (.scalar 32 c)

theorem splitBounds_10_3 :
    (do let ρ ← run (splitEnv 10 3) splitBounds; ρ.get "2") = .ok (.scalar 32 4) := by
  rfl

/-- `%2`, the first loop's upper bound, for every `n` and `c`. -/
theorem splitBounds_2 (n c : I32) :
    (do let ρ ← run (splitEnv n c) splitBounds; ρ.get "2")
      = .ok (.scalar 32 (mini .signed n (addi c 1))) := by
  rfl

/-- `%3`, the second loop's lower bound, for every `n` and `c`. -/
theorem splitBounds_3 (n c : I32) :
    (do let ρ ← run (splitEnv n c) splitBounds; ρ.get "3")
      = .ok (.scalar 32 (maxi .signed 0 (addi c 1))) := by
  rfl

/-- At `c = intMax` the first loop runs from 0 to `intMin`, so it never runs. -/
theorem splitBounds_intMax_2 :
    (do let ρ ← run (splitEnv 10 (BitVec.intMax 32)) splitBounds; ρ.get "2")
      = .ok (.scalar 32 (BitVec.intMin 32)) := by
  rw [splitBounds_2]
  rfl

/-- And the second loop runs from 0: every iteration takes the `else` branch, although
`i <= intMax` holds for every `i`. -/
theorem splitBounds_intMax_3 :
    (do let ρ ← run (splitEnv 10 (BitVec.intMax 32)) splitBounds; ρ.get "3")
      = .ok (.scalar 32 0) := by
  rw [splitBounds_3]
  rfl

end TileIR
