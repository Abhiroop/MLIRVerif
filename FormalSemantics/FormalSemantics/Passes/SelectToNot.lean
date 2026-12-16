import FormalSemantics.Passes.Pass
import FormalSemantics.Passes.Rewrite

/-!
# A rewrite rule: `select %p, false, true → xori %p, true`

`SelectI1ToNot`, from cuda-tile's
[`OpsCanonicalization.td`](https://github.com/NVIDIA/cuda-tile/blob/main/lib/Dialect/CudaTile/IR/OpsCanonicalization.td):

    // select(pred, false, true) => not(pred)
    def SelectI1ToNot :
        Pat<(CudaTile_SelectOp $pred, $falseVal, $trueVal),
            (CudaTile_XOrIOp $pred, $trueVal),
            [(IsConstFalseVal $falseVal), (IsConstTrueVal $trueVal)]>;
-/

namespace TileIR

/-! ## The rule on one operation -/

/-- The rule on one bit. -/
theorem select_false_true_bit (b : BitVec 1) :
    select (b == .ofBool true) (BitVec.ofBool false) (.ofBool true) = b ^^^ .ofBool true := by
  sorry

/-- The rule on tiles of any shape. -/
theorem evalOp_select_xori {p : Value} {s s' : Shape} {ws : List Value}
    (h : evalOp .select [p, .splat s false, .splat s' true] = .ok ws) :
    evalOp .xori [p, .splat s' true] = .ok ws := by
  sorry

/-! ## The pass -/

/-- `SelectI1ToNot` on one statement: `%r = select %p, %f, %t` becomes `%r = xori %p, %t` if
`%f` is known to be false and `%t` to be true. Any other statement stays as it is. -/
def selectI1ToNot : Rule := fun K st =>
  sorry

def selectToNot : Pass := rewrite selectI1ToNot .empty

/-- cuda-tile's test
[`test_if_yield_xor`](https://github.com/NVIDIA/cuda-tile/blob/main/test/Dialect/CudaTile/canonicalize.mlir),
with its `if` already turned into a `select`. -/
def isZero : List Stmt := [
  ⟨["a"], .constant i32 0, [], []⟩,
  ⟨["cond"], .cmpi .equal .signed, ["arg1", "a"], []⟩,
  ⟨["true"], .constant (.tile [] (.i 1)) 1, [], []⟩,
  ⟨["false"], .constant (.tile [] (.i 1)) 0, [], []⟩,
  ⟨["1"], .select, ["cond", "false", "true"], []⟩
]

/-- The test expects `xori %cond, %true`. -/
def isZeroOpt : List Stmt := [
  ⟨["a"], .constant i32 0, [], []⟩,
  ⟨["cond"], .cmpi .equal .signed, ["arg1", "a"], []⟩,
  ⟨["true"], .constant (.tile [] (.i 1)) 1, [], []⟩,
  ⟨["false"], .constant (.tile [] (.i 1)) 0, [], []⟩,
  ⟨["1"], .xori, ["cond", "true"], []⟩
]

theorem selectToNot_isZero : selectToNot isZero = isZeroOpt := by
  sorry

/-- A `select` whose operands have different shapes. -/
def badSelect : List Stmt := [
  ⟨["t"], .constant (.tile [] (.i 1)) 1, [], []⟩,
  ⟨["f"], .constant (.tile [2] (.i 1)) 0, [], []⟩,
  ⟨["1"], .select, ["t", "f", "t"], []⟩
]

/-- `selectToNot` can turn an error into a result. -/
theorem selectToNot_not_equal :
    run .empty badSelect = .error "expected tile<2xi1>, got tile<i1>" ∧
      ∃ ρ', run .empty (selectToNot badSelect) = .ok ρ' := by
  sorry

/-! ## Correctness -/

/-- The operands of the `select` and of the `xori` that replaces it. -/
theorem getAll_select_xori {ρ : Env} {p f t : Var} {s s' : Shape} {vs : List Value}
    (hf : ρ f = some (.splat s false)) (ht : ρ t = some (.splat s' true))
    (h : ρ.getAll [p, f, t] = .ok vs) :
    ∃ v, vs = [v, .splat s false, .splat s' true] ∧
      ρ.getAll [p, t] = .ok [v, .splat s' true] := by
  rw [Env.getAll_cons] at h
  have ⟨v, hp, h⟩ := bind_ok h
  rw [Env.getAll_cons, Env.getAll_cons, Env.getAll_nil, Env.get_ok hf, Env.get_ok ht] at h
  cases h
  refine ⟨v, rfl, ?_⟩
  rw [Env.getAll_cons, Env.getAll_cons, Env.getAll_nil, hp, Env.get_ok ht]
  rfl

theorem selectI1ToNot_correct : selectI1ToNot.Correct := by
  sorry

theorem selectToNot_correct : selectToNot.Correct := by
  sorry

end TileIR
