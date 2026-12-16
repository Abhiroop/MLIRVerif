import FormalSemantics.TileIR.Semantics

/-!
# Passes
Correctness composition.
Composition of proven correct compiler passes is correct. Inspired from Compcert:
[`Compiler.v`](https://github.com/AbsInt/CompCert/blob/master/driver/Compiler.v).
-/

namespace TileIR

/-- A pass over straight-line code. -/
abbrev Pass := List Stmt → List Stmt

/-- If a program runs, its output runs and gives the same environment. The environments are
equal, so a pass that removes dead code is not `Correct` in this sense. -/
def Pass.Correct (o : Pass) : Prop :=
  ∀ {ρ ρ' : Env} {p : List Stmt}, run ρ p = .ok ρ' → run ρ (o p) = .ok ρ'

/-- `o₁`, then `o₂`. -/
def Pass.andThen (o₁ o₂ : Pass) : Pass := fun p => o₂ (o₁ p)

theorem Pass.andThen_correct {o₁ o₂ : Pass} (h₁ : o₁.Correct) (h₂ : o₂.Correct) :
    (o₁.andThen o₂).Correct := by
  intro ρ ρ' p h
  simp [Pass.andThen]
  have h' := h₁ h
  exact h₂ h'

end TileIR
