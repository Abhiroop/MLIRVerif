import FormalSemantics.Passes.Opt

/-!
# Checking another compiler

`validated` and `validated_correct` from README, for straight-line code.
-/

namespace TileIR

/-- The same statement, and neither has regions. -/
def Stmt.same : Stmt → Stmt → Bool
  | { results := rs, op := o, operands := xs, regions := [] },
    { results := rs', op := o', operands := xs', regions := [] } =>
    rs == rs' && o == o' && xs == xs'
  | _, _ => false

/-- The same statements, in the same order. -/
def refines : List Stmt → List Stmt → Bool
  | [], [] => true
  | st :: sts, st' :: sts' => st.same st' && refines sts sts'
  | _, _ => false

def validated (compilerPass : List Stmt → List Stmt) (p : List Stmt) : Option (List Stmt) :=
  let q := compilerPass p
  if refines q (opt p) then some q else none

theorem Stmt.same_eq {a b : Stmt} (h : a.same b = true) : a = b := by
  unfold Stmt.same at h
  split at h
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    rw [eq_of_beq h₁, eq_of_beq h₂, eq_of_beq h₃]
  · contradiction

theorem refines_eq {q r : List Stmt} (h : refines q r = true) : q = r := by
  induction q generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons _ _ => contradiction
  | cons a q ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      unfold refines at h
      rw [Bool.and_eq_true] at h
      rw [Stmt.same_eq h.1, ih h.2]

/-- If `validated` accepts the output and the source runs, the output gives the same
environment. -/
theorem validated_correct {compilerPass : List Stmt → List Stmt} {p q : List Stmt} {ρ ρ' : Env}
    (hv : validated compilerPass p = some q) (h : run ρ p = .ok ρ') : run ρ q = .ok ρ' := by
  sorry

end TileIR
