import FormalSemantics.TileIR.Semantics

/-!
# Rewriting a program with a rule

A rule rewrites one statement, given the constants known at that point. `rewrite` applies it
to every statement of a program.
-/

namespace TileIR

/-! ## Known constants -/

/-- `constant <i1: b> : tile<s x i1>`: `b` at every position. -/
def Value.splat (s : Shape) (b : Bool) : Value := .intTile s 1 (fun _ => .ofBool b)

/-- The names known to hold a constant `i1` tile, each with its value. cuda-tile's
`getConstantBoolValue` answers the same question by looking up the operand's `constant`. -/
abbrev Known := Var → Option Bool

def Known.empty : Known := fun _ => none

/-- What is known after `st`. A name that `st` defines again loses its old value. -/
def Known.update (K : Known) (st : Stmt) : Known :=
  match st with
  | { results := [r], op := .constant (.tile _ (.i 1)) c, operands := [], regions := [] } =>
    fun x => if x = r then some (BitVec.ofInt 1 c == .ofBool true) else K x
  | { results, .. } => fun x => if x ∈ results then none else K x

/-- What `K` says is true of `ρ`. CompCert's constant propagation uses the same kind of
invariant, `ematch`
([`Constpropproof.v`](https://github.com/AbsInt/CompCert/blob/master/backend/Constpropproof.v)). -/
def Agrees (K : Known) (ρ : Env) : Prop :=
  ∀ x b, K x = some b → ∃ s, ρ x = some (.splat s b)

theorem agrees_empty (ρ : Env) : Agrees .empty ρ := by
  sorry

/-! ## The invariant holds after each statement -/

theorem ofBool_beq_true (b : BitVec 1) : BitVec.ofBool (b == .ofBool true) = b := by
  revert b
  decide

theorem update_correct {K : Known} {ρ ρ' : Env} {st : Stmt} (hK : Agrees K ρ)
    (h : evalStmt ρ st = .ok ρ') : Agrees (K.update st) ρ' := by
  sorry

/-! ## Rules -/

/-- Rewrites one statement, given what is known before it. -/
abbrev Rule := Known → Stmt → Stmt

/-- If a statement runs, the rewritten one gives the same environment. -/
def Rule.Correct (rule : Rule) : Prop :=
  ∀ {K : Known} {ρ ρ' : Env} {st : Stmt},
    Agrees K ρ → evalStmt ρ st = .ok ρ' → evalStmt ρ (rule K st) = .ok ρ'

def rewrite (rule : Rule) (K : Known) : List Stmt → List Stmt
  | [] => []
  | st :: sts => rule K st :: rewrite rule (K.update st) sts

theorem rewrite_correct {rule : Rule} (hr : rule.Correct) {K : Known} {ρ ρ' : Env}
    {p : List Stmt} (hK : Agrees K ρ) (h : run ρ p = .ok ρ') :
    run ρ (rewrite rule K p) = .ok ρ' := by
  sorry

end TileIR
