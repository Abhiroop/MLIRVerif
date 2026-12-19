import FormalSemantics.Integers
import FormalSemantics.Comparisons
import FormalSemantics.TileIR.SSASyntax

/-!
# Tile IR semantics

An evaluator for straight-line code.

Spec (CUDA Tile IR 13.5): https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html
-/

namespace TileIR

/-! ## Values and environments -/

/-- A value carries its type. `intTile s w t` is a `tile<s x iw>`; `i1` is `w = 1`.

    This is the classic Haskell existential trick: the shape and width are stored
    in the value instead of appearing in its type.
    Value is the domain where we will interpret the syntax, so a single type has to
    hold tiles of every shape and width (Env and List Value need this).
    (CompCert's `val` plays the same role.)
-/
inductive Value where
  | intTile (s : Shape) (w : Nat) (t : ShapedTile s (BitVec w))

def Value.ty : Value → Ty
  | .intTile s w _ => .tile s (.i w)

/-- A rank-0 tile holding `x`. -/
def Value.scalar (w : Nat) (x : BitVec w) : Value := .intTile [] w (fun _ => x)

theorem Value.ty_scalar (w : Nat) (x : BitVec w) : (Value.scalar w x).ty = .tile [] (.i w) := by
  rfl

/-- Shows elements read as signed, as MLIR prints them, except `i1`, which shows `0` or `1`. -/
instance : Repr Value where
  reprPrec v _ := match v with
    | .intTile s w t =>
      let elems := t.toList.map fun x => if w = 1 then (x.toNat : Int) else x.toInt
      let shown := match s with
        | [] => toString (elems.headD 0)
        | _ => toString elems
      s!"{shown} : {(Ty.tile s (.i w)).toString}"

/-- The tile block's register file: the value of each name defined so far. -/
def Env := Var → Option Value

def Env.empty : Env := fun _ => none

/-- `ρ` with `x` now naming `v`. -/
def Env.set (ρ : Env) (x : Var) (v : Value) : Env :=
  fun x' => if x = x' then some v else ρ x'

theorem Env.set_same (ρ : Env) (x : Var) (v : Value) : ρ.set x v x = some v := by
  unfold Env.set
  split
  . rfl
  . rename_i h_not
    contradiction

theorem Env.set_other (ρ : Env) (x y : Var) (v : Value) (h : y ≠ x) :
    ρ.set x v y = ρ y := by
  unfold Env.set
  split
  . rename_i h_eq
    exact (absurd h_eq (by exact h.symm))
  . rfl

/-! ## Operations on values -/

/-- `v`'s elements, if `v` is a `tile<s x iw>`. -/
def Value.asIntTile (s : Shape) (w : Nat) : Value → Except String (ShapedTile s (BitVec w))
  | .intTile s' w' t =>
    match decEq s' s, decEq w' w with
    | .isTrue rfl, .isTrue rfl => pure t
    | _, _ =>
      throw s!"expected {(Ty.tile s (.i w)).toString}, got {(Ty.tile s' (.i w')).toString}"

-- Scalar semantics comes from `Integers.lean` or `Comparisons.lean`.
/--
`%1 = addi %arg7, %cst_1_i32_4` calls `evalOp .addi [.scalar 32 3, .scalar 32 1]` when
`%arg7` is 3 and `%cst_1_i32_4` is 1.

The operands must agree on shape and width, but a `Value`'s type doesn't show either. So the
pattern opens one operand, and the others are checked against it:

    | .addi, [.intTile s w a, b] => do   -- `a : ShapedTile s (BitVec w)`, `b : Value`
      let b ← b.asIntTile s w            -- now `b : ShapedTile s (BitVec w)` too, or an error
      pure [.intTile s w (fun i => addi (a i) (b i))]

A Tile IR operation might return a collection of values.
-/
def evalOp : OpKind → List Value → Except String (List Value)
  | .constant (.tile s (.i w)) c, [] => pure [.intTile s w (fun _ => BitVec.ofInt w c)]
  | .addi, [.intTile s w a, b] => do
    let b ← b.asIntTile s w
    pure [.intTile s w (fun i => addi (a i) (b i))]
  | .mini sg, [.intTile s w a, b] => do
    let b ← b.asIntTile s w
    pure [.intTile s w (fun i => mini sg (a i) (b i))]
  | .maxi sg, [.intTile s w a, b] => do
    let b ← b.asIntTile s w
    pure [.intTile s w (fun i => maxi sg (a i) (b i))]
  | .cmpi p sg, [.intTile s w a, b] => do
    let b ← b.asIntTile s w
    pure [.intTile s 1 (fun i => BitVec.ofBool (cmpi p sg (a i) (b i)))]
  | .select, [c, .intTile s w t, f] => do
    let c ← c.asIntTile s 1
    let f ← f.asIntTile s w
    pure [.intTile s w (fun i => select (c i == BitVec.ofBool true) (t i) (f i))]
  | .xori, [.intTile s w a, b] => do
    let b ← b.asIntTile s w
    pure [.intTile s w (fun i => a i ^^^ b i)]
  | op, _ => throw s!"{repr op}: no rule for these operands"

theorem evalOp_addi_scalar (x y : I32) :
    evalOp .addi [.scalar 32 x, .scalar 32 y] = .ok [.scalar 32 (addi x y)] := by
  rfl

/-- Adding an `i32` to an `i1` is an error. -/
theorem evalOp_addi_mismatch (x : I32) (y : BitVec 1) :
    evalOp .addi [.scalar 32 x, .scalar 1 y]
      = .error "expected tile<i32>, got tile<i1>" := by
  rfl

theorem evalOp_cmpi_scalar (p : CmpPred) (sg : Signedness) (x y : I32) :
    evalOp (.cmpi p sg) [.scalar 32 x, .scalar 32 y]
      = .ok [.scalar 1 (.ofBool (cmpi p sg x y))] := by
  rfl

theorem evalOp_select_scalar (c : Bool) (t f : I32) :
    evalOp .select [.scalar 1 (.ofBool c), .scalar 32 t, .scalar 32 f]
      = .ok [.scalar 32 (select c t f)] := by
    cases c
    . rfl
    . rfl

theorem xori_ofBool (a b : Bool) :
    BitVec.ofBool a ^^^ BitVec.ofBool b = .ofBool (xori a b) := by
  simp
  rfl

/-- `evalOp`'s bitwise `xori` agrees with `xori` from `Comparisons.lean`. -/
theorem evalOp_xori_scalar (a b : Bool) :
    evalOp .xori [.scalar 1 (.ofBool a), .scalar 1 (.ofBool b)]
      = .ok [.scalar 1 (.ofBool (xori a b))] := by
  rw [←xori_ofBool]
  rfl

/-! ## Running straight-line code -/

def Env.get (ρ : Env) (x : Var) : Except String Value :=
  match ρ x with
  | some v => pure v
  | none => throw s!"%{x} is not defined"

def Env.getAll (ρ : Env) (xs : List Var) : Except String (List Value) :=
  xs.mapM ρ.get

/-- Names the results, in order. -/
def Env.setAll (ρ : Env) : List Var → List Value → Except String Env
  | [], [] => pure ρ
  | x :: xs, v :: vs => (ρ.set x v).setAll xs vs
  | _, _ => throw "wrong number of results"

/-- Runs one statement without regions. -/
def evalStmt (ρ : Env) (st : Stmt) : Except String Env :=
  match st with
  | { results, op, operands, regions := [] } => do
    let operandVals ← ρ.getAll operands      -- ρ(a⃗) = v⃗
    let resVals     ← evalOp op operandVals  -- δ(op, v⃗) = w⃗
    ρ.setAll results resVals                 -- ρ[r⃗ ↦ w⃗]
  | { op, regions := _ :: _, .. } => throw s!"{repr op}: regions aren't modelled yet"

def run (ρ : Env) : List Stmt → Except String Env
  | [] => pure ρ
  | st :: sts => do
    let ρ' ← evalStmt ρ st
    run ρ' sts

/-! ## Taking a successful run apart -/

/-- If `e >>= f` succeeds, so did `e`, and `f` succeeded on its result. This is CompCert's
[`bind_inversion`](https://github.com/AbsInt/CompCert/blob/master/common/Errors.v). -/
theorem bind_ok {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {b : β}
    (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error m => contradiction
  | ok a => exact ⟨a, rfl, h⟩

theorem Value.asIntTile_self (s : Shape) (w : Nat) (t : ShapedTile s (BitVec w)) :
    (Value.intTile s w t).asIntTile s w = .ok t := by
  unfold Value.asIntTile
  dsimp only
  rw [Subsingleton.elim (decEq s s) (.isTrue rfl), Subsingleton.elim (decEq w w) (.isTrue rfl)]
  rfl

/-- If the check succeeds, `v` was a `tile<s x iw>`. -/
theorem Value.asIntTile_ok {v : Value} {s : Shape} {w : Nat} {t : ShapedTile s (BitVec w)}
    (h : v.asIntTile s w = .ok t) : v = .intTile s w t := by
  cases v with
  | intTile s' w' t' =>
    unfold Value.asIntTile at h
    dsimp only at h
    by_cases hs : s' = s
    · subst hs
      rw [Subsingleton.elim (decEq s' s') (.isTrue rfl)] at h
      by_cases hw : w' = w
      · subst hw
        rw [Subsingleton.elim (decEq w' w') (.isTrue rfl)] at h
        cases h
        rfl
      · rw [Subsingleton.elim (decEq w' w) (.isFalse hw)] at h
        contradiction
    · rw [Subsingleton.elim (decEq s' s) (.isFalse hs)] at h
      contradiction

theorem Env.get_ok {ρ : Env} {x : Var} {v : Value} (h : ρ x = some v) : ρ.get x = .ok v := by
  unfold Env.get
  rw [h]
  rfl

theorem Env.getAll_nil (ρ : Env) : ρ.getAll [] = .ok [] := rfl

theorem Env.getAll_cons (ρ : Env) (x : Var) (xs : List Var) :
    ρ.getAll (x :: xs) = (do let v ← ρ.get x; let vs ← ρ.getAll xs; pure (v :: vs)) :=
  List.mapM_cons

/-- Naming results doesn't change any other name. -/
theorem Env.setAll_other {ρ ρ' : Env} {xs : List Var} {vs : List Value} {y : Var}
    (h : ρ.setAll xs vs = .ok ρ') (hy : y ∉ xs) : ρ' y = ρ y := by
  induction xs generalizing ρ vs with
  | nil =>
    cases vs with
    | nil => cases h; rfl
    | cons v vs => contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      unfold Env.setAll at h
      rw [List.mem_cons, not_or] at hy
      rw [ih h hy.2]
      exact Env.set_other ρ x y v hy.1

/-- If a statement runs, its operands had values, its operation gave results, and the results
could be named. -/
theorem evalStmt_ok {ρ ρ' : Env} {rs : List Var} {op : OpKind} {xs : List Var}
    (h : evalStmt ρ ⟨rs, op, xs, []⟩ = .ok ρ') :
    ∃ vs ws, ρ.getAll xs = .ok vs ∧ evalOp op vs = .ok ws ∧ ρ.setAll rs ws = .ok ρ' := by
  sorry
/-- Running a statement only changes the names it defines. -/
theorem evalStmt_other {ρ ρ' : Env} {st : Stmt} {y : Var}
    (h : evalStmt ρ st = .ok ρ') (hy : y ∉ st.results) : ρ' y = ρ y := by
  sorry

end TileIR
