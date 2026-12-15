import FormalSemantics.Integers
import FormalSemantics.Comparisons
import FormalSemantics.Tiles

/-!
# SSA statements: tiles of any shape, values, syntax, `eval`

Tile IR statements in SSA form, with regions, and an evaluator for straight-line code.

Spec (CUDA Tile IR 13.5): https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html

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

deriving instance DecidableEq, Repr for Signedness
deriving instance DecidableEq, Repr for CmpPred

/-! ## Tiles of any shape -/

/-- A tile's shape: `tile<2x4xi32>` has shape `[2, 4]`, and `tile<i32>` has shape `[]`. -/
abbrev Shape := List Nat

/-- A position in a tile of shape `s`: one `Fin` per dimension, ending in `()`. -/
def Index : Shape → Type
  | [] => Unit
  | n :: s => Fin n × Index s

/-- `tile<s x α>`: the element at each position. -/
abbrev ShapedTile (s : Shape) (α : Type) := Index s → α

/-- Every position, in row-major order. -/
def Index.all : (s : Shape) → List (Index s)
  | [] => [()]
  | n :: s => (List.finRange n).flatMap fun i => (Index.all s).map fun r => (i, r)

/-- The elements in row-major order. -/
def ShapedTile.toList {s : Shape} {α : Type} (t : ShapedTile s α) : List α :=
  (Index.all s).map t

/-- A rank-2 tile from `Tiles.lean` as a tile of shape `[m, n]`. -/
def ofTile2 {m n : Nat} {α : Type} (t : Tile2 m n α) : ShapedTile [m, n] α :=
  fun ⟨i, j, ()⟩ => t i j

/-- A tile of shape `[m, n]` as a rank-2 tile from `Tiles.lean`. -/
def toTile2 {m n : Nat} {α : Type} (t : ShapedTile [m, n] α) : Tile2 m n α :=
  fun i => fun j => t ⟨i, j, ()⟩

theorem toTile2_ofTile2 {m n : Nat} {α : Type} (t : Tile2 m n α) :
    toTile2 (ofTile2 t) = t := by
  unfold toTile2
  unfold ofTile2
  rfl

theorem ofTile2_toTile2 {m n : Nat} {α : Type} (t : ShapedTile [m, n] α) :
    ofTile2 (toTile2 t) = t := by rfl

theorem toList_ofTile2_ex : (ofTile2 ex).toList = [0, 1, 2, 3, 4, 5, 6, 7] := by rfl

/-! ## Values and environments -/

/-- Element types. Integers of any width `w`: `i1`, `i8`, `i16`, `i32`, `i64`.
Floats come later. -/
inductive ElemTy where
  | i (w : Nat)
  deriving DecidableEq, Repr

/-- Types of values. Views and tokens come later. -/
inductive Ty where
  | tile (s : Shape) (e : ElemTy)
  deriving DecidableEq, Repr

/-- `tile<i32>`. -/
def i32 : Ty := .tile [] (.i 32)

/-- A value carries its type. `intTile s w t` is a `tile<s x iw>`; `i1` is `w = 1`. -/
inductive Value where
  | intTile (s : Shape) (w : Nat) (t : ShapedTile s (BitVec w))

def Value.ty : Value → Ty
  | .intTile s w _ => .tile s (.i w)

/-- A rank-0 tile holding `x`. -/
def Value.scalar (w : Nat) (x : BitVec w) : Value := .intTile [] w (fun _ => x)

theorem Value.ty_scalar (w : Nat) (x : BitVec w) : (Value.scalar w x).ty = .tile [] (.i w) := by
  rfl

/-- MLIR's spelling of a type: `tile<2x4xi32>`, `tile<i32>`. -/
def Ty.toString : Ty → String
  | .tile s (.i w) => "tile<" ++ String.join (s.map fun n => s!"{n}x") ++ s!"i{w}>"

/-- Shows elements read as signed, as MLIR prints them, except `i1`, which shows `0` or `1`. -/
instance : Repr Value where
  reprPrec v _ := match v with
    | .intTile s w t =>
      let elems := t.toList.map fun x => if w = 1 then (x.toNat : Int) else x.toInt
      let shown := match s with
        | [] => toString (elems.headD 0)
        | _ => toString elems
      s!"{shown} : {(Ty.tile s (.i w)).toString}"

/-- A value's name, without the `%`: `%arg7` is `"arg7"`. -/
abbrev Var := String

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

/-! ## Syntax -/

/-- Operations, with their attributes typed. `constant` carries its result type, since the
attribute `<i32: 1>` and the type `tile<i32>` together say what to build.
The ones named with a trailing `_` are Lean keywords. -/
inductive OpKind where
  | constant (t : Ty) (c : Int)
  | addi
  | cmpi (p : CmpPred) (s : Signedness)
  | mini (s : Signedness)
  | maxi (s : Signedness)
  | select
  | addf
  | subf
  | load_view_tko
  /-- Operand: the condition. Regions: the then-block, and the else-block if there is one.
  ([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-if)) -/
  | if_
  /-- Operands: `lowerBound`, `upperBound`, `step`, then the initial values. One region,
  whose block arguments are the loop index, then the loop-carried values.
  ([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-for)) -/
  | for_ (unsignedCmp : Bool)
  /-- "terminates a block that must yield control back to the parent operation such as
  `if`, `scan`, `reduce`"
  ([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-yield)) -/
  | yield
  /-- "always returns control to the innermost enclosing loop operation, even when it is
  nested within other control constructs such as `if` or additional loops"
  ([spec](https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html#cuda-tile-continue)) -/
  | continue_
  | break_
  | return_
  deriving DecidableEq, Repr

/-- Terminators are ordinary operations. Of each, the spec says: "The operation must
terminate its parent basic block." -/
def OpKind.isTerminator : OpKind → Bool
  | .yield | .continue_ | .break_ | .return_ => true
  | _ => false

mutual
  /-- `%r₁, …, %rₖ = op %a₁, …, %aₙ {regions}`. -/
  structure Stmt where
    results : List Var
    op : OpKind
    operands : List Var
    regions : List Block
    deriving Repr

  /-- A region's one block: its arguments, then its statements. The spec's `if` says "Each
  provided region must contain exactly one block", so a region is a `Block`. -/
  structure Block where
    args : List Var
    body : List Stmt
    deriving Repr
end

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

/-! ## Recursion over nested syntax -/

mutual
  /-- The number of statements, counting those inside regions. -/
  def Stmt.size : Stmt → Nat
    | ⟨_, _, _, rs⟩ => 1 + Block.sizes rs

  def Block.size : Block → Nat
    | ⟨_, body⟩ => Stmt.sizes body

  def Stmt.sizes : List Stmt → Nat
    | [] => 0
    | s :: ss => s.size + Stmt.sizes ss

  def Block.sizes : List Block → Nat
    | [] => 0
    | b :: bs => b.size + Block.sizes bs
end

theorem splitBounds_sizes : Stmt.sizes splitBounds = 5 := by
  rfl

theorem loopOff_size : loopOff.size = 9 := by
  rfl

/-- The last statement is a terminator. -/
def endsWithTerminator (body : List Stmt) : Bool :=
  match body.getLast? with
  | some st => st.op.isTerminator
  | none => false

mutual
  /-- Every block inside the statement ends with a terminator, at every depth. -/
  def Stmt.terminated : Stmt → Bool :=
    sorry

  def Block.terminated : Block → Bool :=
    sorry

  def Stmt.allTerminated : List Stmt → Bool :=
    sorry

  def Block.allTerminated : List Block → Bool :=
    sorry
end

theorem loopOff_terminated : loopOff.terminated = true := by
  sorry

/-- An `if` whose then-block is missing its `yield`. -/
def badIf : Stmt :=
  ⟨["3"], .if_, ["2"], [⟨[], [⟨["4"], .addf, ["iterArg0", "tile"], []⟩]⟩]⟩

theorem badIf_not_terminated : badIf.terminated = false := by
  sorry

/-! ## Operations on values -/

/-- `v`'s elements, if `v` is a `tile<s x iw>`. -/
def Value.asInt (s : Shape) (w : Nat) : Value → Except String (ShapedTile s (BitVec w))
  | .intTile s' w' t =>
    if h : s' = s ∧ w' = w then
      pure (cast (by rw [h.1, h.2]) t)
    else
      throw s!"expected {(Ty.tile s (.i w)).toString}, got {(Ty.tile s' (.i w')).toString}"

/-- What an operation computes from its operands' values. The type of the first integer
operand fixes `s` and `w`, and the others must match it. Each element is computed by the
scalar operation from `Integers.lean` or `Comparisons.lean`. -/
def evalOp : OpKind → List Value → Except String (List Value)
  | .constant (.tile s (.i w)) c, [] => pure [.intTile s w (fun _ => BitVec.ofInt w c)]
  | .addi, [.intTile s w a, b] => do
    let b ← b.asInt s w
    pure [.intTile s w (fun i => addi (a i) (b i))]
  | .mini sg, [.intTile s w a, b] => do
    let b ← b.asInt s w
    pure [.intTile s w (fun i => mini sg (a i) (b i))]
  | .maxi sg, [.intTile s w a, b] => do
    let b ← b.asInt s w
    pure [.intTile s w (fun i => maxi sg (a i) (b i))]
  | .cmpi p sg, [.intTile s w a, b] =>
    sorry
  | .select, [c, .intTile s w t, f] =>
    sorry
  | op, _ => throw s!"{repr op}: wrong operands, or not modelled yet"

theorem evalOp_addi_scalar (x y : I32) :
    evalOp .addi [.scalar 32 x, .scalar 32 y] = .ok [.scalar 32 (addi x y)] := by
  rfl

/-- Adding an `i32` to an `i1` is an error. -/
theorem evalOp_addi_mismatch (x : I32) (y : BitVec 1) :
    (evalOp .addi [.scalar 32 x, .scalar 1 y]).toBool = false := by
  rfl

theorem evalOp_cmpi_scalar (p : CmpPred) (sg : Signedness) (x y : I32) :
    evalOp (.cmpi p sg) [.scalar 32 x, .scalar 32 y]
      = .ok [.scalar 1 (.ofBool (cmpi p sg x y))] := by
  sorry

theorem evalOp_select_scalar (c : Bool) (t f : I32) :
    evalOp .select [.scalar 1 (.ofBool c), .scalar 32 t, .scalar 32 f]
      = .ok [.scalar 32 (select c t f)] := by
  sorry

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
  sorry

def run (ρ : Env) : List Stmt → Except String Env
  | [] => pure ρ
  | st :: sts => do
    let ρ' ← evalStmt ρ st
    run ρ' sts

/-- The kernel arguments that `splitBounds` reads: `%arg6` is the trip count `n` and
`%arg7` is the bound `c` in the source's `if i <= c`. -/
def splitEnv (n c : I32) : Env :=
  (Env.empty.set "arg6" (.scalar 32 n)).set "arg7" (.scalar 32 c)

theorem splitBounds_10_3 :
    (do let ρ ← run (splitEnv 10 3) splitBounds; ρ.get "2") = .ok (.scalar 32 4) := by
  sorry

/-- `%2`, the first loop's upper bound, for every `n` and `c`. -/
theorem splitBounds_2 (n c : I32) :
    (do let ρ ← run (splitEnv n c) splitBounds; ρ.get "2")
      = .ok (.scalar 32 (mini .signed n (addi c 1))) := by
  sorry

/-- `%3`, the second loop's lower bound, for every `n` and `c`. -/
theorem splitBounds_3 (n c : I32) :
    (do let ρ ← run (splitEnv n c) splitBounds; ρ.get "3")
      = .ok (.scalar 32 (maxi .signed 0 (addi c 1))) := by
  sorry

/-- At `c = intMax` the first loop runs from 0 to `intMin`, so it never runs. -/
theorem splitBounds_intMax_2 :
    (do let ρ ← run (splitEnv 10 (BitVec.intMax 32)) splitBounds; ρ.get "2")
      = .ok (.scalar 32 (BitVec.intMin 32)) := by
  sorry

/-- And the second loop runs from 0: every iteration takes the `else` branch, although
`i <= intMax` holds for every `i`. -/
theorem splitBounds_intMax_3 :
    (do let ρ ← run (splitEnv 10 (BitVec.intMax 32)) splitBounds; ρ.get "3")
      = .ok (.scalar 32 0) := by
  sorry

end TileIR
