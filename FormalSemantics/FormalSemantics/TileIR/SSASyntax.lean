import FormalSemantics.Comparisons
import FormalSemantics.TileRep.ShapedTile

/-!
# SSA syntax

Tile IR statements in SSA form, with regions. Nothing here checks that a name is assigned
only once.

Spec (CUDA Tile IR 13.5): https://docs.nvidia.com/cuda/tile-ir/13.5/sections/operations.html
-/

namespace TileIR

deriving instance DecidableEq, Repr for Signedness
deriving instance DecidableEq, Repr for CmpPred

/-! ## Types -/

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

/-- MLIR's spelling of a type: `tile<2x4xi32>`, `tile<i32>`. -/
def Ty.toString : Ty → String
  | .tile s (.i w) => "tile<" ++ String.join (s.map fun n => s!"{n}x") ++ s!"i{w}>"

/-! ## Operations and statements -/

/-- A value's name, without the `%`: `%arg7` is `"arg7"`. -/
abbrev Var := String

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
  | xori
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

/-- The last statement is a terminator. -/
def endsWithTerminator (body : List Stmt) : Bool :=
  match body.getLast? with
  | some st => st.op.isTerminator
  | none => false

mutual
  /-- Every block inside the statement ends with a terminator, at every depth. -/
  def Stmt.terminated : Stmt → Bool
    | ⟨_, _, _, rs⟩ => Block.allTerminated rs

  def Block.terminated : Block → Bool
    | ⟨_, body⟩ => endsWithTerminator body && Stmt.allTerminated body

  def Stmt.allTerminated : List Stmt → Bool
    | [] => true
    | s :: ss => s.terminated && Stmt.allTerminated ss

  def Block.allTerminated : List Block → Bool
    | [] => true
    | b :: bs => b.terminated && Block.allTerminated bs
end

end TileIR
