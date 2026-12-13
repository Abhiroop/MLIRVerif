/-!
# What can this program print?

Spec: CUDA Tile IR 13.5, chapter 3 (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/prog_model.html)
and chapter 8 (https://docs.nvidia.com/cuda/tile-ir/13.5/sections/memory_model.html).
-/

namespace MemoryModel

/-! ## Orderings and scopes -/

/-- `memory_ordering_semantics` (§8.3): "Memory operations have a memory ordering parameter
which controls how that operation can be used for synchronization." -/
inductive MemOrder where
  /-- "No concurrent accesses to the source/destination location." Spec §8.2: "Weak operations
  cannot be used to communicate through memory between threads." -/
  | weak
  /-- "There may be concurrent access to the location, but this access does not establish a
  happens-before relationship." -/
  | relaxed
  /-- "There may be concurrent accesses to the location. If this acquire observes a release
  operation, then happens before is established." -/
  | acquire
  /-- "There may be concurrent access to the location. If this release is observed with an
  acquire operation, then happens before is established." -/
  | release
  /-- "There may be concurrent accesses to the location. This has the effect of both a release
  and acquire operation." -/
  | acq_rel
  deriving DecidableEq, Repr

/-- `memory_scope` (§8.2): "An operation with weak memory ordering omits the scope; every
other supported memory ordering requires one of the scopes below." -/
inductive MemScope where
  /-- "Tile block scope, for communication within a single tile block." -/
  | tl_blk
  /-- "Device scope, for communication within the same GPU." -/
  | device
  /-- "System scope, for communication anywhere in the system." -/
  | sys
  deriving DecidableEq, Repr

/-! ## Statements and tests -/

/-- A token, by its SSA name. Spec §8.5: "Tokens are abstract values in the Tile IR language for
building dependencies between memory operations within the same tile block thread." And: "For
token-ordered operations, program dependencies (i.e. dependencies apparent from control flow,
data dependency, or address dependency) do not provide ordering between two memory operations." -/
abbrev Tok := String

/-- The Tile IR statements litmus tests use. Every name is printed with `%` in front. -/
inductive Stmt where
  /-- `%out = constant <i32: val> : tile<i32>` -/
  | constant (out : String) (val : Nat)
  /-- `%out = make_token : token` -/
  | makeToken (out : Tok)
  /-- `%out = join_tokens %a, %b, … : token` -/
  | joinTokens (out : Tok) (ins : List Tok)
  /-- `%reg, %out = load_ptr_tko <ord> <scope> %loc token=%tok` -/
  | load (reg : String) (out : Tok) (ord : MemOrder) (scope : Option MemScope) (loc : String)
      (tok : Option Tok)
  /-- `%out = store_ptr_tko <ord> <scope> %loc, %val token=%tok` -/
  | store (out : Tok) (ord : MemOrder) (scope : Option MemScope) (loc : String) (val : String)
      (tok : Option Tok)
  deriving Repr

/-- A litmus test: its name, its locations, and the statements of each tile block. -/
structure Litmus where
  name : String
  locs : List String
  blocks : List (List Stmt)

/-! ## Checks

This track's conventions, not definitions from the Tile IR spec or Herding Cats. -/

namespace Litmus

variable (t : Litmus)

/-- The registers the loads write, in statement order. -/
def regs : List String :=
  t.blocks.flatMap fun stmts => stmts.filterMap fun
    | .load r _ _ _ _ _ => some r
    | _ => none

/-- The position of a location in `locs`. -/
def locIndex (l : String) : Nat := (t.locs.idxOf? l).getD 0

/-- The position of a register in `regs`. -/
def regIndex (r : String) : Nat := (t.regs.idxOf? r).getD 0

/-- Each load or store consumes the token produced by the token statement before it. -/
def blockInOrder : Option Tok → List Stmt → Bool
  | _, [] => true
  | k, .constant .. :: rest => blockInOrder k rest
  | none, .makeToken o :: rest => blockInOrder (some o) rest
  | some k, .load _ o _ _ _ (some k') :: rest => k == k' && blockInOrder (some o) rest
  | some k, .store o _ _ _ _ (some k') :: rest => k == k' && blockInOrder (some o) rest
  | _, _ => false

/-- Every block threads one token chain in statement order. -/
def tokensInOrder : Bool := t.blocks.all (blockInOrder none)

def blockValuesDefined : List String → List Stmt → Bool
  | _, [] => true
  | ds, .constant o _ :: rest => blockValuesDefined (o :: ds) rest
  | ds, .store _ _ _ _ v _ :: rest => ds.contains v && blockValuesDefined ds rest
  | ds, _ :: rest => blockValuesDefined ds rest

/-- Every store names a `constant` defined earlier in its block. -/
def valuesDefined : Bool := t.blocks.all (blockValuesDefined [])

/-- Every load and store is `relaxed` at `device` scope. -/
def allRelaxedDevice : Bool := t.blocks.all fun stmts => stmts.all fun
  | .load _ _ .relaxed (some .device) _ _ => true
  | .store _ .relaxed (some .device) _ _ _ => true
  | .load .. | .store .. => false
  | _ => true

/-- Every location a load or store uses is in `locs`. -/
def locsDeclared : Bool := t.blocks.all fun stmts => stmts.all fun
  | .load _ _ _ _ l _ => t.locs.contains l
  | .store _ _ _ l _ _ => t.locs.contains l
  | _ => true

/-- No register is written by two loads. -/
def regsDistinct : Bool := t.regs.eraseDups.length == t.regs.length

/-! ## Helpers -/

/-- The number a block's `constant` gives the name `v`. -/
def valueOf (stmts : List Stmt) (v : String) : Nat :=
  (stmts.findSome? fun | .constant o n => if o == v then some n else none | _ => none).getD 0

def locName (l : Nat) : String := ["x", "y", "z", "w"].getD l s!"l{l}"

def _root_.MemoryModel.MemOrder.name : MemOrder → String
  | .weak => "weak" | .relaxed => "relaxed" | .acquire => "acquire"
  | .release => "release" | .acq_rel => "acq_rel"

def _root_.MemoryModel.MemScope.name : MemScope → String
  | .tl_blk => "tl_blk" | .device => "device" | .sys => "sys"

def orderStr (ord : MemOrder) (scope : Option MemScope) : String :=
  ord.name ++ (match scope with | some s => " " ++ s.name | none => "")

def tokStr : Option Tok → String
  | some k => s!" token=%{k}"
  | none => ""

def _root_.MemoryModel.Stmt.print : Stmt → String
  | .constant o v => s!"%{o} = constant <i32: {v}> : tile<i32>"
  | .makeToken o => s!"%{o} = make_token : token"
  | .joinTokens o ins => s!"%{o} = join_tokens " ++ ", ".intercalate (ins.map (s!"%{·}")) ++ " : token"
  | .load r o ord sc l k => s!"%{r}, %{o} = load_ptr_tko {orderStr ord sc} %{l}{tokStr k}"
  | .store o ord sc l v k => s!"%{o} = store_ptr_tko {orderStr ord sc} %{l}, %{v}{tokStr k}"

/-- The test as Tile IR text. Types are omitted. -/
def print : String :=
  let header := s!"// {t.name}. Every location holds 0 initially.\n" ++
    "// Each block runs its own statements; a real kernel would pick them with get_tile_block_id.\n"
  header ++ "\n".intercalate (t.blocks.zipIdx.map fun (stmts, b) =>
    s!"// tile block {b}\n" ++ String.join (stmts.map fun s => s.print ++ "\n"))

end Litmus

/-! ## Tests -/

/-- sb, store buffering (Herding Cats Fig. 14; the Primer's Table 3.3). -/
def sb : Litmus where
  name := "sb"
  locs := ["x", "y"]
  blocks := [
    [.constant "c1" 1,
     .makeToken "t0",
     .store "t1" .relaxed (some .device) "x" "c1" (some "t0"),
     .load "r0" "t2" .relaxed (some .device) "y" (some "t1")],
    [.constant "c1" 1,
     .makeToken "t0",
     .store "t1" .relaxed (some .device) "y" "c1" (some "t0"),
     .load "r1" "t2" .relaxed (some .device) "x" (some "t1")]]

example : sb.tokensInOrder = true := by decide
example : sb.valuesDefined = true := by decide
example : sb.allRelaxedDevice = true := by decide
example : sb.regs = ["r0", "r1"] := by decide

#eval IO.println sb.print

/-- Exercise. mp, message passing (Herding Cats Fig. 1): block 0 writes 1 to `x` (the data),
then 1 to `y` (the flag); block 1 reads `y` into `%r0`, then `x` into `%r1`. -/
def mp : Litmus where
  name := "mp"
  locs := ["x", "y"]
  blocks := [
    [.constant "c1" 1,
     .makeToken "t0",
     .store "t1" .relaxed (some .device) "x" "c1" (some "t0"),
     .store "t2" .relaxed (some .device) "y" "c1" (some "t1"),
     ],
    [.makeToken "t0",
     .load "r0" "t1" .relaxed (some .device) "y" (some "t0"),
     .load "r1" "t2" .relaxed (some .device) "x" (some "t1")]]

#eval IO.println mp.print

/-- Exercise. mp passes the five checks. -/
theorem mp_shape : mp.tokensInOrder = true ∧ mp.allRelaxedDevice = true ∧
    mp.locsDeclared = true ∧ mp.regsDistinct = true ∧ mp.valuesDefined = true := by decide

end MemoryModel
