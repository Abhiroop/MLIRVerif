/-! Hutton's razor for CUDA Tile IR. -/

/-- `tile<n x i1>`: a block of `n` booleans. The classic pull array from Gotheburg -/
abbrev Tile (n : Nat) := Fin n → Bool

-- an intrinsic typed Expr can catch even more bugs
inductive Expr where
  | var    : String → Expr              -- %p
  | const  : Bool → Expr                -- constant <i1: true>
  | xori   : Expr → Expr → Expr         -- xori %a, %b
  | select : Expr → Expr → Expr → Expr  -- select %c, %t, %f
deriving DecidableEq

/-- The operational semantics of Tiny Tile IR: what each program computes. -/
def eval (env : String → Tile n) : Expr → Tile n
  | .var x        => env x
  | .const b      => fun _ => b
  | .xori a b     => fun i => eval env a i ^^ eval env b i
  | .select c t f => fun i => if eval env c i then eval env t i else eval env f i

/-- The optimisation: our Lean version of MLIR's arith dialect `SelectI1ToNot` rewrite.
`select p, false, true` becomes `xori p, true`.

https://github.com/llvm/llvm-project/blob/main/mlir/lib/Dialect/Arith/IR/ArithCanonicalization.td#L346-L350
-/
def opt : Expr → Expr
  | .select p (.const false) (.const true) => .xori (opt p) (.const true)
  | .select c t f => .select (opt c) (opt t) (opt f)
  | .xori a b     => .xori (opt a) (opt b)
  | e             => e

/-- The compiler correctness theorem.
    This verifies the optimisation pass (modeled in Lean)
    Equality will require weakening as optimisation get more complex
-/
/- theorem opt_correct (env : String → Tile n) (e : Expr) :
    eval env (opt e) = eval env e := by
  fun_induction opt e <;> simp_all [eval]
 -/

theorem opt_correct (env : String → Tile n) (e : Expr) :
    eval env (opt e) = eval env e := by
  fun_induction opt e with
  | case1 p ih =>
    funext i                 -- compare the two tiles element by element
    simp only [eval, ih]     -- now: eval env p i ^^ true = if eval env p i then false else true
    cases eval env p i
    · rfl
    · rfl
  | case2 c t f _ ihc iht ihf =>
    simp only [eval, ihc, iht, ihf]
  | case3 a b iha ihb =>
    simp only [eval, iha, ihb]
  | case4 e _ _ _ =>
    rfl

/-! ## Connecting to the C++ compiler

`before` goes into NVIDIA's C++ pass and `after` comes out. We never look at the C++. -/

/-- Did the C++ produce exactly what our proved `opt` produces? -/
def check (before after : Expr) : Bool :=
  opt before -- this is the Lean optimiser
  ==         -- syntactic equality between 2 exprs; decidable
  after      -- this would be the C++ optimiser output


-- Like differential testing, this compares two implementations of one pass:
-- our proved `opt` and NVIDIA's C++. Unlike it, agreement is a proof
-- (`check_sound`) for every input; disagreement only means "couldn't tell".
-- Syntactic `==` fails more often as passes get complex (renaming, reordering).
-- Then: compare up to renaming or a proved normal form, or check a semantic
-- relation between `before` and `after`, proved sound by a simulation.


/-- If the check says yes, the C++ compiler got this program right. -/
theorem check_sound (env : String → Tile n) (h : check before after = true) :
    eval env after = eval env before := by -- semantic equality
  have h : opt before = after := by simpa [check] using h
  rw [← h, opt_correct]

-- as undefined behaviour gets added the semantic equality becomes
-- a refinement like eval env before = some v → eval env after = some v


def before : Expr := .select (.var "p") (.const false) (.const true)
def after  : Expr := .xori (.var "p") (.const true)
def wrong  : Expr := .var "p"

#eval check before after  -- true:  proved correct
#eval check before wrong  -- false: not proved
