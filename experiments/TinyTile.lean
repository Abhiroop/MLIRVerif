/-! Hutton's razor for CUDA Tile IR. -/

/-- `tile<n x i1>`: a block of `n` booleans. -/
abbrev Tile (n : Nat) := Fin n → Bool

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

/-- The optimisation: our Lean version of NVIDIA's `SelectI1ToNot` rewrite.
`select p, false, true` becomes `xori p, true`. -/
def opt : Expr → Expr
  | .select p (.const false) (.const true) => .xori (opt p) (.const true)
  | .select c t f => .select (opt c) (opt t) (opt f)
  | .xori a b     => .xori (opt a) (opt b)
  | e             => e

/-- The compiler correctness theorem.
    This verifies the optimisation pass (modeled in Lean)
-/
theorem opt_correct (env : String → Tile n) (e : Expr) :
    eval env (opt e) = eval env e := by
  fun_induction opt e <;> simp_all [eval]

/-! ## Connecting to the C++ compiler

`before` goes into NVIDIA's C++ pass and `after` comes out. We never look at the C++. -/

/-- Did the C++ produce exactly what our proved `opt` produces? -/
def check (before after : Expr) : Bool :=
  opt before -- this is the Lean optimiser
  ==
  after      -- this would be the C++ optimiser


-- Like differential testing, this compares two implementations of one pass:
-- our proved `opt` and NVIDIA's C++. Unlike it, agreement is a proof
-- (`check_sound`) for every input; disagreement only means "couldn't tell".
-- Syntactic `==` fails more often as passes get complex (renaming, reordering).
-- Then: compare up to renaming or a proved normal form, or check a semantic
-- relation between `before` and `after`, proved sound by a simulation.


/-- If the check says yes, the C++ compiler got this program right. -/
theorem check_sound (env : String → Tile n) (h : check before after = true) :
    eval env after = eval env before := by
  have h : opt before = after := by simpa [check] using h
  rw [← h, opt_correct]

def before : Expr := .select (.var "p") (.const false) (.const true)
def after  : Expr := .xori (.var "p") (.const true)
def wrong  : Expr := .var "p"

#eval check before after  -- true:  proved correct
#eval check before wrong  -- false: not proved

/-- Two specific IRs, no antecedent. -/
theorem before_eq_after (env : String → Tile n) : eval env before = eval env after := by
  funext i
  cases h : env "p" i <;> simp [before, after, eval, h]
