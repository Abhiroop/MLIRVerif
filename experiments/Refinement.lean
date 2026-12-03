/-! Why real compilers prove refinement instead of equality. -/

abbrev I32 := BitVec 32

/-- `addi %x, %y overflow<no_signed_wrap>`. `none` means undefined behaviour. -/
def addNsw (x y : I32) : Option I32 :=
  if x.saddOverflow y then none else some (x + y)

/-- Whenever the source is defined, the target gives the same answer. -/
def Refines (source target : Bool → I32 → I32 → Option I32) : Prop :=
  ∀ runs x y v, source runs x y = some v → target runs x y = some v

/-- The add is inside a loop. `runs` says whether the loop body runs at all. -/
def inLoop (runs : Bool) (x y : I32) : Option I32 :=
  if runs then addNsw x y else some x

/-- Loop-invariant code motion moves the add in front of the loop. -/
def hoisted (runs : Bool) (x y : I32) : Option I32 := do
  let s ← addNsw x y
  if runs then some s else some x

/-- Hoisting is a miscompile: it adds undefined behaviour when the loop never runs. -/
theorem hoisting_is_wrong : ¬ Refines inLoop hoisted := by
  intro h
  exact absurd (h false 0x7fffffff#32 1#32 0x7fffffff#32 rfl) (by decide)

/-- The other direction is fine: removing undefined behaviour is allowed. -/
theorem sinking_is_fine : Refines hoisted inLoop := by
  intro runs x y v h
  cases runs <;> simp_all [hoisted, inLoop, Option.bind_eq_some_iff]
