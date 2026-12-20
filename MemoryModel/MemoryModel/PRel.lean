import MemoryModel.Interleaving

/-!
# Relations as propositions

A relation `r : PRel α` is a set of pairs; `r x y` is an edge from `x` to `y`. The operators are
cat's (Fig. 6, 19, 20); cycles and orders are Herding Cats' (§4.1).
-/

namespace MemoryModel

/-- A relation on `α`. -/
abbrev PRel (α : Type) := α → α → Prop

/-- A set of elements of `α`. -/
abbrev PSet (α : Type) := α → Prop

namespace PRel

variable {α : Type}

/-! ## Relations, inverse, sequence -/

/-- cat `0`: the empty relation. -/
def empty : PRel α := fun _ _ => False

/-- cat `id`, the identity relation (cat Fig. 6, `iX` with `X` all of `α`). -/
def id : PRel α := fun x y => x = y

/-- cat `S1 * S2` (Fig. 20): every pair with its first element in `S1` and second in `S2`. -/
def prod (S1 S2 : PSet α) : PRel α := fun x y => S1 x ∧ S2 y

/-- cat `r1 | r2` (Fig. 20): union. -/
def union (r1 r2 : PRel α) : PRel α := fun x y => r1 x y ∨ r2 x y

/-- cat `r1 & r2` (Fig. 20): intersection. -/
def inter (r1 r2 : PRel α) : PRel α := fun x y => r1 x y ∧ r2 x y

/-- cat `r1 \ r2` (Fig. 20): difference. -/
def diff (r1 r2 : PRel α) : PRel α := fun x y => r1 x y ∧ ¬ r2 x y

/-- cat `r^-1` (Fig. 19): `{⟨e', e⟩ | ⟨e, e'⟩ ∈ r}`. Every edge, reversed. -/
def inv (r : PRel α) : PRel α := fun x y => r y x

/-- Herding Cats §4.1: `(x, y) ∈ (r1 ; r2) ≜ ∃z. (x, z) ∈ r1 ∧ (z, y) ∈ r2`. An `r1`
edge followed by an `r2` edge. -/
def seq (r1 r2 : PRel α) : PRel α := fun x y => ∃ z, r1 x z ∧ r2 z y

/-- Statement `x` is followed by statement `x + 1`. -/
def followedBy : PRel Nat := fun x y => y = x + 1

example : followedBy 3 4 := rfl

example : ¬ followedBy 3 5 := by
  intro h
  unfold followedBy at h
  exact (absurd h (by decide))

/-- Two steps ahead. -/
theorem seq_followedBy_0_2 : seq followedBy followedBy 0 2 := by
  unfold followedBy
  unfold seq
  exact ⟨1 , by simp, by simp⟩

theorem not_seq_followedBy_0_1 : ¬ seq followedBy followedBy 0 1 := by
  unfold followedBy
  unfold seq
  intro ⟨z, h1, h2⟩
  simp at h1
  simp at h2
  rw [h1] at h2
  contradiction

/-! ## Laws -/

theorem inv_inv (r : PRel α) (x y : α) : inv (inv r) x y ↔ r x y := by
  unfold inv
  rfl

theorem inv_seq (r s : PRel α) (x y : α) : inv (seq r s) x y ↔ seq (inv s) (inv r) x y := by
  unfold inv
  unfold seq
  apply Iff.intro
  . intro h
    simp
    have ⟨z, h1, h2⟩ := h
    exact ⟨z, h2, h1⟩
  . intro h
    simp at h
    have ⟨z, h1, h2⟩ := h
    exact ⟨z, h2, h1⟩

theorem seq_assoc (r s t : PRel α) (x y : α) :
    seq (seq r s) t x y ↔ seq r (seq s t) x y := by
  unfold seq
  constructor
  . intro h
    have ⟨z, h1, h2⟩ := h
    have ⟨z_1, h3, h4⟩ := h1
    exact ⟨z_1, h3, by exact ⟨z, h4, h2⟩⟩
  . intro h
    have ⟨z, h1, h2⟩ := h
    have ⟨z_1, h3, h4⟩ := h2
    exact ⟨z_1, by exact ⟨z, h1, h3⟩, h4⟩

/-! ## Transitive closure, an inductive definition -/

/-- cat Fig. 19: `r+` is `lfp⊆ λX. r ∪ X;r`. One edge is a path (`base`); a path followed by an
edge is a path (`step`). Lean's core `Relation.TransGen` has the same two rules. -/
inductive Plus (r : PRel α) : PRel α
  | base {x y : α} : r x y → Plus r x y
  | step {x y z : α} : Plus r x y → r y z → Plus r x z

-- Plus r : α → α → Prop

/-- Two edges. -/
theorem plus_followedBy_0_2 : Plus followedBy 0 2 := by
  apply Plus.step (y := 1)
  . apply Plus.base
    rfl
  . rfl

  --.step (.base rfl) rfl

/-- Three edges. -/
theorem plus_followedBy_0_3 : Plus followedBy 0 3 := by
  apply Plus.step (y := 2)
  . apply plus_followedBy_0_2
  . rfl

/-! ### Using a path: induction on the derivation -/

/-- A path in a smaller relation is a path in the bigger one. -/
theorem Plus.mono {r m : PRel α} (hsub : ∀ x y, r x y → m x y) {x y : α} (p : Plus r x y) :
    Plus m x y := by
  induction p with
  | base h => apply Plus.base
              apply hsub
              apply h
  | step _ h ih => apply Plus.step
                   apply ih
                   apply hsub
                   apply h

/-- Two paths, end to start, make one path. -/
theorem Plus.trans {r : PRel α} {x y z : α} (h1 : Plus r x y) (h2 : Plus r y z) :
    Plus r x z := by
  induction h2 with
  | base h => apply Plus.step
              . apply h1
              . apply h
  | step _ h ih => apply Plus.step
                   . apply ih h1
                   . apply h

/-! ### Zero or more edges: `Star` -/

/-- cat Fig. 19: `r*` is `lfp⊆ λX. id ∪ X;r`. -/
inductive Star (r : PRel α) : PRel α
  | refl {x : α} : Star r x x
  | step {x y z : α} : Star r x y → r y z → Star r x z

/-- `r*` is `r?` of `r+`, as `Relations.lean` computes it. -/
theorem star_iff (r : PRel α) (x y : α) : Star r x y ↔ x = y ∨ Plus r x y := by
  constructor
  · intro s
    induction s with
    | refl => exact .inl rfl
    | step _ e ih =>
      cases ih with
      | inl hxy => subst hxy; exact .inr (.base e)
      | inr p => exact .inr (.step p e)
  · intro h
    cases h with
    | inl hxy => subst hxy; exact .refl
    | inr p =>
      induction p with
      | base e => exact .step .refl e
      | step _ e ih => exact .step ih e

/-! ## Program order: the closure of "next statement" -/

theorem plus_followedBy_lt {x y : Nat} (h : Plus followedBy x y) : x < y := by
  induction h with
  | base e =>
    unfold followedBy at e        -- e : y✝ = x✝ + 1
    rw [e]
    exact Nat.lt_succ_self _
  | step _ e ih =>
    unfold followedBy at e        -- e : z✝ = y✝ + 1, ih : x✝ < y✝
    rw [e]
    exact Nat.lt_succ_of_lt ih

theorem not_plus_followedBy_3_0 : ¬ Plus followedBy 3 0 := by
  intro h
  exact Nat.not_lt_zero 3 (plus_followedBy_lt h)

theorem lt_plus_followedBy {x y : Nat} (h : x < y) : Plus followedBy x y := by
  induction h with
  | refl => exact .base rfl
  | step _ ih => exact .step ih rfl

/-- The closure of "next statement" is `<`: program order. -/
theorem plus_followedBy_iff (x y : Nat) : Plus followedBy x y ↔ x < y :=
  ⟨plus_followedBy_lt, lt_plus_followedBy⟩

/-! ## Cycles and orders -/

/-- Herding Cats §4.1: `irreflexive(r)` is `¬(∃x. (x, x) ∈ r)`. -/
def irreflexive (r : PRel α) : Prop := ¬ ∃ x, r x x

/-- Herding Cats §4.1: `acyclic(r)` is `¬(∃x. (x, x) ∈ r+)`. -/
def acyclic (r : PRel α) : Prop := ¬ ∃ x, Plus r x x

-- Plus r = r definition requires funext. Hence Plus r x y <-> r x y used
/-- Herding Cats §4.1: transitive, "i.e. `r = r+`", read pointwise. -/
def transitive (r : PRel α) : Prop := ∀ x y, Plus r x y ↔ r x y

/-- Herding Cats §4.1: "A partial order is a relation r that is transitive (i.e. r = r+), and
irreflexive." -/
def partialOrder (r : PRel α) : Prop := transitive r ∧ irreflexive r

/-- Herding Cats §4.1: "A total order is a partial order r defined over a set S that enjoys the
totality property: ∀x ≠ y ∈ S. (x, y) ∈ r ∨ (y, x) ∈ r." -/
def totalOrderOn (S : PSet α) (r : PRel α) : Prop :=
  partialOrder r ∧ (∀ x y, r x y → S x ∧ S y) ∧
    ∀ x y, S x → S y → x ≠ y → r x y ∨ r y x

theorem acyclic_followedBy : acyclic followedBy := by
  unfold acyclic
  intro h
  have ⟨x, p⟩ := h                -- p : Plus followedBy x x
  exact Nat.lt_irrefl x (plus_followedBy_lt p)

/-- The usual definition of transitive is the same as Herding Cats'. -/
theorem transitive_iff (r : PRel α) :
    transitive r ↔ ∀ x y z, r x y → r y z → r x z := by
  unfold transitive
  constructor
  · intro ht x y z hxy hyz
    exact (ht x z).mp (.step (.base hxy) hyz)
  · intro htr x y
    constructor
    · intro p
      induction p with
      | base e => exact e
      | step _ e ih => exact htr _ _ _ ih e
    · intro e
      exact .base e

/-- Herding Cats §4.1, right after defining partial orders: "Note that this entails
that r is also acyclic." -/
theorem acyclic_of_partialOrder {r : PRel α} (h : partialOrder r) : acyclic r := by
  unfold acyclic
  unfold partialOrder at h
  intro hc
  have ⟨x, hyp⟩ := hc
  have ⟨hl, hr⟩ := h
  apply hr
  have rxx := (hl x x).mp hyp -- mp = modus ponens (↔) left
  exact ⟨x, rxx⟩

-- partialOrder (r : PRel α) : Prop := transitive r ∧ irreflexive r
-- acyclic      (r : PRel α) : Prop := ¬ ∃ x, Plus r x x
-- irreflexive  (r : PRel α) : Prop := ¬ ∃ x, r x x

/-- Program order in one block is a total order. -/
theorem plus_followedBy_total : totalOrderOn (fun _ => True) (Plus followedBy) := by
  unfold totalOrderOn partialOrder
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- transitive: two paths make a path, through `<`
    apply (transitive_iff _).mpr
    intro x y z h1 h2
    exact lt_plus_followedBy (Nat.lt_trans (plus_followedBy_lt h1) (plus_followedBy_lt h2))
  · -- irreflexive: a path from x to x would mean x < x
    unfold irreflexive
    intro h
    have ⟨x, p⟩ := h
    exact Nat.lt_irrefl x (plus_followedBy_lt p)
  · -- every element is in S, which is all of Nat
    intro _ _ _
    exact ⟨trivial, trivial⟩
  · -- totality: two different numbers, one is smaller
    intro x y _ _ hne
    cases Nat.lt_or_gt_of_ne hne with
    | inl h => exact .inl (lt_plus_followedBy h)
    | inr h => exact .inr (lt_plus_followedBy h)

/-! ## SC as a memory order -/

/-- The orderings that SC forces on sb's outcome 0, 0 (the Primer, Fig. 3.3d). Each `∨` case is one
edge: `a` must come before `b`.

```text
 block 0              block 1

 sbS 0 (x = 1)        sbS 1 (y = 1)
   |   ^ 4        3 ^   |
   |    \          /    |
 1 |     \        /     | 2
   |      \      /      |
   |       \    /       |
   |        \  /        |
   |         \/         |
   |         /\         |
   |        /  \        |
   |       /    \       |
   v      /      \      v
 sbL 0 (r0 = y)   sbL 1 (r1 = x)
```

1, 2: program order.
3: `r0 = 0`, so block 0's load of `y` came before block 1's store to `y`.
4: `r1 = 0`, so block 1's load of `x` came before block 0's store to `x`.
Following the arrows: sbS 0 -> sbL 0 -> sbS 1 -> sbL 1 -> sbS 0, a cycle. -/
def sb00Edges : PRel Op := fun a b =>
  (a = sbS 0 ∧ b = sbL 0) ∨ (a = sbS 1 ∧ b = sbL 1) ∨
  (a = sbL 0 ∧ b = sbS 1) ∨ (a = sbL 1 ∧ b = sbS 0)

/-- A relation inside an acyclic one is acyclic. -/
theorem acyclic_of_sub {r m : PRel α} (hsub : ∀ x y, r x y → m x y) (hm : acyclic m) :
    acyclic r := by
  unfold acyclic
  unfold acyclic at hm
  intro hc
  have ⟨x, r_plus_x_x⟩ := hc
  have m_plus_x_x := Plus.mono hsub r_plus_x_x
  apply hm
  exact ⟨x, m_plus_x_x⟩

-- Plus.mono {r m : PRel α}
-- (hsub : ∀ x y, r x y → m x y) {x y : α}
-- (p : Plus r x y) : Plus m x y

/-- The four edges form a cycle. -/
theorem sb00Edges_cycle : ¬ acyclic sb00Edges := by
  unfold acyclic
  intro h
  apply h
  refine ⟨sbS 0, ?_⟩ -- picked one of the nodes
  apply Plus.step (y:= sbL 1)
  . apply Plus.step (y:= sbS 1)
    . apply Plus.step (y := sbL 0)
      . apply Plus.base
        unfold sb00Edges
        left
        constructor
        . rfl
        . rfl
      . unfold sb00Edges
        right
        right
        left
        constructor
        · rfl
        · rfl
    . unfold sb00Edges
      right
      left
      constructor
      . rfl
      . rfl
  . unfold sb00Edges
    right
    right
    right
    constructor
    . rfl
    . rfl

/-- No memory order allows sb's 0, 0: no partial order, let alone a total one,
contains the four constraints. -/
theorem no_memory_order (m : PRel Op) (hm : partialOrder m) (h : ∀ a b, sb00Edges a b → m a b) :
    False := by
  have hacyc : acyclic m := acyclic_of_partialOrder hm
  have hacycsub : acyclic sb00Edges := acyclic_of_sub h hacyc
  apply sb00Edges_cycle
  apply hacycsub

end PRel

end MemoryModel
