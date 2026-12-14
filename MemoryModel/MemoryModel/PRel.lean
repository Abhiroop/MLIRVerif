/-!
# Relations as propositions

A relation is `PRel α := α → α → Prop`: `r x y` says there is an edge from `x` to `y`. The
operators translate cat (Alglave, Cousot, Maranget, 2016; Figs. 6, 19 and 20) and Herding Cats
(Alglave, Maranget, Tautschnig, TOPLAS 2014; §4.1).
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

/-- Think of the numbers as the positions of one block's statements: `followedBy`
relates each statement to the next one. -/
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
  cases h2

end PRel

end MemoryModel
