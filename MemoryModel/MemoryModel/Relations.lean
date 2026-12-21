/-!
# Relations on the events of an execution

An execution has finitely many events, numbered `0, …, n-1`. An event is one memory operation
of one run, and `Executions.lean`, next, defines both words. A relation is a set of pairs of
events, as in `PRel.lean`, computed instead of proved.

The operators are those of cat: Alglave, Cousot, Maranget, *Syntax and semantics of the weak
consistency model specification language cat*, 2016, §3.1.6. Here are their names in Lean:

| cat | Lean | meaning |
|---|---|---|
| `0` | `Rel.empty` | the empty relation |
| `id` | `Rel.id` | the identity |
| `S1 * S2` | `Rel.prod S1 S2` | every pair from `S1` and `S2` |
| `r1 \| r2` | `Rel.union r1 r2` | union |
| `r1 & r2` | `Rel.inter r1 r2` | intersection |
| `r1 \ r2` | `Rel.diff r1 r2` | difference |
| `r1 ; r2` | `Rel.seq r1 r2` | sequence: `(x, y)` with `(x, z) ∈ r1` and `(z, y) ∈ r2` for some `z` |
| `r^-1` | `Rel.inv r` | inverse |
| `r+` | `Rel.plus r` | transitive closure |
| `r*` | `Rel.star r` | reflexive-transitive closure |
| `r?` | `Rel.opt r` | identity closure, `r ∪ id` |

The checks are those of §3.2.1: `irreflexive r`, `acyclic r` (cat's shorthand for
`irreflexive r+`), and `empty r`.

**Encoding.** A relation on `n` events is an `n × n` grid of yes/no answers: row `x`,
column `y` says whether `x → y` is an edge. Here is the relation on six events with the two
edges `0 → 5` and `4 → 3`, which `Executions.lean` meets again as `rf` of one run of sb:

```text
            to y:  0  1  2  3  4  5      row as a number
from x = 0         .  .  .  .  .  X      2^5 = 32
from x = 1         .  .  .  .  .  .      0
from x = 2         .  .  .  .  .  .      0
from x = 3         .  .  .  .  .  .      0
from x = 4         .  .  .  X  .  .      2^3 = 8
from x = 5         .  .  .  .  .  .      0
```

`Rel` stores each row as one natural number, with bit `y` set exactly when `x → y` is an
edge, so this relation is `⟨[32, 0, 0, 0, 8, 0]⟩`. A check such as `acyclic r` returns a
`Bool`, and `decide` proves that it returns `true` by having Lean's kernel compute it. The
kernel has built-in arithmetic on natural numbers, including bitwise and, or and shifts, so
a row operation is one step and a litmus test is checked in seconds. Transitive closure
uses Warshall's algorithm.
-/

namespace MemoryModel

/-- A relation on the events `0, …, n-1`. Row `x` is a number whose bit `y` is set exactly
when `x → y` is an edge (see the module comment). -/
structure Rel (n : Nat) where
  rows : List Nat
  deriving DecidableEq, Repr

/-- A set of events, as a test on each event. -/
abbrev EvSet (n : Nat) := Fin n → Bool

namespace Rel

variable {n : Nat}

/-- `(x, y) ∈ r`. -/
def mem (r : Rel n) (x y : Fin n) : Bool := (r.rows.getD x.val 0).testBit y.val

/-- The relation `{(x, y) | f x y}`. -/
def ofFn (f : Fin n → Fin n → Bool) : Rel n :=
  ⟨(List.finRange n).map fun x =>
    (List.finRange n).foldl (fun acc y => if f x y then acc ||| (1 <<< y.val) else acc) 0⟩

/-- The pairs in `r`, as numbers, so that `#eval` can show a relation. -/
def pairs (r : Rel n) : List (Nat × Nat) :=
  (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter fun y => r.mem x y).map fun y => (x.val, y.val)

/-- cat `0`. -/
def empty : Rel n := ⟨List.replicate n 0⟩

/-- cat `id`. -/
def id : Rel n := ofFn fun x y => x == y

/-- cat `S1 * S2`. -/
def prod (s t : EvSet n) : Rel n := ofFn fun x y => s x && t y

/-- cat `r1 | r2`. -/
def union (r s : Rel n) : Rel n := ⟨List.zipWith (· ||| ·) r.rows s.rows⟩

/-- cat `r1 & r2`. -/
def inter (r s : Rel n) : Rel n := ⟨List.zipWith (· &&& ·) r.rows s.rows⟩

/-- cat `r1 \ r2`. -/
def diff (r s : Rel n) : Rel n := ⟨List.zipWith (fun a b => a ^^^ (a &&& b)) r.rows s.rows⟩

/-- cat `r1 ; r2`. -/
def seq (r s : Rel n) : Rel n :=
  ⟨r.rows.map fun row =>
    (List.range n).foldl (fun acc z => if row.testBit z then acc ||| s.rows.getD z 0 else acc) 0⟩

/-- cat `r^-1`. -/
def inv (r : Rel n) : Rel n := ofFn fun x y => r.mem y x

/-- cat `r+`. Encoding: Warshall's algorithm. -/
def plus (r : Rel n) : Rel n :=
  ⟨(List.range n).foldl (fun rows k =>
      let rk := rows.getD k 0
      rows.map fun row => if row.testBit k then row ||| rk else row) r.rows⟩

/-- cat `r?`. -/
def opt (r : Rel n) : Rel n := union r id

/-- cat `r*`. -/
def star (r : Rel n) : Rel n := opt (plus r)

/-- cat `irreflexive r`. -/
def irreflexive (r : Rel n) : Bool := (List.finRange n).all fun x => !r.mem x x

/-- cat `acyclic r`, shorthand for `irreflexive r+`. -/
def acyclic (r : Rel n) : Bool := irreflexive (plus r)

/-- cat `empty r`. -/
def isEmpty (r : Rel n) : Bool := r.rows.all (· == 0)

/-- Every pair of `r` is in `s`. -/
def sub (r s : Rel n) : Bool := isEmpty (diff r s)

end Rel

/-! Small checks of the encoding. -/

private def chain : Rel 3 := Rel.ofFn fun x y => y.val = x.val + 1
private def cycle3 : Rel 3 := Rel.ofFn fun x y => y.val = (x.val + 1) % 3

example : chain.pairs = [(0, 1), (1, 2)] := by decide
example : (Rel.plus chain).pairs = [(0, 1), (0, 2), (1, 2)] := by decide
example : (Rel.seq chain chain).pairs = [(0, 2)] := by decide
example : (Rel.inv chain).pairs = [(1, 0), (2, 1)] := by decide
example : (Rel.diff (Rel.plus chain) chain).pairs = [(0, 2)] := by decide
example : Rel.acyclic chain = true := by decide
example : Rel.acyclic cycle3 = false := by decide

-- `r+` of "next number" on the first six numbers is exactly `<`. `PRel.lean` proves the same
-- for all numbers (`plus_followedBy_iff`).
example : ∀ x y : Fin 6,
    (Rel.plus (Rel.ofFn fun x y : Fin 6 => y.val == x.val + 1)).mem x y = decide (x.val < y.val) := by
  decide

end MemoryModel
