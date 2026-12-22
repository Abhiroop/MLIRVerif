import MemoryModel.Relations
import MemoryModel.Tile

/-!
# Executions

An execution is a set of events and three relations on them: `po` (program order), `rf`
(read-from) and `co` (coherence). `fr` (from-read) and `com` (communications) are derived from
them. The definitions are Herding Cats' (§4.1, Fig. 5).
-/

namespace MemoryModel

/-- An action (§4.1): `R loc val` reads `val` from `loc`; `W loc val` writes `val` to `loc`. -/
inductive Action where
  | R (loc : Loc) (val : Nat)
  | W (loc : Loc) (val : Nat)
  deriving DecidableEq, Repr

/-- An event (§4.1): the block holding its instruction (`tid`), the instruction's position in
the block (`pc`), and its action. Its identifier is its number in the execution. `init` marks
the initial writes (§3), which belong to no block. -/
structure Event where
  tid : Nat
  pc : Nat
  init : Bool
  act : Action
  deriving DecidableEq, Repr

namespace Event

def loc (e : Event) : Loc :=
  match e.act with
  | .R l _ => l
  | .W l _ => l

def val (e : Event) : Nat :=
  match e.act with
  | .R _ v => v
  | .W _ v => v

def isR (e : Event) : Bool :=
  match e.act with
  | .R _ _ => true
  | .W _ _ => false

def isW (e : Event) : Bool :=
  match e.act with
  | .R _ _ => false
  | .W _ _ => true

end Event

/-- An execution `(E, po, rf, co)` (§4.1). Encoding: `E` is the events `0, …, n-1`, and
`ev i` is event `i`. -/
structure Execution (n : Nat) where
  ev : Fin n → Event
  po : Rel n
  rf : Rel n
  co : Rel n

namespace Execution

variable {n : Nat} (X : Execution n)

/-- cat's `R`, the reads (cat §3.1.5). -/
def R : EvSet n := fun e => (X.ev e).isR

/-- cat's `W`, the writes, including the initial writes (cat §3.1.5). -/
def W : EvSet n := fun e => (X.ev e).isW

/-- cat's `loc`, pairs of events with the same location (cat §3.1.6). -/
def loc : Rel n := Rel.ofFn fun x y => (X.ev x).loc == (X.ev y).loc

/-! ## From-read and communications -/

/-- From-read, `rf⁻¹ ; co` (Fig. 5). -/
def fr (X : Execution n) : Rel n :=
  Rel.seq (Rel.inv (X.rf)) X.co

/-- Communications, `co ∪ rf ∪ fr` (Fig. 5). -/
def com (X : Execution n) : Rel n :=
  Rel.union (Rel.union X.co X.rf) (fr X)

/-! ## Well-formedness -/

/-- `r` is transitive: `r ; r ⊆ r`. -/
def transitive (r : Rel n) : Bool := Rel.sub (Rel.seq r r) r

/-- po: a total order over the events of each thread, relating no events of different
threads and no initial writes. -/
def poWf : Bool :=
  Rel.irreflexive X.po && transitive X.po &&
  (List.finRange n).all fun x => (List.finRange n).all fun y =>
    let a := X.ev x
    let b := X.ev y
    (!X.po.mem x y || (!a.init && !b.init && a.tid == b.tid)) &&
    (a.init || b.init || a.tid != b.tid || x == y || X.po.mem x y || X.po.mem y x)

/-- rf: every pair goes from a write to a read of the same location and value, and every read
reads from exactly one write. -/
def rfWf : Bool :=
  (List.finRange n).all fun r =>
    (List.finRange n).all (fun w =>
      !X.rf.mem w r ||
        ((X.ev w).isW && (X.ev r).isR && (X.ev w).loc == (X.ev r).loc &&
          (X.ev w).val == (X.ev r).val)) &&
    (!(X.ev r).isR || ((List.finRange n).filter fun w => X.rf.mem w r).length == 1)

/-- co: a total order over the writes to each location, with the initial write first. -/
def coWf : Bool :=
  Rel.irreflexive X.co && transitive X.co &&
  (List.finRange n).all fun x => (List.finRange n).all fun y =>
    let a := X.ev x
    let b := X.ev y
    let sameLocWrites := a.isW && b.isW && a.loc == b.loc
    (!X.co.mem x y || sameLocWrites) &&
    (!sameLocWrites || x == y || X.co.mem x y || X.co.mem y x) &&
    (!(sameLocWrites && a.init && !b.init) || X.co.mem x y)

/-- The execution satisfies the conditions of §4.1. -/
def wf : Bool := X.poWf && X.rfWf && X.coWf

end Execution

end MemoryModel
