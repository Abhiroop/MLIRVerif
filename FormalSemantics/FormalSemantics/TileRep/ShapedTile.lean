/-!
# Shape Polymorphic Tiles

A tile `tile<2x4xi32>` has a fixed shape. We model it as a function from positions to
elements: `ShapedTile [2, 4] I32`.
-/

namespace TileIR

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

end TileIR
