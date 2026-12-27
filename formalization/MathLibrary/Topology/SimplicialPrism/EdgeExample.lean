import MathLibrary.Topology.SimplicialPrism.Orientation

/-!
# The edge with its first vertex fixed by both maps
-/

namespace MathLibrary.Topology.SimplicialPrism

/-- The first map sends the edge to 0,1. -/
def edgeF (i : Fin 2) : Fin 3 := if i = 0 then 0 else 1

/-- The second map sends the edge to 0,2. -/
def edgeG (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

/-- Math Workspace anchor: h-b29ce2469ec9edbd -/
theorem edge_prism :
    normalize (prism edgeF edgeG (word ([0, 1] : List (Fin 2)))) =
      -normalize (word ([0, 1, 2] : List (Fin 3))) := by
  have nonzero : (1 : Fin 2) ≠ 0 := by decide
  have repeated : normalize (word ([0, 0, 2] : List (Fin 3))) = 0 :=
    normalize_word_repeated _ (by decide)
  have raw : prism edgeF edgeG (word ([0, 1] : List (Fin 2))) =
      word ([0, 0, 2] : List (Fin 3)) - word [0, 1, 2] := by
    simp [prismOn, edgeF, edgeG, nonzero]
  rw [raw, map_sub, repeated, zero_sub]

/-- Math Workspace anchor: h-b29ce2469ec9edbd -/
theorem edge_boundary_prism :
    normalize (prism edgeF edgeG (boundary (word ([0, 1] : List (Fin 2))))) =
      normalize (word ([1, 2] : List (Fin 3))) := by
  have nonzero : (1 : Fin 2) ≠ 0 := by decide
  have repeated : normalize (word ([0, 0] : List (Fin 3))) = 0 :=
    normalize_word_repeated _ (by decide)
  have raw : prism edgeF edgeG (boundary (word ([0, 1] : List (Fin 2)))) =
      word ([1, 2] : List (Fin 3)) - word [0, 0] := by
    simp [boundaryOn, prismOn, edgeF, edgeG, nonzero]
  rw [raw, map_sub, repeated, sub_zero]

/-- Direct deletion of the three vertices of the negative oriented triangle.

Math Workspace anchor: h-b29ce2469ec9edbd -/
theorem negative_triangle_boundary :
    orientedBoundary (-normalize (word ([0, 1, 2] : List (Fin 3)))) =
      -normalize (word ([1, 2] : List (Fin 3))) +
        normalize (word [0, 2]) - normalize (word [0, 1]) := by
  simp only [map_neg, orientedBoundary_normalize, boundary_word, boundaryOn, map_sub, map_zero,
    cone_word, sub_zero]
  abel

/-- The edge 1,2 cancels with the first face of the negative triangle.

Math Workspace anchor: h-b29ce2469ec9edbd -/
theorem edge_prism_identity :
    orientedBoundary (-normalize (word ([0, 1, 2] : List (Fin 3)))) +
      normalize (word ([1, 2] : List (Fin 3))) =
    normalize (word ([0, 2] : List (Fin 3))) - normalize (word [0, 1]) := by
  rw [negative_triangle_boundary]
  abel

end MathLibrary.Topology.SimplicialPrism
