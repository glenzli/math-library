import MathLibrary.GeometricMeasureTheory.SteinerEquilateralThree.SteinerEquilateralForces
import MathLibrary.GeometricMeasureTheory.SteinerNetworkCut.SteinerNetworkCut
import MathLibrary.GeometricMeasureTheory.SteinerObtuseThree.SteinerObtuseThreeNetwork

open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open SteinerObtuseThree (originStar originStar_connected originStar_length)

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every finite connected network reaching the equilateral vertices has length
at least three times the actual circumradius, by the cut-vector lower bound.

Math Workspace anchor: h-4c1fb3cf5d0f20da
-/
theorem steiner_equilateral_network_lower [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) (placement : V → E) (terminal : Fin 3 → V)
    (hTerminal : ∀ i, placement (terminal i) = s.points i) :
    3 * s.circumradius ≤ steiner_network_length G placement := by
  have hBound := steiner_network_cut_lower hG placement terminal (steiner_equilateral_force s)
    (steiner_equilateral_force_balance he) (steiner_equilateral_force_cuts he)
  simp only [hTerminal, steiner_equilateral_force_objective he] at hBound
  exact hBound

/-- Put the common vertex at the actual circumcenter and the three leaves at the simplex vertices. -/
noncomputable def steiner_equilateral_star_placement (s : Affine.Simplex ℝ E 2) : Fin 4 → E :=
  Fin.cases s.circumcenter s.points

theorem steiner_equilateral_star_length (s : Affine.Simplex ℝ E 2) :
    steiner_network_length (originStar 3) (steiner_equilateral_star_placement s) = 3 * s.circumradius :=
  (originStar_length (steiner_equilateral_star_placement s)).trans (steiner_equilateral_radius_star_cost s)

/-- The lower bound is attained by a genuine connected graph with the three radial edges.

Math Workspace anchor: h-6168ff6ccac8f002
-/
theorem steiner_equilateral_network_isLeast {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) :
    IsLeast {L : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (placement : Fin n → E) (terminal : Fin 3 → Fin n),
      G.Connected ∧ (∀ i, placement (terminal i) = s.points i) ∧ L = steiner_network_length G placement}
      (3 * s.circumradius) := by
  refine ⟨⟨4, originStar 3, steiner_equilateral_star_placement s, Fin.succ, originStar_connected 3,
    fun _ => rfl, (steiner_equilateral_star_length s).symm⟩, ?_⟩
  rintro L ⟨n, G, placement, terminal, hG, hPoints, rfl⟩
  exact steiner_equilateral_network_lower hG he placement terminal hPoints

end MathLibrary.GeometricMeasureTheory
