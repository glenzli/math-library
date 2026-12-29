import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerFermatEndpoint
import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerFermatInterior
import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerFermatNetwork

namespace MathLibrary.GeometricMeasureTheory

open SteinerObtuseThree (originStar originStar_connected)

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem steiner_two_other_vertices (j : Fin 3) : ∃ i k : Fin 3, i ≠ j ∧ k ≠ j ∧ i ≠ k := by
  fin_cases j
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- The unique global minimizer coincides with a vertex exactly at the closed 120-degree threshold. -/
theorem steiner_fermat_minimizer_vertex_iff [FiniteDimensional ℝ E] (s : Affine.Simplex ℝ E 2) {q : E}
    (hMin : ∀ y, steiner_three_star_cost s q ≤ steiner_three_star_cost s y)
    {i j k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    q = s.points j ↔ 2 * Real.pi / 3 ≤ EuclideanGeometry.angle (s.points i) (s.points j) (s.points k) := by
  have hCriterion := steiner_vertex_is_minimizer_iff_angle s hij hkj hik
  constructor
  · rintro rfl
    exact hCriterion.mp hMin
  · intro hAngle
    obtain ⟨x, _, hUnique⟩ := existsUnique_steiner_three_star_minimizer s
    exact (hUnique q hMin).trans (hUnique (s.points j) (hCriterion.mpr hAngle)).symm

/-- If every vertex angle is smaller than `2π/3`, the minimizer lies in the
relative interior of the actual simplex and each pair of its outward edges makes angle `2π/3`. -/
theorem steiner_fermat_minimizer_below_threshold [FiniteDimensional ℝ E] (s : Affine.Simplex ℝ E 2) {q : E}
    (hMin : ∀ y, steiner_three_star_cost s q ≤ steiner_three_star_cost s y)
    (hSmall : ∀ i j k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
      EuclideanGeometry.angle (s.points i) (s.points j) (s.points k) < 2 * Real.pi / 3) :
    q ∈ s.interior ∧ ∀ i k : Fin 3, i ≠ k → EuclideanGeometry.angle (s.points i) q (s.points k) = 2 * Real.pi / 3 := by
  have hAvoid (j : Fin 3) : q ≠ s.points j := by
    intro hj
    obtain ⟨i, k, hij, hkj, hik⟩ := steiner_two_other_vertices j
    exact (not_le_of_gt (hSmall i j k hij hkj hik))
      ((steiner_fermat_minimizer_vertex_iff s hMin hij hkj hik).mp hj)
  exact ⟨steiner_fermat_mem_interior s hAvoid hMin, fun _ _ hik => steiner_fermat_angle s hik hAvoid hMin⟩

/-- A genuine distance-sum minimizer yields a length lower bound for every finite connected graph. -/
theorem steiner_fermat_network_lower [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (s : Affine.Simplex ℝ E 2) {q : E} (hMin : ∀ y, steiner_three_star_cost s q ≤ steiner_three_star_cost s y)
    (placement : V → E) (terminal : Fin 3 → V) (hTerminal : ∀ i, placement (terminal i) = s.points i) :
    steiner_three_star_cost s q ≤ steiner_network_length G placement := by
  by_cases hVertex : ∃ j, q = s.points j
  · obtain ⟨j, rfl⟩ := hVertex
    exact steiner_three_terminal_star_network_lower hG s j
      ((steiner_vertex_is_minimizer_iff_unit_sum_norm s j).mp hMin) placement terminal hTerminal
  · have hAvoid : ∀ i, q ≠ s.points i := fun i hi => hVertex ⟨i, hi⟩
    have hBalance : (∑ i, NormedSpace.normalize (s.points i - q)) = 0 := by
      simpa only [steiner_fermat_direction, NormedSpace.normalize, dist_eq_norm'] using
        steiner_fermat_direction_balance s hAvoid hMin
    exact steiner_three_balanced_star_network_lower hG s q hAvoid hBalance placement terminal hTerminal

/-- The three-terminal rule with its actual unrestricted network minimum.

Math Workspace anchor: h-204ff21865ddcc45
-/
theorem steiner_fermat_three_terminal_rule [FiniteDimensional ℝ E] (s : Affine.Simplex ℝ E 2) :
    ∃! q : E, (∀ y, steiner_three_star_cost s q ≤ steiner_three_star_cost s y) ∧
      (∀ i j k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
        (q = s.points j ↔ 2 * Real.pi / 3 ≤ EuclideanGeometry.angle (s.points i) (s.points j) (s.points k))) ∧
      ((∀ i j k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
        EuclideanGeometry.angle (s.points i) (s.points j) (s.points k) < 2 * Real.pi / 3) →
        q ∈ s.interior ∧ ∀ i k : Fin 3, i ≠ k → EuclideanGeometry.angle (s.points i) q (s.points k) = 2 * Real.pi / 3) ∧
      IsLeast {L : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (placement : Fin n → E) (terminal : Fin 3 → Fin n),
        G.Connected ∧ (∀ i, placement (terminal i) = s.points i) ∧ L = steiner_network_length G placement}
        (steiner_three_star_cost s q) := by
  obtain ⟨q, hMin, hUnique⟩ := existsUnique_steiner_three_star_minimizer s
  refine ⟨q, ⟨hMin, fun _ _ _ hij hkj hik => steiner_fermat_minimizer_vertex_iff s hMin hij hkj hik,
      steiner_fermat_minimizer_below_threshold s hMin, ?_⟩, fun x hx => hUnique x hx.1⟩
  refine ⟨⟨4, originStar 3, steiner_three_star_placement s q, Fin.succ, originStar_connected 3,
    fun _ => rfl, (steiner_three_star_network_length s q).symm⟩, ?_⟩
  rintro L ⟨n, G, placement, terminal, hG, hTerminal, rfl⟩
  exact steiner_fermat_network_lower hG s hMin placement terminal hTerminal

end MathLibrary.GeometricMeasureTheory
