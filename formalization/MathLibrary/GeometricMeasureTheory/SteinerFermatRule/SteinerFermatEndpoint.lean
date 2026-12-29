import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerFermatExistence
import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerDistanceDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

namespace MathLibrary.GeometricMeasureTheory

open Filter Set
open scoped BigOperators RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of the actual outward unit directions at vertex `j`. The zero displacement contributes zero. -/
noncomputable def steiner_vertex_unit_sum (s : Affine.Simplex ℝ E 2) (j : Fin 3) : E :=
  ∑ i : Fin 3, NormedSpace.normalize (s.points i - s.points j)

private theorem sum_three_at {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {j i k : Fin 3}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    (∑ l, f l) = f j + f i + f k := by
  classical
  have hNot : j ∉ ({i, k} : Finset (Fin 3)) := by simp [hij.symm, hkj.symm]
  have hSet : ({j, i, k} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_insert_of_notMem hNot, Finset.card_pair hik, Finset.card_univ, Fintype.card_fin])
  rw [← hSet, Finset.sum_insert hNot, Finset.sum_pair hik, add_assoc]

private theorem exists_other_vertices (j : Fin 3) : ∃ i k : Fin 3, i ≠ j ∧ k ≠ j ∧ i ≠ k := by
  fin_cases j
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

theorem steiner_vertex_unit_sum_eq (s : Affine.Simplex ℝ E 2) {j i k : Fin 3}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    steiner_vertex_unit_sum s j = NormedSpace.normalize (s.points i - s.points j) +
      NormedSpace.normalize (s.points k - s.points j) := by
  rw [steiner_vertex_unit_sum, sum_three_at _ hij hkj hik, sub_self, NormedSpace.normalize_zero_eq_zero, zero_add]

private theorem cost_eq_three (s : Affine.Simplex ℝ E 2) {j i k : Fin 3}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (x : E) :
    steiner_three_star_cost s x = dist x (s.points j) + dist x (s.points i) + dist x (s.points k) :=
  sum_three_at (fun l => dist x (s.points l)) hij hkj hik

private theorem endpoint_distance_support {p q : E} (hpq : p ≠ q) (x : E) :
    dist q p - ⟪NormedSpace.normalize (p - q), x - q⟫ ≤ dist x p := by
  let w := p - q
  have hw : w ≠ 0 := sub_ne_zero.mpr hpq
  have hUnit := NormedSpace.norm_normalize hw
  have hSelf : ⟪NormedSpace.normalize w, w⟫ = ‖w‖ := by
    calc
      _ = ⟪NormedSpace.normalize w, ‖w‖ • NormedSpace.normalize w⟫ := by rw [NormedSpace.norm_smul_normalize]
      _ = _ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hUnit, one_pow, mul_one]
  have hdist₀ : dist q p = ‖w‖ := by rw [dist_comm, dist_eq_norm]
  have hdist : ‖w - (x - q)‖ = dist x p := by
    have hEq : w - (x - q) = p - x := by dsimp [w]; abel
    rw [hEq, ← dist_eq_norm, dist_comm]
  change dist q p - ⟪NormedSpace.normalize w, x - q⟫ ≤ dist x p
  calc
    _ = ⟪NormedSpace.normalize w, w - (x - q)⟫ := by simp only [hdist₀, inner_sub_right, hSelf]
    _ ≤ ‖NormedSpace.normalize w‖ * ‖w - (x - q)‖ := real_inner_le_norm _ _
    _ = _ := by rw [hUnit, one_mul, hdist]

/-- The sum of the two projection bounds and the exact distance to the base vertex. -/
theorem steiner_vertex_projection_bound (s : Affine.Simplex ℝ E 2) (j : Fin 3) (x : E) :
    ‖x - s.points j‖ - ⟪steiner_vertex_unit_sum s j, x - s.points j⟫ ≤
      steiner_three_star_cost s x - steiner_three_star_cost s (s.points j) := by
  obtain ⟨i, k, hij, hkj, hik⟩ := exists_other_vertices j
  have hI := endpoint_distance_support (s.independent.injective.ne hij) x
  have hK := endpoint_distance_support (s.independent.injective.ne hkj) x
  rw [steiner_vertex_unit_sum_eq s hij hkj hik, inner_add_left, cost_eq_three s hij hkj hik x,
    cost_eq_three s hij hkj hik (s.points j), dist_self, zero_add, dist_eq_norm x (s.points j)]
  linarith only [hI, hK]

private theorem hasDerivWithinAt_dist_own_vertex (p v : E) :
    HasDerivWithinAt (fun t : ℝ => dist (p + t • v) p) ‖v‖ (Ici 0) 0 := by
  have hp : HasDerivWithinAt (fun t : ℝ => t * ‖v‖) ‖v‖ (Ici 0) 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const ‖v‖).hasDerivWithinAt
  apply hp.congr_of_mem _ self_mem_Ici
  intro t ht
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

private theorem hasDerivAt_dist_other_vertex {p q : E} (hpq : p ≠ q) (v : E) :
    HasDerivAt (fun t : ℝ => dist (q + t • v) p) (-⟪NormedSpace.normalize (p - q), v⟫) 0 := by
  have hp := steiner_hasDerivAt_dist_along_line hpq.symm v
  convert hp using 1
  rw [NormedSpace.normalize, real_inner_smul_left, dist_eq_norm, show q - p = -(p - q) by abel,
    norm_neg, inner_neg_left, div_eq_mul_inv]
  ring

/-- On the closed positive half-line, the distance to the base vertex contributes `‖v‖`,
and the other two distances contribute the negative projection of the outward unit sum. -/
theorem steiner_hasDerivWithinAt_vertex_line (s : Affine.Simplex ℝ E 2) (j : Fin 3) (v : E) :
    HasDerivWithinAt (fun t : ℝ => steiner_three_star_cost s (s.points j + t • v))
      (‖v‖ - ⟪steiner_vertex_unit_sum s j, v⟫) (Ici 0) 0 := by
  obtain ⟨i, k, hij, hkj, hik⟩ := exists_other_vertices j
  have hI := hasDerivAt_dist_other_vertex (s.independent.injective.ne hij) v
  have hK := hasDerivAt_dist_other_vertex (s.independent.injective.ne hkj) v
  convert ((hasDerivWithinAt_dist_own_vertex (s.points j) v).add
    hI.hasDerivWithinAt).add hK.hasDerivWithinAt using 1
  · funext t
    exact cost_eq_three s hij hkj hik _
  · rw [steiner_vertex_unit_sum_eq s hij hkj hik, inner_add_left]
    ring

/-- The positive-radius difference quotient has its true endpoint directional limit. -/
theorem steiner_vertex_right_difference_quotient (s : Affine.Simplex ℝ E 2) (j : Fin 3) (v : E) :
    Tendsto (fun t : ℝ => (steiner_three_star_cost s (s.points j + t • v) -
      steiner_three_star_cost s (s.points j)) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (‖v‖ - ⟪steiner_vertex_unit_sum s j, v⟫)) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    ((steiner_hasDerivWithinAt_vertex_line s j v).mono Ioi_subset_Ici_self)
  apply h.congr'
  exact Eventually.of_forall fun t => by rw [slope_def_field, sub_zero, zero_smul, add_zero]

/-- A vertex minimizes the full-space distance sum exactly for outward unit sum of norm at most one. -/
theorem steiner_vertex_is_minimizer_iff_unit_sum_norm (s : Affine.Simplex ℝ E 2) (j : Fin 3) :
    (∀ x : E, steiner_three_star_cost s (s.points j) ≤ steiner_three_star_cost s x) ↔
      ‖steiner_vertex_unit_sum s j‖ ≤ 1 := by
  constructor
  · intro hMin
    let v := steiner_vertex_unit_sum s j
    have h := steiner_vertex_right_difference_quotient s j v
    have hNonneg : 0 ≤ ‖v‖ - ⟪v, v⟫ := ge_of_tendsto h (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact div_nonneg (sub_nonneg.mpr (hMin _)) ht'.le)
    rw [real_inner_self_eq_norm_sq] at hNonneg
    by_contra! hLarge
    change 1 < ‖v‖ at hLarge
    have hStrict := mul_lt_mul_of_pos_left hLarge (zero_lt_one.trans hLarge)
    rw [mul_one, ← pow_two] at hStrict
    linarith only [hNonneg, hStrict]
  · intro hu x
    have hSupport := steiner_vertex_projection_bound s j x
    have hProjection : ⟪steiner_vertex_unit_sum s j, x - s.points j⟫ ≤ ‖x - s.points j‖ :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (one_mul _))
    linarith only [hSupport, hProjection]

private theorem cosine_angle_of_normalized {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ⟪NormedSpace.normalize a, NormedSpace.normalize b⟫ = Real.cos (InnerProductGeometry.angle a b) := by
  have hAngle : InnerProductGeometry.angle (NormedSpace.normalize a) (NormedSpace.normalize b) =
      InnerProductGeometry.angle a b := by
    simp only [NormedSpace.normalize]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr ha)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hb))]
  rw [← hAngle, InnerProductGeometry.cos_angle, NormedSpace.norm_normalize ha, NormedSpace.norm_normalize hb,
    mul_one, div_one]

/-- The outward unit-sum norm criterion is exactly the closed 120-degree threshold for the actual affine angle. -/
theorem steiner_vertex_unit_sum_norm_iff_angle (s : Affine.Simplex ℝ E 2) {j i k : Fin 3}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    ‖steiner_vertex_unit_sum s j‖ ≤ 1 ↔ 2 * Real.pi / 3 ≤ EuclideanGeometry.angle (s.points i) (s.points j) (s.points k) := by
  let a := s.points i - s.points j
  let b := s.points k - s.points j
  have ha : a ≠ 0 := sub_ne_zero.mpr (s.independent.injective.ne hij)
  have hb : b ≠ 0 := sub_ne_zero.mpr (s.independent.injective.ne hkj)
  have hSq : ‖NormedSpace.normalize a + NormedSpace.normalize b‖ ^ 2 =
      2 + 2 * Real.cos (InnerProductGeometry.angle a b) := by
    rw [norm_add_sq_real, NormedSpace.norm_normalize ha, NormedSpace.norm_normalize hb, cosine_angle_of_normalized ha hb]
    ring
  have hCos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hThreshold : 2 * Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hAngle : InnerProductGeometry.angle a b ∈ Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  rw [steiner_vertex_unit_sum_eq s hij hkj hik]
  change ‖NormedSpace.normalize a + NormedSpace.normalize b‖ ≤ 1 ↔
    2 * Real.pi / 3 ≤ InnerProductGeometry.angle a b
  calc
    _ ↔ ‖NormedSpace.normalize a + NormedSpace.normalize b‖ ^ 2 ≤ 1 ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).symm
    _ ↔ Real.cos (InnerProductGeometry.angle a b) ≤ Real.cos (2 * Real.pi / 3) := by
      rw [hSq, hCos, one_pow]
      constructor <;> intro h <;> linarith only [h]
    _ ↔ _ := Real.strictAntiOn_cos.le_iff_ge hAngle hThreshold

/-- An arbitrary vertex of the actual affine simplex is a global Fermat minimizer exactly at angles of at least 120 degrees. -/
theorem steiner_vertex_is_minimizer_iff_angle (s : Affine.Simplex ℝ E 2) {j i k : Fin 3}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    (∀ x : E, steiner_three_star_cost s (s.points j) ≤ steiner_three_star_cost s x) ↔
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle (s.points i) (s.points j) (s.points k) :=
  (steiner_vertex_is_minimizer_iff_unit_sum_norm s j).trans (steiner_vertex_unit_sum_norm_iff_angle s hij hkj hik)

end MathLibrary.GeometricMeasureTheory
