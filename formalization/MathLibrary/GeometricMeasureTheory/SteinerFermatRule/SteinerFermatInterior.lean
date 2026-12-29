import MathLibrary.GeometricMeasureTheory.SteinerFermatRule.SteinerDistanceDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

open Filter Set

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The outgoing direction of the physical segment from `q` to vertex `i`, normalized by its distance. -/
noncomputable def steiner_fermat_direction (s : Affine.Simplex ℝ E 2) (q : E) (i : Fin 3) : E :=
  (dist q (s.points i))⁻¹ • (s.points i - q)

theorem steiner_fermat_direction_norm (s : Affine.Simplex ℝ E 2) {q : E} (i : Fin 3)
    (hq : q ≠ s.points i) : ‖steiner_fermat_direction s q i‖ = 1 := by
  rw [steiner_fermat_direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg),
    ← dist_eq_norm, dist_comm (s.points i) q, inv_mul_cancel₀ (dist_ne_zero.mpr hq)]

/-- Each straight variation of the three-distance function has derivative given by the total outgoing force. -/
theorem steiner_fermat_distance_sum_hasDerivAt (s : Affine.Simplex ℝ E 2) {q : E}
    (hq : ∀ i, q ≠ s.points i) (v : E) :
    HasDerivAt (fun t : ℝ => ∑ i, dist (q + t • v) (s.points i))
      (-inner ℝ (∑ i, steiner_fermat_direction s q i) v) 0 := by
  have hTerm (i : Fin 3) : inner ℝ (steiner_fermat_direction s q i) v =
      -(inner ℝ (q - s.points i) v / dist q (s.points i)) := by
    rw [steiner_fermat_direction, ← neg_sub q (s.points i), real_inner_smul_left, inner_neg_left, div_eq_mul_inv]
    ring
  rw [sum_inner]
  simp_rw [hTerm, Finset.sum_neg_distrib, neg_neg]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => steiner_hasDerivAt_dist_along_line (hq i) v)

/-- A minimizer of the actual distance sum away from the vertices has zero total outgoing force. -/
theorem steiner_fermat_direction_balance (s : Affine.Simplex ℝ E 2) {q : E}
    (hq : ∀ i, q ≠ s.points i) (hMin : ∀ y : E, (∑ i, dist q (s.points i)) ≤ ∑ i, dist y (s.points i)) :
    (∑ i, steiner_fermat_direction s q i) = 0 := by
  let v := ∑ i, steiner_fermat_direction s q i
  have hLocal : IsLocalMin (fun t : ℝ => ∑ i, dist (q + t • v) (s.points i)) 0 := by
    refine Eventually.of_forall fun t => ?_
    simpa only [zero_smul, add_zero] using hMin (q + t • v)
  have hZero := hLocal.hasDerivAt_eq_zero (steiner_fermat_distance_sum_hasDerivAt s hq v)
  exact inner_self_eq_zero.mp (neg_eq_zero.mp hZero)

/-- The actual inner product of any two distinct outgoing unit directions at such a minimizer is `−1/2`. -/
theorem steiner_fermat_direction_inner (s : Affine.Simplex ℝ E 2) {q : E} {i j : Fin 3} (hij : i ≠ j)
    (hq : ∀ i, q ≠ s.points i) (hMin : ∀ y : E, (∑ k, dist q (s.points k)) ≤ ∑ k, dist y (s.points k)) :
    inner ℝ (steiner_fermat_direction s q i) (steiner_fermat_direction s q j) = -(1 / 2) := by
  let f := steiner_fermat_direction s q
  let I : Finset (Fin 3) := {i, j}
  have hCard : Iᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp [I, hij]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hCard
  have hBalance := Finset.sum_add_sum_compl I f
  rw [hk, Finset.sum_singleton, steiner_fermat_direction_balance s hq hMin] at hBalance
  rw [show I = {i, j} from rfl, Finset.sum_pair hij] at hBalance
  have hNorm : ‖f i + f j‖ ^ 2 = 1 := by
    rw [eq_neg_iff_add_eq_zero.mpr hBalance, norm_neg, steiner_fermat_direction_norm s k (hq k), one_pow]
  rw [norm_add_sq_real, steiner_fermat_direction_norm s i (hq i),
    steiner_fermat_direction_norm s j (hq j), one_pow] at hNorm
  linarith only [hNorm]

/-- The actual angle between any two of the outward segments is `2π/3`. -/
theorem steiner_fermat_angle (s : Affine.Simplex ℝ E 2) {q : E} {i j : Fin 3} (hij : i ≠ j)
    (hq : ∀ i, q ≠ s.points i) (hMin : ∀ y : E, (∑ k, dist q (s.points k)) ≤ ∑ k, dist y (s.points k)) :
    EuclideanGeometry.angle (s.points i) q (s.points j) = 2 * Real.pi / 3 := by
  have hUnit : InnerProductGeometry.angle (steiner_fermat_direction s q i) (steiner_fermat_direction s q j) =
      2 * Real.pi / 3 := by
    rw [InnerProductGeometry.angle, steiner_fermat_direction_inner s hij hq hMin,
      steiner_fermat_direction_norm s i (hq i), steiner_fermat_direction_norm s j (hq j), mul_one, div_one]
    apply Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  unfold steiner_fermat_direction at hUnit
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (dist_pos.mpr (hq i))),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (dist_pos.mpr (hq j)))] at hUnit
  exact hUnit

/-- The normalized reciprocal-distance weights of the actual triangle. -/
noncomputable def steiner_fermat_weights (s : Affine.Simplex ℝ E 2) (q : E) (i : Fin 3) : ℝ :=
  (dist q (s.points i))⁻¹ / ∑ j, (dist q (s.points j))⁻¹

/-- The physical minimizer is the affine combination with these strictly positive normalized weights. -/
theorem steiner_fermat_barycentric (s : Affine.Simplex ℝ E 2) {q : E}
    (hq : ∀ i, q ≠ s.points i) (hMin : ∀ y : E, (∑ i, dist q (s.points i)) ≤ ∑ i, dist y (s.points i)) :
    (∑ i, steiner_fermat_weights s q i) = 1 ∧
      (∀ i, steiner_fermat_weights s q i ∈ Ioo (0 : ℝ) 1) ∧
      Finset.univ.affineCombination ℝ s.points (steiner_fermat_weights s q) = q := by
  let a (i : Fin 3) := (dist q (s.points i))⁻¹
  let total := ∑ i, a i
  have ha (i : Fin 3) : 0 < a i := inv_pos.mpr (dist_pos.mpr (hq i))
  have hTotal : 0 < total := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hWeight (i : Fin 3) : steiner_fermat_weights s q i = a i / total := rfl
  have hSum : (∑ i, steiner_fermat_weights s q i) = 1 := by
    simp_rw [hWeight, ← Finset.sum_div]
    exact div_self hTotal.ne'
  have hPos (i : Fin 3) : steiner_fermat_weights s q i ∈ Ioo (0 : ℝ) 1 := by
    rw [hWeight]
    obtain ⟨j, hji⟩ := exists_ne i
    exact ⟨div_pos (ha i) hTotal, (div_lt_one hTotal).mpr
      (Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) (ha j) (fun k _ _ => (ha k).le))⟩
  have hWeighted : (∑ i, steiner_fermat_weights s q i • (s.points i - q)) = 0 := by
    simp_rw [hWeight, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
    change total⁻¹ • (∑ i, steiner_fermat_direction s q i) = 0
    rw [steiner_fermat_direction_balance s hq hMin, smul_zero]
  refine ⟨hSum, hPos, ?_⟩
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hSum q,
    Finset.weightedVSubOfPoint_apply]
  change (∑ i, steiner_fermat_weights s q i • (s.points i - q)) + q = q
  rw [hWeighted, zero_add]

/-- The minimizer away from the vertices lies in the relative interior of the actual triangle. -/
theorem steiner_fermat_mem_interior (s : Affine.Simplex ℝ E 2) {q : E}
    (hq : ∀ i, q ≠ s.points i) (hMin : ∀ y : E, (∑ i, dist q (s.points i)) ≤ ∑ i, dist y (s.points i)) :
    q ∈ s.interior := by
  obtain ⟨hSum, hPos, hPoint⟩ := steiner_fermat_barycentric s hq hMin
  rw [← hPoint]
  exact (Affine.Simplex.affineCombination_mem_interior_iff hSum).mpr hPos

end MathLibrary.GeometricMeasureTheory
