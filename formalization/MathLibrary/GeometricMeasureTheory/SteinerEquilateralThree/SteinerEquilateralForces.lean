import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.Simplex

open Affine Set

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In an actual equilateral triangle the centroid lies at the circumcenter. -/
theorem steiner_equilateral_centroid_eq_circumcenter {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) :
    s.centroid = s.circumcenter := by
  obtain ⟨ℓ, hSide⟩ := he
  let v (i : Fin 3) := s.points i - s.circumcenter
  let w := s.centroid - s.circumcenter
  let R := s.circumradius
  let cross := R ^ 2 - ℓ ^ 2 / 2
  have hNorm (i : Fin 3) : ‖v i‖ = R :=
    (dist_eq_norm (s.points i) s.circumcenter).symm.trans (s.dist_circumcenter_eq_circumradius i)
  have hW : w = (3 : ℝ)⁻¹ • ∑ i, v i := by
    have h := s.centroid_vsub_eq s.circumcenter
    change w = ((2 : ℝ) + 1)⁻¹ • ∑ i, v i at h
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
    exact h
  have hOff {i j : Fin 3} (hij : i ≠ j) : inner ℝ (v i) (v j) = cross := by
    have hDist : ‖v i - v j‖ = ℓ := by
      dsimp only [v]
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hSide _ _ hij]
    have hSq := norm_sub_sq_real (v i) (v j)
    rw [hDist, hNorm i, hNorm j] at hSq
    dsimp only [cross]
    linarith only [hSq]
  have hDot (i : Fin 3) : inner ℝ (v i) w = (3 : ℝ)⁻¹ * (R ^ 2 + 2 * cross) := by
    have hi := Finset.mem_univ i
    have hRest : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, inner ℝ (v i) (v j)) = 2 * cross := by
      calc
        _ = ∑ _j ∈ (Finset.univ : Finset (Fin 3)).erase i, cross :=
          Finset.sum_congr rfl (fun j hj => hOff (Finset.ne_of_mem_erase hj).symm)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
          norm_num [nsmul_eq_mul]
    rw [hW, real_inner_smul_right, inner_sum, ← Finset.sum_erase_add _ _ hi,
      hRest, real_inner_self_eq_norm_sq, hNorm i]
    ring
  have hFromCentroid (i : Fin 3) : s.points i - s.centroid = v i - w := by
    dsimp only [v, w]
    rw [sub_sub_sub_cancel_right]
  refine s.eq_circumcenter_of_dist_eq s.centroid_mem_affineSpan (r := dist (s.points 0) s.centroid) fun i => ?_
  rw [dist_eq_norm, dist_eq_norm, hFromCentroid i, hFromCentroid 0]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, hNorm, hDot]

/-- The prescribed outward radial force from the actual circumcenter to each vertex. -/
noncomputable def steiner_equilateral_force (s : Affine.Simplex ℝ E 2) (i : Fin 3) : E :=
  s.circumradius⁻¹ • (s.points i - s.circumcenter)

theorem steiner_equilateral_force_norm (s : Affine.Simplex ℝ E 2) (i : Fin 3) :
    ‖steiner_equilateral_force s i‖ = 1 := by
  rw [steiner_equilateral_force, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr s.circumradius_pos.le),
    ← dist_eq_norm, s.dist_circumcenter_eq_circumradius, inv_mul_cancel₀ s.circumradius_pos.ne']

/-- The three actual normalized radii sum to zero. -/
theorem steiner_equilateral_force_balance {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) :
    (∑ i, steiner_equilateral_force s i) = 0 := by
  have hSum := s.centroid_weighted_vsub_eq_zero
  rw [steiner_equilateral_centroid_eq_circumcenter he] at hSum
  change (∑ i, (s.points i - s.circumcenter)) = 0 at hSum
  simp only [steiner_equilateral_force, ← Finset.smul_sum, hSum, smul_zero]

/-- Every actual terminal subset obeys the original cut-force condition. -/
theorem steiner_equilateral_force_cuts {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) (I : Finset (Fin 3)) :
    ‖∑ i ∈ I, steiner_equilateral_force s i‖ ≤ 1 := by
  have hSmall (J : Finset (Fin 3)) (hJ : J.card ≤ 1) : ‖∑ i ∈ J, steiner_equilateral_force s i‖ ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ J, ‖steiner_equilateral_force s i‖ := norm_sum_le _ _
      _ = (J.card : ℝ) := by simp [steiner_equilateral_force_norm, nsmul_eq_mul]
      _ ≤ 1 := by exact_mod_cast hJ
  by_cases hI : I.card ≤ 1
  · exact hSmall I hI
  · have hCompl : Iᶜ.card ≤ 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hBalance := Finset.sum_add_sum_compl I (steiner_equilateral_force s)
    rw [steiner_equilateral_force_balance he] at hBalance
    rw [eq_neg_iff_add_eq_zero.mpr hBalance, norm_neg]
    exact hSmall Iᶜ hCompl

theorem steiner_equilateral_force_inner {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) {i j : Fin 3}
    (hij : i ≠ j) : inner ℝ (steiner_equilateral_force s i) (steiner_equilateral_force s j) = -(1 / 2) := by
  let f := steiner_equilateral_force s
  let I : Finset (Fin 3) := {i, j}
  have hCard : Iᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp [I, hij]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hCard
  have hBalance := Finset.sum_add_sum_compl I f
  rw [hk, Finset.sum_singleton, steiner_equilateral_force_balance he] at hBalance
  rw [show I = {i, j} from rfl, Finset.sum_pair hij] at hBalance
  have hNorm : ‖f i + f j‖ ^ 2 = 1 := by
    rw [eq_neg_iff_add_eq_zero.mpr hBalance, norm_neg, steiner_equilateral_force_norm, one_pow]
  rw [norm_add_sq_real, steiner_equilateral_force_norm, steiner_equilateral_force_norm, one_pow] at hNorm
  linarith only [hNorm]

theorem steiner_equilateral_force_angle {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) {i j : Fin 3}
    (hij : i ≠ j) : InnerProductGeometry.angle (steiner_equilateral_force s i) (steiner_equilateral_force s j) =
      2 * Real.pi / 3 := by
  rw [InnerProductGeometry.angle, steiner_equilateral_force_inner he hij,
    steiner_equilateral_force_norm, steiner_equilateral_force_norm, mul_one, div_one]
  apply Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The actual inner-product lower-bound value of this cut-force configuration.

Math Workspace anchor: h-4c1fb3cf5d0f20da
-/
theorem steiner_equilateral_force_objective {s : Affine.Simplex ℝ E 2} (he : s.Equilateral) :
    (∑ i, inner ℝ (steiner_equilateral_force s i) (s.points i)) = 3 * s.circumradius := by
  have hTerm (i : Fin 3) : inner ℝ (steiner_equilateral_force s i) (s.points i - s.circumcenter) = s.circumradius := by
    rw [steiner_equilateral_force, real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm,
      s.dist_circumcenter_eq_circumradius, pow_two, ← mul_assoc, inv_mul_cancel₀ s.circumradius_pos.ne', one_mul]
  have hSplit (i : Fin 3) : inner ℝ (steiner_equilateral_force s i) (s.points i) =
      inner ℝ (steiner_equilateral_force s i) (s.points i - s.circumcenter) +
        inner ℝ (steiner_equilateral_force s i) s.circumcenter := by
    rw [← inner_add_right, sub_add_cancel]
  simp only [hSplit, Finset.sum_add_distrib, ← sum_inner, steiner_equilateral_force_balance he,
    inner_zero_left, add_zero, hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The actual three radial edges have total Euclidean length `3R`. -/
theorem steiner_equilateral_radius_star_cost (s : Affine.Simplex ℝ E 2) :
    (∑ i, dist s.circumcenter (s.points i)) = 3 * s.circumradius := by
  simp only [s.dist_circumcenter_eq_circumradius', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end MathLibrary.GeometricMeasureTheory
