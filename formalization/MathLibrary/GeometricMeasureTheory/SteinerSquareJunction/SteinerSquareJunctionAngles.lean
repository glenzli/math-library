import MathLibrary.GeometricMeasureTheory.SteinerSquareJunction.SteinerSquareCoordinates
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace MathLibrary.GeometricMeasureTheory.SteinerSquare

open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
private theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
private theorem sqrt_six_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem sqrt_three_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem sqrt_six_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private theorem sqrt_six_split : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

theorem t_pos : 0 < t := sub_pos.2 (one_div_lt_one_div_of_lt sqrt_two_pos
  (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))

private theorem inner_coordinates (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change y 0 * x 0 + y 1 * x 1 = _
  ring

theorem norm_d : ‖d‖ = 1 := by
  have h : ‖d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, d_zero, d_one]
    field_simp [sqrt_two_pos.ne']
    nlinarith only [sqrt_two_sq]
  rw [← Real.sqrt_sq (norm_nonneg d), h, Real.sqrt_one]

theorem norm_b : ‖b‖ = 1 := by
  have h : ‖b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, b_zero, b_one]
    field_simp [sqrt_two_pos.ne']
    nlinarith only [sqrt_two_sq]
  rw [← Real.sqrt_sq (norm_nonneg b), h, Real.sqrt_one]

theorem inner_d_b : ⟪d, b⟫ = 0 := by
  rw [inner_coordinates, d_zero, d_one, b_zero, b_one]
  ring

private theorem inner_combinations (x y z w : ℝ) :
    ⟪x • d + y • b, z • d + w • b⟫ = x * z + y * w := by
  have hb : ⟪b, d⟫ = 0 := by rw [real_inner_comm, inner_d_b]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_d_b, hb,
    real_inner_self_eq_norm_sq, norm_d, norm_b, one_pow, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem p₁_diagonal_basis : p₁ = (1 / Real.sqrt 2) • d + (1 / Real.sqrt 2) • b := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (1 : ℝ) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
    field_simp [sqrt_two_pos.ne']
    nlinarith only [sqrt_two_sq]
  · change (0 : ℝ) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (-(1 / Real.sqrt 2))
    ring

private theorem p₂_diagonal_basis : p₂ = (1 / Real.sqrt 2) • d - (1 / Real.sqrt 2) • b := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (0 : ℝ) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) - (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
    ring
  · change (1 : ℝ) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) - (1 / Real.sqrt 2) * (-(1 / Real.sqrt 2))
    field_simp [sqrt_two_pos.ne']
    nlinarith only [sqrt_two_sq]

/-- The three vectors from the junction near the two positive endpoints. -/
theorem junction_displacements :
    s - q = (2 * t) • (-d) ∧
    p₁ - q = (1 / Real.sqrt 6) • d + (1 / Real.sqrt 2) • b ∧
    p₂ - q = (1 / Real.sqrt 6) • d - (1 / Real.sqrt 2) • b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold s q
    rw [smul_neg, two_mul, add_smul]
    abel
  · rw [p₁_diagonal_basis, q]
    calc
      _ = ((1 / Real.sqrt 2) - t) • d + (1 / Real.sqrt 2) • b := by rw [sub_smul]; abel
      _ = _ := by rw [t, sub_sub_cancel]
  · rw [p₂_diagonal_basis, q]
    calc
      _ = ((1 / Real.sqrt 2) - t) • d - (1 / Real.sqrt 2) • b := by rw [sub_smul]; abel
      _ = _ := by rw [t, sub_sub_cancel]

private noncomputable def u₁ : Plane := (1 / 2 : ℝ) • d + (Real.sqrt 3 / 2) • b
private noncomputable def u₂ : Plane := (1 / 2 : ℝ) • d - (Real.sqrt 3 / 2) • b

private theorem u₂_as_sum : u₂ = (1 / 2 : ℝ) • d + (-(Real.sqrt 3 / 2)) • b := by
  rw [u₂, neg_smul, sub_eq_add_neg]

private theorem neg_d_as_sum : -d = (-1 : ℝ) • d + (0 : ℝ) • b := by simp

private theorem norm_u₁ : ‖u₁‖ = 1 := by
  have h : ‖u₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, u₁, inner_combinations]
    nlinarith only [sqrt_three_sq]
  rw [← Real.sqrt_sq (norm_nonneg u₁), h, Real.sqrt_one]

private theorem norm_u₂ : ‖u₂‖ = 1 := by
  have h : ‖u₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, u₂_as_sum, inner_combinations]
    nlinarith only [sqrt_three_sq]
  rw [← Real.sqrt_sq (norm_nonneg u₂), h, Real.sqrt_one]

private theorem end_scale_component_d : (2 / Real.sqrt 6) * (1 / 2) = 1 / Real.sqrt 6 := by ring

private theorem end_scale_component_b : (2 / Real.sqrt 6) * (Real.sqrt 3 / 2) = 1 / Real.sqrt 2 := by
  rw [sqrt_six_split]
  field_simp [sqrt_two_pos.ne', sqrt_three_pos.ne']

private theorem p₁_sub_q_as_scaled_unit : p₁ - q = (2 / Real.sqrt 6) • u₁ := by
  rw [junction_displacements.2.1, u₁, smul_add, smul_smul, smul_smul, end_scale_component_d, end_scale_component_b]

private theorem p₂_sub_q_as_scaled_unit : p₂ - q = (2 / Real.sqrt 6) • u₂ := by
  rw [junction_displacements.2.2, u₂, smul_sub, smul_smul, smul_smul, end_scale_component_d, end_scale_component_b]

private theorem two_div_sqrt_six : 2 / Real.sqrt 6 = Real.sqrt (2 / 3) := by
  have h : (2 / Real.sqrt 6) ^ 2 = (2 / 3 : ℝ) := by
    field_simp [sqrt_six_pos.ne']
    nlinarith only [sqrt_six_sq]
  rw [← h, Real.sqrt_sq (by positivity)]

theorem junction_displacement_lengths :
    ‖s - q‖ = 2 * t ∧ ‖p₁ - q‖ = Real.sqrt (2 / 3) ∧ ‖p₂ - q‖ = Real.sqrt (2 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [junction_displacements.1, norm_smul, norm_neg, norm_d, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) t_pos)]
  · rw [p₁_sub_q_as_scaled_unit, norm_smul, norm_u₁, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity),
      two_div_sqrt_six]
  · rw [p₂_sub_q_as_scaled_unit, norm_smul, norm_u₂, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity),
      two_div_sqrt_six]

theorem junction_displacements_ne_zero : s - q ≠ 0 ∧ p₁ - q ≠ 0 ∧ p₂ - q ≠ 0 := by
  obtain ⟨hₛ, h₁, h₂⟩ := junction_displacement_lengths
  exact ⟨norm_pos_iff.mp (hₛ.symm ▸ mul_pos (by norm_num : (0 : ℝ) < 2) t_pos),
    norm_pos_iff.mp (h₁.symm ▸ Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2 / 3)),
    norm_pos_iff.mp (h₂.symm ▸ Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2 / 3))⟩

/-- The normalized displacements agree with all three displayed directions.

Math Workspace anchor: h-93d3911ae3afd8c2
-/
theorem junction_unit_directions :
    NormedSpace.normalize (s - q) = -d ∧
    NormedSpace.normalize (p₁ - q) = (1 / 2 : ℝ) • d + (Real.sqrt 3 / 2) • b ∧
    NormedSpace.normalize (p₂ - q) = (1 / 2 : ℝ) • d - (Real.sqrt 3 / 2) • b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [junction_displacements.1, NormedSpace.normalize_smul_of_pos (mul_pos (by norm_num) t_pos),
      NormedSpace.normalize_eq_self_of_norm_eq_one (by rw [norm_neg, norm_d])]
  · rw [p₁_sub_q_as_scaled_unit, NormedSpace.normalize_smul_of_pos (by positivity),
      NormedSpace.normalize_eq_self_of_norm_eq_one norm_u₁, u₁]
  · rw [p₂_sub_q_as_scaled_unit, NormedSpace.normalize_smul_of_pos (by positivity),
      NormedSpace.normalize_eq_self_of_norm_eq_one norm_u₂, u₂]

theorem junction_unit_inner_products :
    let u := NormedSpace.normalize (s - q)
    let v := NormedSpace.normalize (p₁ - q)
    let w := NormedSpace.normalize (p₂ - q)
    ⟪u, v⟫ = -1 / 2 ∧ ⟪u, w⟫ = -1 / 2 ∧ ⟪v, w⟫ = -1 / 2 := by
  dsimp only
  obtain ⟨hu, hv, hw⟩ := junction_unit_directions
  rw [hu, hv, hw]
  change ⟪-d, u₁⟫ = -1 / 2 ∧ ⟪-d, u₂⟫ = -1 / 2 ∧ ⟪u₁, u₂⟫ = -1 / 2
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_d_as_sum, u₁, inner_combinations]
    ring
  · rw [neg_d_as_sum, u₂_as_sum, inner_combinations]
    ring
  · rw [u₁, u₂_as_sum, inner_combinations]
    nlinarith only [sqrt_three_sq]

private theorem angle_of_unit_inner {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫ = -1 / 2) : InnerProductGeometry.angle x y = 2 * Real.pi / 3 := by
  rw [InnerProductGeometry.angle, hx, hy, mul_one, div_one, hxy,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.arccos_neg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

private theorem angle_normalize_of_ne_zero {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle (NormedSpace.normalize x) (NormedSpace.normalize y) =
      InnerProductGeometry.angle x y := by
  simp only [NormedSpace.normalize]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hx)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hy))]

/-- The three normalized outward directions at the prescribed junction make angles of 120 degrees.

Math Workspace anchor: h-ebe990cdbca5883d
-/
theorem junction_unit_pairwise_angles :
    let u := NormedSpace.normalize (s - q)
    let v := NormedSpace.normalize (p₁ - q)
    let w := NormedSpace.normalize (p₂ - q)
    InnerProductGeometry.angle u v = 2 * Real.pi / 3 ∧
    InnerProductGeometry.angle u w = 2 * Real.pi / 3 ∧
    InnerProductGeometry.angle v w = 2 * Real.pi / 3 := by
  dsimp only
  obtain ⟨hu, hv, hw⟩ := junction_displacements_ne_zero
  obtain ⟨huv, huw, hvw⟩ := junction_unit_inner_products
  exact ⟨angle_of_unit_inner (NormedSpace.norm_normalize hu) (NormedSpace.norm_normalize hv) huv,
    angle_of_unit_inner (NormedSpace.norm_normalize hu) (NormedSpace.norm_normalize hw) huw,
    angle_of_unit_inner (NormedSpace.norm_normalize hv) (NormedSpace.norm_normalize hw) hvw⟩

/-- The angles of the original straight edges at the same junction. -/
theorem junction_pairwise_angles :
    InnerProductGeometry.angle (s - q) (p₁ - q) = 2 * Real.pi / 3 ∧
    InnerProductGeometry.angle (s - q) (p₂ - q) = 2 * Real.pi / 3 ∧
    InnerProductGeometry.angle (p₁ - q) (p₂ - q) = 2 * Real.pi / 3 := by
  obtain ⟨hu, hv, hw⟩ := junction_displacements_ne_zero
  obtain ⟨huv, huw, hvw⟩ := junction_unit_pairwise_angles
  exact ⟨(angle_normalize_of_ne_zero hu hv).symm.trans huv,
    (angle_normalize_of_ne_zero hu hw).symm.trans huw,
    (angle_normalize_of_ne_zero hv hw).symm.trans hvw⟩

/-- Summing the five actual edge lengths gives the explicit length of this construction. -/
theorem constructionLength_eq : constructionLength = Real.sqrt 2 + Real.sqrt 6 := by
  obtain ⟨hₛ, h₁, h₂⟩ := junction_displacement_lengths
  have hLink : ‖q - s‖ = ‖s - q‖ := norm_sub_rev _ _
  have h₃ : ‖p₃ - s‖ = ‖p₁ - q‖ := by
    calc
      _ = ‖-(p₁ - q)‖ := by congr 1; unfold p₃ s; abel
      _ = _ := norm_neg _
  have h₄ : ‖p₄ - s‖ = ‖p₂ - q‖ := by
    calc
      _ = ‖-(p₂ - q)‖ := by congr 1; unfold p₄ s; abel
      _ = _ := norm_neg _
  have hTwo : 2 / Real.sqrt 2 = Real.sqrt 2 := (div_eq_iff sqrt_two_pos.ne').mpr
    (Real.mul_self_sqrt (by norm_num)).symm
  have hSix : 6 / Real.sqrt 6 = Real.sqrt 6 := (div_eq_iff sqrt_six_pos.ne').mpr
    (Real.mul_self_sqrt (by norm_num)).symm
  unfold constructionLength
  simp only [dist_eq_norm, h₃, h₄, hLink, hₛ, h₁, h₂]
  rw [← two_div_sqrt_six, t]
  calc
    _ = 2 / Real.sqrt 2 + 6 / Real.sqrt 6 := by ring
    _ = _ := by rw [hTwo, hSix]

theorem constructionLength_lt_cross : constructionLength < 4 := by
  rw [constructionLength_eq]
  have h₂ : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₆ : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

end MathLibrary.GeometricMeasureTheory.SteinerSquare
