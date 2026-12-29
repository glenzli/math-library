import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.RectangleVariationUpper
import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.RectangleEdgeCutoffs

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem rectangle_product_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun p : Plane => f (p 0) * g (p 1)) :=
  (hf.comp (rectangle_coordinate 0).contDiff).mul (hg.comp (rectangle_coordinate 1).contDiff)

private theorem rectangle_product_compact {f g : ℝ → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : Plane => f (p 0) * g (p 1)) := by
  have hK : IsCompact (rectangle_cartesian_coordinates.symm '' (tsupport f ×ˢ tsupport g)) :=
    (hf.prod hg).image rectangle_cartesian_coordinates.symm.continuous
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro p hp
  refine ⟨rectangle_cartesian_coordinates p, ⟨?_, ?_⟩, rectangle_cartesian_coordinates.symm_apply_apply p⟩
  · change p 0 ∈ tsupport f
    apply subset_closure
    change f (p 0) ≠ 0
    intro hz
    exact hp (by change f (p 0) * g (p 1) = 0; rw [hz, zero_mul])
  · change p 1 ∈ tsupport g
    apply subset_closure
    change g (p 1) ≠ 0
    intro hz
    exact hp (by change f (p 0) * g (p 1) = 0; rw [hz, mul_zero])

private theorem norm_rectangle_e₀ : ‖rectangle_point 1 0‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

private theorem norm_rectangle_e₁ : ‖rectangle_point 0 1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

private def direction_sign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

private theorem abs_direction_sign (t : ℝ) : |direction_sign t| = 1 := by
  unfold direction_sign
  split_ifs <;> norm_num

private theorem direction_sign_mul (t : ℝ) : direction_sign t * t = |t| := by
  unfold direction_sign
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private theorem rectangle_flux_of_face_values {a b c₀ c₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F) {χa χb : ℝ → ℝ}
    (hvR : ∀ y, F (rectangle_point a y) 0 = c₀ * χb y)
    (hvL : ∀ y, F (rectangle_point 0 y) 0 = -(c₀ * χb y))
    (hhT : ∀ x, F (rectangle_point x b) 1 = c₁ * χa x)
    (hhB : ∀ x, F (rectangle_point x 0) 1 = -(c₁ * χa x)) :
    (∫ p in rounded_open_rectangle a b, planarTestDivergence F p) =
      2 * c₀ * (∫ y in Ioo 0 b, χb y) + 2 * c₁ * (∫ x in Ioo 0 a, χa x) := by
  rw [open_rectangle_integral_divergence ha hb hF]
  simp_rw [hvR, hvL, hhT, hhB, integral_neg, integral_const_mul]
  ring

/-- For each small scale the constructed scalar and vector tests recover the
flux on the edges away from the corners. The scalar signs come from the
actual direction, and the vector tests use the actual unit coordinate vectors. -/
private theorem rectangle_small_strip_tests {a b ε : ℝ} (hε : 0 < ε)
    (ha : 2 * ε < a) (hb : 2 * ε < b) (θ : Plane) :
    (∃ φ : Plane → ℝ, PlanarDirectionalAdmissible φ ∧
      2 * b * |θ 0| + 2 * a * |θ 1| - 4 * (|θ 0| + |θ 1|) * ε ≤
        ∫ p in rounded_open_rectangle a b, fderiv ℝ φ p θ) ∧
    (∃ F : Plane → Plane, PlanarPerimeterAdmissible F ∧
      2 * (a + b) - 8 * ε ≤ ∫ p in rounded_open_rectangle a b, planarTestDivergence F p) := by
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := by linarith
  let A := rectangle_edge_interior a ε hε ha
  let B := rectangle_edge_interior b ε hε hb
  let V (p : Plane) := rectangle_edge_normal a ε hε (p 0) * B (p 1)
  let H (p : Plane) := A (p 0) * rectangle_edge_normal b ε hε (p 1)
  have hVs : ContDiff ℝ 1 V := rectangle_product_contDiff (rectangle_edge_normal_contDiff a ε hε) B.contDiff
  have hHs : ContDiff ℝ 1 H := rectangle_product_contDiff A.contDiff (rectangle_edge_normal_contDiff b ε hε)
  have hVk : HasCompactSupport V :=
    rectangle_product_compact (rectangle_edge_normal_hasCompactSupport a ε hε) B.hasCompactSupport
  have hHk : HasCompactSupport H :=
    rectangle_product_compact A.hasCompactSupport (rectangle_edge_normal_hasCompactSupport b ε hε)
  have hVbound (p : Plane) : |V p| ≤ 1 := by
    change |rectangle_edge_normal a ε hε (p 0) * B (p 1)| ≤ 1
    rw [abs_mul, abs_of_nonneg B.nonneg]
    exact (mul_le_mul (rectangle_edge_normal_abs_le_one a ε hε (p 0)) B.le_one B.nonneg zero_le_one).trans_eq (one_mul 1)
  have hHbound (p : Plane) : |H p| ≤ 1 := by
    change |A (p 0) * rectangle_edge_normal b ε hε (p 1)| ≤ 1
    rw [abs_mul, abs_of_nonneg A.nonneg]
    exact (mul_le_mul A.le_one (rectangle_edge_normal_abs_le_one b ε hε (p 1)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDisj (p : Plane) : V p = 0 ∨ H p = 0 := by
    by_cases hp : A (p 0) = 0
    · right
      simp [H, hp]
    · have hv : rectangle_edge_normal a ε hε (p 0) = 0 :=
        rectangle_edge_normal_eq_zero_of_interior_ne_zero hε ha hp
      left
      simp [V, hv]
  have hVL (y : ℝ) : V (rectangle_point 0 y) = - B y := by
    simp [V, rectangle_edge_normal_left hε ha]
  have hVR (y : ℝ) : V (rectangle_point a y) = B y := by
    simp [V, rectangle_edge_normal_right hε ha]
  have hHL (y : ℝ) : H (rectangle_point 0 y) = 0 := by
    simp [H, show A 0 = 0 from rectangle_edge_interior_left hε ha]
  have hHR (y : ℝ) : H (rectangle_point a y) = 0 := by
    simp [H, show A a = 0 from rectangle_edge_interior_right hε ha]
  have hVB (x : ℝ) : V (rectangle_point x 0) = 0 := by
    simp [V, show B 0 = 0 from rectangle_edge_interior_left hε hb]
  have hVT (x : ℝ) : V (rectangle_point x b) = 0 := by
    simp [V, show B b = 0 from rectangle_edge_interior_right hε hb]
  have hHB (x : ℝ) : H (rectangle_point x 0) = - A x := by
    simp [H, rectangle_edge_normal_left hε hb]
  have hHT (x : ℝ) : H (rectangle_point x b) = A x := by
    simp [H, rectangle_edge_normal_right hε hb]
  have hIₐ : a - 2 * ε ≤ ∫ x in Ioo 0 a, A x := rectangle_edge_interior_integral_lower hε ha
  have hIᵦ : b - 2 * ε ≤ ∫ y in Ioo 0 b, B y := rectangle_edge_interior_integral_lower hε hb
  constructor
  · let S (p : Plane) := direction_sign (θ 0) * V p + direction_sign (θ 1) * H p
    let F (p : Plane) := S p • θ
    have hS_smooth : ContDiff ℝ 1 S := (contDiff_const.mul hVs).add (contDiff_const.mul hHs)
    have hS_compact : HasCompactSupport S := hVk.mul_left.add hHk.mul_left
    have hS_bound (p : Plane) : |S p| ≤ 1 := by
      rcases hDisj p with h | h
      · simpa [S, h, abs_mul, abs_direction_sign] using hHbound p
      · simpa [S, h, abs_mul, abs_direction_sign] using hVbound p
    have hF_smooth : ContDiff ℝ 1 F := hS_smooth.smul contDiff_const
    have hFvR (y : ℝ) : F (rectangle_point a y) 0 = |θ 0| * B y := by
      simp only [F, S, PiLp.smul_apply, smul_eq_mul, hVR, hHR, mul_zero, add_zero]
      rw [← direction_sign_mul (θ 0)]
      ring
    have hFvL (y : ℝ) : F (rectangle_point 0 y) 0 = -(|θ 0| * B y) := by
      simp only [F, S, PiLp.smul_apply, smul_eq_mul, hVL, hHL, mul_zero, add_zero]
      rw [← direction_sign_mul (θ 0)]
      ring
    have hFhT (x : ℝ) : F (rectangle_point x b) 1 = |θ 1| * A x := by
      simp only [F, S, PiLp.smul_apply, smul_eq_mul, hVT, hHT, mul_zero, zero_add]
      rw [← direction_sign_mul (θ 1)]
      ring
    have hFhB (x : ℝ) : F (rectangle_point x 0) 1 = -(|θ 1| * A x) := by
      simp only [F, S, PiLp.smul_apply, smul_eq_mul, hVB, hHB, mul_zero, zero_add]
      rw [← direction_sign_mul (θ 1)]
      ring
    have hFlux := rectangle_flux_of_face_values ha₀ hb₀ hF_smooth hFvR hFvL hFhT hFhB
    have hDiv (p : Plane) : planarTestDivergence F p = fderiv ℝ S p θ :=
      planarTestDivergence_smul_const hS_smooth θ p
    simp_rw [hDiv] at hFlux
    refine ⟨S, ⟨hS_smooth, hS_compact, hS_bound⟩, ?_⟩
    rw [hFlux]
    nlinarith only [mul_le_mul_of_nonneg_left hIᵦ (by positivity : 0 ≤ 2 * |θ 0|),
      mul_le_mul_of_nonneg_left hIₐ (by positivity : 0 ≤ 2 * |θ 1|)]
  · let G (p : Plane) := V p • rectangle_point 1 0 + H p • rectangle_point 0 1
    have hG_smooth : ContDiff ℝ 1 G := (hVs.smul contDiff_const).add (hHs.smul contDiff_const)
    have hG_compact : HasCompactSupport G := hVk.smul_right.add hHk.smul_right
    have hGbound (p : Plane) : ‖G p‖ ≤ 1 := by
      change ‖V p • rectangle_point 1 0 + H p • rectangle_point 0 1‖ ≤ 1
      rcases hDisj p with h | h
      · rw [h, zero_smul, zero_add, norm_smul, Real.norm_eq_abs, norm_rectangle_e₁, mul_one]
        exact hHbound p
      · rw [h, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, norm_rectangle_e₀, mul_one]
        exact hVbound p
    have hG₀ (p) : G p 0 = V p := by simp [G, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hG₁ (p) : G p 1 = H p := by simp [G, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hGvR (y : ℝ) : G (rectangle_point a y) 0 = (1 : ℝ) * B y := by simp [hG₀, hVR]
    have hGvL (y : ℝ) : G (rectangle_point 0 y) 0 = -((1 : ℝ) * B y) := by simp [hG₀, hVL]
    have hGhT (x : ℝ) : G (rectangle_point x b) 1 = (1 : ℝ) * A x := by simp [hG₁, hHT]
    have hGhB (x : ℝ) : G (rectangle_point x 0) 1 = -((1 : ℝ) * A x) := by simp [hG₁, hHB]
    have hFlux := rectangle_flux_of_face_values ha₀ hb₀ hG_smooth hGvR hGvL hGhT hGhB
    refine ⟨G, ⟨hG_smooth, hG_compact, hGbound⟩, ?_⟩
    rw [hFlux]
    linarith only [hIₐ, hIᵦ]

private theorem rectangle_flux_limit_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (T C : ℝ) (v : ℝ≥0∞)
    (h : ∀ ε > 0, 2 * ε < a → 2 * ε < b → ENNReal.ofReal (T - C * ε) ≤ v) :
    ENNReal.ofReal T ≤ v := by
  let ψ (ε : ℝ) := ENNReal.ofReal (T - C * ε)
  have hψ : Continuous ψ := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hLim : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal T)) := by
    have h := hψ.continuousWithinAt (s := Ioi 0) (x := 0)
    change Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (ψ 0)) at h
    simpa only [ψ, mul_zero, sub_zero] using h
  refine le_of_tendsto hLim ?_
  have hSmallₐ : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < a / 2 :=
    (eventually_lt_nhds (by positivity : 0 < a / 2)).filter_mono nhdsWithin_le_nhds
  have hSmallᵦ : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < b / 2 :=
    (eventually_lt_nhds (by positivity : 0 < b / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hSmallₐ, hSmallᵦ] with ε hpos ha' hb'
  exact h ε hpos (by linarith) (by linarith)

/-- The true distributional variation in each direction for the physical
open rectangle with positive side lengths. The equality is of the actual
variation supremum over compactly supported differentiable tests. -/
theorem open_rectangle_directional_test_variation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : Plane) :
    planarDirectionalTestVariation (rounded_open_rectangle a b) θ =
      ENNReal.ofReal (2 * b * |θ 0| + 2 * a * |θ 1|) := by
  refine le_antisymm (open_rectangle_directional_test_variation_le ha.le hb.le θ) ?_
  apply rectangle_flux_limit_lower ha hb _ (4 * (|θ 0| + |θ 1|))
  intro ε hε hεₐ hεᵦ
  rcases (rectangle_small_strip_tests hε hεₐ hεᵦ θ).1 with ⟨φ, hφ, hFlux⟩
  apply (ENNReal.ofReal_le_ofReal hFlux).trans
  exact le_iSup (fun φ : {φ : Plane → ℝ // PlanarDirectionalAdmissible φ} =>
    ENNReal.ofReal (∫ p in rounded_open_rectangle a b, fderiv ℝ φ.val p θ)) ⟨φ, hφ⟩

/-- The ordinary test-field perimeter equals the perimeter of the open
rectangle with true side lengths and Euclidean test-vector norm. -/
theorem open_rectangle_test_perimeter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    planarTestPerimeter (rounded_open_rectangle a b) = ENNReal.ofReal (2 * (a + b)) := by
  refine le_antisymm (open_rectangle_test_perimeter_le ha.le hb.le) ?_
  apply rectangle_flux_limit_lower ha hb _ 8
  intro ε hε hεₐ hεᵦ
  rcases (rectangle_small_strip_tests hε hεₐ hεᵦ (0 : Plane)).2 with ⟨F, hF, hFlux⟩
  apply (ENNReal.ofReal_le_ofReal hFlux).trans
  exact le_iSup (fun F : {F : Plane → Plane // PlanarPerimeterAdmissible F} =>
    ENNReal.ofReal (∫ p in rounded_open_rectangle a b, planarTestDivergence F.val p)) ⟨F, hF⟩

end MathLibrary.GeometricMeasureTheory
