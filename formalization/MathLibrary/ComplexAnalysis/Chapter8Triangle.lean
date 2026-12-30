import MathLibrary.ComplexAnalysis.Chapter8Residue
import MathLibrary.ComplexAnalysis.TriangleLineIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Exercise 8.3: a parameter-dependent residue inside a triangle -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped BigOperators Convex NNReal Topology

noncomputable section

private def lowerLeft : ℂ := -1 - I
private def lowerRight : ℂ := 3 - I
private def upperLeft : ℂ := -1 + 3 * I

/-- The closed triangle bounded by the three sides in the exercise. -/
def chapter8TriangleRegion : Set ℂ := complexClosedTriangle lowerLeft lowerRight upperLeft

def chapter8TriangleIntegrand (b z : ℂ) : ℂ := (z + b) / ((z - 1) ^ 3 * (z + 2))

def chapter8TriangleIntegral (b : ℂ) : ℂ :=
  complexTriangleCCWIntegral (chapter8TriangleIntegrand b) lowerLeft lowerRight upperLeft

theorem mem_chapter8TriangleRegion {z : ℂ} : z ∈ chapter8TriangleRegion ↔
    -1 ≤ z.re ∧ -1 ≤ z.im ∧ z.re + z.im ≤ 2 := by
  rw [chapter8TriangleRegion, complexClosedTriangle_mem_iff]
  constructor
  · rintro ⟨w, hw, hsum, hz⟩
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [Fin.sum_univ_three, lowerLeft, lowerRight, upperLeft] at hsum hre him
    exact ⟨by linarith [hw 1], by linarith [hw 2], by linarith [hw 0]⟩
  · rintro ⟨hx, hy, hxy⟩
    let w : Fin 3 → ℝ := ![(2 - z.re - z.im) / 4, (z.re + 1) / 4, (z.im + 1) / 4]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> linarith
    · simp [Fin.sum_univ_three, w]
      ring
    · apply Complex.ext <;>
        norm_num [Fin.sum_univ_three, Matrix.cons_val_two, w, lowerLeft, lowerRight, upperLeft,
          Complex.smul_re, Complex.smul_im] <;> ring

theorem chapter8Triangle_pole_positions :
    (1 : ℂ) ∈ interior chapter8TriangleRegion ∧ (-2 : ℂ) ∉ chapter8TriangleRegion := by
  constructor
  · refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds 1 (by norm_num : 0 < (1 / 4 : ℝ))) ?_)
    intro z hz
    have h : ‖z - 1‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hz
    have hx := abs_lt.mp ((abs_re_le_norm (z - 1)).trans_lt h)
    have hy := abs_lt.mp ((abs_im_le_norm (z - 1)).trans_lt h)
    simp at hx hy
    exact mem_chapter8TriangleRegion.mpr ⟨by linarith [hx.1], by linarith [hy.1], by linarith [hx.2, hy.2]⟩
  · norm_num [mem_chapter8TriangleRegion]

theorem chapter8Triangle_analyticAt (b : ℂ) {z : ℂ} (h₁ : z ≠ 1) (h₂ : z + 2 ≠ 0) :
    AnalyticAt ℂ (chapter8TriangleIntegrand b) z :=
  (analyticAt_id.add analyticAt_const).div
    (((analyticAt_id.sub analyticAt_const).pow 3).mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h₁)) h₂)

/-- The holomorphic factor after multiplying by the third power of `z - 1`. -/
def chapter8TriangleFactor (b z : ℂ) : ℂ := 1 + (b - 2) * (z + 2)⁻¹

private theorem triangleFactor_eq (b : ℂ) {z : ℂ} (hz : z + 2 ≠ 0) :
    chapter8TriangleFactor b z = (z + b) / (z + 2) := by
  unfold chapter8TriangleFactor
  field_simp [hz]
  ring

private theorem hasDerivAt_triangleFactor (b : ℂ) {z : ℂ} (hz : z + 2 ≠ 0) :
    HasDerivAt (chapter8TriangleFactor b) (-(b - 2) * ((z + 2) ^ 2)⁻¹) z := by
  convert ((((hasDerivAt_id z).add_const 2).inv hz).const_mul (b - 2)).const_add 1 using 1
  simp [div_eq_mul_inv, mul_neg, neg_mul]
  ring

theorem chapter8Triangle_factor_secondDerivative (b : ℂ) {z : ℂ} (hz : z + 2 ≠ 0) :
    iteratedDeriv 2 (chapter8TriangleFactor b) z = 2 * (b - 2) / (z + 2) ^ 3 := by
  have hformula : deriv (chapter8TriangleFactor b) =ᶠ[𝓝 z] fun w => -(b - 2) * ((w + 2) ^ 2)⁻¹ := by
    have hz' : z ≠ -2 := sub_ne_zero.mp (by simpa only [sub_neg_eq_add] using hz)
    filter_upwards [eventually_ne_nhds hz'] with w hw
    exact (hasDerivAt_triangleFactor b (by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hw)).deriv
  have h₂ : HasDerivAt (fun w : ℂ => -(b - 2) * ((w + 2) ^ 2)⁻¹) (2 * (b - 2) / (z + 2) ^ 3) z := by
    convert ((((hasDerivAt_id z).add_const 2).pow 2).inv (pow_ne_zero 2 hz)).const_mul (-(b - 2)) using 1
    simp only [id_eq, Pi.pow_apply]
    field_simp [hz]
    ring
  change iteratedDeriv (1 + 1) (chapter8TriangleFactor b) z = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, (h₂.congr_of_eventuallyEq hformula).deriv]

private theorem triangleOutside_ne_of_mem_ball {z : ℂ} (hz : z ∈ ball (1 : ℂ) 1) : z + 2 ≠ 0 := by
  have hne : z ≠ -2 := ne_of_mem_of_not_mem hz (by
    norm_num [mem_ball, dist_eq_norm, show (-2 : ℂ) - 1 = -3 by norm_num])
  simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hne

private theorem triangleFactor_differentiableOn (b : ℂ) :
    DifferentiableOn ℂ (chapter8TriangleFactor b) (ball 1 1) :=
  fun _ hz => (hasDerivAt_triangleFactor b (triangleOutside_ne_of_mem_ball hz)).differentiableAt.differentiableWithinAt

private theorem triangleFactor_matches (b : ℂ) : EqOn (chapter8TriangleIntegrand b)
    (fun z => chapter8TriangleFactor b z / (z - 1) ^ 3) (puncturedDisk 1 1) := by
  intro z hz
  change chapter8TriangleIntegrand b z = chapter8TriangleFactor b z / (z - 1) ^ 3
  unfold chapter8TriangleIntegrand
  rw [triangleFactor_eq b (triangleOutside_ne_of_mem_ball hz.1), div_div, mul_comm (z + 2)]

/-- Math Workspace anchor: h-8ee3d922137f4da8
The residue formula holds for every parameter, including cancellation of one denominator factor. -/
theorem chapter8Triangle_residue (b : ℂ) : complexResidue (chapter8TriangleIntegrand b) 1 = (b - 2) / 27 := by
  have h := complexResidue_div_center_pow (R := 1) (m := 3) zero_lt_one (by decide)
    (triangleFactor_differentiableOn b) (triangleFactor_matches b)
  rw [h.1]
  change iteratedDeriv 2 (chapter8TriangleFactor b) 1 / (2 : ℕ).factorial = _
  rw [chapter8Triangle_factor_secondDerivative b (by norm_num : (1 : ℂ) + 2 ≠ 0)]
  norm_num
  ring

theorem chapter8Triangle_pole_order_of_ne_neg_one {b : ℂ} (hb : b ≠ -1) :
    PoleOrderInDisk (chapter8TriangleIntegrand b) 1 1 3 := by
  have h := complexResidue_div_center_pow (R := 1) (m := 3) zero_lt_one (by decide)
    (triangleFactor_differentiableOn b) (triangleFactor_matches b)
  apply h.2
  rw [triangleFactor_eq b (by norm_num : (1 : ℂ) + 2 ≠ 0)]
  have hb' : b + 1 ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hb
  exact div_ne_zero (by simpa only [add_comm] using hb') (by norm_num)

theorem chapter8Triangle_neg_one_pole_order : PoleOrderInDisk (chapter8TriangleIntegrand (-1)) 1 1 2 := by
  let g : ℂ → ℂ := fun z => (z + 2)⁻¹
  have hg : DifferentiableOn ℂ g (ball 1 1) :=
    (differentiable_id.add_const 2).differentiableOn.inv (fun _ hz => triangleOutside_ne_of_mem_ball hz)
  have he : EqOn (chapter8TriangleIntegrand (-1)) (fun z => g z / (z - 1) ^ 2) (puncturedDisk 1 1) := by
    intro z hz
    have h₁ : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
    have h₂ := triangleOutside_ne_of_mem_ball hz.1
    unfold chapter8TriangleIntegrand g
    field_simp [h₁, h₂]
    ring
  exact (complexResidue_div_center_pow (R := 1) (m := 2) zero_lt_one (by decide) hg he).2 (by norm_num [g])

theorem chapter8Triangle_at_two_eq_inv_cube :
    EqOn (chapter8TriangleIntegrand 2) (fun z => ((z - 1) ^ 3)⁻¹) (puncturedDisk 1 1) := by
  intro z hz
  have h₂ := triangleOutside_ne_of_mem_ball hz.1
  simp [chapter8TriangleIntegrand, div_eq_mul_inv, mul_inv_rev, h₂]

/-- The branch cut is checked separately on each oriented segment of the triangle. -/
private def triangleLogDomain (ξ : ℂ) : Set ℂ := {z | ξ * (z - 1) ∈ Complex.slitPlane ∧ -1 ≤ z.re}

private theorem triangle_log_conditions {ξ z : ℂ} (hz : z ∈ triangleLogDomain ξ) :
    z - 1 ≠ 0 ∧ z + 2 ∈ Complex.slitPlane := by
  refine ⟨fun h => Complex.slitPlane_ne_zero hz.1 (by simp [h]), Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
  have hre := hz.2
  simp only [Complex.add_re, Complex.re_ofNat]
  linarith

private def trianglePrimitive (b ξ z : ℂ) : ℂ :=
  (b - 2) / 9 * (z - 1)⁻¹ - (b + 1) / 6 * ((z - 1) ^ 2)⁻¹ -
    (b - 2) / 27 * Complex.log (z + 2) + (b - 2) / 27 * Complex.log (ξ * (z - 1))

private theorem hasDerivAt_trianglePrimitive (b : ℂ) {ξ z : ℂ} (hξ : ξ ≠ 0) (hz : z ∈ triangleLogDomain ξ) :
    HasDerivAt (trianglePrimitive b ξ) (chapter8TriangleIntegrand b z) z := by
  obtain ⟨h₁, h₂⟩ := triangle_log_conditions hz
  have hd := (hasDerivAt_id z).sub_const 1
  have hInv := (hd.inv h₁).const_mul ((b - 2) / 9)
  have hInvSq := ((hd.pow 2).inv (pow_ne_zero 2 h₁)).const_mul ((b + 1) / 6)
  have hLogOuter := ((Complex.hasDerivAt_log h₂).comp z ((hasDerivAt_id z).add_const 2)).const_mul ((b - 2) / 27)
  have hLogInner := ((Complex.hasDerivAt_log hz.1).comp z (hd.const_mul ξ)).const_mul ((b - 2) / 27)
  convert ((hInv.sub hInvSq).sub hLogOuter).add hLogInner using 1
  unfold chapter8TriangleIntegrand
  simp only [id_eq, Pi.pow_apply]
  field_simp [h₁, Complex.slitPlane_ne_zero h₂, hξ]
  ring

private theorem triangleSegmentIntegral_eq (b : ℂ) {ξ p q : ℂ} (hξ : ξ ≠ 0)
    (hS : [p -[ℝ] q] ⊆ triangleLogDomain ξ) :
    complexSegmentIntegral (chapter8TriangleIntegrand b) p q = trianglePrimitive b ξ q - trianglePrimitive b ξ p := by
  refine complexSegmentIntegral_eq_relative_primitive hS ?_ (fun _ hz => (hasDerivAt_trianglePrimitive b hξ hz).hasDerivWithinAt)
  intro z hz
  obtain ⟨h₁, h₂⟩ := triangle_log_conditions hz
  exact (chapter8Triangle_analyticAt b (sub_ne_zero.mp h₁) (Complex.slitPlane_ne_zero h₂)).continuousAt.continuousWithinAt

private theorem triangle_lower_edge : [lowerLeft -[ℝ] lowerRight] ⊆ triangleLogDomain 1 := by
  intro z hz
  refine ⟨?_, (convex_halfSpace_re_ge (-1)).segment_subset (by norm_num [lowerLeft]) (by norm_num [lowerRight]) hz⟩
  obtain ⟨t, _, rfl⟩ := segment_eq_image_lineMap ℝ lowerLeft lowerRight ▸ hz
  change 1 * (complexSegment lowerLeft lowerRight t - 1) ∈ Complex.slitPlane
  rw [one_mul, complexSegment_apply]
  exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
    norm_num [lowerLeft, lowerRight, Complex.add_im, Complex.sub_im, Complex.mul_im]))

private theorem triangle_diagonal_edge : [lowerRight -[ℝ] upperLeft] ⊆ triangleLogDomain 1 := by
  intro z hz
  refine ⟨?_, (convex_halfSpace_re_ge (-1)).segment_subset (by norm_num [lowerRight]) (by norm_num [upperLeft]) hz⟩
  have hline : (z - 1).re + (z - 1).im = 1 := by
    obtain ⟨t, _, rfl⟩ := segment_eq_image_lineMap ℝ lowerRight upperLeft ▸ hz
    change (complexSegment lowerRight upperLeft t - 1).re + (complexSegment lowerRight upperLeft t - 1).im = 1
    rw [complexSegment_apply]
    norm_num [lowerRight, upperLeft, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    ring
  rw [one_mul, Complex.mem_slitPlane_iff]
  by_cases him : (z - 1).im = 0
  · exact Or.inl (by linarith)
  · exact Or.inr him

private theorem triangle_left_edge : [upperLeft -[ℝ] lowerLeft] ⊆ triangleLogDomain (-1) := by
  intro z hz
  refine ⟨?_, (convex_halfSpace_re_ge (-1)).segment_subset (by norm_num [upperLeft]) (by norm_num [lowerLeft]) hz⟩
  obtain ⟨t, _, rfl⟩ := segment_eq_image_lineMap ℝ upperLeft lowerLeft ▸ hz
  change -1 * (complexSegment upperLeft lowerLeft t - 1) ∈ Complex.slitPlane
  rw [neg_one_mul, complexSegment_apply]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
    norm_num [upperLeft, lowerLeft, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.sub_im]))

/-- Math Workspace anchor: h-8ee3d922137f4da8
The three actual edge integrals combine to the residue times `2 * π * I`. -/
theorem chapter8Triangle_integral (b : ℂ) : chapter8TriangleIntegral b = 2 * (π : ℂ) * I * (b - 2) / 27 := by
  have hOrientation : ¬ complexTriangleOrientation lowerLeft lowerRight upperLeft < 0 := by
    norm_num [complexTriangleOrientation, lowerLeft, lowerRight, upperLeft, Complex.sub_re, Complex.sub_im]
  have hPiRe : ((π : ℂ) * I).re = 0 := by simp [Complex.mul_re]
  have hPiIm : ((π : ℂ) * I).im = π := by simp [Complex.mul_im]
  have hLowerLog : Complex.log (-(lowerLeft - 1)) = Complex.log (lowerLeft - 1) + (π : ℂ) * I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_neg, Complex.add_re, Complex.log_re, hPiRe, add_zero]
    · rw [Complex.log_im, Complex.add_im, Complex.log_im, hPiIm,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg (by norm_num [lowerLeft] : (lowerLeft - 1).im < 0)]
  have hUpperLog : Complex.log (-(upperLeft - 1)) = Complex.log (upperLeft - 1) - (π : ℂ) * I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_neg, Complex.sub_re, Complex.log_re, hPiRe, sub_zero]
    · rw [Complex.log_im, Complex.sub_im, Complex.log_im, hPiIm,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by norm_num [upperLeft, Complex.mul_im] : 0 < (upperLeft - 1).im)]
  rw [chapter8TriangleIntegral, complexTriangleCCWIntegral, if_neg hOrientation, complexTriangleBoundaryIntegral,
    triangleSegmentIntegral_eq b one_ne_zero triangle_lower_edge, triangleSegmentIntegral_eq b one_ne_zero triangle_diagonal_edge,
    triangleSegmentIntegral_eq b (by norm_num) triangle_left_edge]
  simp only [trianglePrimitive, one_mul, neg_one_mul, hLowerLog, hUpperLog]
  ring

theorem chapter8Triangle_integral_zero_iff (b : ℂ) : chapter8TriangleIntegral b = 0 ↔ b = 2 := by
  rw [chapter8Triangle_integral, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  norm_num [Complex.I_ne_zero, show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]

theorem chapter8Triangle_at_two_pole_order : PoleOrderInDisk (chapter8TriangleIntegrand 2) 1 1 3 :=
  chapter8Triangle_pole_order_of_ne_neg_one (by norm_num)

end

end MathLibrary.ComplexAnalysis
