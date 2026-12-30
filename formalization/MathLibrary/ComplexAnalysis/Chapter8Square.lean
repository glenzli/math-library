import MathLibrary.ComplexAnalysis.Chapter8Residue
import MathLibrary.ComplexAnalysis.TriangleLineIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Example 8.8: a double pole inside a square -/

namespace MathLibrary.ComplexAnalysis

open Complex Metric Real Set intervalIntegral
open scoped Convex NNReal

noncomputable section

private def bottomLeft : ℂ := -1 - I
private def bottomRight : ℂ := 1 - I
private def topRight : ℂ := 1 + I
private def topLeft : ℂ := -1 + I

/-- The closed square with vertices `±1 ± I`. -/
def chapter8ClosedSquare : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1}

/-- The four sides of the square in counterclockwise order. -/
def chapter8SquareBoundaryIntegral (f : ℂ → ℂ) : ℂ :=
  complexSegmentIntegral f bottomLeft bottomRight + complexSegmentIntegral f bottomRight topRight +
    complexSegmentIntegral f topRight topLeft + complexSegmentIntegral f topLeft bottomLeft

def chapter8SquareIntegrand (z : ℂ) : ℂ := 1 / (z ^ 2 * (z - 2))

theorem chapter8Square_pole_positions :
    (0 : ℂ) ∈ interior chapter8ClosedSquare ∧ (2 : ℂ) ∉ chapter8ClosedSquare := by
  constructor
  · refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds 0 zero_lt_one) ?_)
    intro z hz
    have h : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    exact ⟨(abs_re_le_norm z).trans h.le, (abs_im_le_norm z).trans h.le⟩
  · norm_num [chapter8ClosedSquare]

theorem chapter8Square_integrand_analyticAt {z : ℂ} (h₀ : z ≠ 0) (h₂ : z ≠ 2) :
    AnalyticAt ℂ chapter8SquareIntegrand z :=
  analyticAt_const.div ((analyticAt_id.pow 2).mul (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero (pow_ne_zero _ h₀) (sub_ne_zero.mpr h₂))

/-- Math Workspace anchor: h-612521badd9b4404
The holomorphic factor `1 / (z - 2)` gives a second-order pole with residue `-1 / 4`. -/
theorem chapter8Square_residue_and_pole :
    complexResidue chapter8SquareIntegrand 0 = -1 / 4 ∧ PoleOrderInDisk chapter8SquareIntegrand 0 1 2 := by
  have hg : DifferentiableOn ℂ (fun z : ℂ => (z - 2)⁻¹) (ball 0 1) := by
    refine (differentiable_id.sub_const 2).differentiableOn.inv ?_
    intro z hz
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (by norm_num [mem_ball, dist_eq_norm]))
  have h := complexResidue_div_center_pow (R := 1) (m := 2) (f := chapter8SquareIntegrand)
    zero_lt_one (by decide) hg (fun z _ => by simp [chapter8SquareIntegrand, div_eq_mul_inv, mul_comm])
  constructor
  · have hd := ((hasDerivAt_id (0 : ℂ)).sub_const 2).inv (by norm_num : (0 : ℂ) - 2 ≠ 0)
    rw [h.1]
    norm_num [iteratedDeriv_one, hd.deriv]
  · exact h.2 (by norm_num)

/-- Affine segments in a constant nonzero coordinate miss the origin. -/
private theorem squareSegment_domain {p q : ℂ} (hp : p.re ≤ 1) (hq : q.re ≤ 1)
    (coord : ℂ →L[ℝ] ℝ) (hsame : coord q = coord p) (hne : coord p ≠ 0) :
    [p -[ℝ] q] ⊆ {z : ℂ | z ≠ 0 ∧ z.re ≤ 1} := by
  intro z hz
  refine ⟨?_, (convex_halfSpace_re_le 1).segment_subset hp hq hz⟩
  obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ p q ▸ hz)
  intro h
  change complexSegment p q t = 0 at h
  have he : coord (complexSegment p q t) = coord p := by
    simp [complexSegment, AffineMap.lineMap_apply_module', hsame]
  rw [h, map_zero] at he
  exact hne he.symm

private def squareRemainderPrimitive (z : ℂ) : ℂ := (1 / 2 : ℂ) * z⁻¹ + (1 / 4 : ℂ) * Complex.log (2 - z)

private theorem hasDerivAt_squareRemainderPrimitive {z : ℂ} (h₀ : z ≠ 0) (hre : z.re ≤ 1) :
    HasDerivAt squareRemainderPrimitive (chapter8SquareIntegrand z + (1 / 4 : ℂ) * z⁻¹) z := by
  have hslit : 2 - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith))
  have h₂ : 2 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hlog := (Complex.hasDerivAt_log hslit).comp z ((hasDerivAt_id z).const_sub 2)
  convert ((hasDerivAt_inv h₀).const_mul (1 / 2 : ℂ)).add (hlog.const_mul (1 / 4 : ℂ)) using 1
  unfold chapter8SquareIntegrand
  field_simp [h₀, h₂, sub_ne_zero.mpr (sub_ne_zero.mp h₂).symm]
  ring

private theorem squareSegmentIntegral_eq {p q : ℂ}
    (hS : [p -[ℝ] q] ⊆ {z : ℂ | z ≠ 0 ∧ z.re ≤ 1}) :
    complexSegmentIntegral chapter8SquareIntegrand p q = squareRemainderPrimitive q -
      squareRemainderPrimitive p - (1 / 4 : ℂ) * complexSegmentIntegral (fun z => z⁻¹) p q := by
  let S : Set ℂ := {z | z ≠ 0 ∧ z.re ≤ 1}
  have h₂ (z : ℂ) (hz : z ∈ S) : z - 2 ≠ 0 := by
    have h := hz.2
    intro hz₂
    rw [sub_eq_zero.mp hz₂] at h
    norm_num at h
  have hf : ContinuousOn chapter8SquareIntegrand S :=
    continuousOn_const.div ((continuous_id.pow 2).continuousOn.mul (continuous_id.sub continuous_const).continuousOn)
      (fun z hz => mul_ne_zero (pow_ne_zero _ hz.1) (h₂ z hz))
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) S := continuous_id.continuousOn.inv₀ (fun _ hz => hz.1)
  have hF : complexSegmentIntegral (fun z => chapter8SquareIntegrand z + (1 / 4 : ℂ) * z⁻¹) p q =
      squareRemainderPrimitive q - squareRemainderPrimitive p :=
    complexSegmentIntegral_eq_relative_primitive hS (hf.add (continuousOn_const.mul hi))
      (fun z hz => (hasDerivAt_squareRemainderPrimitive hz.1 hz.2).hasDerivWithinAt)
  have hmap : MapsTo (complexSegment p q) (Icc 0 1) S :=
    fun _ ht => hS (complexSegment_mapsTo p q ht)
  have hc : ContinuousOn (complexSegment p q) (Icc 0 1) :=
    (contDiff_complexSegment p q).continuous.continuousOn
  have hint₁ := ((hf.comp hc hmap).mul (continuousOn_const (c := q - p))).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  have hint₂ := ((continuousOn_const (c := (1 / 4 : ℂ))).mul ((hi.comp hc hmap).mul
    (continuousOn_const (c := q - p)))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  change IntervalIntegrable (fun t => chapter8SquareIntegrand (complexSegment p q t) * (q - p))
    MeasureTheory.volume 0 1 at hint₁
  change IntervalIntegrable (fun t => (1 / 4 : ℂ) * ((complexSegment p q t)⁻¹ * (q - p)))
    MeasureTheory.volume 0 1 at hint₂
  simp only [complexSegmentIntegral_eq, add_mul, mul_assoc] at hF
  have hmul : (∫ t in (0 : ℝ)..1, (1 / 4 : ℂ) * ((complexSegment p q t)⁻¹ * (q - p))) =
      (1 / 4 : ℂ) * (∫ t in (0 : ℝ)..1, (complexSegment p q t)⁻¹ * (q - p)) :=
    intervalIntegral.integral_const_mul _ _
  have hsplit := (integral_add hint₁ hint₂).trans
    (congrArg ((∫ t in (0 : ℝ)..1, chapter8SquareIntegrand (complexSegment p q t) * (q - p)) + ·) hmul)
  simpa only [complexSegmentIntegral_eq] using eq_sub_of_add_eq (hsplit.symm.trans hF)

private theorem squareRightEdge_integral_inv :
    complexSegmentIntegral (fun z => z⁻¹) bottomRight topRight = (π : ℂ) * I / 2 := by
  have hS : [bottomRight -[ℝ] topRight] ⊆ Complex.slitPlane := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := segment_eq_image_lineMap ℝ bottomRight topRight ▸ hz
    change complexSegment bottomRight topRight t ∈ Complex.slitPlane
    rw [complexSegment_apply]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      norm_num [bottomRight, topRight, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.sub_im]))
  have hlog : complexSegmentIntegral (fun z => z⁻¹) bottomRight topRight =
      Complex.log topRight - Complex.log bottomRight :=
    complexSegmentIntegral_eq_relative_primitive hS
      (continuous_id.continuousOn.inv₀ (fun _ hz => Complex.slitPlane_ne_zero hz))
      (fun _ hz => (Complex.hasDerivAt_log hz).hasDerivWithinAt)
  rw [hlog]
  have hn₁ : ‖topRight‖ = √2 := by norm_num [topRight, Complex.norm_def, Complex.normSq_apply]
  have hn₂ : ‖bottomRight‖ = √2 := by norm_num [bottomRight, Complex.norm_def, Complex.normSq_apply]
  have ha : arcsin (1 / √2) = π / 4 := by
    simpa [Real.arctan_one, show (1 : ℝ) + 1 = 2 by norm_num] using (Real.arctan_eq_arcsin 1).symm
  have hp : topRight.arg = π / 4 := by
    rw [Complex.arg_of_re_nonneg (by norm_num [topRight]), hn₁]
    simpa [topRight] using ha
  have hm : bottomRight.arg = -(π / 4) := by
    rw [Complex.arg_of_re_nonneg (by norm_num [bottomRight]), hn₂]
    simpa [bottomRight, neg_div, Real.arcsin_neg] using congrArg Neg.neg ha
  apply Complex.ext
  · simp [Complex.log_re, hn₁, hn₂, Complex.mul_re]
  · simp [Complex.log_im, hp, hm, Complex.mul_im]
    ring

private theorem squareSegmentIntegral_inv_quarter_turn (p q : ℂ) :
    complexSegmentIntegral (fun z => z⁻¹) (I * p) (I * q) = complexSegmentIntegral (fun z => z⁻¹) p q := by
  have h (t : ℝ) : complexSegment (I * p) (I * q) t = I * complexSegment p q t := by
    simp only [complexSegment_apply]
    ring
  simp only [complexSegmentIntegral_eq, h, ← mul_sub, mul_inv_rev]
  refine integral_congr fun t _ => ?_
  rw [mul_assoc, ← mul_assoc I⁻¹, inv_mul_cancel₀ I_ne_zero, one_mul]

/-- Each counterclockwise side contributes `π * I / 2` to the reciprocal kernel. -/
theorem chapter8Square_boundaryIntegral_inv :
    chapter8SquareBoundaryIntegral (fun z => z⁻¹) = 2 * (π : ℂ) * I := by
  have hB : I * bottomRight = topRight := by
    apply Complex.ext <;> norm_num [bottomRight, topRight, Complex.mul_re, Complex.mul_im]
  have hC : I * topRight = topLeft := by
    apply Complex.ext <;> norm_num [topRight, topLeft, Complex.mul_re, Complex.mul_im]
  have hD : I * topLeft = bottomLeft := by
    apply Complex.ext <;> norm_num [topLeft, bottomLeft, Complex.mul_re, Complex.mul_im]
  have hA : I * bottomLeft = bottomRight := by
    apply Complex.ext <;> norm_num [bottomLeft, bottomRight, Complex.mul_re, Complex.mul_im]
  have h₁ := squareSegmentIntegral_inv_quarter_turn bottomRight topRight
  have h₂ := squareSegmentIntegral_inv_quarter_turn topRight topLeft
  have h₃ := squareSegmentIntegral_inv_quarter_turn topLeft bottomLeft
  rw [hB, hC] at h₁
  rw [hC, hD] at h₂
  rw [hD, hA] at h₃
  rw [chapter8SquareBoundaryIntegral, h₃, h₂, h₁, squareRightEdge_integral_inv]
  ring

/-- Math Workspace anchor: h-612521badd9b4404
The integral of the actual rational function along the four sides of the textbook square. -/
theorem chapter8Square_boundaryIntegral :
    chapter8SquareBoundaryIntegral chapter8SquareIntegrand = -(π : ℂ) * I / 2 := by
  have hA : bottomLeft.re ≤ 1 := by norm_num [bottomLeft]
  have hB : bottomRight.re ≤ 1 := by norm_num [bottomRight]
  have hC : topRight.re ≤ 1 := by norm_num [topRight]
  have hD : topLeft.re ≤ 1 := by norm_num [topLeft]
  have hAB := squareSegmentIntegral_eq (squareSegment_domain hA hB Complex.imCLM
    (by norm_num [bottomLeft, bottomRight]) (by norm_num [bottomLeft]))
  have hBC := squareSegmentIntegral_eq (squareSegment_domain hB hC Complex.reCLM
    (by norm_num [bottomRight, topRight]) (by norm_num [bottomRight]))
  have hCD := squareSegmentIntegral_eq (squareSegment_domain hC hD Complex.imCLM
    (by norm_num [topRight, topLeft]) (by norm_num [topRight]))
  have hDA := squareSegmentIntegral_eq (squareSegment_domain hD hA Complex.reCLM
    (by norm_num [topLeft, bottomLeft]) (by norm_num [topLeft]))
  rw [chapter8SquareBoundaryIntegral, hAB, hBC, hCD, hDA]
  have hInv := chapter8Square_boundaryIntegral_inv
  unfold chapter8SquareBoundaryIntegral at hInv
  linear_combination (-1 / 4 : ℂ) * hInv

end

end MathLibrary.ComplexAnalysis
