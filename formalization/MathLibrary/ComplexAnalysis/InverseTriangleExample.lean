import MathLibrary.ComplexAnalysis.CircleLineIntegral
import MathLibrary.ComplexAnalysis.TriangleLineIntegral

/-! # The inverse function on the boundary of the textbook equilateral triangle -/

namespace MathLibrary.ComplexAnalysis

open Complex Real Set intervalIntegral
open scoped BigOperators Convex

private noncomputable def heightI : ℂ := (√3 : ℝ) * I

noncomputable def inverseTriangleLower : ℂ := 1 - heightI
noncomputable def inverseTriangleUpper : ℂ := 1 + heightI
def inverseTriangleLeft : ℂ := -2

private noncomputable def thirdTurn : ℂ := (-1 + heightI) / 2

private theorem heightI_sq : heightI ^ 2 = -3 := by
  have hs : (↑(√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold heightI
  rw [mul_pow, hs, I_sq]
  norm_num

private theorem thirdTurn_eq_exp : thirdTurn = exp ((↑(2 * π / 3) : ℂ) * I) := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Complex.exp_ofReal_mul_I,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold thirdTurn heightI
  push_cast
  ring

private theorem thirdTurn_ne_zero : thirdTurn ≠ 0 := thirdTurn_eq_exp ▸ Complex.exp_ne_zero _

private theorem thirdTurn_lower : thirdTurn * inverseTriangleLower = inverseTriangleUpper := by
  unfold thirdTurn inverseTriangleLower inverseTriangleUpper
  linear_combination -heightI_sq / 2

private theorem thirdTurn_upper : thirdTurn * inverseTriangleUpper = inverseTriangleLeft := by
  unfold thirdTurn inverseTriangleUpper inverseTriangleLeft
  linear_combination heightI_sq / 2

private theorem thirdTurn_left : thirdTurn * inverseTriangleLeft = inverseTriangleLower := by
  unfold thirdTurn inverseTriangleLeft inverseTriangleLower
  ring

theorem inverseTriangle_orientation : 0 <
    complexTriangleOrientation inverseTriangleLower inverseTriangleUpper inverseTriangleLeft := by
  unfold complexTriangleOrientation inverseTriangleLower inverseTriangleUpper inverseTriangleLeft heightI
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- Math Workspace anchor: h-8d66893b939a0224 -/
theorem inverseTriangle_origin_mem_interior :
    0 ∈ interior (complexClosedTriangle inverseTriangleLower inverseTriangleUpper inverseTriangleLeft) := by
  have hai : AffineIndependent ℝ (![inverseTriangleLower, inverseTriangleUpper, inverseTriangleLeft] : Fin 3 → ℂ) :=
    affineIndependent_iff_not_collinear_set.mpr
      (fun h => inverseTriangle_orientation.ne' (complexTriangleOrientation_eq_zero_of_collinear h))
  obtain ⟨b, hb, _, _, hi⟩ := complexClosedTriangle_barycentric hai
  let w : Fin 3 → ℝ := fun _ => 1 / 3
  have hws : ∑ i, w i = 1 := by norm_num [w]
  have hzero : Finset.univ.affineCombination ℝ b w = 0 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hws, hb, Fin.sum_univ_three]
    change (↑(1 / 3 : ℝ) : ℂ) * inverseTriangleLower + (↑(1 / 3 : ℝ) : ℂ) * inverseTriangleUpper +
      (↑(1 / 3 : ℝ) : ℂ) * inverseTriangleLeft = 0
    unfold inverseTriangleLower inverseTriangleUpper inverseTriangleLeft
    push_cast
    ring
  rw [hi]
  intro i
  rw [← hzero, b.coord_apply_combination_of_mem (Finset.mem_univ i) hws]
  norm_num [w]

private theorem complexSegment_rotate (ξ p q : ℂ) (t : ℝ) :
    complexSegment (ξ * p) (ξ * q) t = ξ * complexSegment p q t := by
  simp only [complexSegment_apply]
  ring

private theorem complexSegmentIntegral_inv_rotate {ξ : ℂ} (hξ : ξ ≠ 0) (p q : ℂ) :
    complexSegmentIntegral (fun z => z⁻¹) (ξ * p) (ξ * q) = complexSegmentIntegral (fun z => z⁻¹) p q := by
  simp only [complexSegmentIntegral_eq, complexSegment_rotate, ← mul_sub, mul_inv_rev]
  apply integral_congr
  intro t _
  change (complexSegment p q t)⁻¹ * ξ⁻¹ * (ξ * (q - p)) = (complexSegment p q t)⁻¹ * (q - p)
  rw [mul_assoc, ← mul_assoc ξ⁻¹, inv_mul_cancel₀ hξ, one_mul]

/-- Math Workspace anchor: h-8d66893b939a0224 -/
theorem inverseTriangle_boundary_avoids_zero :
    complexTriangleBoundaryTrace inverseTriangleLower inverseTriangleUpper inverseTriangleLeft ⊆ ({0}ᶜ : Set ℂ) := by
  have hfirst : ∀ z ∈ [inverseTriangleLower -[ℝ] inverseTriangleUpper], z ≠ 0 := by
    intro z hz
    have hm : z ∈ complexSegment inverseTriangleLower inverseTriangleUpper '' Icc 0 1 :=
      (segment_eq_image_lineMap ℝ inverseTriangleLower inverseTriangleUpper) ▸ hz
    obtain ⟨t, _, rfl⟩ := hm
    intro he
    have h := congrArg Complex.re he
    change (complexSegment inverseTriangleLower inverseTriangleUpper t).re = 0 at h
    rw [complexSegment_apply] at h
    norm_num [inverseTriangleLower, inverseTriangleUpper, heightI, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.sub_im, Complex.add_im, Complex.mul_im] at h
  have hrot {p q : ℂ} (h : ∀ z ∈ [p -[ℝ] q], z ≠ 0) : ∀ z ∈ [thirdTurn * p -[ℝ] thirdTurn * q], z ≠ 0 := by
    intro z hz
    have hm : z ∈ complexSegment (thirdTurn * p) (thirdTurn * q) '' Icc 0 1 :=
      (segment_eq_image_lineMap ℝ (thirdTurn * p) (thirdTurn * q)) ▸ hz
    obtain ⟨t, ht, rfl⟩ := hm
    change complexSegment (thirdTurn * p) (thirdTurn * q) t ≠ 0
    rw [complexSegment_rotate]
    exact mul_ne_zero thirdTurn_ne_zero (h _ (complexSegment_mapsTo _ _ ht))
  have hsecond := hrot hfirst
  rw [thirdTurn_lower, thirdTurn_upper] at hsecond
  have hthird := hrot hsecond
  rw [thirdTurn_upper, thirdTurn_left] at hthird
  exact union_subset (union_subset hfirst hsecond) hthird

private noncomputable def verticalReciprocal (t : ℝ) : ℂ := (1 + (t : ℂ) * I)⁻¹ * I

private theorem continuous_verticalReciprocal : Continuous verticalReciprocal := by
  have hcont : Continuous (fun t : ℝ => 1 + (t : ℂ) * I) :=
    continuous_const.add (Complex.ofRealCLM.continuous.mul continuous_const)
  have hne (t : ℝ) : 1 + (t : ℂ) * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at hh
  exact (hcont.inv₀ hne).mul continuous_const

private theorem verticalReciprocal_re_im (t : ℝ) :
    (verticalReciprocal t).re = t / (1 + t ^ 2) ∧ (verticalReciprocal t).im = (1 + t ^ 2)⁻¹ := by
  unfold verticalReciprocal
  simp [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, ← pow_two, one_div, neg_div]

private theorem integral_verticalReciprocal :
    (∫ t in (-(√3 : ℝ))..√3, verticalReciprocal t) = 2 * (π : ℂ) * I / 3 := by
  let s := √(3 : ℝ)
  have hint : IntervalIntegrable verticalReciprocal MeasureTheory.volume (-s) s :=
    continuous_verticalReciprocal.intervalIntegrable (-s) s
  have hR := Complex.reCLM.intervalIntegral_comp_comm hint
  have hI := Complex.imCLM.intervalIntegral_comp_comm hint
  change (∫ t in -s..s, (verticalReciprocal t).re) = (∫ t in -s..s, verticalReciprocal t).re at hR
  change (∫ t in -s..s, (verticalReciprocal t).im) = (∫ t in -s..s, verticalReciprocal t).im at hI
  have hodd : (∫ t in -s..s, t / (1 + t ^ 2)) = 0 := by
    have h := integral_comp_neg (a := -s) (b := s) (fun t : ℝ => t / (1 + t ^ 2))
    simp only [neg_sq, neg_div, integral_neg, neg_neg] at h
    linarith
  apply Complex.ext
  · change (∫ t in -s..s, verticalReciprocal t).re = _
    rw [← hR]
    simp only [(verticalReciprocal_re_im _).1, hodd]
    norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  · change (∫ t in -s..s, verticalReciprocal t).im = _
    rw [← hI]
    simp only [(verticalReciprocal_re_im _).2, integral_inv_one_add_sq, Real.arctan_neg, s, Real.arctan_sqrt_three]
    norm_num [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring

/-- Math Workspace anchor: h-8d66893b939a0224 -/
theorem complexSegmentIntegral_inv_triangle_first_edge :
    complexSegmentIntegral (fun z => z⁻¹) inverseTriangleLower inverseTriangleUpper = 2 * (π : ℂ) * I / 3 := by
  let s := √(3 : ℝ)
  have hpos : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have ht (t : ℝ) : complexSegment inverseTriangleLower inverseTriangleUpper t =
      1 + (↑(2 * s * t - s) : ℂ) * I := by
    rw [complexSegment_apply]
    unfold inverseTriangleLower inverseTriangleUpper heightI s
    push_cast
    ring
  have hv : inverseTriangleUpper - inverseTriangleLower = (↑(2 * s) : ℂ) * I := by
    unfold inverseTriangleUpper inverseTriangleLower heightI s
    push_cast
    ring
  calc
    _ = ∫ t in (0 : ℝ)..1, (2 * s) • verticalReciprocal (2 * s * t - s) := by
      rw [complexSegmentIntegral_eq]
      apply integral_congr
      intro t _
      change (complexSegment inverseTriangleLower inverseTriangleUpper t)⁻¹ *
          (inverseTriangleUpper - inverseTriangleLower) = (2 * s) • verticalReciprocal (2 * s * t - s)
      rw [ht, hv, verticalReciprocal]
      change _ = (↑(2 * s) : ℂ) * (_ * I)
      ring
    _ = (2 * s) • (∫ t in (0 : ℝ)..1, verticalReciprocal (2 * s * t - s)) := integral_smul _ _
    _ = ∫ t in -s..s, verticalReciprocal t := by
      convert smul_integral_comp_mul_sub (a := 0) (b := 1) verticalReciprocal (2 * s) s using 2 <;> ring
    _ = _ := integral_verticalReciprocal

/-- Math Workspace anchor: h-8d66893b939a0224 -/
theorem complexTriangleCCWIntegral_inv_textbook :
    complexTriangleCCWIntegral (fun z => z⁻¹) inverseTriangleLower inverseTriangleUpper inverseTriangleLeft =
      2 * (π : ℂ) * I := by
  have hs := complexSegmentIntegral_inv_rotate thirdTurn_ne_zero inverseTriangleLower inverseTriangleUpper
  have ht := complexSegmentIntegral_inv_rotate thirdTurn_ne_zero inverseTriangleUpper inverseTriangleLeft
  rw [thirdTurn_lower, thirdTurn_upper] at hs
  rw [thirdTurn_upper, thirdTurn_left] at ht
  rw [complexTriangleCCWIntegral, if_neg inverseTriangle_orientation.not_gt, complexTriangleBoundaryIntegral,
    ht, hs, complexSegmentIntegral_inv_triangle_first_edge]
  ring

end MathLibrary.ComplexAnalysis
