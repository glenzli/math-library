import MathLibrary.ComplexAnalysis.CircleLineIntegral
import MathLibrary.ComplexAnalysis.ComplexDerivativeBasics
import MathLibrary.ComplexAnalysis.InverseTriangleExample
import MathLibrary.ComplexAnalysis.LineIntegralReparametrization
import MathLibrary.ComplexAnalysis.TriangleInteriorIntegral

/-! # Reparametrized circles and conjugation along line segments -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Real Set intervalIntegral
open scoped ComplexConjugate

private theorem unit_bijOn_of_strictMono {φ : ℝ → ℝ} {T : ℝ}
    (hc : Continuous φ) (hm : StrictMonoOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = T) :
    BijOn φ (Icc 0 1) (Icc 0 T) := by
  refine ⟨?_, hm.injOn, ?_⟩
  · intro t ht
    have hlo := hm.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
    have hhi := hm.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
    exact ⟨h0 ▸ hlo, h1 ▸ hhi⟩
  · simpa only [h0, h1] using hc.continuousOn.surjOn_Icc
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private theorem unit_bijOn_of_strictAnti {φ : ℝ → ℝ} {T : ℝ}
    (hc : Continuous φ) (hm : StrictAntiOn φ (Icc 0 1)) (h0 : φ 0 = T) (h1 : φ 1 = 0) :
    BijOn φ (Icc 0 1) (Icc 0 T) := by
  refine ⟨?_, hm.injOn, ?_⟩
  · intro t ht
    have hlo := hm.antitoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
    have hhi := hm.antitoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
    exact ⟨h1 ▸ hlo, h0 ▸ hhi⟩
  · simpa only [h0, h1] using hc.continuousOn.surjOn_Icc
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)

/-- The two cubic changes of parameter for the unit circle. -/
noncomputable def circleCubicAngle (s : ℝ) : ℝ := 2 * π * s ^ 3
noncomputable def circleReverseCubicAngle (s : ℝ) : ℝ := 2 * π * (1 - s ^ 3)

/-- Math Workspace anchor: h-f3151130b38d0033 -/
theorem circleCubicAngle_orientation :
    StrictMonoOn circleCubicAngle (Icc 0 1) ∧ BijOn circleCubicAngle (Icc 0 1) (Icc 0 (2 * π)) ∧
      HasDerivAt circleCubicAngle 0 0 := by
  have hm : StrictMonoOn circleCubicAngle (Icc 0 1) := by
    intro x hx y _ hxy
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by decide)) Real.two_pi_pos
  refine ⟨hm, unit_bijOn_of_strictMono (by unfold circleCubicAngle; fun_prop) hm
    (by simp [circleCubicAngle]) (by simp [circleCubicAngle]), ?_⟩
  simpa [circleCubicAngle] using (hasDerivAt_pow 3 (0 : ℝ)).const_mul (2 * π)

/-- Math Workspace anchor: h-f3151130b38d0033 -/
theorem circleReverseCubicAngle_orientation :
    StrictAntiOn circleReverseCubicAngle (Icc 0 1) ∧
      BijOn circleReverseCubicAngle (Icc 0 1) (Icc 0 (2 * π)) ∧ HasDerivAt circleReverseCubicAngle 0 0 := by
  have heq : circleReverseCubicAngle = fun s => 2 * π - circleCubicAngle s := by
    funext s
    simp only [circleReverseCubicAngle, circleCubicAngle]
    ring
  have hm : StrictAntiOn circleReverseCubicAngle (Icc 0 1) := by
    rw [heq]
    intro x hx y hy hxy
    exact sub_lt_sub_left (circleCubicAngle_orientation.1 hx hy hxy) _
  refine ⟨hm, ?_, ?_⟩
  · apply unit_bijOn_of_strictAnti (by unfold circleReverseCubicAngle; fun_prop) hm
    · simp [circleReverseCubicAngle]
    · simp [circleReverseCubicAngle]
  · rw [heq]
    simpa only [neg_zero] using circleCubicAngle_orientation.2.2.const_sub (2 * π)

private theorem inv_continuousOn_circle_trace (T : ℝ) :
    ContinuousOn (fun z : ℂ => z⁻¹) (complexCurveTrace (circleMap 0 1) 0 T) := by
  apply differentiableOn_inv_punctured.continuousOn.mono
  rintro _ ⟨t, _, rfl⟩
  exact circleMap_ne_center one_ne_zero

private theorem inv_circle_reparam {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφ : ContDiff ℝ 1 (fun t => (φ t : ℂ))) (hb : BijOn φ (Icc 0 1) (Icc 0 T))
    (hd : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) :
    (StrictMonoOn φ (Icc 0 1) →
        complexLineIntegral (fun z => z⁻¹) (circleMap 0 1 ∘ φ) 0 1 = (T : ℂ) * I) ∧
      (StrictAntiOn φ (Icc 0 1) →
        complexLineIntegral (fun z => z⁻¹) (circleMap 0 1 ∘ φ) 0 1 = -((T : ℂ) * I)) := by
  have h := complexLineIntegral_reparam
    (isPiecewiseC1CurveOn_of_contDiffOn hT (contDiff_circleMap 0 1).contDiffOn)
    (isPiecewiseC1CurveOn_of_contDiffOn zero_lt_one hφ.contDiffOn) hb hd (inv_continuousOn_circle_trace T)
  simpa only [complexLineIntegral_inv_circleMap_interval one_ne_zero, sub_zero] using h.2.2

/-- Math Workspace anchor: h-f3151130b38d0033 -/
theorem complexLineIntegral_inv_circleCubic :
    complexLineIntegral (fun z => z⁻¹) (circleMap 0 1 ∘ circleCubicAngle) 0 1 = 2 * (π : ℂ) * I := by
  obtain ⟨hm, hb, _⟩ := circleCubicAngle_orientation
  have hc : ContDiff ℝ 1 circleCubicAngle := by unfold circleCubicAngle; fun_prop
  have hφ : ContDiff ℝ 1 (fun t => (circleCubicAngle t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hc
  simpa using (inv_circle_reparam Real.two_pi_pos hφ hb (Or.inl hm)).1 hm

/-- Math Workspace anchor: h-f3151130b38d0033 -/
theorem complexLineIntegral_inv_circleReverseCubic :
    complexLineIntegral (fun z => z⁻¹) (circleMap 0 1 ∘ circleReverseCubicAngle) 0 1 = -(2 * (π : ℂ) * I) := by
  obtain ⟨hm, hb, _⟩ := circleReverseCubicAngle_orientation
  have hc : ContDiff ℝ 1 circleReverseCubicAngle := by unfold circleReverseCubicAngle; fun_prop
  have hφ : ContDiff ℝ 1 (fun t => (circleReverseCubicAngle t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hc
  simpa using (inv_circle_reparam Real.two_pi_pos hφ hb (Or.inr hm)).2 hm

/-- The unit circle traversed twice on `[0,1]`. -/
noncomputable def doubleUnitCircle : ℝ → ℂ := circleMap 0 1 ∘ fun s => 4 * π * s

private theorem doubleUnitCircle_angle_bij : BijOn (fun s : ℝ => 4 * π * s) (Icc 0 1) (Icc 0 (4 * π)) :=
  unit_bijOn_of_strictMono (by fun_prop) (fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by positivity))
    (by simp) (by simp)

/-- Math Workspace anchor: h-f3151130b38d0033 -/
theorem complexLineIntegral_inv_doubleUnitCircle :
    complexLineIntegral (fun z => z⁻¹) doubleUnitCircle 0 1 = 4 * (π : ℂ) * I := by
  have hm : StrictMonoOn (fun s : ℝ => 4 * π * s) (Icc 0 1) :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by positivity)
  have hc : ContDiff ℝ 1 (fun t : ℝ => 4 * π * t) := by fun_prop
  have hφ : ContDiff ℝ 1 (fun t : ℝ => (↑(4 * π * t) : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  simpa only [doubleUnitCircle, ofReal_mul, ofReal_ofNat] using
    (inv_circle_reparam (by positivity) hφ doubleUnitCircle_angle_bij (Or.inl hm)).1 hm

theorem doubleUnitCircle_trace_eq :
    complexCurveTrace doubleUnitCircle 0 1 = complexCurveTrace (circleMap 0 1) 0 (2 * π) := by
  have H (T : ℝ) (hT : 2 * π ≤ T) : complexCurveTrace (circleMap 0 1) 0 T = Metric.sphere 0 1 := by
    change circleMap 0 1 '' Icc 0 T = _
    refine Subset.antisymm ?_ ?_
    · exact fun _ ⟨t, _, ht⟩ => ht ▸ circleMap_mem_sphere 0 zero_le_one t
    · have heq := image_circleMap_Ioc 0 1
      rw [abs_one] at heq
      rw [← heq]
      exact image_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hT))
  change (circleMap 0 1 ∘ fun s : ℝ => 4 * π * s) '' Icc 0 1 = _
  rw [image_comp, doubleUnitCircle_angle_bij.image_eq]
  exact (H (4 * π) (by linarith [Real.pi_pos])).trans (H (2 * π) le_rfl).symm

/-- Math Workspace anchor: h-f3151130b38d0033 -/
theorem doubleUnitCircle_not_single_reparam :
    ¬ ∃ φ : ℝ → ℝ, IsPiecewiseC1CurveOn (fun t => (φ t : ℂ)) 0 1 ∧
      BijOn φ (Icc 0 1) (Icc 0 (2 * π)) ∧
      (StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) ∧
      EqOn doubleUnitCircle (circleMap 0 1 ∘ φ) (Icc 0 1) := by
  rintro ⟨φ, hp, hb, hd, heq⟩
  have hi := complexLineIntegral_reparam
    (isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos (contDiff_circleMap 0 1).contDiffOn)
    hp hb hd (inv_continuousOn_circle_trace (2 * π))
  have h : complexLineIntegral (fun z => z⁻¹) doubleUnitCircle 0 1 =
      complexLineIntegral (fun z => z⁻¹) (circleMap 0 1 ∘ φ) 0 1 := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hnear : doubleUnitCircle =ᶠ[nhds t] circleMap 0 1 ∘ φ :=
      (show ∀ᶠ s in nhds t, s ∈ Icc (0 : ℝ) 1 from Icc_mem_nhds ht.1 ht.2).mono heq
    simp only [heq (Ioo_subset_Icc_self ht), hnear.deriv_eq]
  rw [complexLineIntegral_inv_doubleUnitCircle] at h
  have hπ := Real.pi_pos
  rcases hd with hinc | hdec
  · rw [hi.2.2.1 hinc, complexLineIntegral_inv_fullCircle zero_lt_one] at h
    have hh := congrArg Complex.im h
    norm_num [Complex.mul_im] at hh
  · rw [hi.2.2.2 hdec, complexLineIntegral_inv_fullCircle zero_lt_one] at h
    have hh := congrArg Complex.im h
    norm_num [Complex.mul_im] at hh
    linarith

theorem complexSegmentIntegral_conjugate (p q : ℂ) :
    complexSegmentIntegral conj p q = conj p * (q - p) + (conj (q - p) * (q - p)) / 2 := by
  let v := q - p
  let F (t : ℝ) : ℂ := (conj p * v) * (t : ℂ) + (conj v * v) * ((t : ℂ) ^ 2 / 2)
  have hD (t : ℝ) : HasDerivAt F (conj (complexSegment p q t) * v) t := by
    have h := (((hasDerivAt_id' t).ofReal_comp).const_mul (conj p * v)).add
      (((hasDerivAt_half_square (t : ℂ)).comp_ofReal).const_mul (conj v * v))
    convert h using 1
    simp only [complexSegment_apply, map_add, map_mul, conj_ofReal, ofReal_one, mul_one, v]
    ring
  have hcont : Continuous (fun t => conj (complexSegment p q t) * v) :=
    (continuous_conj.comp (contDiff_complexSegment p q).continuous).mul continuous_const
  have h := integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hcont.intervalIntegrable 0 1)
  rw [complexSegmentIntegral_eq]
  rw [h]
  simp only [F, ofReal_one, ofReal_zero, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, add_zero, sub_zero, one_pow, mul_one_div, v]

/-- Math Workspace anchor: h-65622892863710e3 -/
theorem conjugate_segment_and_polygon_integrals :
    complexSegmentIntegral conj 0 (1 + I) = 1 ∧
      complexSegmentIntegral conj 0 1 + complexSegmentIntegral conj 1 (1 + I) = 1 + I ∧
      complexTriangleBoundaryIntegral conj 0 1 (1 + I) = I ∧
      ∀ z : ℂ, ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  have h₁ : complexSegmentIntegral conj 0 (1 + I) = 1 := by
    rw [complexSegmentIntegral_conjugate]
    simp only [map_zero, sub_zero, zero_mul, zero_add, map_add, map_one, conj_I]
    linear_combination -I_sq / 2
  have h₂ : complexSegmentIntegral conj 0 1 + complexSegmentIntegral conj 1 (1 + I) = 1 + I := by
    simp only [complexSegmentIntegral_conjugate, map_zero, map_one, sub_zero, zero_mul, zero_add,
      one_mul, add_sub_cancel_left, conj_I, neg_mul, ← pow_two, I_sq]
    ring
  refine ⟨h₁, h₂, ?_, not_differentiableAt_complex_conjugate⟩
  rw [complexTriangleBoundaryIntegral, h₂, complexSegmentIntegral_reverse conj 0 (1 + I), h₁]
  ring

end MathLibrary.ComplexAnalysis
