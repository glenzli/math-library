import MathLibrary.ComplexAnalysis.CauchyLineExamples

/-! # The one-sided divergence of the Cauchy kernel at a boundary pole -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Real Set intervalIntegral
open scoped Topology

/-- The parameter integrand for the kernel with its pole at `1` on the unit circle. -/
noncomputable def unitCircleBoundaryPoleVelocity (t : ℝ) : ℂ :=
  (circleMap 0 1 t - 1)⁻¹ * deriv (circleMap 0 1) t

/-- Math Workspace anchor: h-10d484dc4c51bb99 -/
theorem unitCircleBoundaryPoleVelocity_eq {t : ℝ} (ht : t ∈ Ioo 0 (2 * π)) :
    unitCircleBoundaryPoleVelocity t = (↑(Real.cot (t / 2) / 2) : ℂ) + (↑(1 / 2 : ℝ) : ℂ) * I := by
  let u := t / 2
  let E := exp ((u : ℂ) * I)
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi (by dsimp [u]; linarith [ht.1])
    (by dsimp [u]; linarith [ht.2])
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hsin' : (↑(Real.sin u) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin.ne'
  have he₂ : exp ((t : ℂ) * I) = E ^ 2 := by
    change _ = exp ((u : ℂ) * I) ^ 2
    rw [pow_two, ← Complex.exp_add]
    congr 1
    unfold u
    push_cast
    ring
  have hα : E - E⁻¹ = 2 * (↑(Real.sin u) : ℂ) * I := by
    change exp ((u : ℂ) * I) - (exp ((u : ℂ) * I))⁻¹ = _
    have he_inv : (exp ((u : ℂ) * I))⁻¹ = exp ((↑(-u) : ℂ) * I) := by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [he_inv, Complex.exp_ofReal_mul_I u, Complex.exp_ofReal_mul_I (-u),
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hd : exp ((t : ℂ) * I) - 1 = E * (2 * (↑(Real.sin u) : ℂ) * I) := by
    rw [he₂, ← hα, mul_sub, mul_inv_cancel₀ hE, pow_two]
  calc
    _ = E / (2 * (↑(Real.sin u) : ℂ)) := by
      simp only [unitCircleBoundaryPoleVelocity, deriv_circleMap, circleMap_zero, ofReal_one, one_mul]
      rw [hd, he₂]
      field_simp [hE, hsin', I_ne_zero]
    _ = _ := by
      change exp ((u : ℂ) * I) / (2 * (↑(Real.sin u) : ℂ)) =
        (↑(Real.cot u / 2) : ℂ) + (↑(1 / 2 : ℝ) : ℂ) * I
      rw [Complex.exp_ofReal_mul_I u, Real.cot_eq_cos_div_sin]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      field_simp [hsin']

private theorem continuousOn_halfCot {s : Set ℝ} (hs : ∀ t ∈ s, Real.sin (t / 2) ≠ 0) :
    ContinuousOn (fun t => Real.cot (t / 2) / 2) s := by
  have hl : Continuous (fun t : ℝ => t / 2) := continuous_id'.div_const 2
  simp only [Real.cot_eq_cos_div_sin]
  exact ((Real.continuous_cos.comp hl).continuousOn.div (Real.continuous_sin.comp hl).continuousOn hs).div_const 2

/-- Math Workspace anchor: h-10d484dc4c51bb99 -/
theorem unitCircleBoundaryPoleVelocity_re_integral {ε δ : ℝ}
    (hε : 0 < ε) (hε' : ε < δ) (hδ : δ < π) :
    (∫ t in ε..δ, unitCircleBoundaryPoleVelocity t).re =
      Real.log (Real.sin (δ / 2)) - Real.log (Real.sin (ε / 2)) := by
  have hin (t : ℝ) (ht : t ∈ Icc ε δ) : t ∈ Ioo 0 (2 * π) :=
    ⟨hε.trans_le ht.1, ht.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hs (t : ℝ) (ht : t ∈ Icc ε δ) : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hin t ht).1]) (by linarith [(hin t ht).2])
  have hcs := continuousOn_halfCot (fun t ht => (hs t ht).ne')
  have hcv : ContinuousOn unitCircleBoundaryPoleVelocity (Icc ε δ) :=
    ((Complex.ofRealCLM.continuous.comp_continuousOn hcs).add
      (continuousOn_const (c := (↑(1 / 2 : ℝ) : ℂ) * I))).congr (fun t ht => unitCircleBoundaryPoleVelocity_eq (hin t ht))
  have hI : IntervalIntegrable unitCircleBoundaryPoleVelocity MeasureTheory.volume ε δ :=
    hcv.intervalIntegrable_of_Icc hε'.le
  have hr := Complex.reCLM.intervalIntegral_comp_comm hI
  change (∫ t in ε..δ, (unitCircleBoundaryPoleVelocity t).re) = (∫ t in ε..δ, unitCircleBoundaryPoleVelocity t).re at hr
  rw [← hr]
  calc
    _ = ∫ t in ε..δ, Real.cot (t / 2) / 2 := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hε'.le] at ht
      change (unitCircleBoundaryPoleVelocity t).re = _
      simp only [unitCircleBoundaryPoleVelocity_eq (hin t ht), Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, I_re, mul_zero, zero_mul, sub_zero, add_zero]
    _ = _ := by
      have hderiv (t : ℝ) (ht : t ∈ uIcc ε δ) :
          HasDerivAt (fun x => Real.log (Real.sin (x / 2))) (Real.cot (t / 2) / 2) t := by
        rw [uIcc_of_le hε'.le] at ht
        have h := (Real.hasDerivAt_log (hs t ht).ne').comp t
          ((Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id' t).div_const 2))
        convert h using 1
        simp only [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
        ring
      exact integral_eq_sub_of_hasDerivAt hderiv (hcs.intervalIntegrable_of_Icc hε'.le)

theorem unitCircleBoundaryPoleVelocity_real_integral_tendsto_atTop {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    Tendsto (fun ε : ℝ => (∫ t in ε..δ, unitCircleBoundaryPoleVelocity t).re) (𝓝[>] 0) atTop := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  have hcont : Continuous (fun ε : ℝ => Real.sin (ε / 2)) := Real.continuous_sin.comp (continuous_id'.div_const 2)
  have hs : Tendsto (fun ε : ℝ => Real.sin (ε / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_div, Real.sin_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [hpos, hnear] with ε he hl
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hlog : Tendsto (fun ε : ℝ => Real.log (Real.sin (ε / 2))) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hs
  have hneg := tendsto_neg_atBot_atTop.comp hlog
  have hlim : Tendsto (fun ε : ℝ => Real.log (Real.sin (δ / 2)) - Real.log (Real.sin (ε / 2))) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left
      (𝓝[>] (0 : ℝ)) (Real.log (Real.sin (δ / 2))) hneg
  refine hlim.congr' ?_
  filter_upwards [hpos, hnear] with ε he hlt
  exact (unitCircleBoundaryPoleVelocity_re_integral he hlt hδπ).symm

/-- Math Workspace anchor: h-10d484dc4c51bb99 -/
theorem unitCircleBoundaryPole_improper_integral_diverges {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ¬ ∃ L : ℂ, Tendsto (fun ε : ℝ => ∫ t in ε..δ, unitCircleBoundaryPoleVelocity t) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop (unitCircleBoundaryPoleVelocity_real_integral_tendsto_atTop hδ hδπ) L.re
    (Complex.continuous_re.continuousAt.tendsto.comp hL)

/-- Math Workspace anchor: h-10d484dc4c51bb99 -/
theorem unitCircleBoundaryPole_not_intervalIntegrable :
    ¬ IntervalIntegrable unitCircleBoundaryPoleVelocity MeasureTheory.volume 0 (2 * π) := by
  intro h
  apply not_circleIntegrable_kernel_at_one
  apply (circleIntegrable_iff 1).mpr
  have heq : (fun t => deriv (circleMap 0 1) t • (circleMap 0 1 t - 1)⁻¹) = unitCircleBoundaryPoleVelocity :=
    funext fun _ => mul_comm _ _
  rw [heq]
  exact h

end MathLibrary.ComplexAnalysis
