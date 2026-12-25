import MathLibrary.Probability.NormalLimits.CdfWeakEquivalence
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Uniform

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence

local notation "radius[" n "]" => ((n : ℝ)+1)

private theorem radius_pos (n : ℕ) : 0 < radius[n] := by positivity

/-- The uniform law on the symmetric interval. Index zero denotes radius one. -/
noncomputable def expandingUniform (n : ℕ) : ProbabilityMeasure ℝ := by
  refine ⟨ProbabilityTheory.cond (volume : Measure ℝ) (Ioo (-radius[n]) radius[n]),
    cond_isProbabilityMeasure_of_finite ?_ ?_⟩
  · rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [radius_pos n])).ne'
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top

private theorem integral_imaginary_scaled (r t : ℝ) (ht : t ≠ 0) :
    (∫ x in -r..r, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      ((2*Real.sin (t*r)/t : ℝ) : ℂ) := by
  let c := (t : ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hform : (fun x : ℝ => Complex.exp ((t : ℂ)*(x : ℂ)*Complex.I)) =
      fun x : ℝ => Complex.exp (c*(x : ℂ)) := by
    funext x
    simp only [c, mul_right_comm (t : ℂ) (x : ℂ) Complex.I]
  rw [hform, integral_exp_mul_complex hc]
  have hPos : c*(r : ℂ) = (↑(t*r) : ℂ)*Complex.I := by
    dsimp only [c]
    push_cast
    ring
  have hNeg : c*((-r : ℝ) : ℂ) = (↑(-(t*r)) : ℂ)*Complex.I := by
    dsimp only [c]
    push_cast
    ring
  rw [hPos, hNeg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg]
  dsimp only [c]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht, Complex.I_ne_zero]
  ring

/-- The characteristic function of the actual normalized Lebesgue restriction is sinc. -/
theorem expandingUniform_charFun (n : ℕ) (t : ℝ) :
    charFun (expandingUniform n : Measure ℝ) t = (Real.sinc (t*radius[n]) : ℂ) := by
  by_cases ht : t = 0
  · rw [ht, charFun_zero, zero_mul, Real.sinc_zero, probReal_univ]
  · let r := radius[n]
    have hr : 0 < r := radius_pos n
    have hr₂ : 0 < 2*r := by positivity
    have hLength : (volume : Measure ℝ) (Ioo (-r) r) = ENNReal.ofReal (2*r) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hNonzero : t*r ≠ 0 := mul_ne_zero ht hr.ne'
    change charFun (ProbabilityTheory.cond (volume : Measure ℝ) (Ioo (-r) r)) t =
      (Real.sinc (t*r) : ℂ)
    rw [charFun_apply_real, ProbabilityTheory.cond, hLength, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hr₂.le, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (show -r ≤ r by linarith), integral_imaginary_scaled r t ht,
      Real.sinc_of_ne_zero hNonzero]
    change (↑((2*r)⁻¹) : ℂ) * ↑(2*Real.sin (t*r)/t : ℝ) = _
    rw [← Complex.ofReal_mul, Complex.ofReal_inj]
    field_simp [ht, hr.ne']

/-- Away from zero, the characteristic function tends to zero by an inverse-radius bound. -/
theorem expandingUniform_pointwise_limit (t : ℝ) :
    Tendsto (fun n => charFun (expandingUniform n : Measure ℝ) t) atTop
      (𝓝 (if t = 0 then 1 else 0)) := by
  by_cases ht : t = 0
  · subst t
    simp
  · rw [if_neg ht, tendsto_zero_iff_norm_tendsto_zero]
    have hMesh : Tendsto (fun n : ℕ => 1/radius[n]) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hBound : Tendsto (fun n : ℕ => (1/radius[n])/|t|) atTop (𝓝 0) := by
      simpa only [zero_div] using hMesh.div_const |t|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => norm_nonneg _) ?_
    intro n
    change ‖charFun (expandingUniform n : Measure ℝ) t‖ ≤ (1/radius[n])/|t|
    rw [expandingUniform_charFun, Complex.norm_real, Real.norm_eq_abs,
      Real.sinc_of_ne_zero (mul_ne_zero ht (radius_pos n).ne'), abs_div, abs_mul,
      abs_of_pos (radius_pos n), div_div, mul_comm radius[n] (|t|)]
    apply (div_le_div_iff_of_pos_right (mul_pos (abs_pos.mpr ht) (radius_pos n))).mpr
    exact Real.abs_sin_le_one _

private theorem strict_zero_spike_not_continuous :
    ¬ ContinuousAt (fun t : ℝ => if t = 0 then (1 : ℂ) else 0) 0 := by
  intro h
  have hMesh : Tendsto (fun n : ℕ => 1/radius[n]) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hComp := h.tendsto.comp hMesh
  have hRecip (n : ℕ) : 1 / radius[n] ≠ 0 := by positivity
  simp only [Function.comp_def, if_neg (hRecip _)] at hComp
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hComp)

/-- No real probability law can have the discontinuous characteristic limit of the expanding
uniform laws. No moment hypotheses are imposed on the hypothetical limit. -/
theorem expandingUniform_no_cdf_limit (law : ProbabilityMeasure ℝ) :
    ¬ CdfConverges expandingUniform atTop law := by
  intro h
  have hWeak := weak_of_cdfConverges h
  have hChar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hWeak
  have he : charFun (law : Measure ℝ) = (fun t => if t = 0 then 1 else 0) :=
    funext fun t => tendsto_nhds_unique (hChar t) (expandingUniform_pointwise_limit t)
  have hCon : ContinuousAt (charFun (law : Measure ℝ)) 0 := by fun_prop
  rw [he] at hCon
  exact strict_zero_spike_not_continuous hCon

end MathLibrary.Probability.NormalLimits
