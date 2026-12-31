import MathLibrary.OpticalCoherence.UniformLineSpatialCoherence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.Variance

/-!
# Short-baseline visibility and source variance

The independent copy lives on the product probability space. A sinc form of
the cosine difference quotient extends it across zero and gives the same
second-moment dominating function as in the book.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ProbabilityTheory Topology

noncomputable section

namespace MathLibrary.OpticalCoherence

def spatialSourceDifference (w : ℝ × ℝ) : ℝ := w.1 - w.2

private theorem spatial_phase_charFun (ν : Measure ℝ) (q : ℝ) :
    (∫ s, phase (q * s) ∂ν) = charFun ν q := by
  simp only [charFun_apply_real, phase, Complex.ofReal_mul]

private theorem spatial_difference_phase (q : ℝ) (w : ℝ × ℝ) :
    phase (q * spatialSourceDifference w) = phase (q * w.1) * phase (-q * w.2) := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  unfold spatialSourceDifference
  push_cast
  ring

theorem spatialSourceDifference_characteristic (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) :
    (∫ w, phase (q * spatialSourceDifference w) ∂ν.prod ν) = (‖charFun ν q‖ ^ 2 : ℝ) := by
  simp_rw [spatial_difference_phase q]
  calc
    _ = (∫ s, phase (q * s) ∂ν) * (∫ s, phase (-q * s) ∂ν) :=
      integral_prod_mul (fun s => phase (q * s)) (fun s => phase (-q * s))
    _ = _ := by
      rw [spatial_phase_charFun, spatial_phase_charFun, charFun_neg, Complex.mul_conj', Complex.ofReal_pow]

theorem spatialSourceDifference_cosine (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) :
    (∫ w, Real.cos (q * spatialSourceDifference w) ∂ν.prod ν) = ‖charFun ν q‖ ^ 2 := by
  have hc : Continuous (fun w => phase (q * spatialSourceDifference w)) := by
    unfold phase spatialSourceDifference
    fun_prop
  have hi : Integrable (fun w => phase (q * spatialSourceDifference w)) (ν.prod ν) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun w => (norm_phase _).le)
  have hr : (∫ w, (phase (q * spatialSourceDifference w)).re ∂ν.prod ν) =
      (∫ w, phase (q * spatialSourceDifference w) ∂ν.prod ν).re := integral_re hi
  calc
    _ = (∫ w, phase (q * spatialSourceDifference w) ∂ν.prod ν).re := by
      simpa only [phase, Complex.exp_ofReal_mul_I_re] using hr
    _ = _ := congrArg Complex.re (spatialSourceDifference_characteristic ν q)

private theorem spatialProd_fst_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (ν.prod ν) ν :=
  ⟨measurable_fst, by simp⟩

private theorem spatialProd_snd_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (ν.prod ν) ν :=
  ⟨measurable_snd, by simp⟩

theorem spatialSourceDifference_memLp (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp (id : ℝ → ℝ) 2 ν) : MemLp spatialSourceDifference 2 (ν.prod ν) := by
  exact (hν.comp_measurePreserving (spatialProd_fst_preserving ν)).sub
    (hν.comp_measurePreserving (spatialProd_snd_preserving ν))

theorem spatialSourceDifference_second_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp (id : ℝ → ℝ) 2 ν) :
    (∫ w, spatialSourceDifference w ^ 2 ∂ν.prod ν) = 2 * Var[id; ν] := by
  have hF : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (ν.prod ν) :=
    hν.comp_measurePreserving (spatialProd_fst_preserving ν)
  have hS : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (ν.prod ν) :=
    hν.comp_measurePreserving (spatialProd_snd_preserving ν)
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (ν.prod ν) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hmean : (∫ w, spatialSourceDifference w ∂ν.prod ν) = 0 := by
    have hfInt : (∫ w : ℝ × ℝ, w.1 ∂ν.prod ν) = ∫ s : ℝ, s ∂ν := by
      simpa using integral_fun_fst (μ := ν) (ν := ν) (fun s : ℝ => s)
    have hsInt : (∫ w : ℝ × ℝ, w.2 ∂ν.prod ν) = ∫ s : ℝ, s ∂ν := by
      simpa using integral_fun_snd (μ := ν) (ν := ν) (fun s : ℝ => s)
    calc
      _ = (∫ w : ℝ × ℝ, w.1 ∂ν.prod ν) - ∫ w : ℝ × ℝ, w.2 ∂ν.prod ν :=
        integral_sub (hF.integrable (by norm_num)) (hS.integrable (by norm_num))
      _ = _ := by rw [hfInt, hsInt, sub_self]
  have hfv : Var[Prod.fst; ν.prod ν] = Var[id; ν] :=
    (spatialProd_fst_preserving ν).variance_fun_comp measurable_id.aemeasurable
  have hsv : Var[Prod.snd; ν.prod ν] = Var[id; ν] :=
    (spatialProd_snd_preserving ν).variance_fun_comp measurable_id.aemeasurable
  have hv : Var[spatialSourceDifference; ν.prod ν] = 2 * Var[id; ν] := by
    have hsub : Var[spatialSourceDifference; ν.prod ν] =
        Var[Prod.fst; ν.prod ν] - 2 * cov[Prod.fst, Prod.snd; ν.prod ν] + Var[Prod.snd; ν.prod ν] :=
      variance_fun_sub hF hS
    rw [hsub, hindep.covariance_eq_zero hF hS, hfv, hsv]
    ring
  rwa [variance_of_integral_eq_zero (spatialSourceDifference_memLp ν hν).aemeasurable hmean] at hv

/-- The continuously extended cosine difference quotient used for dominated convergence. -/
def spatialCosineQuotient (q d : ℝ) : ℝ := (d ^ 2 / 2) * Real.sinc (q * d / 2) ^ 2

theorem spatialCosineQuotient_eq {q : ℝ} (hq : q ≠ 0) (d : ℝ) :
    spatialCosineQuotient q d = (1 - Real.cos (q * d)) / q ^ 2 := by
  by_cases hd : d = 0
  · simp [hd, spatialCosineQuotient]
  · have hs : q * d / 2 ≠ 0 := div_ne_zero (mul_ne_zero hq hd) (by norm_num)
    have hcos : 1 - Real.cos (q * d) = 2 * Real.sin (q * d / 2) ^ 2 := by
      have h := Real.cos_two_mul (q * d / 2)
      rw [show 2 * (q * d / 2) = q * d by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (q * d / 2)]
    rw [spatialCosineQuotient, Real.sinc_of_ne_zero hs, hcos]
    field_simp

theorem spatialCosineQuotient_bounds (q d : ℝ) :
    0 ≤ spatialCosineQuotient q d ∧ spatialCosineQuotient q d ≤ d ^ 2 / 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (q * d / 2)) 2
  rw [sq_abs, one_pow] at h
  exact ⟨by unfold spatialCosineQuotient; positivity, mul_le_of_le_one_right (by positivity) h⟩

theorem spatialCosineQuotient_tendsto (d : ℝ) :
    Tendsto (fun q => spatialCosineQuotient q d) (𝓝 0) (𝓝 (d ^ 2 / 2)) := by
  have hc : Continuous (fun q => spatialCosineQuotient q d) := by
    unfold spatialCosineQuotient
    fun_prop
  have h := hc.continuousAt (x := (0 : ℝ)).tendsto
  simpa [spatialCosineQuotient] using h

theorem spatialCosineQuotient_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {q : ℝ} (hq : q ≠ 0) :
    (∫ w, spatialCosineQuotient q (spatialSourceDifference w) ∂ν.prod ν) =
      (1 - ‖charFun ν q‖ ^ 2) / q ^ 2 := by
  have hc : Continuous (fun w => Real.cos (q * spatialSourceDifference w)) := by
    unfold spatialSourceDifference
    fun_prop
  have hi : Integrable (fun w => Real.cos (q * spatialSourceDifference w)) (ν.prod ν) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  simp_rw [spatialCosineQuotient_eq hq]
  rw [integral_div, integral_sub (integrable_const _) hi, spatialSourceDifference_cosine]
  simp

theorem spatialVisibility_sq_short_baseline_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp (id : ℝ → ℝ) 2 ν) :
    Tendsto (fun q => (1 - ‖charFun ν q‖ ^ 2) / q ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (Var[id; ν])) := by
  have hbound : Integrable (fun w => spatialSourceDifference w ^ 2 / 2) (ν.prod ν) :=
    (spatialSourceDifference_memLp ν hν).integrable_sq.div_const _
  have hmeas (q : ℝ) : AEStronglyMeasurable (fun w => spatialCosineQuotient q (spatialSourceDifference w))
      (ν.prod ν) := by
    apply Continuous.aestronglyMeasurable
    unfold spatialCosineQuotient spatialSourceDifference
    fun_prop
  have hlim : Tendsto (fun q => ∫ w, spatialCosineQuotient q (spatialSourceDifference w) ∂ν.prod ν)
      (𝓝 (0 : ℝ)) (𝓝 (∫ w, spatialSourceDifference w ^ 2 / 2 ∂ν.prod ν)) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
      (Eventually.of_forall fun q => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (spatialCosineQuotient_bounds q _).1]
        exact (spatialCosineQuotient_bounds q _).2)
      hbound (Eventually.of_forall fun w => spatialCosineQuotient_tendsto (spatialSourceDifference w))
  rw [integral_div, spatialSourceDifference_second_moment ν hν, mul_div_cancel_left₀ _ two_ne_zero] at hlim
  refine (hlim.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with q hq
  exact spatialCosineQuotient_integral ν hq

/-- Exercise 3.5: short-baseline loss of visibility has the variance coefficient.

Math Workspace anchor: h-f025dce8af5e44f1
-/
theorem spatialVisibility_short_baseline_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp (id : ℝ → ℝ) 2 ν) :
    Tendsto (fun q => (1 - ‖charFun ν q‖) / q ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (Var[id; ν] / 2)) := by
  have hchar : Tendsto (fun q => ‖charFun ν q‖) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (continuous_charFun (μ := ν)).norm.continuousAt (x := (0 : ℝ)).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun q => 1 + ‖charFun ν q‖) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    simpa only [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hchar
  refine ((spatialVisibility_sq_short_baseline_limit ν hν).div hden two_ne_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with q hq
  have hq' : q ≠ 0 := hq
  have hd : 0 < 1 + ‖charFun ν q‖ := by positivity
  change ((1 - ‖charFun ν q‖ ^ 2) / q ^ 2) / (1 + ‖charFun ν q‖) = (1 - ‖charFun ν q‖) / q ^ 2
  field_simp [hq', hd.ne']
  ring

theorem spatialVisibility_short_baseline_limit_of_random_source {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : MemLp S 2 μ) :
    Tendsto (fun q => (1 - ‖charFun (μ.map S) q‖) / q ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (Var[S; μ] / 2)) := by
  letI := Measure.isProbabilityMeasure_map hS.aemeasurable
  have hν : MemLp (id : ℝ → ℝ) 2 (μ.map S) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hS.aemeasurable).2 hS
  have h := spatialVisibility_short_baseline_limit (μ.map S) hν
  rwa [variance_map measurable_id.aemeasurable hS.aemeasurable] at h

/-- At zero variance, the characteristic function is the unit phase of the mean.

Math Workspace anchor: h-67ec49ce1da7f35f
-/
theorem spatialCharFun_eq_phase_of_variance_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp (id : ℝ → ℝ) 2 ν) (hvar : Var[id; ν] = 0) (q : ℝ) :
    charFun ν q = phase (q * ∫ s, s ∂ν) := by
  have ha := ae_eq_integral_of_variance_eq_zero hν hvar
  rw [← spatial_phase_charFun]
  calc
    _ = ∫ _ : ℝ, phase (q * ∫ s, s ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with s hs
      change s = (∫ t, t ∂ν) at hs
      rw [hs]
    _ = _ := by simp

theorem spatialVisibility_eq_one_of_variance_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp (id : ℝ → ℝ) 2 ν) (hvar : Var[id; ν] = 0)
    (wavelength b : ℝ) {z : ℝ} (hz : 0 < z) :
    ‖symmetricParaxialDegree ν wavelength z b‖ = 1 := by
  rw [symmetricParaxialDegree_eq_charFun _ _ _ hz, spatialCharFun_eq_phase_of_variance_zero ν hν hvar, norm_phase]

end MathLibrary.OpticalCoherence
