import MathLibrary.InformationTheory.GaussianHeatFlow.ScalarMixture.MixtureBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# de Bruijn's identity for actual finite Gaussian mixtures on the real line
-/

open scoped Topology MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

private theorem abs_mul_envelope_le {a b A B c x : ℝ} {k j : ℕ}
    (hA : 0 ≤ A) (ha : |a| ≤ A*(1+|x|)^k) (hb : |b| ≤ B*gaussianEnvelope j c x) :
    |a*b| ≤ (A*B)*gaussianEnvelope (k+j) c x := by
  rw [abs_mul]
  calc
    _ ≤ (A*(1+|x|)^k) * (B*gaussianEnvelope j c x) :=
      mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = _ := by unfold gaussianEnvelope; rw [pow_add]; ring

namespace RealGaussianMixture

variable {ι : Type*} [Fintype ι] (P : RealGaussianMixture ι)

private theorem exists_valid_time_window {t : ℝ} (ht : P.ValidAt t) :
    ∃ lower upper, lower < t ∧ t < upper ∧ P.ValidAt lower := by
  have hi (i : ι) : ∀ᶠ s in 𝓝 t, 0 < P.variance i + s := by
    have hc : ContinuousAt (fun s => P.variance i + s) t := by fun_prop
    exact hc.tendsto.eventually (Ioi_mem_nhds (ht i))
  have hn : ∀ᶠ s in 𝓝 t, P.ValidAt s := eventually_all.mpr hi
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨t-ε/2,t+ε/2,by linarith,by linarith,hBall ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, show t-ε/2-t = -(ε/2) by ring, abs_neg,
    abs_of_pos (by positivity : 0 < ε/2)]
  linarith

theorem measurable_density_log (t : ℝ) : Measurable (fun x => Real.log (P.density t x)) :=
  Real.measurable_log.comp (P.continuous_density t).measurable

theorem measurable_score {t : ℝ} (ht : P.ValidAt t) :
    Measurable (scalarScore (P.density t)) := by
  have h : scalarScore (P.density t) = fun x => P.derivative t x / P.density t x :=
    funext (P.score_eq_derivative_div_density ht)
  rw [h]
  exact (P.continuous_derivative t).measurable.div (P.continuous_density t).measurable

theorem integral_density {t : ℝ} (ht : P.ValidAt t) : (∫ x, P.density t x) = 1 := by
  have h := P.integral_law_eq_density ht (fun _ => 1)
  simpa only [integral_const, probReal_univ, one_smul, mul_one] using h.symm

private theorem abs_one_add_log_le {f C x : ℝ}
    (h : |Real.log f| ≤ C*(1+|x|)^2) : |1+Real.log f| ≤ (C+1)*(1+|x|)^2 := by
  have hr : (1 : ℝ) ≤ (1+|x|)^2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  calc
    _ ≤ |(1 : ℝ)| + |Real.log f| := abs_add_le _ _
    _ = 1 + |Real.log f| := by rw [abs_one]
    _ ≤ (1+|x|)^2 + C*(1+|x|)^2 := add_le_add hr h
    _ = _ := by ring

private theorem entropy_integrand_measurable (t : ℝ) :
    Measurable (fun x => P.density t x * Real.log (P.density t x)) :=
  (P.continuous_density t).measurable.mul (P.measurable_density_log t)

theorem density_and_derivatives_integrable {t : ℝ} (ht : P.ValidAt t) :
    Integrable (P.density t) ∧ Integrable (P.derivative t) ∧ Integrable (P.secondDerivative t) := by
  obtain ⟨_,_,C,c,_,_,hC,hc,hb⟩ := P.compact_time_bounds t t ht le_rfl
  have h (x : ℝ) := hb t ⟨le_rfl,le_rfl⟩ x
  refine ⟨((gaussianEnvelope_integrable 0 hc).const_mul C).mono'
    (P.continuous_density t).aestronglyMeasurable (.of_forall fun x => ?_),
    ((gaussianEnvelope_integrable 1 hc).const_mul C).mono'
      (P.continuous_derivative t).aestronglyMeasurable (.of_forall fun x => ?_),
    ((gaussianEnvelope_integrable 2 hc).const_mul C).mono'
      (P.continuous_secondDerivative t).aestronglyMeasurable (.of_forall fun x => ?_)⟩
  · simpa only [Real.norm_eq_abs, abs_of_pos (P.density_pos ht x)] using (h x).2.1
  · simpa only [Real.norm_eq_abs] using (h x).2.2.2.2.1
  · simpa only [Real.norm_eq_abs] using (h x).2.2.2.2.2

theorem entropy_integrand_integrable {t : ℝ} (ht : P.ValidAt t) :
    Integrable (fun x => P.density t x * Real.log (P.density t x)) := by
  obtain ⟨_,_,C,c,_,_,hC,hc,hb⟩ := P.compact_time_bounds t t ht le_rfl
  refine ((gaussianEnvelope_integrable 2 hc).const_mul (C*C)).mono'
    (P.entropy_integrand_measurable t).aestronglyMeasurable (.of_forall fun x => ?_)
  obtain ⟨_,hd,hl,_,_,_⟩ := hb t ⟨le_rfl,le_rfl⟩ x
  rw [Real.norm_eq_abs, mul_comm]
  have h := abs_mul_envelope_le (a := Real.log (P.density t x)) (b := P.density t x)
    (zero_le_one.trans hC) hl (show |P.density t x| ≤ C * gaussianEnvelope 0 c x by
      rwa [abs_of_pos (P.density_pos ht x)])
  simpa only [add_zero] using h

theorem fisher_integrand_integrable {t : ℝ} (ht : P.ValidAt t) :
    Integrable (fun x => P.density t x * (scalarScore (P.density t) x)^2) := by
  obtain ⟨_,_,C,c,_,_,hC,hc,hb⟩ := P.compact_time_bounds t t ht le_rfl
  have hm : Measurable (fun x => P.density t x * (scalarScore (P.density t) x)^2) :=
    (P.continuous_density t).measurable.mul ((P.measurable_score ht).pow_const _)
  refine ((gaussianEnvelope_integrable 2 hc).const_mul (C^2*C)).mono'
    hm.aestronglyMeasurable (.of_forall fun x => ?_)
  obtain ⟨_,hd,_,hs,_,_⟩ := hb t ⟨le_rfl,le_rfl⟩ x
  have hsq := pow_le_pow_left₀ (abs_nonneg (scalarScore (P.density t) x)) hs 2
  rw [sq_abs, mul_pow] at hsq
  rw [Real.norm_eq_abs, mul_comm]
  have h := abs_mul_envelope_le (a := (scalarScore (P.density t) x)^2) (b := P.density t x)
    (sq_nonneg C) (show |(scalarScore (P.density t) x)^2| ≤ C^2*(1+|x|)^2 by simpa only [abs_sq] using hsq)
    (show |P.density t x| ≤ C*gaussianEnvelope 0 c x by rwa [abs_of_pos (P.density_pos ht x)])
  simpa only [add_zero] using h

private theorem entropy_integrand_hasDerivAt {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    HasDerivAt (fun s => P.density s x * Real.log (P.density s x))
      (((1 + Real.log (P.density t x)) * P.secondDerivative t x)/2) t := by
  have hD := P.density_hasDerivAt_time ht x
  have hLog := hD.log (P.density_pos ht x).ne'
  convert hD.mul hLog using 1
  field_simp [(P.density_pos ht x).ne']
  ring

theorem integral_entropy_derivative_by_parts {t : ℝ} (ht : P.ValidAt t) :
    (∫ x, (1 + Real.log (P.density t x)) * P.secondDerivative t x) =
      -scalarFisher (P.density t) := by
  let u (x : ℝ) := 1 + Real.log (P.density t x)
  let v := P.derivative t
  let u' := scalarScore (P.density t)
  let v' := P.secondDerivative t
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    change HasDerivAt u (scalarScore (P.density t) x) x
    rw [P.score_eq_derivative_div_density ht]
    exact (P.density_log_hasDerivAt ht x).const_add 1
  have hv (x : ℝ) : HasDerivAt v (v' x) x := P.derivative_hasDerivAt ht x
  have hu_meas : Measurable u := (P.measurable_density_log t).const_add 1
  obtain ⟨_,_,C,c,_,_,hC,hc,hb⟩ := P.compact_time_bounds t t ht le_rfl
  have hi {k : ℕ} (g : ℝ → ℝ) (hg : Measurable g)
      (h : ∀ x, |g x| ≤ C*gaussianEnvelope k c x) :
      Integrable (fun x => u x * g x) := by
    refine ((gaussianEnvelope_integrable (2+k) hc).const_mul ((C+1)*C)).mono'
      (hu_meas.mul hg).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_envelope_le (by linarith) (abs_one_add_log_le (hb t ⟨le_rfl,le_rfl⟩ x).2.2.1) (h x)
  have hv_int := hi v (P.continuous_derivative t).measurable
    (fun x => (hb t ⟨le_rfl,le_rfl⟩ x).2.2.2.2.1)
  have hv'_int := hi v' (P.continuous_secondDerivative t).measurable
    (fun x => (hb t ⟨le_rfl,le_rfl⟩ x).2.2.2.2.2)
  have hF (x : ℝ) : u' x * v x = P.density t x * (u' x)^2 := by
    have he : v x = P.density t x * u' x := by
      unfold u'
      rw [P.score_eq_derivative_div_density ht, mul_div_cancel₀ _ (P.density_pos ht x).ne']
    rw [show u' x * v x = u' x * (P.density t x * u' x) from congrArg (u' x * ·) he]
    ring
  have hF_int : Integrable (fun x => u' x * v x) :=
    (P.fisher_integrand_integrable ht).congr (.of_forall fun x => (hF x).symm)
  have hParts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := v) (u' := u') (v' := v')
    (fun x _ => hu x) (fun x _ => hv x) hv'_int hF_int hv_int
  change (∫ x, u x * v' x) = _
  rw [hParts, integral_congr_ae (.of_forall hF)]
  rfl

theorem entropy_hasDerivAt {t : ℝ} (ht : P.ValidAt t) :
    HasDerivAt (fun s => densityEntropy (P.density s)) (scalarFisher (P.density t)/2) t := by
  obtain ⟨l,u,hl,hu,hL⟩ := P.exists_valid_time_window ht
  obtain ⟨_,_,C,c,_,_,hC,hc,hB⟩ := P.compact_time_bounds l u hL (hl.le.trans hu.le)
  let F (s x : ℝ) := P.density s x * Real.log (P.density s x)
  let F' (s x : ℝ) := ((1 + Real.log (P.density s x)) * P.secondDerivative s x)/2
  let bound (x : ℝ) := (((C+1)*C)/2) * gaussianEnvelope 4 c x
  have hValid (s : ℝ) (hs : s ∈ Icc l u) : P.ValidAt s :=
    fun i => (hL i).trans_le (add_le_add le_rfl hs.1)
  have hMeas (s : ℝ) : AEStronglyMeasurable (F s) := (P.entropy_integrand_measurable s).aestronglyMeasurable
  have hDiffMeas : AEStronglyMeasurable (F' t) := by
    have hm := (P.measurable_density_log t).const_add 1
    exact ((hm.mul (P.continuous_secondDerivative t).measurable).div_const _).aestronglyMeasurable
  have hBound : ∀ x, ∀ s ∈ Icc l u, ‖F' s x‖ ≤ bound x := by
    intro x s hs
    obtain ⟨_,_,hlog,_,_,h₂⟩ := hB s hs x
    have h := abs_mul_envelope_le (a := 1+Real.log (P.density s x)) (b := P.secondDerivative s x)
      (by linarith) (abs_one_add_log_le hlog) h₂
    change ‖((1 + Real.log (P.density s x)) * P.secondDerivative s x)/2‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by unfold bound; ring)
  have hBoundInt : Integrable bound := (gaussianEnvelope_integrable 4 hc).const_mul _
  obtain ⟨_, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hl hu)
    (.of_forall hMeas) (P.entropy_integrand_integrable ht) hDiffMeas
    (.of_forall hBound) hBoundInt
    (.of_forall fun x s hs => P.entropy_integrand_hasDerivAt (hValid s hs) x)
  have hEq : (∫ x, F' t x) = -scalarFisher (P.density t)/2 := by
    rw [show (∫ x, F' t x) =
      (∫ x, (1 + Real.log (P.density t x)) * P.secondDerivative t x)/2 from integral_div _ _,
      P.integral_entropy_derivative_by_parts ht]
  change HasDerivAt (fun s => -(∫ x, F s x)) _ t
  have hNeg := hD.neg
  rw [hEq] at hNeg
  simpa only [neg_div, neg_neg] using hNeg

/-- Math Workspace anchor: #h-43a316c103400194

de Bruijn's identity in dimension one, for arbitrary positive finite
mixture weights, means, and nonzero variances, including the right
derivative at time zero. -/
theorem scalar_mixture_de_bruijn (t : ℝ) (ht : 0 ≤ t) :
    scalarHeatLaw (P.law 0) t =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (P.density t x)) ∧
    HasDerivWithinAt (fun s => densityEntropy (P.density s))
      (scalarFisher (P.density t)/2) (Ici 0) t :=
  ⟨(P.law_heat t ht).trans (P.law_withDensity (P.validAt_of_nonneg ht)),
    (P.entropy_hasDerivAt (P.validAt_of_nonneg ht)).hasDerivWithinAt⟩

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
