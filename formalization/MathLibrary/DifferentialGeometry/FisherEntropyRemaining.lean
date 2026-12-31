import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace MathLibrary.DifferentialGeometry.FisherEntropyRemaining
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The actual time-dependent numerical upper envelope in (49.6),
with the prescribed I(0)=8 and K=2. -/
def envelope (t : ℝ) : ℝ := 8 * Real.exp (-4*t)

theorem envelope_integrable (a : ℝ) : IntegrableOn envelope (Ioi a) := by
  exact (integrableOn_exp_mul_Ioi (a:=(-4:ℝ)) (by norm_num) a).const_mul 8

theorem envelope_integral (a : ℝ) :
    (∫ t in Ioi a,envelope t)=2*Real.exp (-4*a) := by
  unfold envelope
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-4:ℝ)<0)]
  ring

/-- Only (49.6) is used here, as prescribed by the source exercise.
It is a previously established heat-flow estimate, not a conclusion
about an unidentified abstract Riemannian operator. -/
theorem info_bound (I : ℝ→ℝ) (h0 : I 0=8)
    (hdecay : ∀ t≥0,I t≤I 0*Real.exp (-2*(2:ℝ)*t))
    {t : ℝ} (ht : 0≤t) : I t≤envelope t := by
  have H := hdecay t ht
  rw [h0] at H
  norm_num at H
  simpa only [envelope,neg_mul] using H

theorem info_integrable (I : ℝ→ℝ) (h0 : I 0=8)
    (hdecay : ∀ t≥0,I t≤I 0*Real.exp (-2*(2:ℝ)*t))
    (hnonneg : ∀ t≥0,0≤I t)
    (hI : AEStronglyMeasurable I (volume.restrict (Ioi (1:ℝ)))) :
    IntegrableOn I (Ioi 1) := by
  apply (envelope_integrable 1).mono_nonneg hI
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnonneg t (by linarith [mem_Ioi.mp ht])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact info_bound I h0 hdecay (by linarith [mem_Ioi.mp ht])

/-- The actual Lebesgue integral over the unbounded future interval,
not a bound on a finite or unspecified cumulative quantity. -/
theorem integrated_bound (I : ℝ→ℝ) (h0 : I 0=8)
    (hdecay : ∀ t≥0,I t≤I 0*Real.exp (-2*(2:ℝ)*t))
    (hnonneg : ∀ t≥0,0≤I t)
    (hI : AEStronglyMeasurable I (volume.restrict (Ioi (1:ℝ)))) :
    (∫ t in Ioi 1,I t)≤2*Real.exp (-4) := by
  have H := setIntegral_mono_on (info_integrable I h0 hdecay hnonneg hI)
    (envelope_integrable 1) measurableSet_Ioi
    (fun t ht=>info_bound I h0 hdecay (by linarith [mem_Ioi.mp ht]))
  rw [envelope_integral] at H
  simpa using H

/-- The source's genuine differential identity E'=-I, together with
integrability of I, proves existence of the future entropy limit and
identifies the full remaining entropy decrease exactly. No identity
between the remainder and its time integral is assumed. -/
theorem entropy_drop (E I : ℝ→ℝ)
    (hderiv : ∀ t≥1,HasDerivAt E (-I t) t)
    (hI : IntegrableOn I (Ioi 1)) :
    Tendsto E atTop (𝓝 (limUnder atTop E)) ∧
    E 1-limUnder atTop E=(∫ t in Ioi 1,I t) := by
  have hneg : IntegrableOn (fun t=>-I t) (Ioi 1) := hI.neg
  have Hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t (ht : t∈Ioi (1:ℝ))=>hderiv t (mem_Ioi.mp ht).le) hneg
  refine ⟨Hlim,?_⟩
  have H := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t∈Ici (1:ℝ))=>hderiv t ht) hneg Hlim
  rw [integral_neg] at H
  linarith

/-- Math Workspace anchor: h-f5b27d75cc6e83c2
Exact exercise 49.1. E and I are the real-valued time traces of the
entropy and Fisher information (49.2). Their derivative relation
(49.3) and decay (49.6) are the expressly prescribed previous results;
the original numeric bounds and the exact tail integral follow. -/
theorem original_exercise (E I : ℝ→ℝ) (h0 : I 0=8)
    (hdecay : ∀ t≥0,I t≤I 0*Real.exp (-2*(2:ℝ)*t))
    (hnonneg : ∀ t≥0,0≤I t)
    (hI : AEStronglyMeasurable I (volume.restrict (Ioi (1:ℝ))))
    (hderiv : ∀ t≥1,HasDerivAt E (-I t) t) :
    I 1≤8*Real.exp (-4) ∧
    IntegrableOn I (Ioi 1) ∧
    Tendsto E atTop (𝓝 (limUnder atTop E)) ∧
    E 1-limUnder atTop E=(∫ t in Ioi 1,I t) ∧
    (∫ t in Ioi 1,I t)≤2*Real.exp (-4) := by
  have H1 := info_bound I h0 hdecay (t:=1) (by norm_num)
  have HF := info_integrable I h0 hdecay hnonneg hI
  have HE := entropy_drop E I hderiv HF
  refine ⟨?_,HF,HE.1,HE.2,integrated_bound I h0 hdecay hnonneg hI⟩
  simpa [envelope] using H1

/-- At the equilibrium established in §49.3 this is also precisely
the residual value of the relative entropy from t=1. -/
theorem equilibrium_bound (E I : ℝ→ℝ) (h0 : I 0=8)
    (hdecay : ∀ t≥0,I t≤I 0*Real.exp (-2*(2:ℝ)*t))
    (hnonneg : ∀ t≥0,0≤I t)
    (hI : AEStronglyMeasurable I (volume.restrict (Ioi (1:ℝ))))
    (hderiv : ∀ t≥1,HasDerivAt E (-I t) t)
    (hzero : Tendsto E atTop (𝓝 0)) :
    E 1≤2*Real.exp (-4) := by
  have H := original_exercise E I h0 hdecay hnonneg hI hderiv
  have Hlim := tendsto_nhds_unique H.2.2.1 hzero
  have HH := H.2.2.2.1
  rw [Hlim,sub_zero] at HH
  rw [HH]
  exact H.2.2.2.2

end
end MathLibrary.DifferentialGeometry.FisherEntropyRemaining
