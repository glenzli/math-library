import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators

noncomputable section

private theorem entire_nonzero_eventually_punctured {g : ℂ→ℂ}
    (hg : Differentiable ℂ g) (hgn : g≠0) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, g z≠0 := by
  by_contra hh
  have he : EqOn g 0 univ :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ a) (by simpa only [Filter.Frequently,not_not] using hh)
  exact hgn (funext fun z => he (mem_univ z))

private theorem local_equal_order_factor {f g : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hgn : g≠0)
    (horder : ∀ z, analyticOrderAt f z=analyticOrderAt g z) (a : ℂ) :
    ∃ w : ℂ→ℂ, AnalyticAt ℂ w a ∧ w a≠0 ∧ ∀ᶠ z in 𝓝 a, f z=g z*w z := by
  have hga := (hg.differentiableOn.analyticOnNhd isOpen_univ) a (mem_univ a)
  have hfa := (hf.differentiableOn.analyticOnNhd isOpen_univ) a (mem_univ a)
  have hfinite : analyticOrderAt g a ≠ ⊤ := by
    intro ht
    have he := (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ a) (analyticOrderAt_eq_top.mp ht)
    exact hgn (funext fun z => he (mem_univ z))
  let n := analyticOrderNatAt g a
  have hn : analyticOrderAt g a=(n:ℕ∞) := (Nat.cast_analyticOrderNatAt hfinite).symm
  obtain ⟨u,hu,hun,heU⟩ := (hfa.analyticOrderAt_eq_natCast).mp ((horder a).trans hn)
  obtain ⟨v,hv,hvn,heV⟩ := (hga.analyticOrderAt_eq_natCast).mp hn
  refine ⟨fun z => u z/v z,hu.div hv hvn,div_ne_zero hun hvn,?_⟩
  filter_upwards [heU,heV,hv.continuousAt.eventually_ne hvn] with z h1 h2 h3
  rw [h1,h2,smul_eq_mul,smul_eq_mul]
  field_simp

/-- Math Workspace anchor: h-5ea8426595615257 -/
theorem equalOrderEntireQuotient {f g : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hgn : g≠0)
    (horder : ∀ z, analyticOrderAt f z=analyticOrderAt g z) :
    ∃ Q : ℂ→ℂ, Differentiable ℂ Q ∧ (∀ z, Q z≠0) ∧
      (∀ z, f z=g z*Q z) ∧ (∀ z, g z≠0 → Q z=f z/g z) := by
  choose H hA hne he using local_equal_order_factor hf hg hgn horder
  let Q : ℂ→ℂ := fun z => H z z
  have hglob : ∀ z, f z=g z*Q z := by
    intro z
    exact (show f =ᶠ[𝓝 z] (fun w => g w*H z w) from he z).eq_of_nhds
  have hQlocal : ∀ a, Q =ᶠ[𝓝 a] H a := by
    intro a
    filter_upwards [(he a).eventually_nhds,(hA a).eventually_analyticAt] with z hz ha
    have hE : H z =ᶠ[𝓝[≠] z] H a := by
      filter_upwards [(he z).filter_mono nhdsWithin_le_nhds,
        hz.filter_mono nhdsWithin_le_nhds,entire_nonzero_eventually_punctured hg hgn z] with w h1 h2 h3
      exact mul_left_cancel₀ h3 (h1.symm.trans h2)
    exact tendsto_nhds_unique
      (((hA z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hE)
      (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hd : Differentiable ℂ Q := fun a => ((hA a).congr (hQlocal a).symm).differentiableAt
  refine ⟨Q,hd,hne,hglob,?_⟩
  intro z hz
  apply (eq_div_iff hz).mpr
  rw [mul_comm]
  exact (hglob z).symm

/-- Math Workspace anchor: h-5ea8426595615257 -/
theorem normalized_entire_bounded_quotient {f g : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (horder : ∀ z, analyticOrderAt f z=analyticOrderAt g z)
    (hf1 : f 1=1) (hg1 : g 1=1)
    (hb : ∃ B : ℝ, ∀ z, g z≠0 → ‖f z/g z‖≤B) :
    f=g := by
  have hgn : g≠0 := by intro h; have he := congrFun h 1; simp [hg1] at he
  obtain ⟨Q,hQ,hne,hF,hQeq⟩ := equalOrderEntireQuotient hf hg hgn horder
  obtain ⟨B,hB⟩ := hb
  have hbound : ∀ z, ‖Q z‖≤B := by
    intro z
    apply le_of_tendsto ((hQ.continuous.continuousAt (x:=z)).tendsto.norm.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    filter_upwards [entire_nonzero_eventually_punctured hg hgn z] with w hw
    rw [hQeq w hw]
    exact hB w hw
  have hconst : ∀ z, Q z=Q 1 := fun z => hQ.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨B,by rintro _ ⟨w,rfl⟩; exact hbound w⟩) z 1
  have hQ1 : Q 1=1 := by
    rw [hQeq 1 (by rw [hg1]; exact one_ne_zero),hf1,hg1,div_one]
  exact funext fun z => by rw [hF z,hconst z,hQ1,mul_one]

/-- Math Workspace anchor: h-5ea8426595615257 -/
def normalizedEntireCounterexample (z : ℂ) : ℂ :=
  z*Complex.exp (z*(z-1))

/-- Math Workspace anchor: h-5ea8426595615257 -/
theorem normalizedEntireCounterexample_properties :
    Differentiable ℂ normalizedEntireCounterexample ∧
    (∀ z, analyticOrderAt normalizedEntireCounterexample z=analyticOrderAt (id : ℂ→ℂ) z) ∧
    analyticOrderAt normalizedEntireCounterexample 0=1 ∧
    deriv normalizedEntireCounterexample 0=1 ∧ normalizedEntireCounterexample 1=1 ∧
    normalizedEntireCounterexample 2=2*Complex.exp 2 ∧
    normalizedEntireCounterexample ≠ id := by
  have hD : Differentiable ℂ normalizedEntireCounterexample := by
    unfold normalizedEntireCounterexample; fun_prop
  have he : ∀ z, analyticOrderAt normalizedEntireCounterexample z=analyticOrderAt (id : ℂ→ℂ) z := by
    intro z
    have hA : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w*(w-1))) z := by fun_prop
    change analyticOrderAt ((id : ℂ→ℂ)*(fun w => Complex.exp (w*(w-1)))) z=_
    rw [analyticOrderAt_mul analyticAt_id hA,hA.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _),add_zero]
  have h0 : analyticOrderAt normalizedEntireCounterexample 0=1 := by rw [he,analyticOrderAt_id]
  have h1 : deriv normalizedEntireCounterexample 0=1 := by
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w*(w-1))) 0 := by fun_prop
    have hd := (hasDerivAt_id (0:ℂ)).mul hdiff.hasDerivAt
    simpa [normalizedEntireCounterexample] using hd.deriv
  have h2 : normalizedEntireCounterexample 2=2*Complex.exp 2 := by norm_num [normalizedEntireCounterexample]
  refine ⟨hD,he,h0,h1,by simp [normalizedEntireCounterexample],h2,?_⟩
  intro hh
  have h := congrFun hh (2:ℂ)
  rw [h2] at h
  have hexp : Complex.exp 2=1 := mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) (by simpa using h)
  have hreal : Real.exp 2=1 := by
    change Complex.exp ((2:ℝ):ℂ)=1 at hexp
    rw [← Complex.ofReal_exp] at hexp
    exact_mod_cast hexp
  exact (ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2))) hreal

/-- Math Workspace anchor: h-5ea8426595615257 -/
theorem normalized_entire_counterexample_exists :
    ∃ f g : ℂ→ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      (∀ z, analyticOrderAt f z=analyticOrderAt g z) ∧
      analyticOrderAt f 0=1 ∧ analyticOrderAt g 0=1 ∧
      deriv f 0=1 ∧ deriv g 0=1 ∧ f 1=1 ∧ g 1=1 ∧ f≠g := by
  obtain ⟨hD,hord,h0,hd,h1,h2,hne⟩ := normalizedEntireCounterexample_properties
  exact ⟨id,normalizedEntireCounterexample,differentiable_id,hD,
    fun z => (hord z).symm,analyticOrderAt_id,h0,by simp,hd,rfl,h1,Ne.symm hne⟩

end
end MathLibrary.ComplexAnalysis
