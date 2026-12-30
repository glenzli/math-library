import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace MathLibrary.ComplexAnalysis
open Complex Filter Set
open scoped Topology ENNReal

noncomputable section

/-- Math Workspace anchor: h-9b203be88fcb9adb -/
theorem locallyUniformlyOn_iff_compact_sup_error {U : Set ℂ} (hU : IsOpen U)
    (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) :
    TendstoLocallyUniformlyOn F f atTop U ↔
      ∀ K : Set ℂ, K.Nonempty → K ⊆ U → IsCompact K →
        Tendsto (fun n : ℕ => ⨆ z : K, edist (F n z) (f z)) atTop (𝓝 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  constructor
  · intro h K _ hKU hK
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hh := (EMetric.tendstoUniformlyOn_iff.mp (h K hKU hK)) ε hε
    filter_upwards [hh] with n hn
    apply iSup_le
    intro z
    rw [edist_comm]
    exact (hn z z.property).le
  · intro h K hKU hK
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    by_cases hne : K.Nonempty
    · obtain ⟨δ,hd,hdε⟩ := exists_between hε
      filter_upwards [(ENNReal.tendsto_nhds_zero.mp (h K hne hKU hK)) δ hd] with n hn
      intro z hz
      rw [edist_comm]
      exact ((le_iSup (fun w : K => edist (F n w) (f w)) ⟨z,hz⟩).trans hn).trans_lt hdε
    · exact Filter.Eventually.of_forall fun _ z hz => (hne ⟨z,hz⟩).elim

/-- Math Workspace anchor: h-77f1b6dd595ac768 -/
theorem holomorphic_locally_uniform_limit_all_orders {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U ∧ ∀ k : ℕ,
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) atTop U := by
  refine ⟨ht.differentiableOn (Filter.Eventually.of_forall hF) hU,?_⟩
  have hdiff : ∀ k : ℕ, ∀ n, DifferentiableOn ℂ (iteratedDeriv k (F n)) U := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hF
    | succ k ih =>
      intro n
      rw [iteratedDeriv_succ]
      exact (ih n).deriv hU
  intro k
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ht
  | succ k ih =>
    simpa only [iteratedDeriv_succ,Function.comp_def] using
      ih.deriv (Filter.Eventually.of_forall (hdiff k)) hU

end
end MathLibrary.ComplexAnalysis
