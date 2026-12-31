import MathLibrary.ComplexAnalysis.NormalInfiniteProducts
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Topology.MetricSpace.Thickening

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators Classical

noncomputable section

/-- Math Workspace anchor: h-1ffc497631c7c101 -/
def normalProductNonzeroDomain (U : Set ℂ) (u : ℕ→ℂ→ℂ) : Set ℂ :=
  {z | z ∈ U ∧ normalProductLimit u z ≠ 0}

/-- Math Workspace anchor: h-1ffc497631c7c101 -/
def normalProductLogTerm (u : ℕ→ℂ→ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  deriv (fun w => 1+u n w) z / (1+u n z)

private theorem logProduct_domain_open {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hu : ∀ n, DifferentiableOn ℂ (u n) U) (hs : NormallySummableDeviation U u) :
    IsOpen (normalProductNonzeroDomain U u) := by
  have hd := normalProduct_holomorphic hU hu hs
  have H := hd.continuousOn.isOpen_inter_preimage hU (isClosed_singleton (x:=(0:ℂ))).isOpen_compl
  simpa [normalProductNonzeroDomain,Set.preimage,Set.inter_def] using H

private theorem logProduct_factors_nonzero {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬EqOn (fun z => 1+u n z) 0 U) (hs : NormallySummableDeviation U u)
    {z : ℂ} (hz : z∈normalProductNonzeroDomain U u) (n : ℕ) : 1+u n z≠0 := by
  intro h
  exact hz.2 ((normalProduct_zero_iff hU hc hu hne hs hz.1).mpr ⟨n,h⟩)

private theorem logProduct_compact_bound {U K : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hu : ∀ n, DifferentiableOn ℂ (u n) U) (hK : IsCompact K) (hKU : K⊆U)
    (n : ℕ) {z : ℂ} (hz : z∈K) : ‖u n z‖≤compactDeviationSup u K n := by
  exact le_csSup (hK.bddAbove_image ((hu n).continuousOn.mono hKU).norm) (mem_image_of_mem _ hz)

private theorem logProduct_compact_nonneg {U K : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hu : ∀ n, DifferentiableOn ℂ (u n) U) (hK : IsCompact K) (hKn : K.Nonempty)
    (hKU : K⊆U) (n : ℕ) : 0≤compactDeviationSup u K n := by
  obtain ⟨z,hz⟩ := hKn
  exact (norm_nonneg _).trans (logProduct_compact_bound hu hK hKU n hz)

private theorem logProduct_term_continuous {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬EqOn (fun z => 1+u n z) 0 U) (hs : NormallySummableDeviation U u)
    (n : ℕ) : ContinuousOn (normalProductLogTerm u n) (normalProductNonzeroDomain U u) := by
  have hsub : normalProductNonzeroDomain U u⊆U := fun _ hz => hz.1
  have hD := (hu n).const_add 1
  exact ((hD.deriv hU).continuousOn.mono hsub).div (hD.continuousOn.mono hsub)
    (fun z hz => logProduct_factors_nonzero hU hc hu hne hs hz n)

/-- Math Workspace anchor: h-1ffc497631c7c101 -/
theorem normalProductLogTerm_compact_summable {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬EqOn (fun z => 1+u n z) 0 U) (hs : NormallySummableDeviation U u)
    {K : Set ℂ} (hK : IsCompact K) (hKn : K.Nonempty)
    (hKV : K⊆normalProductNonzeroDomain U u) :
    Summable (compactDeviationSup (normalProductLogTerm u) K) := by
  let V := normalProductNonzeroDomain U u
  have hVU : V⊆U := fun _ hz => hz.1
  have hKsub : K⊆U := hKV.trans hVU
  have hV := logProduct_domain_open hU hu hs
  obtain ⟨δ,hδ,hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  let K' := cthickening δ K
  have hK' : IsCompact K' := hK.cthickening
  have hKsub' : K⊆K' := self_subset_cthickening _
  have hK'n : K'.Nonempty := hKn.mono hKsub'
  have hK'U : K'⊆U := hδV.trans hVU
  have hs' := hs K' hK' hK'n hK'U
  apply (hs'.mul_left (2/δ)).of_norm_bounded_eventually_nat
  filter_upwards [(hs K hK hKn hKsub).tendsto_atTop_zero.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hsmall
  have hn0 : 0≤compactDeviationSup (normalProductLogTerm u) K n := by
    obtain ⟨z,hz⟩ := hKn
    exact (norm_nonneg _).trans (le_csSup
      (hK.bddAbove_image ((logProduct_term_continuous hU hc hu hne hs n).mono hKV).norm) (mem_image_of_mem _ hz))
  rw [Real.norm_eq_abs,abs_of_nonneg hn0,compactDeviationSup]
  apply csSup_le (hKn.image _)
  rintro _ ⟨z,hz,rfl⟩
  have hMz := logProduct_compact_nonneg hu hK' hK'n hK'U n
  have hzu := logProduct_compact_bound hu hK hKsub n hz
  have hsmallz : ‖u n z‖ < 1/2 := hzu.trans_lt hsmall
  have htri : (1:ℝ) ≤ ‖1+u n z‖ + ‖u n z‖ := by
    have h := norm_sub_le (1+u n z) (u n z)
    simpa using h
  have hden : (1/2:ℝ)≤‖1+u n z‖ := by linarith
  have hdenpos : 0<‖1+u n z‖ := (by norm_num : (0:ℝ)<1/2).trans_le hden
  have hball : closedBall z δ ⊆ K' := closedBall_subset_cthickening hz δ
  have hD := (hu n).diffContOnCl_ball (hball.trans hK'U)
  have hnorm : ∀ w ∈ sphere z δ, ‖u n w‖≤compactDeviationSup u K' n :=
    fun w hw => logProduct_compact_bound hu hK' hK'U n (hball (sphere_subset_closedBall hw))
  have hder : ‖deriv (u n) z‖≤compactDeviationSup u K' n/δ :=
    norm_deriv_le_of_forall_mem_sphere_norm_le hδ hD hnorm
  change ‖normalProductLogTerm u n z‖ ≤ _
  unfold normalProductLogTerm
  rw [deriv_const_add,norm_div]
  apply (div_le_iff₀ hdenpos).2
  calc
    _ ≤ compactDeviationSup u K' n/δ := hder
    _ = (2/δ*compactDeviationSup u K' n)*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- Math Workspace anchor: h-1ffc497631c7c101 -/
theorem normalProductLogTerm_summable {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬EqOn (fun z => 1+u n z) 0 U) (hs : NormallySummableDeviation U u)
    {z : ℂ} (hz : z∈normalProductNonzeroDomain U u) :
    Summable (fun n => normalProductLogTerm u n z) := by
  have h := normalProductLogTerm_compact_summable hU hc hu hne hs
    isCompact_singleton (singleton_nonempty z) (singleton_subset_iff.mpr hz)
  apply h.of_norm_bounded
  intro n
  simp [compactDeviationSup]

/-- Math Workspace anchor: h-1ffc497631c7c101 -/
theorem normalProductLogDerivative {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬EqOn (fun z => 1+u n z) 0 U) (hs : NormallySummableDeviation U u)
    {z : ℂ} (hz : z∈normalProductNonzeroDomain U u) :
    deriv (normalProductLimit u) z / normalProductLimit u z =
      ∑' n : ℕ, deriv (fun w => 1+u n w) z / (1+u n z) := by
  have hm := normalProductLogTerm_summable hU hc hu hne hs hz
  have hpartial : ∀ N, DifferentiableOn ℂ (normalProductPartial u N) U := by
    intro N; unfold normalProductPartial
    exact DifferentiableOn.fun_finset_prod (fun n _ => (hu n).const_add 1)
  have hcon := normalProduct_locally_uniform hU hu hs
  have ht := Complex.logDeriv_tendsto hU hz.1 hcon (Filter.Eventually.of_forall hpartial) hz.2
  have he : ∀ N : ℕ, logDeriv (normalProductPartial u N) z =
      ∑ n ∈ Finset.range N, normalProductLogTerm u n z := by
    intro N
    unfold normalProductPartial
    rw [logDeriv_prod (fun n _ => logProduct_factors_nonzero hU hc hu hne hs hz n)
      (fun n _ => ((hu n).const_add 1).differentiableAt (hU.mem_nhds hz.1))]
    rfl
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht hm.hasSum.tendsto_sum_nat

end
end MathLibrary.ComplexAnalysis
