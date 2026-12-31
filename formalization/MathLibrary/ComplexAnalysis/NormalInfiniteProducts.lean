import MathLibrary.ComplexAnalysis.LocallyUniformHolomorphicLimits
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.ENat.BigOperators

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Math Workspace anchor: h-15696aeb37bad98d -/
def compactDeviationSup (u : ℕ→ℂ→ℂ) (K : Set ℂ) (n : ℕ) : ℝ :=
  sSup ((fun z => ‖u n z‖) '' K)

/-- Math Workspace anchor: h-15696aeb37bad98d -/
def NormallySummableDeviation (U : Set ℂ) (u : ℕ→ℂ→ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → K ⊆ U →
    Summable (compactDeviationSup u K)

/-- Math Workspace anchor: h-15696aeb37bad98d -/
def normalProductLimit (u : ℕ→ℂ→ℂ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, (1+u n z)

/-- Math Workspace anchor: h-15696aeb37bad98d -/
def normalProductPartial (u : ℕ→ℂ→ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1+u n z)

private theorem compactDeviation_bound {U K : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hu : ∀ n, DifferentiableOn ℂ (u n) U) (hK : IsCompact K)
    (hKU : K⊆U) (n : ℕ) {z : ℂ} (hz : z∈K) :
    ‖u n z‖≤compactDeviationSup u K n := by
  exact le_csSup (hK.bddAbove_image ((hu n).continuousOn.mono hKU).norm) (mem_image_of_mem _ hz)

private theorem normalProduct_point_summable {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hu : ∀ n, DifferentiableOn ℂ (u n) U) (hs : NormallySummableDeviation U u)
    {z : ℂ} (hz : z∈U) : Summable (fun n => ‖u n z‖) := by
  apply (hs {z} isCompact_singleton (singleton_nonempty z) (singleton_subset_iff.mpr hz)).of_nonneg_of_le
    (fun n => norm_nonneg _)
  intro n
  exact compactDeviation_bound hu isCompact_singleton (singleton_subset_iff.mpr hz) n (mem_singleton z)

private theorem normalProduct_partial_holomorphic {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hu : ∀ n, DifferentiableOn ℂ (u n) U) (N : ℕ) :
    DifferentiableOn ℂ (normalProductPartial u N) U := by
  unfold normalProductPartial
  apply DifferentiableOn.fun_finset_prod
  exact fun n _ => (hu n).const_add 1

/-- Math Workspace anchor: h-15696aeb37bad98d -/
theorem normalProduct_locally_uniform {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hs : NormallySummableDeviation U u) :
    TendstoLocallyUniformlyOn (normalProductPartial u) (normalProductLimit u) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  by_cases hn : K.Nonempty
  · have hm := (hs K hK hn hKU).hasProdUniformlyOn_nat_one_add hK
      (Filter.Eventually.of_forall fun n z hz => compactDeviation_bound hu hK hKU n hz)
      (fun n => (hu n).continuousOn.mono hKU)
    exact hm.tendstoUniformlyOn_finsetRange
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun n z hz => (hn ⟨z,hz⟩).elim

/-- Math Workspace anchor: h-15696aeb37bad98d -/
theorem normalProduct_holomorphic {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hs : NormallySummableDeviation U u) :
    DifferentiableOn ℂ (normalProductLimit u) U :=
  (normalProduct_locally_uniform hU hu hs).differentiableOn
    (Filter.Eventually.of_forall (normalProduct_partial_holomorphic hu)) hU

private theorem normalProduct_shift_hypothesis {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hs : NormallySummableDeviation U u) (N : ℕ) :
    NormallySummableDeviation U (fun n => u (n+N)) := by
  intro K hK hn hKU
  exact (summable_nat_add_iff N).2 (hs K hK hn hKU)

private theorem normalProduct_split {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hs : NormallySummableDeviation U u) (N : ℕ) {z : ℂ} (hz: z∈U) :
    normalProductLimit u z =
      normalProductPartial u N z * normalProductLimit (fun n => u (n+N)) z := by
  let v : ℕ→ℂ := fun n => u (n+N) z
  have hv : Summable (fun n => ‖v n‖) :=
    (summable_nat_add_iff N).2 (normalProduct_point_summable hu hs hz)
  have hm : Multipliable (fun n : ℕ => 1+u (n+N) z) :=
    multipliable_one_add_of_summable hv
  have h := Multipliable.prod_mul_tprod_nat_mul' (f := fun n : ℕ => (1+u n z)) (k := N) hm
  exact h.symm

private theorem normalProduct_partial_order {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    {a : ℂ} (ha : a∈U) (N : ℕ) :
    analyticOrderAt (normalProductPartial u N) a =
      ∑ n ∈ Finset.range N, analyticOrderAt (fun z => 1+u n z) a := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) a).analyticOrderAt_eq_zero.mpr one_ne_zero
  | succ N ih =>
    have he : normalProductPartial u (N+1) =
      (normalProductPartial u N) * (fun z => 1+u N z) := by
      funext z
      simp [normalProductPartial,Finset.prod_range_succ]
    rw [he,analyticOrderAt_mul
      ((normalProduct_partial_holomorphic hu N).analyticAt (hU.mem_nhds ha))
      (((hu N).const_add 1).analyticAt (hU.mem_nhds ha)),ih,Finset.sum_range_succ]

/-- Math Workspace anchor: h-15696aeb37bad98d -/
theorem normalProduct_zero_orders {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬ EqOn (fun z => 1+u n z) 0 U)
    (hs : NormallySummableDeviation U u) {a : ℂ} (ha : a∈U) :
    ∃ N : ℕ, (∀ n≥N, 1+u n a ≠ 0) ∧
      analyticOrderAt (normalProductLimit u) a =
        ∑ n ∈ Finset.range N, analyticOrderAt (fun z => 1+u n z) a ∧
      analyticOrderAt (normalProductLimit u) a ≠ ⊤ ∧
      ((∀ n, 1+u n a ≠ 0) → normalProductLimit u a ≠ 0) := by
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU a ha
  let K := closedBall a (r/2)
  have hr2 : 0<r/2 := by positivity
  have hK : IsCompact K := isCompact_closedBall _ _
  have haK : a∈K := mem_closedBall_self hr2.le
  have hKU : K⊆U := (closedBall_subset_ball (by linarith : r/2<r)).trans hrU
  have hsmall := (hs K hK ⟨a,haK⟩ hKU).tendsto_atTop_zero.eventually
    (Iio_mem_nhds (half_pos zero_lt_one))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  have htail : ∀ n≥N, ∀ z∈K, 1+u n z ≠ 0 := by
    intro n hn z hz hzero
    have hb := (compactDeviation_bound hu hK hKU n hz).trans_lt (hN n hn)
    have he : u n z = -1 := by linear_combination hzero
    norm_num [he] at hb
  let T := normalProductLimit (fun n => u (n+N))
  have hT : DifferentiableOn ℂ T U :=
    normalProduct_holomorphic hU (fun n => hu (n+N)) (normalProduct_shift_hypothesis hs N)
  have hTne : T a ≠ 0 := by
    exact tprod_one_add_ne_zero_of_summable (fun n => htail (n+N) (by omega) a haK)
      ((summable_nat_add_iff N).2 (normalProduct_point_summable hu hs ha))
  have hTa := hT.analyticAt (hU.mem_nhds ha)
  have hP := normalProduct_partial_holomorphic hu N
  have he : normalProductLimit u =ᶠ[𝓝 a] (normalProductPartial u N)*T := by
    filter_upwards [hU.mem_nhds ha] with z hz
    exact normalProduct_split hu hs N hz
  have horder : analyticOrderAt (normalProductLimit u) a =
      ∑ n ∈ Finset.range N, analyticOrderAt (fun z => 1+u n z) a := by
    rw [analyticOrderAt_congr he,analyticOrderAt_mul (hP.analyticAt (hU.mem_nhds ha)) hTa,
      hTa.analyticOrderAt_eq_zero.mpr hTne,add_zero,normalProduct_partial_order hU hu ha]
  have hfinite : analyticOrderAt (normalProductLimit u) a ≠ ⊤ := by
    rw [horder]
    intro hh
    obtain ⟨n,hn,ht⟩ := ENat.sum_eq_top.mp hh
    exact hne n ((((hu n).const_add 1).analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hc.isPreconnected ha (analyticOrderAt_eq_top.mp ht))
  refine ⟨N,fun n hn => htail n hn a haK,horder,hfinite,?_⟩
  intro hn
  rw [normalProduct_split hu hs N ha]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun n _ => hn n) hTne

/-- Math Workspace anchor: h-15696aeb37bad98d -/
theorem normalProduct_zero_iff {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬ EqOn (fun z => 1+u n z) 0 U)
    (hs : NormallySummableDeviation U u) {a : ℂ} (ha : a∈U) :
    normalProductLimit u a = 0 ↔ ∃ n, 1+u n a = 0 := by
  obtain ⟨N,htail,_,_,hnz⟩ := normalProduct_zero_orders hU hc hu hne hs ha
  constructor
  · intro hp
    by_contra! hn
    exact hnz hn hp
  · rintro ⟨n,hn⟩
    have hN : n<N := lt_of_not_ge (fun h => htail n h hn)
    rw [normalProduct_split hu hs N ha]
    have he : normalProductPartial u N a = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hN) hn
    rw [he,zero_mul]

/-- Math Workspace anchor: h-15696aeb37bad98d -/
theorem normalProduct_not_identically_zero {U : Set ℂ} {u : ℕ→ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hu : ∀ n, DifferentiableOn ℂ (u n) U)
    (hne : ∀ n, ¬ EqOn (fun z => 1+u n z) 0 U)
    (hs : NormallySummableDeviation U u) :
    ¬ EqOn (normalProductLimit u) 0 U := by
  intro he
  obtain ⟨a,ha⟩ := hc.nonempty
  obtain ⟨N,_,_,hf,_⟩ := normalProduct_zero_orders hU hc hu hne hs ha
  apply hf
  apply analyticOrderAt_eq_top.mpr
  filter_upwards [hU.mem_nhds ha] with z hz
  exact he hz

end
end MathLibrary.ComplexAnalysis
