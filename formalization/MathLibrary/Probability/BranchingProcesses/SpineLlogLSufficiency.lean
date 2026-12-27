import MathLibrary.Probability.BranchingProcesses.SpineConditionalImmigration
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

local instance observedPrefixMeasurableSpace (n : ℕ) : MeasurableSpace (ObservedPrefix n) := ⊤
local instance observedPrefixMeasurableSingletonClass (n : ℕ) : MeasurableSingletonClass (ObservedPrefix n) :=
  ⟨fun _ => trivial⟩

/-- Forget all levels after depth i in a genuine observed depth-j prefix. -/
def finite_mean_prefix_truncate (i j : ℕ) (h : i≤j) (T : ObservedPrefix j) :
    ObservedPrefix i := fun k=>T ⟨k.val,lt_of_lt_of_le k.isLt (Nat.succ_le_succ h)⟩

theorem finite_mean_prefix_truncate_eq (i j : ℕ) (h : i≤j) (x : Label→ℕ) :
    finite_mean_prefix_truncate i j h (observed_prefix j x)=observed_prefix i x := rfl

/-- The genuine filtration of all observed ordered prefixes in the ordinary
tree, not the enlarged σ-algebra of offspring counts of absent labels. -/
def finite_mean_observed_filtration : Filtration ℕ (inferInstance : MeasurableSpace (Label→ℕ)) where
  seq n := MeasurableSpace.comap (observed_prefix n) inferInstance
  mono' := by
    intro i j hij A hA
    obtain ⟨B,hB,rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
    apply (MeasurableSpace.measurableSet_comap).mpr
    refine ⟨finite_mean_prefix_truncate i j hij ⁻¹' B,
      hB.preimage (measurable_of_countable _),?_⟩
    ext x
    simp [finite_mean_prefix_truncate_eq]
  le' n := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
    exact measurableSet_observed_prefix n B

theorem finite_mean_growth_adapted (ν : Measure ℕ) :
    StronglyAdapted finite_mean_observed_filtration (finite_mean_growth_weight ν) := by
  intro n
  let j : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
  have h : Measurable[finite_mean_observed_filtration n]
      (observed_prefix n) := measurable_iff_comap_le.mpr le_rfl
  have h' : Measurable[finite_mean_observed_filtration n]
      (fun x=>( (observed_prefix n x j).card:ℝ)/(offspring_mean ν).toReal^n) :=
    (measurable_of_countable (fun T : ObservedPrefix n=>( (T j).card:ℝ)/(offspring_mean ν).toReal^n)).comp h
  have he : (fun x=>( (observed_prefix n x j).card:ℝ)/(offspring_mean ν).toReal^n)=
      finite_mean_growth_weight ν n := by
    funext x
    unfold finite_mean_growth_weight
    change ( (typed_frontier n x).card:ℝ)/(offspring_mean ν).toReal^n=_
    rw [typed_frontier_card]
  exact he ▸ h'.stronglyMeasurable

/-- The true normalized count process is a mean-one nonnegative martingale
in exactly the observed-prefix filtration. This follows by comparing the
already verified marked prefix change of measure at two adjacent depths. -/
theorem finite_mean_growth_martingale (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    Martingale (finite_mean_growth_weight ν) finite_mean_observed_filtration
      (infinitePi fun _ : Label=>ν) := by
  apply martingale_of_setIntegral_eq_succ (finite_mean_growth_adapted ν)
    (finite_mean_growth_weight_integrable ν hm0 hmfin)
  intro n A hA
  obtain ⟨B,hB,rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
  let C := finite_mean_prefix_truncate n (n+1) (Nat.le_succ n) ⁻¹' B
  have he (x : Label→ℕ) :
      x∈(observed_prefix (n+1))⁻¹' C ↔ x∈(observed_prefix n)⁻¹' B := by
    simp [C,finite_mean_prefix_truncate_eq]
  have he1 : (observed_prefix (n+1))⁻¹' C=(observed_prefix n)⁻¹' B := Set.ext he
  have he2 :
      ((fun z : FiniteMeanMarkedSpace=>observed_prefix (n+1) (marked_spine_family z.1 z.2)) ⁻¹' C) =
      ((fun z : FiniteMeanMarkedSpace=>observed_prefix n (marked_spine_family z.1 z.2)) ⁻¹' B) := by
    ext z
    exact he (marked_spine_family z.1 z.2)
  have h1 := finite_mean_marked_prefix_weighted_expectation ν hm0 hmfin n B
  have h2 := finite_mean_marked_prefix_weighted_expectation ν hm0 hmfin (n+1) C
  rw [he1,he2] at h2
  rw [← integral_indicator (measurableSet_observed_prefix n B),
    ← integral_indicator (measurableSet_observed_prefix n B),← h1,← h2]

theorem finite_mean_growth_nonneg (ν : Measure ℕ) (n : ℕ) (x : Label→ℕ) :
    0≤finite_mean_growth_weight ν n x :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg ENNReal.toReal_nonneg _)

theorem finite_mean_growth_L1_norm (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    eLpNorm (finite_mean_growth_weight ν n) 1 (infinitePi fun _ : Label=>ν)=1 := by
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm
    (finite_mean_growth_weight_integrable ν hm0 hmfin n)]
  have he : (fun x=>‖finite_mean_growth_weight ν n x‖)=finite_mean_growth_weight ν n :=
    funext fun x=>Real.norm_of_nonneg (finite_mean_growth_nonneg ν n x)
  rw [he,finite_mean_growth_weight_expectation ν hm0 hmfin,ENNReal.ofReal_one]

/-- The real almost-sure limit of the actual observed-prefix normalized
population, using Mathlib's actual martingale limitProcess. -/
noncomputable def finite_mean_growth_limit (ν : Measure ℕ) : (Label→ℕ)→ℝ :=
  finite_mean_observed_filtration.limitProcess (finite_mean_growth_weight ν)
    (infinitePi fun _ : Label=>ν)

theorem finite_mean_growth_ae_tendsto (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    ∀ᵐ x ∂infinitePi (fun _ : Label=>ν),
      Tendsto (fun n=>finite_mean_growth_weight ν n x) atTop (𝓝 (finite_mean_growth_limit ν x)) := by
  exact (finite_mean_growth_martingale ν hm0 hmfin).submartingale.ae_tendsto_limitProcess
    (R:=1) (fun n=>(finite_mean_growth_L1_norm ν hm0 hmfin n).le)

theorem finite_mean_growth_limit_integrable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    Integrable (finite_mean_growth_limit ν) (infinitePi fun _ : Label=>ν) :=
  ((finite_mean_growth_martingale ν hm0 hmfin).submartingale.memLp_limitProcess
    (p:=1) (R:=1) (fun n=>(finite_mean_growth_L1_norm ν hm0 hmfin n).le)).integrable le_rfl

theorem finite_mean_growth_limit_nonneg (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    ∀ᵐ x ∂infinitePi (fun _ : Label=>ν),0≤finite_mean_growth_limit ν x := by
  filter_upwards [finite_mean_growth_ae_tendsto ν hm0 hmfin] with x hx
  exact ge_of_tendsto' hx (fun n=>finite_mean_growth_nonneg ν n x)


/-- The nonnegative offspring X log⁺X moment, with the zero-count
contribution exactly zero. Lean's log 0=0, and log k≥0 for natural k. -/
noncomputable def offspring_xlogx_moment (ν : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ,(k:ℝ≥0∞)*ENNReal.ofReal (Real.log (k:ℝ)) ∂ν

/-- The size-biased marked count really has log moment m⁻¹ E[X log⁺X]. -/
theorem finite_mean_spine_log_moment (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    (∫⁻ p : SpinePick,ENNReal.ofReal (Real.log (p.val.1:ℝ)) ∂finite_mean_spine_pick_measure ν hm0 hmfin)=
      offspring_xlogx_moment ν*(offspring_mean ν)⁻¹ := by
  let g := fun p : SpinePick=>p.val.1
  rw [← lintegral_map (measurable_of_countable (fun k : ℕ=>ENNReal.ofReal (Real.log (k:ℝ))))
    (measurable_of_countable g),lintegral_countable']
  have hmass (k : ℕ) : (finite_mean_spine_pick_measure ν hm0 hmfin).map g {k} =
      (k:ℝ≥0∞)*ν {k}*(offspring_mean ν)⁻¹ := by
    rw [Measure.map_apply (measurable_of_countable g) (measurableSet_singleton k)]
    exact finite_mean_spine_pick_count_mass ν hm0 hmfin k
  simp_rw [hmass]
  unfold offspring_xlogx_moment
  rw [lintegral_countable',← ENNReal.tsum_mul_right]
  congr 1
  funext k
  ac_rfl

/-- An integrable nonnegative function has summable probabilities of its
linearly growing threshold events. The bound below follows by counting,
pointwise, at most floor(U/a) possible positive-integer thresholds. -/
private theorem spine_log_tail_tsum_ne_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Ω→ℝ) (hU : Measurable U) (hU0 : ∀ ω,0≤U ω)
    (hUfin : (∫⁻ ω,ENNReal.ofReal (U ω) ∂P)≠∞) {a : ℝ} (ha : 0<a) :
    (∑' n : ℕ,P {ω | a*((n+1:ℕ):ℝ)≤U ω})≠∞ := by
  let E := fun n : ℕ=>{ω | a*((n+1:ℕ):ℝ)≤U ω}
  let f := fun n : ℕ=> (E n).indicator (fun _ : Ω=>(1:ℝ≥0∞))
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const hU
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hE n)
  have hpoint (ω : Ω) : (∑' n,f n ω)≤ENNReal.ofReal (U ω/a) := by
    let N := ⌊U ω/a⌋₊
    let g := fun n : ℕ=>if n<N then (1:ℝ≥0∞) else 0
    have hle (n : ℕ) : f n ω≤g n := by
      by_cases hmem : ω∈E n
      · have hmem' : a*((n+1:ℕ):ℝ)≤U ω := hmem
        have hs : ((n+1:ℕ):ℝ)≤U ω/a :=
          (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hmem')
        have hN : n<N := Nat.lt_of_succ_le (Nat.le_floor hs)
        simp [f,g,hmem,hN]
      · simp [f,hmem,g]
    have hg : (∑' n,g n)=(N:ℝ≥0∞) := by
      rw [tsum_eq_sum (s:=Finset.range N) (fun n hn=>by have hn' : ¬ n<N := fun h=>hn (Finset.mem_range.mpr h); simp [g,hn'])]
      calc
        _ = ∑ _n ∈ Finset.range N,(1:ℝ≥0∞) := Finset.sum_congr rfl fun n hn=>if_pos (Finset.mem_range.mp hn)
        _ = _ := by simp
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [hg,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (div_nonneg (hU0 ω) ha.le))
  have hsum :
      (∑' n,P (E n))≤∫⁻ ω,ENNReal.ofReal (U ω/a) ∂P := by
    simp_rw [← lintegral_indicator_one (hE _)]
    change (∑' n,∫⁻ ω,f n ω ∂P)≤_
    rw [← lintegral_tsum (fun n=>(hf n).aemeasurable)]
    exact lintegral_mono hpoint
  have hfin : (∫⁻ ω,ENNReal.ofReal (U ω/a) ∂P)≠∞ := by
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (hU0 _)]
    rw [lintegral_mul_const _ hU.ennreal_ofReal]
    exact ENNReal.mul_ne_top hUfin ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin hsum

/-- For any 0<a, the genuine marked counts eventually satisfy
ξ_n≤exp(a(n+1)) almost surely if E[X log⁺X] is finite. -/
theorem marked_count_eventually_exponential_bounded (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) {a : ℝ} (ha : 0<a) :
    ∀ᵐ z ∂finite_mean_marked_spine_space ν hm0 hmfin,
      ∀ᶠ n : ℕ in atTop,((z.1 n).val.1:ℝ)≤Real.exp (a*((n+1:ℕ):ℝ)) := by
  let P := finite_mean_spine_pick_measure ν hm0 hmfin
  let Q := finite_mean_marked_spine_space ν hm0 hmfin
  let U := fun p : SpinePick=>Real.log (p.val.1:ℝ)
  have hU0 (p : SpinePick) : 0≤U p := Real.log_nonneg
    (by exact_mod_cast Nat.zero_lt_of_lt p.2)
  have hUfin : (∫⁻ p,ENNReal.ofReal (U p) ∂P)≠∞ := by
    rw [finite_mean_spine_log_moment ν hm0 hmfin]
    exact ENNReal.mul_ne_top hlog (ENNReal.inv_ne_top.mpr hm0)
  let E := fun n : ℕ=>{p : SpinePick | a*((n+1:ℕ):ℝ)≤U p}
  let F := fun n : ℕ=>{z : FiniteMeanMarkedSpace | a*((n+1:ℕ):ℝ)≤U (z.1 n)}
  have hsum : (∑' n,P (E n))≠∞ :=
    spine_log_tail_tsum_ne_top P U (measurable_of_countable U) hU0 hUfin ha
  have heq (n : ℕ) : Q (F n)=P (E n) := by
    change Q (F n)=finite_mean_spine_pick_measure ν hm0 hmfin (E n)
    rw [← finite_mean_marked_pick_coordinate_law ν hm0 hmfin n]
    have hcoord : Measurable (fun z : FiniteMeanMarkedSpace=>z.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    exact (Measure.map_apply (μ:=Q) hcoord (Set.to_countable (E n)).measurableSet).symm
  have hsum' : (∑' n,Q (F n))≠∞ := by simpa only [heq] using hsum
  filter_upwards [ae_eventually_notMem hsum'] with z hz
  filter_upwards [hz] with n hn
  change ¬ a*((n+1:ℕ):ℝ)≤Real.log ((z.1 n).val.1:ℝ) at hn
  have hpos : (0:ℝ)<(z.1 n).val.1 := by exact_mod_cast Nat.zero_lt_of_lt (z.1 n).2
  have h := Real.exp_le_exp.mpr (lt_of_not_ge hn).le
  rwa [Real.exp_log hpos] at h

/-- Finite conditional immigration upper bound on the marked law,
valid simultaneously for every depth. -/
noncomputable def spine_total_scaled_immigration (ν : Measure ℕ) (S : ℕ→SpinePick) : ℝ≥0∞ :=
  1+∑' k : ℕ,((S k).val.1-1:ℕ)*(offspring_mean ν)⁻¹^(k+1)

theorem measurable_spine_total_scaled_immigration (ν : Measure ℕ) :
    Measurable (spine_total_scaled_immigration ν) :=
  measurable_const.add (Measurable.ennreal_tsum fun k=>
    ((measurable_of_countable (fun p : SpinePick=>((p.val.1-1:ℕ):ℝ≥0∞))).comp
      (measurable_pi_apply k)).mul_const _)

theorem spine_side_conditional_mean_le_total (ν : Measure ℕ) (hm : 1<offspring_mean ν)
    (n : ℕ) (S : ℕ→SpinePick) :
    spine_side_conditional_mean ν n S≤spine_total_scaled_immigration ν S := by
  apply add_le_add
  · exact pow_le_one₀ (zero_le _) (ENNReal.inv_le_one.mpr hm.le)
  · exact ENNReal.sum_le_tsum _

/-- The total scaled side immigration is genuinely finite almost surely
under the marked law when the offspring log moment is finite. -/
theorem spine_total_scaled_immigration_ae_finite (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    ∀ᵐ z ∂finite_mean_marked_spine_space ν (ne_of_gt (zero_lt_one.trans hm)) hmfin,
      spine_total_scaled_immigration ν z.1≠∞ := by
  let m := (offspring_mean ν).toReal
  have hmR : 1<m := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hmfin).mpr hm
  have hmP : 0<m := zero_lt_one.trans hmR
  have hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  let a := Real.log m/2
  have ha : 0<a := div_pos (Real.log_pos hmR) (by norm_num)
  have hal : a<Real.log m := by dsimp [a];linarith [Real.log_pos hmR]
  let q := Real.exp a/m
  have hq0 : 0≤q := div_nonneg (Real.exp_pos _).le hmP.le
  have hq1 : q<1 := (div_lt_one hmP).mpr (by rw [← Real.exp_log hmP];exact Real.exp_lt_exp.mpr hal)
  filter_upwards [marked_count_eventually_exponential_bounded ν hm0 hmfin hlog ha] with z hz
  let f := fun n : ℕ=>(((z.1 n).val.1-1:ℕ):ℝ)/m^(n+1)
  have hf0 (n : ℕ) : 0≤f n := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hmP.le _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz
  have hf_le (n : ℕ) (hn : N≤n) : f n≤q^(n+1) := by
    dsimp only [f,q]
    rw [div_pow,← Real.exp_nat_mul]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hmP.le _)
    calc
      _ ≤ ((z.1 n).val.1:ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ Real.exp (a*((n+1:ℕ):ℝ)) := hN n hn
      _ = _ := by rw [mul_comm]
  have hsum : Summable f := by
    apply (summable_nat_add_iff N).1
    have hg : Summable (fun n=>q^(n+N+1)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff (N+1)).2
        (summable_geometric_of_lt_one hq0 hq1)
    exact hg.of_nonneg_of_le (fun n=>hf0 _) (fun n=>hf_le _ (by omega))
  have he (n : ℕ) : ENNReal.ofReal (f n)=
      ((z.1 n).val.1-1:ℕ)*(offspring_mean ν)⁻¹^(n+1) := by
    dsimp only [f,m]
    rw [ENNReal.ofReal_div_of_pos (pow_pos hmP _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hmP.le,ENNReal.ofReal_toReal hmfin,div_eq_mul_inv,ENNReal.inv_pow]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,by
      simpa only [he] using hsum.tsum_ofReal_ne_top⟩


/-- A true bound on every marked-population tail, obtained by Markov's
inequality inside the ordinary-label kernel given the actual full spine
stream and integration over that stream. No global marked first moment
is needed. -/
theorem marked_normalized_generation_tail_bound (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (n N : ℕ) (hN : 0<N) :
    finite_mean_marked_spine_space ν (ne_of_gt (zero_lt_one.trans hm)) hmfin
      {z | (N:ℝ≥0∞)≤marked_normalized_generation ν n z} ≤
        ∫⁻ S : ℕ→SpinePick,min 1 (spine_total_scaled_immigration ν S/(N:ℝ≥0∞))
          ∂infinitePi (fun _ : ℕ=>finite_mean_spine_pick_measure ν
            (ne_of_gt (zero_lt_one.trans hm)) hmfin) := by
  let hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  let A := {z : FiniteMeanMarkedSpace | (N:ℝ≥0∞)≤marked_normalized_generation ν n z}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_marked_normalized_generation ν n)
  change finite_mean_marked_spine_space ν hm0 hmfin A ≤ _
  rw [finite_mean_marked_spine_space,Measure.prod_apply hA]
  apply lintegral_mono
  intro S
  have hf : Measurable (fun O : Label→ℕ=>marked_normalized_generation ν n (S,O)) :=
    (measurable_marked_normalized_generation ν n).comp (measurable_const.prodMk measurable_id)
  have hN0 : (N:ℝ≥0∞)≠0 := by exact_mod_cast hN.ne'
  apply le_min prob_le_one
  have h := meas_ge_le_lintegral_div (μ:=infinitePi fun _ : Label=>ν) hf.aemeasurable
    hN0 (ENNReal.natCast_ne_top N)
  refine h.trans ?_
  rw [marked_normalized_generation_slice_mean ν hm0 hmfin n S]
  exact ENNReal.div_le_div_right (spine_side_conditional_mean_le_total ν hm n S) _

/-- The integrated Markov bound tends to zero as the common cutoff tends
to infinity, using a.s. finite total scaled immigration and bounded DCT. -/
theorem spine_immigration_tail_bound_tendsto_zero (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    Tendsto (fun N : ℕ=>∫⁻ S : ℕ→SpinePick,min 1 (spine_total_scaled_immigration ν S/(N:ℝ≥0∞))
      ∂infinitePi (fun _ : ℕ=>finite_mean_spine_pick_measure ν
        (ne_of_gt (zero_lt_one.trans hm)) hmfin)) atTop (𝓝 0) := by
  let hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  let P := infinitePi (fun _ : ℕ=>finite_mean_spine_pick_measure ν hm0 hmfin)
  let Q := finite_mean_marked_spine_space ν hm0 hmfin
  let C := spine_total_scaled_immigration ν
  have hC : Measurable C := measurable_spine_total_scaled_immigration ν
  have hfiniteQ := spine_total_scaled_immigration_ae_finite ν hm hmfin hlog
  have hfinite : ∀ᵐ S ∂P,C S≠∞ := by
    have he : Q.map Prod.fst=P := finite_mean_marked_pick_stream_law ν hm0 hmfin
    rw [← he]
    have hs : MeasurableSet {S | C S≠∞} := (measurableSet_eq_fun hC measurable_const).compl
    exact (ae_map_iff measurable_fst.aemeasurable hs).2 hfiniteQ
  have hnat : Tendsto (fun n : ℕ=>(n:ℝ≥0∞)) atTop (𝓝 ∞) := by
    convert ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)) using 1
    funext n
    simp
  have hinv : Tendsto (fun n : ℕ=>(n:ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top] using (tendsto_inv_iff.mpr hnat)
  have hpoint : ∀ᵐ S ∂P,Tendsto (fun N : ℕ=>min 1 (C S/(N:ℝ≥0∞))) atTop (𝓝 0) := by
    filter_upwards [hfinite] with S hS
    have h := ENNReal.Tendsto.const_mul (a:=C S) hinv (Or.inr hS)
    simpa only [ENNReal.div_eq_inv_mul,mul_comm,mul_zero,zero_mul,_root_.min_zero] using
      (tendsto_const_nhds (x:=(1:ℝ≥0∞))).min h
  have ht := tendsto_lintegral_of_dominated_convergence (μ:=P) (f:=fun _=>0) (fun _=>1)
    (fun N=>measurable_const.min (hC.div_const _))
    (fun N=>ae_of_all _ fun S=>min_le_left _ _)
    (by simp) hpoint
  simpa only [lintegral_zero] using ht

/-- Exact equality of marked normalized upper-tail mass and the original
mean-one martingale's truncated first moment, from the true finite-prefix
density rather than an assumed size-bias relation. -/
theorem finite_mean_growth_tail_expectation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (n N : ℕ) :
    (finite_mean_marked_spine_space ν hm0 hmfin).real
      {z | (N:ℝ≥0∞)≤marked_normalized_generation ν n z}=
        ∫ x,{x | (N:ℝ)≤finite_mean_growth_weight ν n x}.indicator
          (finite_mean_growth_weight ν n) x ∂infinitePi (fun _ : Label=>ν) := by
  let j : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
  let B : Set (ObservedPrefix n) := {T | (N:ℝ)≤((T j).card:ℝ)/(offspring_mean ν).toReal^n}
  have he (x : Label→ℕ) : observed_prefix n x∈B ↔ (N:ℝ)≤finite_mean_growth_weight ν n x := by
    change (N:ℝ)≤((typed_frontier n x).card:ℝ)/(offspring_mean ν).toReal^n ↔ _
    rw [typed_frontier_card]
    rfl
  have hE : ((fun z : FiniteMeanMarkedSpace=>observed_prefix n (marked_spine_family z.1 z.2)) ⁻¹' B)=
      {z : FiniteMeanMarkedSpace | (N:ℝ≥0∞)≤marked_normalized_generation ν n z} := by
    ext z
    rw [Set.mem_preimage,he,Set.mem_setOf_eq]
    have hfin : marked_normalized_generation ν n z≠∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0))
    rw [← ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top N) hfin,ENNReal.toReal_natCast,
      marked_normalized_generation_toReal]
  have hF : observed_prefix n ⁻¹' B={x | (N:ℝ)≤finite_mean_growth_weight ν n x} :=
    Set.ext he
  simpa only [hE,hF] using finite_mean_marked_prefix_weighted_expectation ν hm0 hmfin n B

/-- Under the actual X log⁺X condition, the original normalized population
martingale is uniformly integrable. -/
theorem finite_mean_growth_uniformIntegrable_of_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    UniformIntegrable (finite_mean_growth_weight ν) 1 (infinitePi fun _ : Label=>ν) := by
  let hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  let P := infinitePi (fun _ : Label=>ν)
  let Q := finite_mean_marked_spine_space ν hm0 hmfin
  let W := finite_mean_growth_weight ν
  apply (uniformIntegrable_iff (by norm_num : (1:ℝ≥0∞)≤1) ENNReal.one_ne_top).mpr
  refine ⟨fun n=>(finite_mean_growth_weight_integrable ν hm0 hmfin n).aestronglyMeasurable,
    fun ε hε=>?_⟩
  have ht := spine_immigration_tail_bound_tendsto_zero ν hm hmfin hlog
  have ht' := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht'
  let K := N+1
  have hpK : 0<K := Nat.succ_pos _
  refine ⟨(K:ℝ≥0),fun n=>?_⟩
  let B := {x : Label→ℕ | (K:ℝ)≤W n x}
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_finite_mean_growth_weight ν n)
  have hEq : {x : Label→ℕ | (K:ℝ≥0)≤‖W n x‖₊}=B := by
    ext x
    change (K:ℝ≥0)≤‖W n x‖₊ ↔ (K:ℝ)≤W n x
    rw [← NNReal.coe_le_coe,NNReal.coe_natCast,coe_nnnorm,Real.norm_of_nonneg (finite_mean_growth_nonneg ν n x)]
  change eLpNorm ({x : Label→ℕ | (K:ℝ≥0)≤‖W n x‖₊}.indicator (W n)) 1 P ≤_
  rw [hEq,eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm
    ((finite_mean_growth_weight_integrable ν hm0 hmfin n).indicator hB)]
  have hnonneg (x : Label→ℕ) : 0≤B.indicator (W n) x := Set.indicator_nonneg
    (fun x _=>finite_mean_growth_nonneg ν n x) x
  have hn : (fun x=>‖B.indicator (W n) x‖)=B.indicator (W n) :=
    funext fun x=>Real.norm_of_nonneg (hnonneg x)
  change ENNReal.ofReal (∫ x,‖B.indicator (W n) x‖ ∂P)≤_
  rw [hn]
  have hEq' := finite_mean_growth_tail_expectation ν hm0 hmfin n K
  change Q.real {z | (K:ℝ≥0∞)≤marked_normalized_generation ν n z} =
      ∫ x,B.indicator (W n) x ∂P at hEq'
  rw [← hEq',Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (marked_normalized_generation_tail_bound ν hm hmfin n K hpK).trans (hN K (Nat.le_succ N)).le

/-- The L log L condition gives genuine L¹ convergence of the original
observed-prefix normalized growth martingale to its true a.s. limit. -/
theorem finite_mean_growth_L1_tendsto_of_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    Tendsto (fun n=>eLpNorm (finite_mean_growth_weight ν n-finite_mean_growth_limit ν) 1
      (infinitePi fun _ : Label=>ν)) atTop (𝓝 0) :=
  (finite_mean_growth_martingale ν (ne_of_gt (zero_lt_one.trans hm)) hmfin).submartingale.tendsto_eLpNorm_one_limitProcess
    (finite_mean_growth_uniformIntegrable_of_xlogx ν hm hmfin hlog)

/-- The actual branching growth limit retains its mean exactly one,
without any finite-second-moment hypothesis. -/
theorem finite_mean_growth_limit_expectation_of_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    (∫ x,finite_mean_growth_limit ν x ∂infinitePi (fun _ : Label=>ν))=1 := by
  have hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  have ht := tendsto_integral_of_L1' (finite_mean_growth_limit ν)
    (finite_mean_growth_limit_integrable ν hm0 hmfin) (Eventually.of_forall
      (finite_mean_growth_weight_integrable ν hm0 hmfin))
    (finite_mean_growth_L1_tendsto_of_xlogx ν hm hmfin hlog)
  simp_rw [finite_mean_growth_weight_expectation ν hm0 hmfin] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds


/-- The canonical martingale limit is measurable in the full original
probability space. -/
theorem measurable_finite_mean_growth_limit (ν : Measure ℕ) :
    Measurable (finite_mean_growth_limit ν) := by
  have h : StronglyMeasurable[⨆ n,finite_mean_observed_filtration n] (finite_mean_growth_limit ν) :=
    Filtration.stronglyMeasurable_limitProcess (ℱ:=finite_mean_observed_filtration)
      (f:=finite_mean_growth_weight ν) (μ:=infinitePi fun _ : Label=>ν)
  exact (h.mono (iSup_le fun n=>finite_mean_observed_filtration.le n)).measurable

/-- Laplace transform of the actual normalized generation; no formal
independence of limit variables is assumed. -/
noncomputable def finite_mean_growth_laplace (ν : Measure ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x,Real.exp (-t*finite_mean_growth_weight ν n x) ∂infinitePi (fun _ : Label=>ν)

noncomputable def finite_mean_growth_limit_laplace (ν : Measure ℕ) (t : ℝ) : ℝ :=
  ∫ x,Real.exp (-t*finite_mean_growth_limit ν x) ∂infinitePi (fun _ : Label=>ν)

theorem finite_mean_growth_laplace_eq_pgf (ν : Measure ℕ) (n : ℕ) (t : ℝ) :
    finite_mean_growth_laplace ν n t =
      generation_pgf (infinitePi fun _ : Label=>ν) (fun v x=>x v) n
        (Real.exp (-t/(offspring_mean ν).toReal^n)) := by
  unfold finite_mean_growth_laplace generation_pgf
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change Real.exp (-t*((generation_size n x:ℝ)/(offspring_mean ν).toReal^n)) =
      Real.exp (-t/(offspring_mean ν).toReal^n)^generation_size n x
    rw [← Real.exp_nat_mul]
    congr 1
    ring

/-- True PGF recursion of the original independently labeled process
gives the exact scaling recursion for the normalized Laplace transform. -/
theorem finite_mean_growth_laplace_succ (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (n : ℕ) (t : ℝ) (ht : 0≤t) :
    finite_mean_growth_laplace ν (n+1) t =
      pgf (fun k=>ν.real {k}) (finite_mean_growth_laplace ν n (t/(offspring_mean ν).toReal)) := by
  let P := infinitePi (fun _ : Label=>ν)
  let X := fun v : Label=>fun x : Label→ℕ=>x v
  have hX (v : Label) : Measurable (X v) := measurable_pi_apply _
  have hi : iIndepFun X P := iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id)
  have hl (v : Label) : P.map (X v)=ν := infinitePi_map_eval _ _
  let m := (offspring_mean ν).toReal
  have hm : 0<m := ENNReal.toReal_pos hm0 hmfin
  have hs : Real.exp (-t/m^(n+1)) ∈ Set.Icc 0 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht) (pow_nonneg hm.le _))⟩
  rw [finite_mean_growth_laplace_eq_pgf,finite_mean_growth_laplace_eq_pgf,
    generation_pgf_succ P ν X hX hi hl n hs]
  congr 2
  congr 1
  change -t/m^(n+1)=-(t/m)/m^n
  rw [pow_succ]
  field_simp [hm.ne']

theorem finite_mean_growth_laplace_mem_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) (t : ℝ) (ht : 0≤t) : finite_mean_growth_laplace ν n t ∈ Set.Icc 0 1 := by
  rw [finite_mean_growth_laplace_eq_pgf]
  exact generation_pgf_mem_Icc _ _ (fun v=>measurable_pi_apply v) n
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht) (pow_nonneg ENNReal.toReal_nonneg _))⟩

/-- Genuine bounded Laplace transforms converge to the transform of
the actual almost-sure martingale limit. -/
theorem finite_mean_growth_laplace_tendsto (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (t : ℝ) (ht : 0≤t) :
    Tendsto (fun n=>finite_mean_growth_laplace ν n t) atTop
      (𝓝 (finite_mean_growth_limit_laplace ν t)) := by
  unfold finite_mean_growth_laplace finite_mean_growth_limit_laplace
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
  · intro n
    exact ((measurable_finite_mean_growth_weight ν n).const_mul (-t)).exp.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (finite_mean_growth_nonneg ν n x)
  · filter_upwards [finite_mean_growth_ae_tendsto ν hm0 hmfin] with x hx
    exact (Real.continuous_exp.tendsto _).comp (hx.const_mul (-t))

theorem finite_mean_growth_limit_laplace_mem_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (t : ℝ) (ht : 0≤t) : finite_mean_growth_limit_laplace ν t ∈ Set.Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (finite_mean_growth_laplace_tendsto ν hm0 hmfin t ht)
    (Eventually.of_forall fun n=>finite_mean_growth_laplace_mem_Icc ν n t ht)

/-- The actual limit Laplace transform satisfies the true offspring PGF
recursion. This follows by the already checked original-tree finite-law
recursion and actual a.s. convergence, rather than assuming independent
copies of the unknown limit. -/
theorem finite_mean_growth_limit_laplace_fixed (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (t : ℝ) (ht : 0≤t) :
    finite_mean_growth_limit_laplace ν t =
      pgf (fun k=>ν.real {k}) (finite_mean_growth_limit_laplace ν (t/(offspring_mean ν).toReal)) := by
  let p := fun k=>ν.real {k}
  let s := t/(offspring_mean ν).toReal
  have hs : 0≤s := div_nonneg ht ENNReal.toReal_nonneg
  have hcont := (pgf_properties (fun _=>measureReal_nonneg) (offspring_mass_hasSum ν)).2.2.1
  have hz := finite_mean_growth_limit_laplace_mem_Icc ν hm0 hmfin s hs
  have hct : Tendsto (pgf p) (𝓝[Set.Icc 0 1] finite_mean_growth_limit_laplace ν s)
      (𝓝 (pgf p (finite_mean_growth_limit_laplace ν s))) := hcont _ hz
  have hR := hct.comp
    (tendsto_nhdsWithin_iff.mpr ⟨finite_mean_growth_laplace_tendsto ν hm0 hmfin s hs,
      Eventually.of_forall fun n=>finite_mean_growth_laplace_mem_Icc ν n s hs⟩)
  have hL := (finite_mean_growth_laplace_tendsto ν hm0 hmfin t ht).comp (tendsto_add_atTop_nat 1)
  have hEq : (fun n=>finite_mean_growth_laplace ν (n+1) t)=
      fun n=>pgf p (finite_mean_growth_laplace ν n s) :=
    funext fun n=>finite_mean_growth_laplace_succ ν hm0 hmfin n t ht
  change Tendsto (fun n=>finite_mean_growth_laplace ν (n+1) t) atTop
    (𝓝 (finite_mean_growth_limit_laplace ν t)) at hL
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

/-- True zero-limit event of the original marked-weight-free tree. -/
def finite_mean_growth_zero_event (ν : Measure ℕ) : Set (Label→ℕ) :=
  {x | finite_mean_growth_limit ν x=0}

theorem measurableSet_finite_mean_growth_zero_event (ν : Measure ℕ) :
    MeasurableSet (finite_mean_growth_zero_event ν) :=
  measurableSet_eq_fun (measurable_finite_mean_growth_limit ν) measurable_const

/-- Letting the nonnegative Laplace parameter tend to infinity recovers
the genuine mass of the zero growth-limit event. -/
theorem finite_mean_growth_laplace_zero_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (t : ℕ→ℝ) (ht0 : ∀ n,0≤t n) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n=>finite_mean_growth_limit_laplace ν (t n)) atTop
      (𝓝 ((infinitePi fun _ : Label=>ν).real (finite_mean_growth_zero_event ν))) := by
  let P := infinitePi (fun _ : Label=>ν)
  let E := finite_mean_growth_zero_event ν
  let L := finite_mean_growth_limit ν
  have hE : MeasurableSet E := measurableSet_finite_mean_growth_zero_event ν
  have h : Tendsto (fun n=>∫ x,Real.exp (-(t n)*L x) ∂P) atTop
      (𝓝 (∫ x,E.indicator (fun _=> (1:ℝ)) x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · intro n
      exact ((measurable_finite_mean_growth_limit ν).const_mul (-(t n))).exp.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [finite_mean_growth_limit_nonneg ν hm0 hmfin] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht0 n)) hx
    · filter_upwards [finite_mean_growth_limit_nonneg ν hm0 hmfin] with x hx
      by_cases he : x∈E
      · have hz : L x=0 := he
        rw [Set.indicator_of_mem he]
        simpa only [hz,mul_zero,Real.exp_zero] using
          (tendsto_const_nhds (x:=(1:ℝ)) : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
      · have hz : L x≠0 := he
        have hp : 0<L x := lt_of_le_of_ne hx hz.symm
        rw [Set.indicator_of_notMem he]
        simpa only [neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const hp)
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one] at h
  exact h

/-- The true zero-limit mass is a fixed point of the original offspring PGF. -/
theorem finite_mean_growth_zero_mass_fixed (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    pgf (fun k=>ν.real {k}) ((infinitePi fun _ : Label=>ν).real (finite_mean_growth_zero_event ν))=
      (infinitePi fun _ : Label=>ν).real (finite_mean_growth_zero_event ν) := by
  let P := infinitePi (fun _ : Label=>ν)
  let r := P.real (finite_mean_growth_zero_event ν)
  let m := (offspring_mean ν).toReal
  let p := fun k=>ν.real {k}
  have hp : 0<m := ENNReal.toReal_pos hm0 hmfin
  have ht : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ=>(n:ℝ)/m) atTop atTop := by
    simpa only [div_eq_mul_inv] using ht.atTop_mul_const (inv_pos.mpr hp)
  have hL := finite_mean_growth_laplace_zero_mass ν hm0 hmfin (fun n=>(n:ℝ))
    (fun _=>Nat.cast_nonneg _) ht
  have hR := finite_mean_growth_laplace_zero_mass ν hm0 hmfin (fun n=>(n:ℝ)/m)
    (fun _=>div_nonneg (Nat.cast_nonneg _) hp.le) ht'
  have hr : r∈Set.Icc 0 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hcont := (pgf_properties (fun _=>measureReal_nonneg) (offspring_mass_hasSum ν)).2.2.1
  have hct : Tendsto (pgf p) (𝓝[Set.Icc 0 1] r) (𝓝 (pgf p r)) := hcont r hr
  have hR' := hct.comp (tendsto_nhdsWithin_iff.mpr ⟨hR,
    Eventually.of_forall fun n=>finite_mean_growth_limit_laplace_mem_Icc ν hm0 hmfin _
      (div_nonneg (Nat.cast_nonneg _) hp.le)⟩)
  have he (n : ℕ) : finite_mean_growth_limit_laplace ν (n:ℝ)=
      pgf p (finite_mean_growth_limit_laplace ν ((n:ℝ)/m)) := by
    exact finite_mean_growth_limit_laplace_fixed ν hm0 hmfin _ (Nat.cast_nonneg _)
  exact tendsto_nhds_unique hR' (hL.congr he)


/-- The normalized growth limit has zero mass strictly below one when
the log moment condition preserves its true mean at one. -/
theorem finite_mean_growth_zero_mass_lt_one_of_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    (infinitePi fun _ : Label=>ν).real (finite_mean_growth_zero_event ν)<1 := by
  let P := infinitePi (fun _ : Label=>ν)
  let E := finite_mean_growth_zero_event ν
  have hr : P.real E ≤1 := measureReal_le_one
  apply lt_of_le_of_ne hr
  intro h
  have hmE : P E=1 := (ENNReal.toReal_eq_one_iff (P E)).mp h
  have ha : ∀ᵐ x ∂P,x∈E := (mem_ae_iff_prob_eq_one (measurableSet_finite_mean_growth_zero_event ν)).mpr hmE
  have he : (∫ x,finite_mean_growth_limit ν x ∂P)=0 := by
    calc
      _ = ∫ _x : Label→ℕ,(0:ℝ) ∂P := integral_congr_ae ha
      _ = _ := integral_zero _ _
  rw [finite_mean_growth_limit_expectation_of_xlogx ν hm hmfin hlog] at he
  norm_num at he

/-- Extinction event of the actual original independently labeled tree. -/
def finite_mean_original_extinction : Set (Label→ℕ) :=
  {x | ∃ n : ℕ,generation_size n x=0}

theorem finite_mean_original_extinction_eq_union :
    finite_mean_original_extinction = ⋃ n,branching_empty_event (fun v x=>x v) n := by
  ext x
  simp [finite_mean_original_extinction,branching_empty_event,empty_generation]

theorem measurableSet_finite_mean_original_extinction :
    MeasurableSet finite_mean_original_extinction := by
  rw [finite_mean_original_extinction_eq_union]
  exact MeasurableSet.iUnion fun n=>measurableSet_branching_empty_event _ (fun v=>measurable_pi_apply v) n

/-- The real zero-limit mass equals the actual labeled-tree eventual
extinction probability by uniqueness of the subunit offspring PGF fixed
point, using the mean-one property to exclude the spurious root 1. -/
theorem finite_mean_growth_zero_mass_eq_extinction (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    (infinitePi fun _ : Label=>ν).real (finite_mean_growth_zero_event ν)=
      (infinitePi fun _ : Label=>ν).real finite_mean_original_extinction := by
  let P := infinitePi (fun _ : Label=>ν)
  let X := fun v : Label=>fun x : Label→ℕ=>x v
  let r := P.real (finite_mean_growth_zero_event ν)
  have hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  have hX (v : Label) : Measurable (X v) := measurable_pi_apply _
  have hi : iIndepFun X P := iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id)
  have hl (v : Label) : P.map (X v)=ν := infinitePi_map_eval _ _
  have hne : ν.real {1}≠1 := fun h=>hm.ne' (deterministic_one_mean_pgf ν h).1
  have hC := (branching_pgf_fixed_point_classification P ν X hX hi hl hne).2 hm
  have hr : r∈{s : ℝ | s∈Set.Icc 0 1∧pgf (fun k=>ν.real {k}) s=s} :=
    ⟨⟨measureReal_nonneg,measureReal_le_one⟩,finite_mean_growth_zero_mass_fixed ν hm0 hmfin⟩
  rw [hC.2] at hr
  rcases Set.mem_insert_iff.mp hr with he | he
  · rw [finite_mean_original_extinction_eq_union]
    exact he
  · exact ((finite_mean_growth_zero_mass_lt_one_of_xlogx ν hm hmfin hlog).ne (Set.mem_singleton_iff.mp he)).elim

/-- Actual extinction entails an eventually zero normalized path and
hence the actual almost-sure limit is zero. Equality of the two genuine
event masses proves full a.e. equivalence, not just probability equality. -/
theorem finite_mean_growth_zero_iff_extinction_of_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    ∀ᵐ x ∂infinitePi (fun _ : Label=>ν),
      finite_mean_growth_limit ν x=0 ↔ ∃ n : ℕ,generation_size n x=0 := by
  let P := infinitePi (fun _ : Label=>ν)
  let R := finite_mean_growth_zero_event ν
  let E := finite_mean_original_extinction
  have hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  have hsub : E ≤ᵐ[P] R := by
    filter_upwards [finite_mean_growth_ae_tendsto ν hm0 hmfin] with x hx
    intro he
    obtain ⟨n,hn⟩ := (show ∃ n,generation_size n x=0 from he)
    have hzero : (fun k=>finite_mean_growth_weight ν k x)=ᶠ[atTop] (fun _=>0) := by
      filter_upwards [eventually_ge_atTop n] with k hk
      have hnk : x∈branching_empty_event (fun v x=>x v) k :=
        branching_empty_event_mono (fun v (x : Label→ℕ)=>x v) hk hn
      have hnk' : generation_size k x=0 := hnk
      simp [finite_mean_growth_weight,hnk']
    have ht : Tendsto (fun k=>finite_mean_growth_weight ν k x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' hzero.symm
    exact tendsto_nhds_unique hx ht
  have heq : P R=P E := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (finite_mean_growth_zero_mass_eq_extinction ν hm hmfin hlog)
  have hae : E=ᵐ[P]R := ae_eq_of_ae_subset_of_measure_ge hsub heq.le
    measurableSet_finite_mean_original_extinction.nullMeasurableSet (measure_ne_top _ _)
  exact hae.symm.mem_iff

/-- Exact expected absolute error form of L¹ convergence. -/
theorem finite_mean_growth_L1_integral_error_of_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    Tendsto (fun n=>∫ x,|finite_mean_growth_weight ν n x-finite_mean_growth_limit ν x|
      ∂infinitePi (fun _ : Label=>ν)) atTop (𝓝 0) := by
  let P := infinitePi (fun _ : Label=>ν)
  let W := finite_mean_growth_weight ν
  let L := finite_mean_growth_limit ν
  have hm0 : offspring_mean ν≠0 := ne_of_gt (zero_lt_one.trans hm)
  have he (n : ℕ) : (eLpNorm (W n-L) 1 P).toReal=∫ x,|W n x-L x| ∂P := by
    have hi := (finite_mean_growth_weight_integrable ν hm0 hmfin n).sub
      (finite_mean_growth_limit_integrable ν hm0 hmfin)
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.toReal_ofReal (integral_nonneg fun x=>norm_nonneg _)]
    rfl
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (finite_mean_growth_L1_tendsto_of_xlogx ν hm hmfin hlog)
  change Tendsto (fun n=>(eLpNorm (W n-L) 1 P).toReal) atTop (𝓝 (0:ℝ≥0∞).toReal) at ht
  simpa only [he,ENNReal.toReal_zero,W,L,P] using ht

/-- The stated log⁺ moment and the actual X log X with the conventional
zero contribution at X=0 are the same on natural offspring counts. -/
theorem offspring_xlogx_moment_eq_logPlus (ν : Measure ℕ) :
    offspring_xlogx_moment ν =
      ∫⁻ k : ℕ,ENNReal.ofReal (if k=0 then 0 else (k:ℝ)*max 0 (Real.log (k:ℝ))) ∂ν := by
  apply lintegral_congr
  intro k
  by_cases hk : k=0
  · simp [hk]
  · have hlog : 0≤Real.log (k:ℝ) := Real.log_nonneg
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
    rw [if_neg hk,max_eq_right hlog,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- Full theorem 12.2: for the original i.i.d. labeled supercritical tree
with finite positive first moment and finite X log⁺X moment, the actual
normalized population has its canonical a.s. and L¹ limit of mean one;
the zero-limit event is a.s. precisely actual extinction. -/
theorem supercritical_branching_llogl_sufficiency (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<offspring_mean ν) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν≠∞) :
    (∀ᵐ x ∂infinitePi (fun _ : Label=>ν),
      Tendsto (fun n=>finite_mean_growth_weight ν n x) atTop (𝓝 (finite_mean_growth_limit ν x))) ∧
    Tendsto (fun n=>∫ x,|finite_mean_growth_weight ν n x-finite_mean_growth_limit ν x|
      ∂infinitePi (fun _ : Label=>ν)) atTop (𝓝 0) ∧
    (∫ x,finite_mean_growth_limit ν x ∂infinitePi (fun _ : Label=>ν))=1 ∧
    (∀ᵐ x ∂infinitePi (fun _ : Label=>ν),
      finite_mean_growth_limit ν x=0 ↔ ∃ n : ℕ,generation_size n x=0) :=
  ⟨finite_mean_growth_ae_tendsto ν (ne_of_gt (zero_lt_one.trans hm)) hmfin,
    finite_mean_growth_L1_integral_error_of_xlogx ν hm hmfin hlog,
    finite_mean_growth_limit_expectation_of_xlogx ν hm hmfin hlog,
    finite_mean_growth_zero_iff_extinction_of_xlogx ν hm hmfin hlog⟩

end MathLibrary.Probability.BranchingProcesses
