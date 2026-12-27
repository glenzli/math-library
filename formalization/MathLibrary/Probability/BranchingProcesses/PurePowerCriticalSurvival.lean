import MathLibrary.Probability.BranchingProcesses.CriticalSurvival
import Mathlib.Analysis.Analytic.Binomial

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Signed generalized binomial coefficients for the power of 1-s. -/
noncomputable def signed_binomial (b : ℝ) (k : ℕ) : ℝ :=
  Ring.choose b k * (-1:ℝ)^k

theorem signed_binomial_succ (b : ℝ) (k : ℕ) :
    signed_binomial b (k+1) = signed_binomial b k*((k:ℝ)-b)/(k+1) := by
  unfold signed_binomial
  rw [Ring.choose_eq_smul (n:=k+1),Ring.choose_eq_smul (n:=k)]
  simp only [descPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_sub,
    Polynomial.smeval_X,Polynomial.smeval_natCast,smul_eq_mul,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  rw [mul_inv_rev]
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem signed_binomial_nonneg_after_two (b : ℝ) (hb : 1≤b) (hb2 : b≤2) (k : ℕ) :
    0≤signed_binomial b (k+2) := by
  induction k with
  | zero =>
    rw [show 0+2=1+1 by rfl,signed_binomial_succ]
    simp [signed_binomial]
    nlinarith
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,signed_binomial_succ]
    exact div_nonneg (mul_nonneg ih (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]))
      (by positivity)

noncomputable def pure_power_mass (α c : ℝ) (k : ℕ) : ℝ :=
  (if k=1 then 1 else 0)+c*signed_binomial (1+α) k

theorem pure_power_mass_nonneg {α c : ℝ} (ha : 0<α) (ha1 : α≤1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) (k : ℕ) : 0≤pure_power_mass α c k := by
  cases k with
  | zero => simp [pure_power_mass,signed_binomial,hc.le]
  | succ k =>
    cases k with
    | zero =>
      have h : c*(1+α)≤1 := (le_div_iff₀ (by linarith)).mp hc1
      simp [pure_power_mass,signed_binomial]
      linarith
    | succ k =>
      simp only [pure_power_mass,show k+1+1≠1 by omega,if_false,zero_add]
      exact mul_nonneg hc.le (signed_binomial_nonneg_after_two _ (by linarith) (by linarith) k)

/-- Mathlib's generalized binomial series, specialized to the exact
nonnegative count mass sequence of the manuscript. -/
theorem pure_power_pgf_hasSum_inside (α c : ℝ) {s : ℝ} (hs : s∈Set.Ico 0 1) :
    HasSum (fun k => pure_power_mass α c k * s^k) (s+c*(1-s)^(1+α)) := by
  have hm : -s ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
    simp [Metric.mem_ball,abs_of_nonneg hs.1,hs.2]
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=1+α)).hasSum_sub hm
  simp only [sub_zero,binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] at h
  rw [← sub_eq_add_neg] at h
  have hb : HasSum (fun k => signed_binomial (1+α) k*s^k) ((1-s)^(1+α)) := by
    convert h using 1
    funext k
    rw [signed_binomial,show -s=(-1:ℝ)*s by ring,mul_pow]
    ring
  have hlin : HasSum (fun k : ℕ => if k=1 then s else 0) s := hasSum_ite_eq _ _
  have hsum := hlin.add (hb.mul_left c)
  convert hsum using 1
  funext k
  simp only [pure_power_mass,add_mul,mul_assoc]
  by_cases hk : k=1 <;> simp [hk]

private theorem pure_power_continuousAt_one (α c : ℝ) (ha : 0<α) :
    ContinuousAt (fun s : ℝ => s+c*(1-s)^(1+α)) 1 := by
  exact continuous_id.continuousAt.add
    (continuousAt_const.mul ((continuous_const.sub continuous_id).continuousAt.rpow_const
      (Or.inr (by linarith))))

/-- The exact coefficients constitute a normalized real probability law.
Finite partial sums bounded by the generating function before 1 give
summability; continuity on approach to 1 fixes the mass exactly. -/
theorem pure_power_mass_hasSum {α c : ℝ} (ha : 0<α) (ha1 : α≤1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) :
    HasSum (pure_power_mass α c) 1 := by
  let p := pure_power_mass α c
  have hp := pure_power_mass_nonneg ha ha1 hc hc1
  have hlim : Tendsto (fun s : ℝ => s+c*(1-s)^(1+α)) (𝓝[Ico 0 1] 1) (𝓝 1) := by
    have h := (pure_power_continuousAt_one α c ha).continuousWithinAt
      (s := Ico 0 1)
    change Tendsto _ _ (𝓝 (1+c*(1-1:ℝ)^(1+α))) at h
    simpa [Real.zero_rpow (show 1+α≠0 by linarith)] using h
  have hn : NeBot (𝓝[Ico (0:ℝ) 1] 1) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ico (by norm_num : (0:ℝ)≠1)]
    exact ⟨by norm_num,le_rfl⟩
  letI := hn
  have hpartial (n : ℕ) : ∑ k ∈ Finset.range n,p k ≤ 1 := by
    have hL : Tendsto (fun s : ℝ => ∑ k ∈ Finset.range n,p k*s^k)
        (𝓝[Ico 0 1] 1) (𝓝 (∑ k ∈ Finset.range n,p k)) := by
      have hC : Continuous (fun s : ℝ => ∑ k ∈ Finset.range n,p k*s^k) :=
        continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_id.pow _))
      have h := hC.continuousAt (x:=1) |>.continuousWithinAt (s:=Ico 0 1)
      change Tendsto _ _ (𝓝 (∑ k ∈ Finset.range n,p k*(1:ℝ)^k)) at h
      simpa using h
    apply le_of_tendsto_of_tendsto hL hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := pure_power_pgf_hasSum_inside α c hs
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum (Finset.range n)
      (fun k _ => mul_nonneg (hp k) (pow_nonneg hs.1 _))
  have hsum : Summable p := summable_of_sum_range_le hp hpartial
  have hC : ContinuousOn (pgf p) (Icc 0 1) := by
    apply continuousOn_tsum (u:=p) (f:=fun k s => p k*s^k)
    · intro k
      exact (continuous_const.mul (continuous_id.pow k)).continuousOn
    · exact hsum
    · intro k s hs
      rw [Real.norm_of_nonneg (mul_nonneg (hp k) (pow_nonneg hs.1 _))]
      exact mul_le_of_le_one_right (hp k) (pow_le_one₀ hs.1 hs.2)
  have hT : Tendsto (pgf p) (𝓝[Ico 0 1] 1) (𝓝 (pgf p 1)) :=
    (hC 1 ⟨by norm_num,le_rfl⟩).mono (fun _ hx => ⟨hx.1,hx.2.le⟩)
  have hT' : Tendsto (pgf p) (𝓝[Ico 0 1] 1) (𝓝 1) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (pure_power_pgf_hasSum_inside α c hs).tsum_eq.symm
  have he := tendsto_nhds_unique hT hT'
  have he' : (∑' k,p k)=1 := by simpa [pgf] using he
  rw [← he']
  exact hsum.hasSum


/-- The actual count probability measure of the pure-power family. -/
noncomputable def pure_power_offspring (α c : ℝ) (ha : 0<α) (ha1 : α≤1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (pure_power_mass α c k),by
    have h := pure_power_mass_hasSum ha ha1 hc hc1
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (pure_power_mass_nonneg ha ha1 hc hc1) h.summable,
      h.tsum_eq,ENNReal.ofReal_one]⟩

theorem pure_power_offspring_real_mass (α c : ℝ) (ha : 0<α) (ha1 : α≤1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) (k : ℕ) :
    (pure_power_offspring α c ha ha1 hc hc1).toMeasure.real {k} = pure_power_mass α c k := by
  rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (pure_power_mass_nonneg ha ha1 hc hc1 k)

theorem pure_power_pgf (α c : ℝ) (ha : 0<α) (ha1 : α≤1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    pgf (fun k => (pure_power_offspring α c ha ha1 hc hc1).toMeasure.real {k}) s =
      s+c*(1-s)^(1+α) := by
  simp_rw [pure_power_offspring_real_mass]
  rcases lt_or_eq_of_le hs.2 with h | rfl
  · exact (pure_power_pgf_hasSum_inside α c ⟨hs.1,h⟩).tsum_eq
  · simp [pgf,(pure_power_mass_hasSum ha ha1 hc hc1).tsum_eq,
      Real.zero_rpow (show 1+α≠0 by linarith)]

theorem pure_power_offspring_mean (α c : ℝ) (ha : 0<α) (ha1 : α≤1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) :
    offspring_mean (pure_power_offspring α c ha ha1 hc hc1).toMeasure = 1 := by
  let ν := (pure_power_offspring α c ha ha1 hc hc1).toMeasure
  let p := fun k => ν.real {k}
  have hp (k : ℕ) : 0≤p k := ENNReal.toReal_nonneg
  have hD (s : ℝ) (hs : s ∈ Set.Ico 0 1) :
      extinction_defect p s = 1-c*(1-s)^α := by
    unfold extinction_defect
    rw [pure_power_pgf α c ha ha1 hc hc1 ⟨hs.1,hs.2.le⟩,
      show 1+α=α+1 by ring,Real.rpow_add_one (sub_ne_zero.mpr hs.2.ne')]
    field_simp [sub_ne_zero.mpr hs.2.ne']
    ring
  have hlim : Tendsto (fun s : ℝ => 1-c*(1-s)^α) (𝓝[Set.Ico 0 1] 1) (𝓝 1) := by
    have hC : ContinuousAt (fun s : ℝ => 1-c*(1-s)^α) 1 :=
      continuousAt_const.sub (continuousAt_const.mul
        ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr ha.le)))
    have h := hC.continuousWithinAt (s:=Set.Ico 0 1)
    change Tendsto _ _ (𝓝 (1-c*(1-1:ℝ)^α)) at h
    simpa [Real.zero_rpow ha.ne'] using h
  letI : NeBot (𝓝[Set.Ico (0:ℝ) 1] 1) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ico (by norm_num : (0:ℝ)≠1)]
    exact ⟨by norm_num,le_rfl⟩
  have hpartial (n : ℕ) : ∑ k ∈ Finset.range n,p k*(k:ℝ)≤1 := by
    have hL : Tendsto (fun s : ℝ => ∑ k ∈ Finset.range n,p k*geom_count s k)
        (𝓝[Set.Ico 0 1] 1) (𝓝 (∑ k ∈ Finset.range n,p k*(k:ℝ))) := by
      have hC : Continuous (fun s : ℝ => ∑ k ∈ Finset.range n,p k*geom_count s k) :=
        continuous_finset_sum _ (fun k _ => continuous_const.mul
          (continuous_finset_sum _ fun j _ => continuous_id.pow j))
      have h := hC.continuousAt (x:=1) |>.continuousWithinAt (s:=Set.Ico 0 1)
      change Tendsto _ _ (𝓝 (∑ k ∈ Finset.range n,p k*geom_count 1 k)) at h
      simpa [geom_count] using h
    apply le_of_tendsto_of_tendsto hL hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := extinction_defect_hasSum hp (offspring_mass_hasSum ν) hs
    rw [← hD s hs,← h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun k _ => mul_nonneg (hp k)
      (Finset.sum_nonneg fun j _ => pow_nonneg hs.1 j))
  have hsum : Summable (fun k => p k*(k:ℝ)) :=
    summable_of_sum_range_le (fun k => mul_nonneg (hp k) (Nat.cast_nonneg _)) hpartial
  have hbound : (∑' k,p k*(k:ℝ)) ≤ 1 := hsum.tsum_le_of_sum_range_le hpartial
  have he : offspring_mean ν = ENNReal.ofReal (∑' k,p k*(k:ℝ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hp k) (Nat.cast_nonneg _)) hsum,
      offspring_mean]
    congr 1
    funext k
    rw [ENNReal.ofReal_mul (hp k),ENNReal.ofReal_natCast]
    change _ = ENNReal.ofReal (ν {k}).toReal * _
    rw [ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact mul_comm _ _
  have hfin : offspring_mean ν ≠ ∞ := by rw [he]; exact ENNReal.ofReal_ne_top
  have hlower : 1≤(offspring_mean ν).toReal := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← hD s hs]
    exact extinction_defect_le_mean ν hfin hs
  have hle : offspring_mean ν ≤ 1 := by
    rw [he,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hbound
  have hge : 1≤offspring_mean ν := by
    have h := ENNReal.ofReal_le_ofReal hlower
    simpa [ENNReal.ofReal_toReal hfin] using h
  exact le_antisymm hle hge

/-- The pure-power survival map sends positive values at most one to
strictly smaller positive values. -/
noncomputable def pure_power_survival_map (α c u : ℝ) : ℝ :=
  u-c*u^(1+α)

theorem pure_power_survival_map_bounds {α c u : ℝ} (ha : 0<α)
    (hc : 0<c) (hc1 : c≤1/(1+α)) (hu : u∈Set.Ioc 0 1) :
    0<pure_power_survival_map α c u ∧ pure_power_survival_map α c u<u := by
  have hc' : c<1 := hc1.trans_lt (by
    apply (div_lt_iff₀ (by linarith : 0<1+α)).mpr
    linarith)
  have hr : u^α≤1 := Real.rpow_le_one hu.1.le hu.2 ha.le
  have hr0 : 0<u^α := Real.rpow_pos_of_pos hu.1 _
  have hcu : c*u^α<1 := (mul_le_of_le_one_right hc.le hr).trans_lt hc'
  unfold pure_power_survival_map
  rw [Real.rpow_add hu.1,Real.rpow_one]
  constructor
  · have h := mul_pos hu.1 (sub_pos.mpr hcu)
    linarith only [h,show u*(1-c*u^α)=u-c*(u*u^α) by ring]
  · exact sub_lt_self _ (mul_pos hc (mul_pos hu.1 hr0))

/-- Actual positive survival probabilities obey the pure-power
recursion and tend to zero, obtained from the given offspring count law. -/
theorem pure_power_survival_controls {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α c : ℝ} (ha : 0<α) (ha1 : α≤1) (hc : 0<c) (hc1 : c≤1/(1+α))
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (hi : iIndepFun X μ)
    (hlaw : ∀ v,μ.map (X v)=(pure_power_offspring α c ha ha1 hc hc1).toMeasure) :
    let u := branching_survival_probability μ X
    (∀ n, u n∈Set.Ioc 0 1) ∧
    (∀ n,u (n+1)=pure_power_survival_map α c (u n)) ∧
    Tendsto u atTop (𝓝 0) := by
  dsimp only
  let u := branching_survival_probability μ X
  let ν := (pure_power_offspring α c ha ha1 hc hc1).toMeasure
  have hu0 : u 0=1 := by
    change branching_survival_probability μ X 0=1
    rw [branching_survival_probability_eq_positive]
    simp [generation_size,probReal_univ]
  have hrec (n : ℕ) (hun : u n∈Set.Ioc 0 1) :
      u (n+1)=pure_power_survival_map α c (u n) := by
    change branching_survival_probability μ X (n+1)=pure_power_survival_map α c (u n)
    rw [branching_survival_probability_succ μ ν X hm hi hlaw,survival_pgf,
      pure_power_pgf α c ha ha1 hc hc1 (show 1-u n ∈ Set.Icc 0 1 from
        ⟨sub_nonneg.mpr hun.2,by linarith [hun.1]⟩),pure_power_survival_map,sub_sub_cancel]
    ring
  have hp (n : ℕ) : u n∈Set.Ioc 0 1 := by
    induction n with
    | zero => rw [hu0]; exact ⟨by norm_num,le_rfl⟩
    | succ n ih =>
      rw [hrec n ih]
      have hb := pure_power_survival_map_bounds ha hc hc1 ih
      exact ⟨hb.1,hb.2.le.trans ih.2⟩
  have hR (n : ℕ) := hrec n (hp n)
  have hanti : Antitone u := antitone_nat_of_succ_le (fun n => by
    rw [hR n]
    exact (pure_power_survival_map_bounds ha hc hc1 (hp n)).2.le)
  have hbdd : BddBelow (Set.range u) := ⟨0,by
    rintro _ ⟨n,rfl⟩; exact (hp n).1.le⟩
  let l := ⨅ n,u n
  have hl : Tendsto u atTop (𝓝 l) := tendsto_atTop_ciInf hanti hbdd
  have hl0 : 0≤l := le_ciInf fun n => (hp n).1.le
  have hcont : ContinuousAt (pure_power_survival_map α c) l := by
    exact continuous_id.continuousAt.sub
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by linarith))))
  have hlim2 : Tendsto (fun n => u (n+1)) atTop (𝓝 l) :=
    hl.comp (tendsto_add_atTop_nat 1)
  simp_rw [hR] at hlim2
  have hlim3 : Tendsto (fun n => pure_power_survival_map α c (u n)) atTop
      (𝓝 (pure_power_survival_map α c l)) := hcont.tendsto.comp hl
  have he := tendsto_nhds_unique hlim2 hlim3
  have hlz : l=0 := by
    by_contra hn
    have hpos : 0<l := lt_of_le_of_ne hl0 (Ne.symm hn)
    have hcpos := mul_pos hc (Real.rpow_pos_of_pos hpos (1+α))
    unfold pure_power_survival_map at he
    linarith
  exact ⟨hp,hR,hlz ▸ hl⟩


/-- One-step power reciprocal drift, derived from an actual derivative
at zero, for arbitrary positive α. -/
theorem pure_power_reciprocal_drift (α c : ℝ) (ha : 0<α) :
    Tendsto (fun u : ℝ => (pure_power_survival_map α c u)^(-α)-u^(-α))
      (𝓝[Set.Ioi 0] 0) (𝓝 (α*c)) := by
  let f := fun x : ℝ => (1-c*x)^(-α)
  have hd : HasDerivAt f (α*c) 0 := by
    have h0 : HasDerivAt (fun x : ℝ => 1-c*x) (-c) 0 := by
      simpa using (hasDerivAt_const (x:=(0:ℝ)) (c:=(1:ℝ))).sub
        ((hasDerivAt_id 0).const_mul c)
    have h := h0.rpow_const (p:=-α) (Or.inl (by simp))
    simpa [f,mul_comm c α] using h
  have hs := hd.tendsto_slope_zero_right
  have hs' : Tendsto (fun x : ℝ => x⁻¹*((1-c*x)^(-α)-1)) (𝓝[Set.Ioi 0] 0)
      (𝓝 (α*c)) := by
    simpa [f,smul_eq_mul] using hs
  have hp : Tendsto (fun u : ℝ => u^α) (𝓝[Set.Ioi 0] 0)
      (𝓝[Set.Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Tendsto (fun u : ℝ => u) (𝓝[Set.Ioi 0] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa [Real.zero_rpow ha.ne'] using h.rpow_const (p:=α) (Or.inr ha.le)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Real.rpow_pos_of_pos hu _
  have h := hs'.comp hp
  apply h.congr'
  have hε : ∀ᶠ u : ℝ in 𝓝[Set.Ioi 0] 0, c*u^α<1 := by
    have hh : Tendsto (fun u : ℝ => c*u^α) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      simpa using (hp.mono_right nhdsWithin_le_nhds).const_mul c
    exact hh.eventually_lt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,hε] with u hu hcu
  have hu' : 0<u := hu
  have he : pure_power_survival_map α c u=u*(1-c*u^α) := by
    unfold pure_power_survival_map
    rw [Real.rpow_add hu',Real.rpow_one]
    ring
  simp only [Function.comp_apply,he,Real.mul_rpow hu'.le (sub_nonneg.mpr hcu.le),Real.rpow_neg hu'.le]
  ring

/-- Telescoping + Cesàro gives the exact normalized power-reciprocal
limit. No asymptotic is assumed in its hypotheses. -/
theorem pure_power_reciprocal_sequence_limit (u : ℕ → ℝ)
    {α c : ℝ} (ha : 0<α)
    (hu : ∀ n,0<u n) (hlim : Tendsto u atTop (𝓝 0))
    (hrec : ∀ n,u (n+1)=pure_power_survival_map α c (u n)) :
    Tendsto (fun n : ℕ => (u n)^(-α)/(n:ℝ)) atTop (𝓝 (α*c)) := by
  have hin : Tendsto u atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hu⟩
  let d := fun n => (u (n+1))^(-α)-(u n)^(-α)
  have hd : Tendsto d atTop (𝓝 (α*c)) := by
    have h := (pure_power_reciprocal_drift α c ha).comp hin
    simpa [d,hrec,Function.comp_def] using h
  have htel (n : ℕ) : ∑ i ∈ Finset.range n,d i = (u n)^(-α)-(u 0)^(-α) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      dsimp [d]
      ring
  have hce := hd.cesaro
  simp_rw [htel] at hce
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*(u 0)^(-α)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ((u 0)^(-α))
  have h := hce.add h0
  simp only [add_zero] at h
  refine h.congr fun n => ?_
  rw [mul_sub,sub_add_cancel,div_eq_mul_inv,mul_comm]

/-- Actual single-root pure-power critical family, proved extinction
almost surely and exact survival asymptotic u_n ~ (α c n)^(-1/α). -/
theorem pure_power_critical_survival {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α c : ℝ} (ha : 0<α) (ha1 : α≤1) (hc : 0<c) (hc1 : c≤1/(1+α))
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (hi : iIndepFun X μ)
    (hlaw : ∀ v,μ.map (X v)=(pure_power_offspring α c ha ha1 hc hc1).toMeasure) :
    let u := branching_survival_probability μ X
    (∀ᵐ ω ∂μ, ∃ n,generation_size n (fun v => X v ω)=0) ∧
    Tendsto (fun n => u n / (α*c*(n:ℝ))^(-1/α)) atTop (𝓝 1) := by
  dsimp only
  let u := branching_survival_probability μ X
  obtain ⟨hU,hrec,hlim⟩ := pure_power_survival_controls μ ha ha1 hc hc1 X hm hi hlaw
  have hu (n : ℕ) : 0<u n := (hU n).1
  have hac : 0<α*c := mul_pos ha hc
  have hr := pure_power_reciprocal_sequence_limit u ha hu hlim hrec
  have hdiv : Tendsto (fun n => ((u n)^(-α)/(n:ℝ))/(α*c)) atTop (𝓝 1) := by
    simpa [hac.ne'] using hr.div_const (α*c)
  have hp := hdiv.rpow_const (p:=-1/α) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hp
  have hasym : Tendsto (fun n => u n/(α*c*(n:ℝ))^(-1/α)) atTop (𝓝 1) := by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have he : (u n)^(-α)/(n:ℝ)/(α*c) = (u n)^(-α)/(α*c*(n:ℝ)) := by
      rw [div_div,mul_comm (n:ℝ)]
    rw [he,Real.div_rpow (Real.rpow_nonneg (hu n).le _) (mul_nonneg hac.le hn'.le),
      ← Real.rpow_mul (hu n).le,show -α*(-1/α)=1 by field_simp [ha.ne'],Real.rpow_one]
  let E := branching_empty_event X
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_branching_empty_event X hm n
  have hR : Tendsto (fun n => μ.real (E n)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds.sub hlim (a:=(1:ℝ))
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    have he := branching_survival_probability_eq μ X hm n
    change u n=1-μ.real (E n) at he
    linarith
  have hUnion := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n,E n))).comp
    (tendsto_measure_iUnion_atTop (branching_empty_event_mono X))
  have hm1 : (μ (⋃ n,E n)).toReal=1 := tendsto_nhds_unique hUnion hR
  have hprob : μ (⋃ n,E n)=1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),hm1,ENNReal.ofReal_one]
  have hae : ∀ᵐ ω ∂μ,ω∈⋃ n,E n := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hE)).mpr hprob
  refine ⟨?_,hasym⟩
  filter_upwards [hae] with ω hω
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
  exact ⟨n,hn⟩


/-- For α<1 the actual count law has infinite second moment: otherwise
its finite quadratic-defect limit contradicts the pure-power divergence. -/
theorem pure_power_offspring_second_infinite (α c : ℝ) (ha : 0<α) (ha1 : α<1)
    (hc : 0<c) (hc1 : c≤1/(1+α)) :
    offspring_second_moment (pure_power_offspring α c ha ha1.le hc hc1).toMeasure = ∞ := by
  let ν := (pure_power_offspring α c ha ha1.le hc hc1).toMeasure
  let p := fun k => ν.real {k}
  by_contra hfin
  have hm : offspring_mean ν=1 := pure_power_offspring_mean α c ha ha1.le hc hc1
  have hmfin : offspring_mean ν≠∞ := by rw [hm]; simp
  have hmean : HasSum (fun k : ℕ => p k*(k:ℝ)) 1 := by
    have h := ENNReal.hasSum_toReal hmfin
    rw [← ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k : ℝ≥0∞) * ν {k})
      (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top ν {k}))] at h
    change HasSum (fun k : ℕ => ((k : ℝ≥0∞) * ν {k}).toReal) (offspring_mean ν).toReal at h
    simpa [hm,ENNReal.toReal_mul,Measure.real,p,mul_comm] using h
  have hsecond : Summable (fun k : ℕ => p k*(k:ℝ)^2) := by
    have h := (ENNReal.hasSum_toReal hfin).summable
    simpa [p,ENNReal.toReal_mul,ENNReal.toReal_pow,Measure.real,mul_comm] using h
  have hlim := critical_defect_limit (fun _ => ENNReal.toReal_nonneg)
    (offspring_mass_hasSum ν) hmean hsecond
  letI : NeBot (𝓝[Set.Ioc (0:ℝ) 1] 0) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioc (by norm_num : (0:ℝ)≠1)]
    exact ⟨le_rfl,by norm_num⟩
  have htop : Tendsto (fun u : ℝ => c*u^(α-1)) (𝓝[Set.Ioc 0 1] 0) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr ha1)).const_mul_atTop hc).mono_left
      (nhdsWithin_mono _ fun _ hu => hu.1)
  have he : Tendsto (fun u : ℝ => (u-survival_pgf p u)/u^2)
      (𝓝[Set.Ioc 0 1] 0) atTop := by
    apply htop.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0<u := hu.1
    unfold survival_pgf
    rw [pure_power_pgf α c ha ha1.le hc hc1 (show 1-u∈Set.Icc 0 1 from
      ⟨sub_nonneg.mpr hu.2,by linarith⟩),sub_sub_cancel]
    have hx : u-(1-(1-u+c*u^(1+α)))=c*u^(1+α) := by ring
    rw [hx,show u^2=u^(2:ℝ) by norm_num [Real.rpow_natCast]]
    rw [mul_div_assoc,← Real.rpow_sub hu']
    congr 2
    ring
  exact not_tendsto_nhds_of_tendsto_atTop he _ hlim

theorem pure_power_quadratic_mass (c : ℝ) (k : ℕ) :
    pure_power_mass 1 c k = if k=0 then c else if k=1 then 1-2*c else if k=2 then c else 0 := by
  unfold pure_power_mass signed_binomial
  rw [show (1:ℝ)+1=((2:ℕ):ℝ) by norm_num,Ring.choose_natCast]
  rcases k with _ | k
  · norm_num
  rcases k with _ | k
  · norm_num
    ring
  rcases k with _ | k
  · norm_num
  rw [Nat.choose_eq_zero_of_lt (show 2<k+1+1+1 by omega)]
  simp

theorem pure_power_quadratic_variance (c : ℝ) (hc : 0<c) (hc1 : c≤1/(1+1:ℝ)) :
    ProbabilityTheory.variance (fun k : ℕ => (k:ℝ))
        (pure_power_offspring 1 c (by norm_num) le_rfl hc hc1).toMeasure = 2*c := by
  let ν := (pure_power_offspring 1 c (by norm_num) le_rfl hc hc1).toMeasure
  have hm : offspring_mean ν=1 := pure_power_offspring_mean 1 c (by norm_num) le_rfl hc hc1
  rw [← critical_variance_eq_variance ν hm]
  unfold critical_variance
  have hmass (k : ℕ) : ν.real {k}=pure_power_mass 1 c k := pure_power_offspring_real_mass _ _ _ _ _ _ _
  simp_rw [hmass,pure_power_quadratic_mass]
  rw [tsum_eq_sum (s:=Finset.range 3)]
  · norm_num [Finset.sum_range_succ]
    ring
  · intro k hk
    have h : 3≤k := Nat.not_lt.mp (fun hlt => hk (Finset.mem_range.mpr hlt))
    simp [show k≠0 by omega,show k≠1 by omega,show k≠2 by omega]

end MathLibrary.Probability.BranchingProcesses
