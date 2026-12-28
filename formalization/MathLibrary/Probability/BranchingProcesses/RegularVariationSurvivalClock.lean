import MathLibrary.Probability.BranchingProcesses.ImmigrationStationaryLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- Critical PGF defect, with a harmless continuous extension outside
the unit interval (all branching arguments lie in the unit interval). -/
noncomputable def branching_regular_defect (ν : Measure ℕ) (u : ℝ) : ℝ :=
  let v := max 0 (min 1 u)
  pgf (fun k=>ν.real {k}) (1-v)-1+v

theorem branching_regular_defect_eq (ν : Measure ℕ) {u : ℝ} (hu : u∈Set.Icc 0 1) :
    branching_regular_defect ν u=pgf (fun k=>ν.real {k}) (1-u)-1+u := by
  simp [branching_regular_defect,min_eq_right hu.2,max_eq_right hu.1]

theorem branching_regular_defect_continuous (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Continuous (branching_regular_defect ν) := by
  let v := fun u : ℝ=>max 0 (min 1 u)
  have hv : Continuous v := continuous_const.max (continuous_const.min continuous_id)
  have hvm (u : ℝ) : v u∈Set.Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hmap : MapsTo (fun u=>1-v u) Set.univ (Set.Icc 0 1) := by
    intro u _
    exact ⟨sub_nonneg.mpr (hvm u).2,by linarith [(hvm u).1]⟩
  have h := (pgf_properties (fun _=>measureReal_nonneg (μ:=ν)) (offspring_mass_hasSum ν)).2.2.1
  have hg := h.comp (continuous_const.sub hv).continuousOn hmap
  exact ((continuousOn_univ.mp hg).sub continuous_const).add hv

private theorem branching_regular_mean_integrable (ν : Measure ℕ) (hmean : offspring_mean ν=1) :
    Integrable (fun k : ℕ=>(k:ℝ)) ν := by
  have h : (∫⁻ k : ℕ,(k:ℝ≥0∞) ∂ν)≠⊤ := by
    rw [← offspring_mean_eq_lintegral,hmean]
    exact ENNReal.one_ne_top
  simpa using integrable_toReal_of_lintegral_ne_top
    (measurable_of_countable (fun k : ℕ=>(k:ℝ≥0∞))).aemeasurable h

private theorem branching_regular_mean_real (ν : Measure ℕ) (hmean : offspring_mean ν=1) :
    immigration_count_mean ν=1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (branching_regular_mean_integrable ν hmean)
    (ae_of_all _ fun k=>Nat.cast_nonneg k)
  simp_rw [ENNReal.ofReal_natCast] at h
  rw [← offspring_mean_eq_lintegral,hmean] at h
  change ENNReal.ofReal (immigration_count_mean ν)=1 at h
  have he := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal (immigration_count_mean_nonneg ν)] using he

theorem branching_regular_defect_factored (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) {u : ℝ} (hu : u∈Set.Icc 0 1) :
    branching_regular_defect ν u=u*(1-immigration_defect_coefficient ν u) := by
  rw [branching_regular_defect_eq ν hu,immigration_pgf_exact_first_defect ν
    (branching_regular_mean_integrable ν hmean) hu]
  ring

theorem branching_regular_defect_pos (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {u : ℝ} (hu : u∈Set.Ioc 0 1) : 0< branching_regular_defect ν u := by
  have h := pgf_strictly_above_self_of_mean_le_one ν (by rw [hmean]) hne
    (s:=1-u) ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩
  rw [branching_regular_defect_eq ν ⟨hu.1.le,hu.2⟩]
  linarith

/-- Monotonicity of the actual defect follows directly from the
integrable finite geometric sums and mean one, not a second moment. -/
theorem branching_regular_defect_mono (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) : MonotoneOn (branching_regular_defect ν) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  let B := immigration_defect_coefficient ν
  have hβ := branching_regular_mean_real ν hmean
  have hi := branching_regular_mean_integrable ν hmean
  have hBx := immigration_defect_coefficient_bounds ν hi hx
  have hBy := immigration_defect_coefficient_bounds ν hi hy
  have hB : B y≤ B x := by
    unfold B immigration_defect_coefficient
    have hI (u : ℝ) (hu : u∈Set.Icc 0 1) :
        Integrable (fun k : ℕ=>geom_count (1-u) k) ν := by
      apply hi.mono' (measurable_of_countable _).aestronglyMeasurable
      exact ae_of_all _ fun k=>by
        have hs : 1-u∈Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩
        have hpos : 0≤ geom_count (1-u) k := Finset.sum_nonneg fun _ _=>pow_nonneg hs.1 _
        rw [Real.norm_of_nonneg hpos]
        calc
          geom_count (1-u) k≤ ∑ _j∈Finset.range k,(1:ℝ) :=
            Finset.sum_le_sum fun j _=>pow_le_one₀ hs.1 hs.2
          _=_:=by simp
    apply integral_mono (hI y hy) (hI x hx)
    intro k
    exact Finset.sum_le_sum fun j _=>pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith) j
  have h1 : 0≤1-B x := by
    change 0≤1-immigration_defect_coefficient ν x
    linarith [hBx.2]
  have h2 : 1-B x≤1-B y := by linarith
  rw [branching_regular_defect_factored ν hmean hx,branching_regular_defect_factored ν hmean hy]
  exact mul_le_mul hxy h2 h1 hy.1

theorem branching_regular_defect_ratio_zero (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) :
    Tendsto (fun u=>branching_regular_defect ν u/u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let hi := branching_regular_mean_integrable ν hmean
  have h := immigration_defect_coefficient_tendsto ν hi
  rw [branching_regular_mean_real ν hmean] at h
  have h' : Tendsto (fun u=>1-immigration_defect_coefficient ν u)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₁ := h.const_sub 1
    simp only [sub_self] at h₁
    apply h₁.mono_left
    rw [← nhdsWithin_Ioc_eq_nhdsGT (show (0:ℝ)<1 by norm_num)]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  refine h'.congr' ?_
  rw [← nhdsWithin_Ioc_eq_nhdsGT (show (0:ℝ)<1 by norm_num)]
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [branching_regular_defect_factored ν hmean ⟨hu.1.le,hu.2⟩]
  field_simp [hu.1.ne']

/-- Actual one-ancestor survival probability on a complete iid tree. -/
noncomputable def branching_regular_q (ν : Measure ℕ) (n : ℕ) : ℝ :=
  branching_survival_probability (immigration_root_tree_measure ν) (fun v S=>S v) n

theorem branching_regular_q_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    branching_regular_q ν 0=1 := by
  rw [branching_regular_q,branching_survival_probability,branching_empty_event_zero]
  simp [probReal_univ]

theorem branching_regular_q_succ (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    branching_regular_q ν (n+1)=branching_regular_q ν n-
      branching_regular_defect ν (branching_regular_q ν n) := by
  let P := immigration_root_tree_measure ν
  have h := branching_survival_probability_succ P ν (fun v S=>S v)
    (fun _=>measurable_pi_apply _)
    (iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id))
    (fun _=>infinitePi_map_eval _ _) n
  have hn : branching_regular_q ν n∈Set.Icc 0 1 :=
    ⟨measureReal_nonneg,measureReal_le_one⟩
  change branching_regular_q ν (n+1)=_ at h
  rw [branching_regular_defect_eq ν hn,h,survival_pgf]
  change 1-pgf (fun k=>ν.real {k}) (1-branching_regular_q ν n)=_
  ring

theorem branching_regular_q_controls (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1) :
    (∀ n,branching_regular_q ν n∈Set.Ioc 0 1) ∧
    StrictAnti (branching_regular_q ν) ∧
    Tendsto (branching_regular_q ν) atTop (𝓝 0) := by
  let P := immigration_root_tree_measure ν
  let X := fun v : Label=>fun S : Label→ℕ=>S v
  have hp (n : ℕ) : 0< branching_regular_q ν n := by
    apply lt_of_le_of_ne (show 0≤branching_regular_q ν n from measureReal_nonneg)
    intro h
    have h' : P.real {S | 0< generation_size n S}=0 := by
      have hh := branching_survival_probability_eq_positive P X n
      change branching_regular_q ν n=_ at hh
      rw [← hh,← h]
    have hzero : P {S | 0< generation_size n S}=0 :=
      (MeasureTheory.measureReal_eq_zero_iff (measure_ne_top _ _)).mp h'
    have hAE : ∀ᵐ S ∂P,generation_size n S=0 := by
      rw [ae_iff]
      have he : {S : Label→ℕ | ¬generation_size n S=0}={S | 0< generation_size n S} := by
        ext S; simp
      rw [he]
      exact hzero
    have hm := immigration_age_root_extended_mean ν n
    change (∫⁻ S,(generation_size n S:ℝ≥0∞) ∂P)=_ at hm
    rw [hmean,one_pow] at hm
    have hz : (∫⁻ S,(generation_size n S:ℝ≥0∞) ∂P)=0 :=
      lintegral_eq_zero_of_ae_eq_zero (hAE.mono fun S hS=>by simp [hS])
    rw [hz] at hm
    exact zero_ne_one hm
  have hpos (n : ℕ) : branching_regular_q ν n∈Set.Ioc 0 1 := ⟨hp n,measureReal_le_one⟩
  refine ⟨hpos,strictAnti_nat_of_succ_lt fun n=>?_,?_⟩
  · rw [branching_regular_q_succ]
    exact sub_lt_self _ (branching_regular_defect_pos ν hmean hne (hpos n))
  · have hq := (branching_mean_extinction_criterion P ν X (fun _=>measurable_pi_apply _)
      (iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id))
      (fun _=>infinitePi_map_eval _ _) hne).mpr (by rw [hmean])
    have ht : Tendsto (fun n=>P.real (branching_empty_event X n)) atTop (𝓝 1) := by
      rw [← hq]
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop (branching_empty_event_mono X))
    have h := ht.const_sub 1
    simp only [sub_self] at h
    exact h.congr fun n=>(branching_survival_probability_eq P X (fun _=>measurable_pi_apply _) n).symm

/-- Genuine regular variation at the positive-side origin. -/
def RegularVariationAtZero (r : ℝ→ℝ) (ρ : ℝ) : Prop :=
  ∀ a>0,Tendsto (fun u=>r (a*u)/r u) (𝓝[>] (0:ℝ)) (𝓝 (a^ρ))

noncomputable def regular_survival_clock (r : ℝ→ℝ) (U u : ℝ) : ℝ :=
  ∫ v in u..U,(r v)⁻¹


private theorem regular_clock_integrable {r : ℝ→ℝ}
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hp : ∀ u∈Set.Ioc 0 1,0< r u)
    {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    IntervalIntegrable (fun v=>(r v)⁻¹) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact (hc.inv₀ fun u hu=>(hp u hu).ne').mono fun u hu=>⟨hx.trans_le hu.1,hu.2.trans hy⟩

/-- The source one-step integral clock bounds, using only positivity,
monotonicity and the literal recurrence interval. -/
theorem regular_survival_clock_step {r : ℝ→ℝ}
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hr : MonotoneOn r (Set.Icc 0 1))
    (hp : ∀ u∈Set.Ioc 0 1,0< r u)
    {U u : ℝ} (hU : U≤1) (hu : u≤U) (hg : 0<u-r u) (hu0 : 0<u) :
    1≤regular_survival_clock r U (u-r u)-regular_survival_clock r U u ∧
    regular_survival_clock r U (u-r u)-regular_survival_clock r U u≤ r u/r (u-r u) := by
  have hu1 : u≤1 := hu.trans hU
  have hru : 0< r u := hp u ⟨hu0,hu1⟩
  have hle : u-r u≤u := sub_le_self _ hru.le
  have hrl : 0< r (u-r u) := hp _ ⟨hg,hle.trans hu1⟩
  have hI := regular_clock_integrable hc hp hg hle hu1
  have hI2 := regular_clock_integrable hc hp hu0 hu hU
  have he := intervalIntegral.integral_add_adjacent_intervals hI hI2
  have hdiff : regular_survival_clock r U (u-r u)-regular_survival_clock r U u=
      ∫ v in (u-r u)..u,(r v)⁻¹ := by
    unfold regular_survival_clock
    linarith
  rw [hdiff]
  have hlo : (∫ _ in (u-r u)..u,(r u)⁻¹)≤∫ v in (u-r u)..u,(r v)⁻¹ := by
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const hI
    intro v hv
    have hrv : 0< r v := hp v ⟨hg.trans_le hv.1,hv.2.trans hu1⟩
    exact inv_le_inv₀ hru hrv |>.mpr (hr ⟨(hg.trans_le hv.1).le,hv.2.trans hu1⟩ ⟨hu0.le,hu1⟩ hv.2)
  have hhi : (∫ v in (u-r u)..u,(r v)⁻¹)≤∫ _ in (u-r u)..u,(r (u-r u))⁻¹ := by
    apply intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
    intro v hv
    have hrv : 0< r v := hp v ⟨hg.trans_le hv.1,hv.2.trans hu1⟩
    exact inv_le_inv₀ hrv hrl |>.mpr (hr ⟨hg.le,hle.trans hu1⟩ ⟨(hg.trans_le hv.1).le,hv.2.trans hu1⟩ hv.1)
  rw [intervalIntegral.integral_const] at hlo hhi
  simp only [smul_eq_mul,sub_sub_cancel] at hlo hhi
  rw [mul_inv_cancel₀ hru.ne'] at hlo
  exact ⟨hlo,by simpa [div_eq_mul_inv] using hhi⟩

private theorem rv_near_zero_eventually_le {U : ℝ} (hU : 0<U) :
    ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),u∈Set.Ioc 0 U := by
  rw [← nhdsWithin_Ioc_eq_nhdsGT hU]
  exact self_mem_nhdsWithin

/-- A moving multiplier tending to one can be handled by monotonicity
and pointwise regular variation; no uniform convergence theorem assumed. -/
theorem regular_defect_shift_ratio {r : ℝ→ℝ} {ρ : ℝ} (_hρ : 0<ρ)
    (hr : MonotoneOn r (Set.Icc 0 1)) (hp : ∀ u∈Set.Ioc 0 1,0< r u)
    (hz : Tendsto (fun u=>r u/u) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hreg : RegularVariationAtZero r ρ) :
    Tendsto (fun u=>r (u-r u)/r u) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have he (a : ℝ) (ha0 : 0<a) (ha1 : a<1) :
      ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),a^ρ/2<r (u-r u)/r u ∧ r (u-r u)/r u≤1 := by
    have h1 : ∀ᶠ u in 𝓝[>] (0:ℝ),r u/u<1-a := hz.eventually (gt_mem_nhds (sub_pos.mpr ha1))
    have h2 : ∀ᶠ u in 𝓝[>] (0:ℝ),a^ρ/2<r (a*u)/r u :=
      (hreg a ha0).eventually (lt_mem_nhds (by linarith [Real.rpow_pos_of_pos ha0 ρ]))
    filter_upwards [h1,h2,rv_near_zero_eventually_le (show (0:ℝ)<1 by norm_num)] with u hx hy hu
    have hru := hp u hu
    have hmul : a*u≤u-r u := by
      have h := (div_lt_iff₀ hu.1).mp hx
      nlinarith
    have hpos : 0<a*u := mul_pos ha0 hu.1
    have hle : u-r u≤u := sub_le_self _ hru.le
    have haU : a*u∈Set.Icc 0 1 := ⟨hpos.le,hmul.trans (hle.trans hu.2)⟩
    have hbU : u-r u∈Set.Icc 0 1 := ⟨hpos.le.trans hmul,hle.trans hu.2⟩
    refine ⟨hy.trans_le (div_le_div_of_nonneg_right (hr haU hbU hmul) hru.le),?_⟩
    exact (div_le_iff₀ hru).mpr (by simpa using hr hbU ⟨hu.1.le,hu.2⟩ hle)
  rw [tendsto_order]
  refine ⟨?_,?_⟩
  · intro b hb
    have hcont : Tendsto (fun a : ℝ=>a^ρ) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
    have hbA : ∀ᶠ a : ℝ in 𝓝[<] 1,b < a^ρ := hcont.eventually (lt_mem_nhds hb)
    have hpos : ∀ᶠ a : ℝ in 𝓝[<] 1,0<a :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨a,ha0,ha1,hba⟩ : ∃ a : ℝ,0<a ∧ a<1 ∧ b < a^ρ :=
      (show ∀ᶠ a : ℝ in 𝓝[<] 1,0<a ∧ a<1 ∧ b < a^ρ from by
        filter_upwards [hpos,self_mem_nhdsWithin,hbA] with a h0 h1 h2
        exact ⟨h0,h1,h2⟩).exists
    have h1 : ∀ᶠ u in 𝓝[>] (0:ℝ),r u/u<1-a := hz.eventually (gt_mem_nhds (sub_pos.mpr ha1))
    have h2 : ∀ᶠ u in 𝓝[>] (0:ℝ),b< r (a*u)/r u :=
      (hreg a ha0).eventually (lt_mem_nhds hba)
    filter_upwards [h1,h2,rv_near_zero_eventually_le (show (0:ℝ)<1 by norm_num)] with u hx hy hu
    have hru := hp u hu
    have hmul : a*u≤u-r u := by
      have h := (div_lt_iff₀ hu.1).mp hx
      nlinarith
    have hposu : 0<a*u := mul_pos ha0 hu.1
    have hle : u-r u≤u := sub_le_self _ hru.le
    exact hy.trans_le (div_le_div_of_nonneg_right
      (hr ⟨hposu.le,hmul.trans (hle.trans hu.2)⟩ ⟨hposu.le.trans hmul,hle.trans hu.2⟩ hmul) hru.le)
  · intro b hb
    filter_upwards [he (1/2) (by norm_num) (by norm_num)] with u hu
    exact hu.2.trans_lt hb

theorem regular_survival_clock_step_tendsto {r : ℝ→ℝ} {ρ U : ℝ} (hρ : 0<ρ)
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hr : MonotoneOn r (Set.Icc 0 1))
    (hp : ∀ u∈Set.Ioc 0 1,0< r u) (hU : U∈Set.Ioc 0 1)
    (hz : Tendsto (fun u=>r u/u) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hreg : RegularVariationAtZero r ρ) :
    Tendsto (fun u=>regular_survival_clock r U (u-r u)-regular_survival_clock r U u)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hratio := regular_defect_shift_ratio hρ hr hp hz hreg
  have hinv := hratio.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hgood : ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Set.Ioc 0 U ∧ 0<u-r u := by
    filter_upwards [rv_near_zero_eventually_le hU.1,hz.eventually (gt_mem_nhds zero_lt_one)] with u hu h
    exact ⟨hu,sub_pos.mpr ((div_lt_iff₀ hu.1).mp h |>.trans_eq (one_mul u))⟩
  have hbounds : ∀ᶠ u in 𝓝[>] (0:ℝ),1≤regular_survival_clock r U (u-r u)-regular_survival_clock r U u ∧
      regular_survival_clock r U (u-r u)-regular_survival_clock r U u≤ (r (u-r u)/r u)⁻¹ := by
    filter_upwards [hgood] with u hu
    simpa only [inv_div] using regular_survival_clock_step hc hr hp hU.2 hu.1.2 hu.2 hu.1.1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (hbounds.mono fun _ h=>h.1) (hbounds.mono fun _ h=>h.2)

/-- Clock accumulation uses actual recurrence and Cesaro averaging;
the arbitrary finite initial segment cannot affect the limit. -/
theorem regular_survival_clock_along_sequence {r : ℝ→ℝ} {q : ℕ→ℝ} {ρ U : ℝ} (hρ : 0<ρ)
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hr : MonotoneOn r (Set.Icc 0 1))
    (hp : ∀ u∈Set.Ioc 0 1,0< r u) (hU : U∈Set.Ioc 0 1)
    (hz : Tendsto (fun u=>r u/u) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hreg : RegularVariationAtZero r ρ)
    (hqpos : ∀ n : ℕ,0< q n)
    (hqlim : Tendsto (fun n : ℕ=>q n) atTop (𝓝 0))
    (hqrec : ∀ n : ℕ,q (n+1:ℕ)=q n-r (q n)) :
    Tendsto (fun n : ℕ=>regular_survival_clock r U (q n)/(n:ℝ)) atTop (𝓝 1) := by
  let d := fun n : ℕ=>regular_survival_clock r U (q (n+1:ℕ))-regular_survival_clock r U (q n)
  have hq := tendsto_nhdsWithin_iff.mpr ⟨hqlim,Eventually.of_forall hqpos⟩
  have hd : Tendsto d atTop (𝓝 1) := by
    have h := (regular_survival_clock_step_tendsto hρ hc hr hp hU hz hreg).comp hq
    exact h.congr fun n=>by simp [Function.comp_apply,d,hqrec]
  have htel (n : ℕ) : (∑ i∈Finset.range n,d i)=
      regular_survival_clock r U (q n)-regular_survival_clock r U (q 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; dsimp [d]; ring
  have h := hd.cesaro
  simp_rw [htel] at h
  have h0 : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹*regular_survival_clock r U (q 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (regular_survival_clock r U (q 0))
  have htot := h.add h0
  simpa only [add_zero,Pi.add_apply,mul_sub,sub_add_cancel] using
    htot.congr (fun n=>by ring : ∀ n : ℕ,_=regular_survival_clock r U (q n)/(n:ℝ))


/-- The dyadic Potter-type envelope is established from monotonicity
and a single doubling estimate; no asymptotic bound is assumed. -/
theorem regular_defect_dyadic_bound {r : ℝ→ℝ} {U p u z : ℝ}
    (hU : U∈Set.Ioc 0 1) (hp : 0<p)
    (hm : MonotoneOn r (Set.Icc 0 1)) (hpos : ∀ x∈Set.Ioc 0 1,0< r x)
    (hD : ∀ v∈Set.Ioc 0 U,2^p*r v≤ r (2*v))
    (hu : u∈Set.Ioc 0 U) (hz : 1≤z) (huz : u*z≤U) :
    r u/r (u*z)≤2^p*z^(-p) := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hz (show (1:ℝ)<2 by norm_num)
  have hru : 0< r u := hpos u ⟨hu.1,hu.2.trans hU.2⟩
  have hz0 : 0<z := zero_lt_one.trans_le hz
  have huz0 : 0<u*z := mul_pos hu.1 hz0
  have hrz : 0< r (u*z) := hpos _ ⟨huz0,huz.trans hU.2⟩
  have he (j : ℕ) (hj : j≤k) : ((2:ℝ)^p)^j*r u≤ r (u*(2:ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j≤k := (Nat.le_succ j).trans hj
      have hv : u*(2:ℝ)^j∈Set.Ioc 0 U := by
        refine ⟨mul_pos hu.1 (by positivity),?_⟩
        apply le_trans _ huz
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num) hj').trans hk) hu.1.le
      have hh := hD _ hv
      calc
        _=2^p*(((2:ℝ)^p)^j*r u) := by rw [pow_succ]; ring
        _≤2^p*r (u*2^j) := mul_le_mul_of_nonneg_left (ih hj') (by positivity)
        _≤ r (2*(u*2^j)) := hh
        _=_ := by rw [pow_succ]; ring_nf
  have hku : u*(2:ℝ)^k∈Set.Icc 0 1 :=
    ⟨mul_nonneg hu.1.le (by positivity),(mul_le_mul_of_nonneg_left hk hu.1.le).trans (huz.trans hU.2)⟩
  have hlow : ((2:ℝ)^p)^k*r u≤ r (u*z) :=
    (he k le_rfl).trans (hm hku ⟨huz0.le,huz.trans hU.2⟩ (mul_le_mul_of_nonneg_left hk hu.1.le))
  have hpow0 : 0<((2:ℝ)^p)^k := by positivity
  have hzpow : z^p≤(2:ℝ)^p*((2:ℝ)^p)^k := by
    calc
      z^p≤(((2:ℝ)^(k+1))^p) := Real.rpow_le_rpow hz0.le hk'.le hp.le
      _=((2:ℝ)*2^k)^p := by rw [pow_succ']
      _=(2:ℝ)^p*((2:ℝ)^k)^p := Real.mul_rpow (by norm_num) (by positivity)
      _=_ := by
        congr 1
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num)]
        simp
  have h1 : r u/r (u*z)≤ (((2:ℝ)^p)^k)⁻¹ := by
    apply (div_le_iff₀ hrz).mpr
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hpow0).mpr (by simpa [mul_comm] using hlow)
  rw [Real.rpow_neg hz0.le]
  refine h1.trans ?_
  have hzpow0 : 0<z^p := Real.rpow_pos_of_pos hz0 _
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hzpow0).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hpow0).mpr hzpow

/-- One-sided real integral change of variables to the infinite
interval, with the actual cutoff included as an indicator. -/
theorem regular_clock_scaled_integral (r : ℝ→ℝ) {U u : ℝ} (hu : 0<u) (huU : u≤U) :
    r u/u*regular_survival_clock r U u=
      ∫ z : ℝ,(Set.Iic (U/u)).indicator (fun z=>r u/r (u*z)) z ∂volume.restrict (Set.Ioi 1) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a:=1) (b:=U/u)
    (f:=fun v=>(r v)⁻¹) u
  rw [mul_one,show u*(U/u)=U by field_simp] at h
  unfold regular_survival_clock
  rw [← h]
  have he : r u/u*(u*∫ z in (1:ℝ)..U/u,(r (u*z))⁻¹)=
      r u*∫ z in (1:ℝ)..U/u,(r (u*z))⁻¹ := by
    field_simp
  rw [he,← intervalIntegral.integral_const_mul]
  simp_rw [← div_eq_mul_inv]
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  rw [intervalIntegral.integral_of_le ((le_div_iff₀ hu).mpr (by simpa using huU))]
  rw [show Set.Iic (U/u) ∩ Set.Ioi (1:ℝ)=Set.Ioc 1 (U/u) by ext z; simp [and_comm]]

/-- The clock has Karamata's precise constant, proved by actual
dyadic domination and the improper-integral identity. -/
theorem regular_survival_clock_asymptotic {r : ℝ→ℝ} {α : ℝ}
    (hα : 0<α) (hm : MonotoneOn r (Set.Icc 0 1))
    (hpos : ∀ u∈Set.Ioc 0 1,0< r u) (hme : Measurable r)
    (hreg : RegularVariationAtZero r (1+α)) :
    ∃ U∈Set.Ioc (0:ℝ) 1,
      Tendsto (fun u=>r u/u*regular_survival_clock r U u)
        (𝓝[>] (0:ℝ)) (𝓝 (1/α)) := by
  let p := 1+α/2
  have hp : 1<p := by dsimp [p]; linarith
  have hpρ : p<1+α := by dsimp [p]; linarith
  have h2 := hreg 2 (by norm_num)
  have h2lt : (2:ℝ)^p<(2:ℝ)^(1+α) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hpρ
  have hE : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),(2:ℝ)^p<r (2*u)/r u :=
    h2.eventually (lt_mem_nhds h2lt)
  obtain ⟨δ,hδ,hδE⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hE
  let U := min (δ/2) (1/2)
  have hU0 : 0<U := lt_min (by exact div_pos hδ (by norm_num)) (by norm_num)
  have hU1 : U≤1 := (min_le_right _ _).trans (by norm_num)
  have hU : U∈Set.Ioc 0 1 := ⟨hU0,hU1⟩
  have hδU : U<δ := (min_le_left _ _).trans_lt (by linarith [show 0< δ from hδ])
  have hD (v : ℝ) (hv : v∈Set.Ioc 0 U) : (2:ℝ)^p*r v≤ r (2*v) := by
    have hl : (2:ℝ)^p<r (2*v)/r v := hδE ⟨hv.1,hv.2.trans_lt hδU⟩
    exact ((lt_div_iff₀ (hpos v ⟨hv.1,hv.2.trans hU1⟩)).mp hl).le
  refine ⟨U,hU,?_⟩
  let F := fun u : ℝ=>fun z : ℝ=>(Set.Iic (U/u)).indicator (fun z=>r u/r (u*z)) z
  let G := fun z : ℝ=>z^(-(1+α))
  have hInt : Integrable (fun z : ℝ=>(2:ℝ)^p*z^(-p)) (volume.restrict (Set.Ioi 1)) := by
    apply Integrable.const_mul
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hF : ∀ᶠ u in 𝓝[>] (0:ℝ),AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi 1)) :=
    Eventually.of_forall fun u=>((measurable_const.div (hme.comp (measurable_const.mul measurable_id))).indicator
      measurableSet_Iic).aestronglyMeasurable
  have hbound : ∀ᶠ u in 𝓝[>] (0:ℝ),∀ᵐ z : ℝ ∂volume.restrict (Set.Ioi 1),‖F u z‖≤(2:ℝ)^p*z^(-p) := by
    filter_upwards [rv_near_zero_eventually_le hU0] with u hu
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Ioi (1:ℝ)) measurableSet_Ioi] with z hz
    have hz1 : 1<z := hz
    have hz0 : 0<z := zero_lt_one.trans hz1
    by_cases hzU : z≤U/u
    · have huz : u*z≤U := by
        have h := (le_div_iff₀ hu.1).mp hzU
        simpa [mul_comm] using h
      have hrz : 0< r (u*z) := hpos _ ⟨mul_pos hu.1 hz0,huz.trans hU1⟩
      have hru : 0< r u := hpos _ ⟨hu.1,hu.2.trans hU1⟩
      simp only [F,Set.indicator_of_mem (show z∈Set.Iic (U/u) from hzU),Real.norm_of_nonneg (div_nonneg hru.le hrz.le)]
      exact regular_defect_dyadic_bound hU (zero_lt_one.trans hp) hm hpos hD hu hz1.le huz
    · rw [show F u z=0 from Set.indicator_of_notMem (show z∉Set.Iic (U/u) from hzU) _]
      rw [norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) (Real.rpow_nonneg hz0.le _)
  have hpoint : ∀ᵐ z : ℝ ∂volume.restrict (Set.Ioi 1),
      Tendsto (fun u=>F u z) (𝓝[>] (0:ℝ)) (𝓝 (G z)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Ioi (1:ℝ)) measurableSet_Ioi] with z hz
    have hz0 : 0<z := zero_lt_one.trans hz
    have h := (hreg z hz0).inv₀ (Real.rpow_pos_of_pos hz0 _).ne'
    rw [← Real.rpow_neg hz0.le] at h
    refine h.congr' ?_
    filter_upwards [rv_near_zero_eventually_le (div_pos hU0 hz0)] with u hu
    have hzU : z≤U/u := by
      apply (le_div_iff₀ hu.1).mpr
      simpa [mul_comm] using (le_div_iff₀ hz0).mp hu.2 
    simp [F,Set.indicator_of_mem (show z∈Set.Iic (U/u) from hzU),mul_comm]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Set.Ioi (1:ℝ))) (fun z : ℝ=>(2:ℝ)^p*z^(-p)) hF hbound hInt hpoint
  have hG : (∫ z : ℝ,G z ∂volume.restrict (Set.Ioi 1))=1/α := by
    unfold G
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,Real.one_rpow]
    ring_nf
  rw [hG] at hdct
  refine hdct.congr' ?_
  filter_upwards [rv_near_zero_eventually_le hU0] with u hu
  exact (regular_clock_scaled_integral r hu.1 hu.2).symm


/-- Canonical slowly-varying factor in the source normalization. -/
noncomputable def regular_defect_slow_factor (r : ℝ→ℝ) (α x : ℝ) : ℝ :=
  x^(1+α)*r (1/x)

theorem regular_defect_slow_factor_identity (r : ℝ→ℝ) (α : ℝ)
    {u : ℝ} (hu : 0<u) :
    u^α*regular_defect_slow_factor r α (1/u)=r u/u := by
  unfold regular_defect_slow_factor
  rw [one_div,one_div,inv_inv,Real.inv_rpow hu.le]
  rw [← Real.rpow_neg hu.le,← mul_assoc,← Real.rpow_add hu]
  rw [show α+ -(1+α)= -1 by ring,Real.rpow_neg_one]
  ring

theorem regular_defect_slow_factor_tendsto {r : ℝ→ℝ} {α : ℝ}
    (hpos : ∀ u∈Set.Ioc 0 1,0< r u)
    (hreg : RegularVariationAtZero r (1+α)) {t : ℝ} (ht : 0<t) :
    Tendsto (fun x=>regular_defect_slow_factor r α (t*x)/regular_defect_slow_factor r α x)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ=>1/x) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ)),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact one_div_pos.mpr hx
  have h := ((hreg (1/t) (one_div_pos.mpr ht)).comp hinv).const_mul (t^(1+α))
  have he : t^(1+α)*(1/t)^(1+α)=1 := by
    rw [one_div,Real.inv_rpow ht.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne']
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hxu : 1/x∈Set.Ioc 0 1 := ⟨one_div_pos.mpr hx0,(div_le_iff₀ hx0).mpr (by simpa using hx)⟩
  have hrx := hpos _ hxu
  simp only [Function.comp_apply,regular_defect_slow_factor,Real.mul_rpow ht.le hx0.le]
  rw [show (1/t)*(1/x)=1/(t*x) by field_simp]
  field_simp [(Real.rpow_pos_of_pos hx0 (1+α)).ne',hrx.ne']

/-- The actual critical age-survival asymptotic, using only first
moment and exact positive-side regular variation of its own PGF defect. -/
theorem branching_regular_variation_survival (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {α : ℝ} (hα : 0<α) (_hα1 : α≤1)
    (hreg : RegularVariationAtZero (branching_regular_defect ν) (1+α)) :
    ∃ U∈Set.Ioc (0:ℝ) 1,
      Tendsto (fun u=>branching_regular_defect ν u/u*
        regular_survival_clock (branching_regular_defect ν) U u)
        (𝓝[>] (0:ℝ)) (𝓝 (1/α)) ∧
      Tendsto (fun n : ℕ=>regular_survival_clock (branching_regular_defect ν) U
          (branching_regular_q ν n)/(n:ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ=>(n:ℝ)*(branching_regular_q ν n)^α*
        regular_defect_slow_factor (branching_regular_defect ν) α (1/branching_regular_q ν n))
        atTop (𝓝 (1/α)) := by
  let r := branching_regular_defect ν
  let q := branching_regular_q ν
  have hc := branching_regular_defect_continuous ν
  have hm := branching_regular_defect_mono ν hmean
  have hp (u : ℝ) (hu : u∈Set.Ioc 0 1) : 0< r u := branching_regular_defect_pos ν hmean hne hu
  have hz := branching_regular_defect_ratio_zero ν hmean
  obtain ⟨U,hU,hΦ⟩ := regular_survival_clock_asymptotic hα hm hp hc.measurable hreg
  obtain ⟨hqp,hqm,hqlim⟩ := branching_regular_q_controls ν hmean hne
  have hq : Tendsto q atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim,Eventually.of_forall fun n=>(hqp n).1⟩
  have hclock := regular_survival_clock_along_sequence (q:=q) (ρ:=1+α) (by linarith)
    hc.continuousOn hm hp hU hz hreg (fun n=>(hqp n).1) hqlim (branching_regular_q_succ ν)
  refine ⟨U,hU,hΦ,hclock,?_⟩
  have hnorm := hΦ.comp hq
  have hratio := hnorm.div hclock one_ne_zero
  simp only [div_one] at hratio
  have hnonzero : ∀ᶠ n : ℕ in atTop,regular_survival_clock r U (q n)≠0 := by
    filter_upwards [hclock.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
    exact fun hzero=>by rw [hzero,zero_div] at hn; exact lt_irrefl _ hn
  refine hratio.congr' ?_
  filter_upwards [hnonzero,eventually_gt_atTop (0:ℕ)] with n hΦn hn
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hqn := (hqp n).1
  change _=(n:ℝ)*q n^α*regular_defect_slow_factor r α (1/q n)
  rw [mul_assoc,regular_defect_slow_factor_identity r α hqn]
  change (r (q n)/q n*regular_survival_clock r U (q n))/
      (regular_survival_clock r U (q n)/(n:ℝ))=_
  field_simp [show q n≠0 from hqn.ne']
  ring

/-- The integral clock is strictly decreasing on its positive domain. -/
theorem regular_survival_clock_strictAnti {r : ℝ→ℝ}
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hr : MonotoneOn r (Set.Icc 0 1))
    (hp : ∀ u∈Set.Ioc 0 1,0< r u) {U : ℝ} (hU : U∈Set.Ioc 0 1) :
    StrictAntiOn (regular_survival_clock r U) (Set.Ioc 0 U) := by
  intro x hx y hy hxy
  have hI := regular_clock_integrable hc hp hx.1 hxy.le (hy.2.trans hU.2)
  have hI2 := regular_clock_integrable hc hp hy.1 hy.2 hU.2
  have he := intervalIntegral.integral_add_adjacent_intervals hI hI2
  have hpy : 0< r y := hp y ⟨hy.1,hy.2.trans hU.2⟩
  have hlow : (∫ _ in x..y,(r y)⁻¹)≤∫ v in x..y,(r v)⁻¹ := by
    apply intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const hI
    intro v hv
    have hv0 : 0< v := hx.1.trans_le hv.1
    have hv1 : v≤1 := hv.2.trans (hy.2.trans hU.2)
    exact (inv_le_inv₀ hpy (hp v ⟨hv0,hv1⟩)).mpr
      (hr ⟨hv0.le,hv1⟩ ⟨hy.1.le,hy.2.trans hU.2⟩ hv.2)
  have hP : 0<∫ v in x..y,(r v)⁻¹ := by
    rw [intervalIntegral.integral_const,smul_eq_mul] at hlow
    exact (mul_pos (sub_pos.mpr hxy) (inv_pos.mpr hpy)).trans_le hlow
  unfold regular_survival_clock
  linarith

theorem regular_clock_ratio {r : ℝ→ℝ} {α U : ℝ} (hα : 0<α)
    (hp : ∀ u∈Set.Ioc 0 1,0< r u)
    (hreg : RegularVariationAtZero r (1+α))
    (hΦ : Tendsto (fun u=>r u/u*regular_survival_clock r U u)
      (𝓝[>] (0:ℝ)) (𝓝 (1/α))) {a : ℝ} (ha : 0<a) :
    Tendsto (fun u=>regular_survival_clock r U (a*u)/regular_survival_clock r U u)
      (𝓝[>] (0:ℝ)) (𝓝 (a^(-α))) := by
  let A := fun u=>r u/u*regular_survival_clock r U u
  have ha0 : Tendsto (fun u : ℝ=>a*u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun u : ℝ=>u) (𝓝[>] 0) (𝓝 0)).const_mul a,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_pos ha hu
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (1/α)) := hΦ
  have hAlim := (hA.comp ha0).div hA (one_div_ne_zero hα.ne')
  have hR := hreg a ha
  have hd := (hAlim.const_mul a).div hR (Real.rpow_pos_of_pos ha _).ne'
  have he : a*((1/α)/(1/α))/a^(1+α)=a^(-α) := by
    rw [div_self (one_div_ne_zero hα.ne'),mul_one,Real.rpow_add ha,Real.rpow_one]
    rw [Real.rpow_neg ha.le]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha α).ne']
  rw [he] at hd
  refine hd.congr' ?_
  have hUlim : ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Set.Ioc 0 1 ∧ a*u∈Set.Ioc 0 1 := by
    filter_upwards [rv_near_zero_eventually_le (show (0:ℝ)<1 by norm_num),
      ha0.eventually (rv_near_zero_eventually_le (show (0:ℝ)<1 by norm_num))] with u hu hau
    exact ⟨hu,hau⟩
  filter_upwards [hUlim,hA.eventually (lt_mem_nhds (one_div_pos.mpr hα))] with u hu hAu
  have hru := hp u hu.1
  have hra := hp (a*u) hu.2
  have hΦu : regular_survival_clock r U u≠0 := by
    intro hzero
    change 0< r u/u*regular_survival_clock r U u at hAu
    rw [hzero,mul_zero] at hAu
    exact lt_irrefl _ hAu
  change a*(A (a*u)/A u)/(r (a*u)/r u)=_
  dsimp [A]
  field_simp [ha.ne',hu.1.1.ne',hru.ne',hra.ne',hΦu]


/-- The regular-variation clock can be inverted on positive sequences
without assuming a uniform regular-variation theorem. -/
theorem regular_clock_inverse_ratio {r : ℝ→ℝ} {α U b : ℝ} (hα : 0<α)
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hm : MonotoneOn r (Set.Icc 0 1))
    (hp : ∀ u∈Set.Ioc 0 1,0< r u) (hU : U∈Set.Ioc 0 1)
    (hreg : RegularVariationAtZero r (1+α))
    (hΦ : Tendsto (fun u=>r u/u*regular_survival_clock r U u)
      (𝓝[>] (0:ℝ)) (𝓝 (1/α)))
    (x y : ℕ→ℝ) (hx : Tendsto x atTop (𝓝[>] 0)) (hy : Tendsto y atTop (𝓝[>] 0))
    (hb : 0<b)
    (hratio : Tendsto (fun n=>regular_survival_clock r U (x n)/regular_survival_clock r U (y n))
      atTop (𝓝 b)) :
    Tendsto (fun n=>x n/y n) atTop (𝓝 (b^(-1/α))) := by
  let Φ := regular_survival_clock r U
  let c := b^(-1/α)
  have hc0 : 0<c := Real.rpow_pos_of_pos hb _
  have hcval : c^(-α)=b := by
    dsimp [c]
    rw [← Real.rpow_mul hb.le,show (-1/α)*(-α)=1 by field_simp [hα.ne'],Real.rpow_one]
  have hstrict := regular_survival_clock_strictAnti hc hm hp hU
  have hxyU : ∀ᶠ n in atTop,x n∈Set.Ioc 0 U ∧ y n∈Set.Ioc 0 U := by
    filter_upwards [hx.eventually (rv_near_zero_eventually_le hU.1),
      hy.eventually (rv_near_zero_eventually_le hU.1)] with n h1 h2
    exact ⟨h1,h2⟩
  have hyΦ : ∀ᶠ n in atTop,0< Φ (y n) := by
    filter_upwards [hxyU,(hΦ.comp hy).eventually (lt_mem_nhds (one_div_pos.mpr hα))] with n hn hA
    have hry : 0< r (y n) := hp _ ⟨hn.2.1,hn.2.2.trans hU.2⟩
    have hcoef : 0< r (y n)/y n := div_pos hry hn.2.1
    exact (mul_pos_iff_of_pos_left hcoef).mp hA
  have haevent (a : ℝ) (ha : 0<a) : ∀ᶠ n in atTop,a*y n∈Set.Ioc 0 U := by
    filter_upwards [hy.eventually (rv_near_zero_eventually_le (div_pos hU.1 ha))] with n hn
    exact ⟨mul_pos ha hn.1,by
      have h := (le_div_iff₀ ha).mp hn.2
      simpa [mul_comm] using h⟩
  have hlow (a : ℝ) (ha : 0<a) (hac : a<c) : ∀ᶠ n in atTop,a<x n/y n := by
    have haVal : b<a^(-α) := by
      rw [← hcval]
      exact Real.rpow_lt_rpow_of_neg ha hac (neg_lt_zero.mpr hα)
    have hca := (regular_clock_ratio hα hp hreg hΦ ha).comp hy
    have h1 : ∀ᶠ n in atTop,Φ (x n)/Φ (y n)<(b+a^(-α))/2 :=
      hratio.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ n in atTop,(b+a^(-α))/2<Φ (a*y n)/Φ (y n) :=
      hca.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1,h2,hxyU,hyΦ,haevent a ha] with n h1n h2n hxy hnΦ han
    have hh := (div_lt_div_iff_of_pos_right hnΦ).mp (h1n.trans h2n)
    have hxy' : a*y n<x n := by
      by_contra! h
      have hh' := hstrict.antitoneOn hxy.1 han h
      linarith
    exact (lt_div_iff₀ hxy.2.1).mpr hxy'
  have hhigh (a : ℝ) (ha : c<a) : ∀ᶠ n in atTop,x n/y n<a := by
    have ha0 := hc0.trans ha
    have haVal : a^(-α)<b := by
      rw [← hcval]
      exact Real.rpow_lt_rpow_of_neg hc0 ha (neg_lt_zero.mpr hα)
    have hca := (regular_clock_ratio hα hp hreg hΦ ha0).comp hy
    have h1 : ∀ᶠ n in atTop,(b+a^(-α))/2<Φ (x n)/Φ (y n) :=
      hratio.eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ n in atTop,Φ (a*y n)/Φ (y n)<(b+a^(-α))/2 :=
      hca.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1,h2,hxyU,hyΦ,haevent a ha0] with n h1n h2n hxy hnΦ han
    have hh := (div_lt_div_iff_of_pos_right hnΦ).mp (h2n.trans h1n)
    have hxy' : x n<a*y n := by
      by_contra! h
      have hh' := hstrict.antitoneOn han hxy.1 h
      linarith
    exact (div_lt_iff₀ hxy.2.1).mpr hxy'
  change Tendsto (fun n=>x n/y n) atTop (𝓝 c)
  rw [tendsto_order]
  refine ⟨?_,?_⟩
  · intro l hl
    let a := (max 0 l+c)/2
    have hL : max 0 l<c := max_lt hc0 hl
    have ha : 0<a := by dsimp [a]; linarith [le_max_left (0:ℝ) l]
    have hac : a<c := by dsimp [a]; linarith
    have hla : l<a := by dsimp [a]; linarith [le_max_right (0:ℝ) l]
    exact (hlow a ha hac).mono fun _ h=>hla.trans h
  · exact fun a ha=>hhigh a ha

/-- Moving positive macroscopic times and the floor convention in the
source follow by genuine clock inversion. -/
theorem branching_regular_variation_time_ratio (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {α : ℝ} (hα : 0<α) (hα1 : α≤1)
    (hreg : RegularVariationAtZero (branching_regular_defect ν) (1+α))
    (m : ℕ→ℕ) {t : ℝ} (ht : 0<t)
    (hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n=>branching_regular_q ν (m n)/branching_regular_q ν n)
      atTop (𝓝 (t^(-1/α))) := by
  let q := branching_regular_q ν
  let r := branching_regular_defect ν
  obtain ⟨U,hU,hΦ,hclock,_⟩ := branching_regular_variation_survival ν hmean hne hα hα1 hreg
  obtain ⟨hqpos,_,hqlim⟩ := branching_regular_q_controls ν hmean hne
  have hNat : Tendsto m atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
    have hcoef : ∀ᶠ n : ℕ in atTop,t/2≤(m n:ℝ)/(n:ℝ) :=
      (hm.eventually (lt_mem_nhds (by linarith))).mono fun _ h=>h.le
    have hbound : ∀ᶠ n : ℕ in atTop,(t/2)*(n:ℝ)≤(m n:ℝ) := by
      filter_upwards [hcoef,eventually_gt_atTop (0:ℕ)] with n hn hpos
      exact (le_div_iff₀ (by exact_mod_cast hpos)).mp hn
    exact tendsto_atTop_mono' _ hbound (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  have hq : Tendsto q atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim,Eventually.of_forall fun n=>(hqpos n).1⟩
  have hcm := hclock.comp hNat
  have hratio := (hcm.div hclock one_ne_zero).mul hm
  simp only [div_one,one_mul] at hratio
  have hnzero : ∀ᶠ n : ℕ in atTop,regular_survival_clock r U (q n)≠0 := by
    filter_upwards [hclock.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
    exact fun hzero=>by rw [hzero,zero_div] at hn; exact lt_irrefl _ hn
  have hratio' : Tendsto (fun n=>regular_survival_clock r U (q (m n))/regular_survival_clock r U (q n))
      atTop (𝓝 t) := by
    refine hratio.congr' ?_
    filter_upwards [hnzero,eventually_gt_atTop (0:ℕ),hNat.eventually (eventually_gt_atTop (0:ℕ))] with n hzero hn hmn
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have hmR : (m n:ℝ)≠0 := by exact_mod_cast hmn.ne'
    change (regular_survival_clock r U (q (m n))/(m n:ℝ))/
      (regular_survival_clock r U (q n)/(n:ℝ))*((m n:ℝ)/(n:ℝ))=_
    field_simp [hmR,hnR,hzero]
  exact regular_clock_inverse_ratio hα (branching_regular_defect_continuous ν).continuousOn
    (branching_regular_defect_mono ν hmean) (fun u hu=>branching_regular_defect_pos ν hmean hne hu)
    hU hreg hΦ (fun n=>q (m n)) q (hq.comp hNat) hq ht hratio'

theorem branching_regular_variation_floor_time_ratio (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {α : ℝ} (hα : 0<α) (hα1 : α≤1)
    (hreg : RegularVariationAtZero (branching_regular_defect ν) (1+α))
    {t : ℝ} (ht : 0<t) :
    Tendsto (fun n : ℕ=>branching_regular_q ν ⌊t*(n:ℝ)⌋₊/branching_regular_q ν n)
      atTop (𝓝 (t^(-1/α))) := by
  apply branching_regular_variation_time_ratio ν hmean hne hα hα1 hreg _ ht
  have h := (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact h.congr fun n=>by simp [Function.comp_apply]

end MathLibrary.Probability.BranchingProcesses
