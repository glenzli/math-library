import MathLibrary.Probability.BranchingProcesses.RegularVariationSurvivalClock

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- The genuine critical survival PGF transform, represented by the
defect on its unit interval. -/
noncomputable def slack_survival_map (ν : Measure ℕ) (u : ℝ) : ℝ :=
  u-branching_regular_defect ν u

theorem slack_survival_map_eq_pgf (ν : Measure ℕ) {u : ℝ} (hu : u∈Set.Icc 0 1) :
    slack_survival_map ν u=survival_pgf (fun k=>ν.real {k}) u := by
  rw [slack_survival_map,branching_regular_defect_eq ν hu,survival_pgf]
  ring

theorem slack_survival_map_mono (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MonotoneOn (slack_survival_map ν) (Set.Icc 0 1) := by
  intro u hu v hv huv
  rw [slack_survival_map_eq_pgf ν hu,slack_survival_map_eq_pgf ν hv,survival_pgf,survival_pgf]
  have h := (pgf_properties (fun _=>measureReal_nonneg (μ:=ν)) (offspring_mass_hasSum ν)).2.1
  have h₁ : 1-v∈Set.Icc 0 1 := ⟨sub_nonneg.mpr hv.2,by linarith [hv.1]⟩
  have h₂ : 1-u∈Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩
  exact sub_le_sub_left (h h₁ h₂ (by linarith)) _

/-- Strict positivity of the true survival map uses actual finite
survival probabilities approaching zero, not a second moment. -/
theorem slack_survival_map_bounds (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {u : ℝ} (hu : u∈Set.Ioc 0 1) :
    0< slack_survival_map ν u ∧ slack_survival_map ν u<u := by
  obtain ⟨hq,_,ht⟩ := branching_regular_q_controls ν hmean hne
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hu.1)).exists
  have hmon := slack_survival_map_mono ν
  have he := branching_regular_q_succ ν n
  have hg : slack_survival_map ν (branching_regular_q ν n)=branching_regular_q ν (n+1) := he.symm
  have hle := hmon ⟨(hq n).1.le,(hq n).2⟩ ⟨hu.1.le,hu.2⟩ hn.le
  rw [hg] at hle
  exact ⟨(hq (n+1)).1.trans_le hle,sub_lt_self _ (branching_regular_defect_pos ν hmean hne hu)⟩

theorem slack_iterate_bounds (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {x : ℝ} (hx : x∈Set.Ioc 0 1) (k : ℕ) :
    0<(slack_survival_map ν)^[k] x ∧ (slack_survival_map ν)^[k] x≤ x := by
  induction k with
  | zero => simpa using hx.1
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := slack_survival_map_bounds ν hmean hne ⟨ih.1,ih.2.trans hx.2⟩
    exact ⟨h.1,h.2.le.trans ih.2⟩

theorem slack_survival_map_iterate_eq_pgf (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {x : ℝ} (hx : x∈Set.Ioc 0 1) (k : ℕ) :
    (slack_survival_map ν)^[k] x=(survival_pgf (fun j=>ν.real {j}))^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    have h := slack_iterate_bounds ν hmean hne hx k
    exact slack_survival_map_eq_pgf ν ⟨h.1.le,h.2.trans hx.2⟩

private theorem slack_eventually_small (U : ℝ) (hU : 0<U) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,u∈Set.Ioc 0 U := by
  rw [← nhdsWithin_Ioc_eq_nhdsGT hU]
  exact self_mem_nhdsWithin

/-- The forward moving-point clock ratio follows from fixed-multiplier
regular variation and the strictly decreasing integral clock. -/
theorem slack_clock_forward_ratio {r : ℝ→ℝ} {α U ell : ℝ} (hα : 0<α)
    (hc : ContinuousOn r (Set.Ioc 0 1)) (hm : MonotoneOn r (Set.Icc 0 1))
    (hp : ∀ u∈Set.Ioc 0 1,0< r u) (hU : U∈Set.Ioc 0 1)
    (hreg : RegularVariationAtZero r (1+α))
    (hΦ : Tendsto (fun u=>r u/u*regular_survival_clock r U u)
      (𝓝[>] (0:ℝ)) (𝓝 (1/α)))
    (x y : ℕ→ℝ) (hx : Tendsto x atTop (𝓝[>] 0)) (hy : Tendsto y atTop (𝓝[>] 0))
    (hell : 0< ell) (hratio : Tendsto (fun n=>x n/y n) atTop (𝓝 ell)) :
    Tendsto (fun n=>regular_survival_clock r U (x n)/regular_survival_clock r U (y n))
      atTop (𝓝 (ell^(-α))) := by
  let Φ := regular_survival_clock r U
  have hstrict := regular_survival_clock_strictAnti hc hm hp hU
  have hxy : ∀ᶠ n in atTop,x n∈Set.Ioc 0 U ∧ y n∈Set.Ioc 0 U := by
    filter_upwards [hx.eventually (slack_eventually_small U hU.1),
      hy.eventually (slack_eventually_small U hU.1)] with n h1 h2
    exact ⟨h1,h2⟩
  have hΦpos : ∀ᶠ n in atTop,0< Φ (y n) := by
    filter_upwards [hxy,(hΦ.comp hy).eventually (lt_mem_nhds (one_div_pos.mpr hα))] with n hn hA
    exact (mul_pos_iff_of_pos_left (div_pos (hp _ ⟨hn.2.1,hn.2.2.trans hU.2⟩) hn.2.1)).mp hA
  have hscale (a : ℝ) (ha : 0< a) : ∀ᶠ n in atTop,a*y n∈Set.Ioc 0 U := by
    filter_upwards [hy.eventually (slack_eventually_small (U/a) (div_pos hU.1 ha))] with n hn
    exact ⟨mul_pos ha hn.1,by simpa [mul_comm] using (le_div_iff₀ ha).mp hn.2⟩
  rw [tendsto_order]
  refine ⟨?_,?_⟩
  · intro b hb
    have hcont := (Real.continuousAt_rpow_const ell (-α) (Or.inl hell.ne')).tendsto
    have hright : Tendsto (fun a : ℝ=>a^(-α)) (𝓝[>] ell) (𝓝 (ell^(-α))) :=
      hcont.mono_left nhdsWithin_le_nhds
    obtain ⟨a,ha,hba⟩ : ∃ a : ℝ,ell< a ∧ b<a^(-α) :=
      (show ∀ᶠ a : ℝ in 𝓝[>] ell,ell< a ∧ b<a^(-α) from
        (show ∀ᶠ a : ℝ in 𝓝[>] ell,ell< a from self_mem_nhdsWithin).and (hright.eventually (lt_mem_nhds hb))).exists
    have ha0 := hell.trans ha
    have hfg := (regular_clock_ratio hα hp hreg hΦ ha0).comp hy
    filter_upwards [hratio.eventually (gt_mem_nhds ha),hfg.eventually (lt_mem_nhds hba),
      hxy,hΦpos,hscale a ha0] with n hxn hFn hxyN hΦN han
    have hlt : x n<a*y n := (div_lt_iff₀ hxyN.2.1).mp hxn
    have hdec := hstrict hxyN.1 han hlt
    exact hFn.trans (div_lt_div_of_pos_right hdec hΦN)
  · intro b hb
    have hcont := (Real.continuousAt_rpow_const ell (-α) (Or.inl hell.ne')).tendsto
    have hleft : Tendsto (fun a : ℝ=>a^(-α)) (𝓝[<] ell) (𝓝 (ell^(-α))) :=
      hcont.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ a : ℝ in 𝓝[<] ell,0< a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hell)
    obtain ⟨a,ha0,ha,hba⟩ : ∃ a : ℝ,0< a ∧ a< ell ∧ a^(-α)<b :=
      (show ∀ᶠ a : ℝ in 𝓝[<] ell,0< a ∧ a< ell ∧ a^(-α)<b from
        hpos.and ((show ∀ᶠ a : ℝ in 𝓝[<] ell,a< ell from self_mem_nhdsWithin).and (hleft.eventually (gt_mem_nhds hb)))).exists
    have hfg := (regular_clock_ratio hα hp hreg hΦ ha0).comp hy
    filter_upwards [hratio.eventually (lt_mem_nhds ha),hfg.eventually (gt_mem_nhds hba),
      hxy,hΦpos,hscale a ha0] with n hxn hFn hxyN hΦN han
    have hlt : a*y n<x n := (lt_div_iff₀ hxyN.2.1).mp hxn
    have hdec := hstrict han hxyN.1 hlt
    exact (div_lt_div_of_pos_right hdec hΦN).trans hFn


/-- Uniform clock error along every iterate of an eventually small
starting point, with arbitrary moving number of steps k_n/n→s. -/
theorem slack_moving_clock_increment (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {α U s : ℝ} (hα : 0<α) (hU : U∈Set.Ioc 0 1) (hs : 0≤s)
    (hreg : RegularVariationAtZero (branching_regular_defect ν) (1+α))
    (x : ℕ→ℝ) (k : ℕ→ℕ)
    (hx : Tendsto x atTop (𝓝[>] 0))
    (hk : Tendsto (fun n : ℕ=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ=>(regular_survival_clock (branching_regular_defect ν) U
      ((slack_survival_map ν)^[k n] (x n))-
      regular_survival_clock (branching_regular_defect ν) U (x n))/(n:ℝ))
      atTop (𝓝 s) := by
  let r := branching_regular_defect ν
  let g := slack_survival_map ν
  let Φ := regular_survival_clock r U
  let d := fun n j=>Φ (g^[j+1] (x n))-Φ (g^[j] (x n))
  let E := fun n : ℕ=>(∑ j∈Finset.range (k n),(d n j-1))/(n:ℝ)
  have hc : ContinuousOn r (Set.Ioc 0 1) := (branching_regular_defect_continuous ν).continuousOn
  have hm := branching_regular_defect_mono ν hmean
  have hp (u : ℝ) (hu : u∈Set.Ioc 0 1) : 0< r u :=
    branching_regular_defect_pos ν hmean hne hu
  have hz := branching_regular_defect_ratio_zero ν hmean
  have hstep := regular_survival_clock_step_tendsto (ρ:=1+α) (by linarith) hc hm hp hU hz hreg
  have hE : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η := ε/(2*(s+1))
    have hη : 0< η := div_pos hε (mul_pos (by norm_num) (by linarith))
    obtain ⟨δ,hδ,hδstep⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hstep) η hη
    have hsmall : ∀ᶠ n in atTop,x n∈Set.Ioc 0 (min U (δ/2)) :=
      hx.eventually (slack_eventually_small _ (lt_min hU.1 (div_pos hδ (by norm_num))))
    have hkn : ∀ᶠ n : ℕ in atTop,(k n:ℝ)/(n:ℝ)<s+1 :=
      hk.eventually (gt_mem_nhds (by linarith))
    have hfinal : ∀ᶠ n : ℕ in atTop,dist (E n) 0<ε := by
      filter_upwards [hsmall,hkn,eventually_gt_atTop (0:ℕ)] with n hn hknN hn0
      have hxI : x n∈Set.Ioc 0 1 := ⟨hn.1,hn.2.trans ((min_le_left _ _).trans hU.2)⟩
      have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
      have hterm (j : ℕ) : |d n j-1|≤η := by
        let z := g^[j] (x n)
        have hzb := slack_iterate_bounds ν hmean hne hxI j
        have hz0 : 0<z := hzb.1
        have hzδ : z<δ := hzb.2.trans_lt
          (hn.2.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
        have hdist : dist z 0<δ := by rwa [Real.dist_eq,sub_zero,abs_of_pos hz0]
        have h := hδstep (show z∈Set.Ioi (0:ℝ) from hz0) hdist
        change dist (Φ (z-r z)-Φ z) 1<η at h
        unfold d
        rw [Function.iterate_succ_apply']
        have he : Φ (z-r z)-Φ z-1=Φ (z-r z)-(1+Φ z) := by ring
        rw [Real.dist_eq] at h
        change |Φ (z-r z)-Φ z-1|≤η
        rw [he]
        simpa only [sub_sub,add_comm] using h.le
      have hsum : |∑ j∈Finset.range (k n),(d n j-1)|≤(k n:ℝ)*η := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _≤ ∑ _j∈Finset.range (k n),η := Finset.sum_le_sum fun j _=>hterm j
          _=_ := by simp [nsmul_eq_mul]
      rw [Real.dist_eq,sub_zero]
      change |(∑ j∈Finset.range (k n),(d n j-1))/(n:ℝ)|<ε
      rw [abs_div,abs_of_pos hnR]
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right hsum hnR.le) ?_
      have hbound : (k n:ℝ)*η/(n:ℝ)<(s+1)*η := by
        have h := mul_lt_mul_of_pos_right hknN hη
        convert h using 1
        ring
      have he : (s+1)*η=ε/2 := by dsimp [η]; field_simp [show s+1≠0 by linarith]
      rw [he] at hbound
      exact hbound.trans (by linarith)
    exact eventually_atTop.mp hfinal
  have htel (n m : ℕ) :
      (∑ j∈Finset.range m,d n j)=Φ (g^[m] (x n))-Φ (x n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      dsimp [d]
      ring
  have h := hE.add hk
  simp only [zero_add] at h
  refine h.congr fun n=>?_
  unfold E
  rw [Finset.sum_sub_distrib,htel,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  change _=(Φ (g^[k n] (x n))-Φ (x n))/(n:ℝ)
  ring

/-- The macroscopic critical Slack flow for a moving initial survival
scale and moving iteration count. -/
noncomputable def slack_flow (α s ell : ℝ) : ℝ :=
  (ell^(-α)+s)^(-1/α)

theorem branching_slack_moving_iterate (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {α s ell : ℝ} (hα : 0<α) (hα1 : α≤1) (hs : 0≤s) (hell : 0< ell)
    (hreg : RegularVariationAtZero (branching_regular_defect ν) (1+α))
    (x : ℕ→ℝ) (k : ℕ→ℕ)
    (hx : Tendsto (fun n=>x n/branching_regular_q ν n) atTop (𝓝 ell))
    (hk : Tendsto (fun n : ℕ=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n=>(slack_survival_map ν)^[k n] (x n)/branching_regular_q ν n)
      atTop (𝓝 (slack_flow α s ell)) := by
  let r := branching_regular_defect ν
  let q := branching_regular_q ν
  let g := slack_survival_map ν
  obtain ⟨U,hU,hΦ,hclock,_⟩ := branching_regular_variation_survival ν hmean hne hα hα1 hreg
  let Φ := regular_survival_clock r U
  obtain ⟨hqpos,_,hqlim⟩ := branching_regular_q_controls ν hmean hne
  have hq : Tendsto q atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim,Eventually.of_forall fun n=>(hqpos n).1⟩
  have hxlim : Tendsto x atTop (𝓝 0) := by
    have h := hx.mul hqlim
    simp only [mul_zero] at h
    exact h.congr fun n=>div_mul_cancel₀ _ (hqpos n).1.ne'
  have hxpos : ∀ᶠ n in atTop,0< x n := by
    filter_upwards [hx.eventually (lt_mem_nhds hell)] with n hn
    exact (div_pos_iff_of_pos_right (hqpos n).1).mp hn
  have hx' : Tendsto x atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hxlim,hxpos⟩
  have hc : ContinuousOn r (Set.Ioc 0 1) := (branching_regular_defect_continuous ν).continuousOn
  have hm := branching_regular_defect_mono ν hmean
  have hp (u : ℝ) (hu : u∈Set.Ioc 0 1) : 0< r u := branching_regular_defect_pos ν hmean hne hu
  have hforward := slack_clock_forward_ratio hα hc hm hp hU hreg hΦ x q hx' hq hell hx
  have hinc := slack_moving_clock_increment ν hmean hne hα hU hs hreg x k hx' hk
  have hincRatio := hinc.div hclock one_ne_zero
  simp only [div_one] at hincRatio
  have hΦnonzero : ∀ᶠ n : ℕ in atTop,Φ (q n)≠0 := by
    filter_upwards [hclock.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
    change 0<Φ (q n)/(n:ℝ) at hn
    exact fun hzero=>by rw [hzero,zero_div] at hn; exact lt_irrefl _ hn
  let y := fun n=>g^[k n] (x n)
  have hratio : Tendsto (fun n=>Φ (y n)/Φ (q n)) atTop (𝓝 (ell^(-α)+s)) := by
    refine (hforward.add hincRatio).congr' ?_
    filter_upwards [hΦnonzero,eventually_gt_atTop (0:ℕ)] with n hΦn hn
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    change Φ (x n)/Φ (q n)+((Φ (y n)-Φ (x n))/(n:ℝ))/(Φ (q n)/(n:ℝ))=_
    field_simp [hnR,hΦn]
    ring
  have hybounds : ∀ᶠ n in atTop,0< y n ∧ y n≤ x n := by
    filter_upwards [hx'.eventually (slack_eventually_small 1 zero_lt_one)] with n hn
    exact slack_iterate_bounds ν hmean hne hn (k n)
  have hylim : Tendsto y atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hxlim
      (hybounds.mono fun _ h=>h.1.le) (hybounds.mono fun _ h=>h.2)
  have hy : Tendsto y atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hylim,hybounds.mono fun _ h=>h.1⟩
  have hb : 0< ell^(-α)+s := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hell _) hs
  exact regular_clock_inverse_ratio hα hc hm hp hU hreg hΦ y q hy hq hb hratio


/-- The precise o(n) remainder of the source clock equality. -/
theorem slack_moving_clock_error (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (hne : ν.real {1}≠1)
    {α U s : ℝ} (hα : 0<α) (hU : U∈Set.Ioc 0 1) (hs : 0≤s)
    (hreg : RegularVariationAtZero (branching_regular_defect ν) (1+α))
    (x : ℕ→ℝ) (k : ℕ→ℕ)
    (hx : Tendsto x atTop (𝓝[>] 0))
    (hk : Tendsto (fun n : ℕ=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ=>(regular_survival_clock (branching_regular_defect ν) U
      ((slack_survival_map ν)^[k n] (x n))-
      regular_survival_clock (branching_regular_defect ν) U (x n)-(k n:ℝ))/(n:ℝ))
      atTop (𝓝 0) := by
  have h := (slack_moving_clock_increment ν hmean hne hα hU hs hreg x k hx hk).sub hk
  simp only [sub_self] at h
  exact h.congr fun n=>by simp only [sub_div]

end MathLibrary.Probability.BranchingProcesses
