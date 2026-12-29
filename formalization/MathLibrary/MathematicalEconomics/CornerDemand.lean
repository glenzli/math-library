import MathLibrary.MathematicalEconomics.ContinuousTatonnement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Topology MeasureTheory

namespace MathLibrary.MathematicalEconomics

noncomputable def corner_v (x : ℝ) : ℝ := 2*(Real.sqrt (1+x)-1)
noncomputable def corner_utility (x : Bundle) : ℝ := corner_v x.1+x.2
noncomputable def net_gain (p x : ℝ) : ℝ := corner_v x-p*x
noncomputable def unconstrained_x (p : ℝ) : ℝ := max (1/p^2-1) 0
noncomputable def corner_x (p m : ℝ) : ℝ := min (unconstrained_x p) (m/p)
noncomputable def corner_bundle (p m : ℝ) : Bundle := (corner_x p m,m-p*corner_x p m)
noncomputable def corner_cost (p : ℝ) : ℝ := p*unconstrained_x p
noncomputable def corner_surplus (p : ℝ) : ℝ := net_gain p (unconstrained_x p)
noncomputable def corner_value (p m : ℝ) : ℝ := corner_utility (corner_bundle p m)

theorem corner_v_derivative (x : ℝ) (hx : 0≤x) :
    HasDerivAt corner_v (1/Real.sqrt (1+x)) x := by
  have hpos : 0<1+x := by linarith
  have h := ((((hasDerivAt_id x).const_add 1).sqrt hpos.ne').sub_const 1).const_mul 2
  convert h using 1
  simp only [id_eq]
  field_simp

theorem corner_v_mono : StrictMonoOn corner_v (Ici 0) := by
  intro x hx y hy hxy
  unfold corner_v
  have h := Real.sqrt_lt_sqrt (by linarith [show 0≤x from hx]) (show 1+x<1+y by linarith)
  linarith

theorem net_gain_derivative (p x : ℝ) (hx : 0≤x) :
    HasDerivAt (net_gain p) (1/Real.sqrt (1+x)-p) x := by
  simpa [net_gain] using (corner_v_derivative x hx).sub ((hasDerivAt_id x).const_mul p)

theorem net_gain_square (p x : ℝ) (hp : 0<p) (hx : 0≤x) :
    net_gain p x=1/p+p-2-p*(Real.sqrt (1+x)-1/p)^2 := by
  have h := Real.sq_sqrt (show 0≤1+x by linarith)
  unfold net_gain corner_v
  field_simp
  linear_combination p^2*h

theorem unconstrained_x_large (p : ℝ) (hp : 1≤p) : unconstrained_x p=0 := by
  have hp' : 0<p := by linarith
  unfold unconstrained_x
  apply max_eq_right
  have H : 1≤p^2 := by nlinarith
  have h : 1/p^2≤1 := (div_le_iff₀ (sq_pos_of_pos hp')).mpr (by linarith)
  linarith

theorem unconstrained_x_small (p : ℝ) (hp : 0<p) (h : p≤1) :
    unconstrained_x p=1/p^2-1 := by
  unfold unconstrained_x
  apply max_eq_left
  have H : p^2≤1 := by nlinarith [mul_nonneg hp.le (show 0≤1-p by linarith)]
  have h' : 1≤1/p^2 := (le_div_iff₀ (sq_pos_of_pos hp)).mpr (by linarith)
  linarith

theorem unconstrained_x_nonnegative (p : ℝ) : 0≤unconstrained_x p := le_max_right _ _

theorem net_gain_shape (p : ℝ) (hp : 0<p) :
    StrictMonoOn (net_gain p) (Icc 0 (unconstrained_x p)) ∧
    StrictAntiOn (net_gain p) (Ici (unconstrained_x p)) := by
  let z := unconstrained_x p
  have hcont : Continuous (net_gain p) := by unfold net_gain corner_v; fun_prop
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn ?_⟩
  · intro x hx
    rw [interior_Icc] at hx
    have hpos : 0<x := hx.1
    have hlt : x<z := hx.2
    rw [(net_gain_derivative p x hpos.le).deriv]
    by_cases H : p<1
    · have hz : z=1/p^2-1 := unconstrained_x_small p hp H.le
      rw [hz] at hlt
      have hS : Real.sqrt (1+x)<1/p := (Real.sqrt_lt' (one_div_pos.mpr hp)).mpr (by
        have h := show (1/p)^2=1/p^2 by ring
        rw [h]; linarith)
      have hSpos := Real.sqrt_pos.mpr (show 0<1+x by linarith)
      have H' : p < 1/Real.sqrt (1+x) := by
        apply (lt_div_iff₀ hSpos).mpr
        simpa [mul_comm] using (lt_div_iff₀ hp).mp hS
      exact sub_pos.mpr H'
    · have hz : z=0 := unconstrained_x_large p (by linarith)
      rw [hz] at hlt
      linarith
  · intro x hx
    rw [interior_Ici] at hx
    have hlt : z<x := hx
    have hx' : 0<x := (unconstrained_x_nonnegative p).trans_lt hlt
    rw [(net_gain_derivative p x hx'.le).deriv]
    have hZ : 1/p^2-1≤z := le_max_left _ _
    have hS : 1/p<Real.sqrt (1+x) := (Real.lt_sqrt (one_div_pos.mpr hp).le).mpr (by
      rw [show (1/p)^2=1/p^2 by ring]; linarith)
    have hSpos := Real.sqrt_pos.mpr (show 0<1+x by linarith)
    apply sub_neg.mpr
    apply (div_lt_iff₀ hSpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hp).mp hS

theorem net_gain_truncation (p L : ℝ) (hp : 0<p) (hL : 0≤L) :
    let z := min (unconstrained_x p) L;
    z∈Icc (0:ℝ) L ∧ ∀ x∈Icc (0:ℝ) L, x≠z → net_gain p x<net_gain p z := by
  dsimp only
  let z := unconstrained_x p
  have hz : 0≤z := unconstrained_x_nonnegative p
  have ⟨hinc,hdec⟩ := net_gain_shape p hp
  refine ⟨⟨le_min hz hL,min_le_right _ _⟩,?_⟩
  intro x hx hne
  rcases le_total z L with h|h
  · rw [min_eq_left h] at hne ⊢
    rcases lt_or_gt_of_ne hne with H|H
    · exact hinc ⟨hx.1,H.le⟩ ⟨hz,le_rfl⟩ H
    · exact hdec (show z∈Ici z by change z≤z; exact le_rfl) (show x∈Ici z from H.le) H
  · rw [min_eq_right h] at hne ⊢
    exact hinc ⟨hx.1,hx.2.trans h⟩ ⟨hL,h⟩ (lt_of_le_of_ne hx.2 hne)

theorem corner_bundle_budget (p m : ℝ) (hp : 0<p) (hm : 0≤m) :
    corner_bundle p m∈budget (p,1) m ∧ spend (p,1) (corner_bundle p m)=m := by
  have hX := (net_gain_truncation p (m/p) hp (div_nonneg hm hp.le)).1
  change 0≤corner_x p m ∧ corner_x p m≤m/p at hX
  have hY : 0≤m-p*corner_x p m := by
    have h := (le_div_iff₀ hp).mp hX.2
    linarith [mul_comm p (corner_x p m)]
  have hs : spend (p,1) (corner_bundle p m)=m := by unfold spend corner_bundle; simp
  exact ⟨⟨⟨hX.1,hY⟩,hs.le⟩,hs⟩

theorem corner_budget_comparison (p m : ℝ) (hp : 0<p) (hm : 0≤m)
    (x : Bundle) (hx : x∈budget (p,1) m) (hne : x≠corner_bundle p m) :
    corner_utility x<corner_utility (corner_bundle p m) := by
  have hx₁ : 0≤x.1 := hx.1.1
  have hx₂ : 0≤x.2 := hx.1.2
  have hsp : p*x.1+x.2≤m := by simpa [spend] using hx.2
  have hlim : x.1≤m/p := (le_div_iff₀ hp).mpr (by linarith [mul_comm p x.1])
  have hX := (net_gain_truncation p (m/p) hp (div_nonneg hm hp.le)).2
  by_cases H : x.1=corner_x p m
  · have hY : x.2 < m-p*corner_x p m := by
      have hne' : x.2≠m-p*corner_x p m := by
        intro h
        exact hne (Prod.ext H h)
      rw [H] at hsp
      exact lt_of_le_of_ne (by linarith) hne'
    change corner_v x.1+x.2<corner_v (corner_x p m)+(m-p*corner_x p m)
    rw [H]
    linarith
  · have h := hX x.1 ⟨hx₁,hlim⟩ H
    change corner_v x.1-p*x.1<corner_v (corner_x p m)-p*corner_x p m at h
    change corner_v x.1+x.2<corner_v (corner_x p m)+(m-p*corner_x p m)
    linarith

theorem corner_free_x (m : ℝ) (hm : 0≤m) :
    demand corner_utility (0,1) m=∅ ∧
    ∀ L : ℝ, ∃ x∈budget (0,1) m, L<corner_utility x := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hbest⟩
    have hy : (x.1+1,x.2)∈budget (0,1) m := by
      refine ⟨⟨by linarith [hx.1.1],hx.1.2⟩,?_⟩
      simpa [spend] using hx.2
    have H := corner_v_mono hx.1.1 (show x.1+1∈Ici 0 by change 0≤x.1+1; linarith [hx.1.1]) (show x.1<x.1+1 by linarith)
    have Hb := hbest _ hy
    change corner_v (x.1+1)+x.2 ≤ corner_v x.1+x.2 at Hb
    linarith
  · intro L
    let z := max L 0+2
    have hz : 0<z := by dsimp [z]; linarith [le_max_right L (0:ℝ)]
    have z' : 0≤z^2-1 := by dsimp [z]; nlinarith [le_max_right L (0:ℝ)]
    refine ⟨(z^2-1,0),⟨⟨z',le_rfl⟩,by simpa [spend] using hm⟩,?_⟩
    change L<2*(Real.sqrt (1+(z^2-1))-1)+0
    rw [show 1+(z^2-1)=z^2 by ring,Real.sqrt_sq hz.le]
    dsimp [z]
    linarith [le_max_left L (0:ℝ),le_max_right L (0:ℝ)]

theorem corner_free_y (p m : ℝ) (hm : 0≤m) :
    demand corner_utility (p,0) m=∅ ∧
    ∀ L : ℝ, ∃ x∈budget (p,0) m, L<corner_utility x := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hbest⟩
    have hy : (x.1,x.2+1)∈budget (p,0) m := by
      refine ⟨⟨hx.1.1,by linarith [hx.1.2]⟩,?_⟩
      simpa [spend] using hx.2
    have H := hbest _ hy
    change corner_v x.1+(x.2+1)≤corner_v x.1+x.2 at H
    linarith
  · intro L
    refine ⟨(0,max L 0+1),⟨⟨le_rfl,by linarith [le_max_right L (0:ℝ)]⟩,
      by simpa [spend] using hm⟩,?_⟩
    simp [corner_utility,corner_v]
    linarith [le_max_left L (0:ℝ)]

/-- Math Workspace anchor: h-aed4acff658e331c 截断后的需求. -/
theorem truncated_corner_demand (p m : ℝ) (hp : 0<p) (hm : 0≤m) :
    demand corner_utility (p,1) m={corner_bundle p m} ∧
    spend (p,1) (corner_bundle p m)=m ∧
    (m=0 → budget (p,1) m={(0,0)}) := by
  have hb := corner_bundle_budget p m hp hm
  refine ⟨?_,hb.2,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hmax⟩
      apply Set.mem_singleton_iff.mpr
      by_contra H
      exact (not_lt_of_ge (hmax _ hb.1)) (corner_budget_comparison p m hp hm x hx H)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨hb.1,?_⟩
      intro y hy
      by_cases H : y=corner_bundle p m
      · rw [H]
      · exact (corner_budget_comparison p m hp hm y hy H).le
  · intro h
    rw [h]
    ext x
    constructor
    · intro hx
      have h₁ : 0≤x.1 := hx.1.1
      have h₂ : 0≤x.2 := hx.1.2
      have hsp : p*x.1+x.2≤0 := by simpa [spend] using hx.2
      have h₁' : x.1=0 := by
        by_contra hn
        nlinarith [mul_pos hp (lt_of_le_of_ne h₁ (Ne.symm hn))]
      have h₂' : x.2=0 := by rw [h₁',mul_zero,zero_add] at hsp; linarith
      exact Set.mem_singleton_iff.mpr (Prod.ext h₁' h₂')
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      simp [budget,spend,Nonnegative]

theorem corner_cost_small (p : ℝ) (hp : 0<p) (hp' : p≤1) :
    corner_cost p=1/p-p := by
  unfold corner_cost
  rw [unconstrained_x_small p hp hp']
  field_simp

theorem corner_cost_large (p : ℝ) (hp : 1≤p) :
    corner_cost p=0 := by simp [corner_cost,unconstrained_x_large p hp]

theorem corner_cost_anti : StrictAntiOn corner_cost (Ioo 0 1) := by
  intro p hp q hq hpq
  rw [corner_cost_small p hp.1 hp.2.le,corner_cost_small q hq.1 hq.2.le]
  have h := (div_lt_div_iff_of_pos_left (show (0:ℝ)<1 by norm_num) hq.1 hp.1).mpr hpq
  linarith

theorem corner_cost_nonincreasing : AntitoneOn corner_cost (Ioi 0) := by
  intro p hp q hq hpq
  rcases le_total 1 q with h|h
  · rw [corner_cost_large q h]
    exact mul_nonneg (show 0≤p from hp.le) (unconstrained_x_nonnegative p)
  · rcases eq_or_lt_of_le hpq with he|he
    · rw [he]
    · rw [corner_cost_small p hp (hpq.trans h),corner_cost_small q hq h]
      have H := (div_lt_div_iff_of_pos_left (show (0:ℝ)<1 by norm_num) hq hp).mpr he
      linarith

theorem corner_cost_limits :
    Tendsto corner_cost (𝓝[>] (0:ℝ)) atTop ∧
    Tendsto corner_cost (𝓝[<] (1:ℝ)) (𝓝 0) := by
  constructor
  · have H : Tendsto (fun p : ℝ=>p⁻¹-1) (𝓝[>] (0:ℝ)) atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero
    apply tendsto_atTop_mono' _ _ H
    have ha : ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), p∈Ioi 0 := self_mem_nhdsWithin
    have hb : ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), p<1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [ha,hb] with p ha hb
    rw [corner_cost_small p ha hb.le,one_div]
    linarith
  · have H : ContinuousAt corner_cost (1:ℝ) := by
      unfold corner_cost unconstrained_x
      fun_prop (disch := norm_num)
    have hT := (H.continuousWithinAt : ContinuousWithinAt corner_cost (Iio 1) 1).tendsto
    simpa [corner_cost_large 1 le_rfl] using hT

noncomputable def price_threshold (m : ℝ) : ℝ := (Real.sqrt (m^2+4)-m)/2

theorem price_threshold_properties (m : ℝ) (hm : 0<m) :
    0<price_threshold m ∧ price_threshold m<1 ∧
    price_threshold m^2+m*price_threshold m-1=0 := by
  let d := Real.sqrt (m^2+4)
  have hd : 0≤d := Real.sqrt_nonneg _
  have hs : d^2=m^2+4 := Real.sq_sqrt (by positivity)
  have h₁ : m<d := by
    by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0≤m+d by linarith)]
  have h₂ : d<m+2 := by
    by_contra! H
    nlinarith [mul_nonneg (show 0≤d-(m+2) by linarith) (show 0≤d+(m+2) by linarith)]
  change 0<(d-m)/2 ∧ (d-m)/2<1 ∧ ((d-m)/2)^2+m*((d-m)/2)-1=0
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem threshold_cost (m : ℝ) (hm : 0<m) :
    corner_cost (price_threshold m)=m ∧
    ∀ p>0, corner_cost p=m ↔ p=price_threshold m := by
  have ⟨hb,hb',hpoly⟩ := price_threshold_properties m hm
  have H : corner_cost (price_threshold m)=m := by
    rw [corner_cost_small _ hb hb'.le]
    field_simp
    linarith
  refine ⟨H,?_⟩
  intro p hp
  constructor
  · intro h
    have hp' : p<1 := by
      by_contra! K
      rw [corner_cost_large p K] at h
      linarith
    exact corner_cost_anti.injOn ⟨hp,hp'⟩ ⟨hb,hb'⟩ (h.trans H.symm)
  · rintro rfl
    exact H

theorem corner_budget_regimes (p m : ℝ) (hp : 0<p) (_hm : 0≤m) :
    (m≤corner_cost p → corner_bundle p m=(m/p,0)) ∧
    (corner_cost p≤m → corner_bundle p m=(unconstrained_x p,m-corner_cost p)) := by
  constructor
  · intro h
    have hX : m/p≤unconstrained_x p := (div_le_iff₀ hp).mpr (by simpa [corner_cost,mul_comm] using h)
    unfold corner_bundle corner_x
    rw [min_eq_right hX]
    simp
    field_simp
    ring
  · intro h
    have hX : unconstrained_x p≤m/p := (le_div_iff₀ hp).mpr (by simpa [corner_cost,mul_comm] using h)
    unfold corner_bundle corner_x corner_cost
    rw [min_eq_left hX]

theorem unconstrained_x_strictAnti : StrictAntiOn unconstrained_x (Ioo 0 1) := by
  intro p hp q hq hpq
  rw [unconstrained_x_small p hp.1 hp.2.le,unconstrained_x_small q hq.1 hq.2.le]
  apply sub_lt_sub_right
  exact (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (sq_pos_of_pos hq.1) (sq_pos_of_pos hp.1)).mpr
    (by nlinarith [mul_pos (sub_pos.mpr hpq) (add_pos hp.1 hq.1)])

theorem corner_x_strictAnti (m : ℝ) (hm : 0<m) :
    StrictAntiOn (fun p=>corner_x p m) (Ioo 0 1) := by
  intro p hp q hq hpq
  have H := unconstrained_x_strictAnti hp hq hpq
  have H' := (div_lt_div_iff_of_pos_left hm hq.1 hp.1).mpr hpq
  change min (unconstrained_x q) (m/q)<min (unconstrained_x p) (m/p)
  rcases le_total (unconstrained_x p) (m/p) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans_lt H
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans_lt H'

theorem corner_demand_continuous (m p : ℝ) (hp : 0<p) :
    ContinuousAt (fun t=>corner_bundle t m) p := by
  unfold corner_bundle corner_x unconstrained_x
  fun_prop (disch := positivity)

/-- Math Workspace anchor: h-375fc75c9122e344 两个价格阈值. -/
theorem corner_threshold_demand (m : ℝ) (hm : 0<m) :
    let b := price_threshold m;
    0<b ∧ b<1 ∧ corner_cost b=m ∧ (∀ p>0, corner_cost p=m ↔ p=b) ∧
    (∀ p>0,
      (p≤b → corner_bundle p m=(m/p,0)) ∧
      (b<p → p<1 → corner_bundle p m=(1/p^2-1,m-1/p+p)) ∧
      (1≤p → corner_bundle p m=(0,m))) ∧
    corner_bundle b m=(1/b^2-1,m-1/b+b) ∧
    ContinuousAt (fun t=>corner_bundle t m) b ∧
    ContinuousAt (fun t=>corner_bundle t m) 1 ∧
    StrictAntiOn (fun p=>corner_x p m) (Ioo 0 1) ∧
    StrictMonoOn (fun p=>(corner_bundle p m).2) (Ioo b 1) := by
  dsimp only
  let b := price_threshold m
  have ⟨hb,hb',_⟩ := price_threshold_properties m hm
  have ⟨hc,hu⟩ := threshold_cost m hm
  have low : ∀ p>0, p≤b → corner_bundle p m=(m/p,0) := by
    intro p hp H
    apply (corner_budget_regimes p m hp hm.le).1
    rw [←hc]
    exact corner_cost_nonincreasing hp hb H
  have mid : ∀ p>0, b≤p → p≤1 → corner_bundle p m=(1/p^2-1,m-1/p+p) := by
    intro p hp H H'
    have h := (corner_budget_regimes p m hp hm.le).2 (by
      rw [←hc]
      exact corner_cost_nonincreasing hb hp H)
    rw [unconstrained_x_small p hp H',corner_cost_small p hp H'] at h
    convert h using 1
    ring
  have high : ∀ p>0, 1≤p → corner_bundle p m=(0,m) := by
    intro p hp H
    have h := (corner_budget_regimes p m hp hm.le).2 (by rw [corner_cost_large p H]; exact hm.le)
    simpa [unconstrained_x_large p H,corner_cost_large p H] using h
  refine ⟨hb,hb',hc,hu,fun p hp => ⟨low p hp,fun h h' => mid p hp h.le h'.le,high p hp⟩,
    mid b hb le_rfl hb'.le,corner_demand_continuous m b hb,corner_demand_continuous m 1 zero_lt_one,
    corner_x_strictAnti m hm,?_⟩
  intro p hp q hq hpq
  have hp' : 0<p := hb.trans hp.1
  have hq' : 0<q := hb.trans hq.1
  change (corner_bundle p m).2<(corner_bundle q m).2
  rw [mid p hp' hp.1.le hp.2.le,mid q hq' hq.1.le hq.2.le]
  simp
  have H := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hq' hp').mpr hpq
  rw [one_div,one_div] at H
  linarith

theorem unconstrained_gain_maximum (p : ℝ) (hp : 0<p) :
    IsGreatest (net_gain p '' Ici 0) (corner_surplus p) ∧
    ∀ x≥0, x≠unconstrained_x p → net_gain p x<corner_surplus p := by
  have hz := unconstrained_x_nonnegative p
  have ⟨hI,hD⟩ := net_gain_shape p hp
  have hstrict : ∀ x≥0, x≠unconstrained_x p → net_gain p x<corner_surplus p := by
    intro x hX hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hI ⟨hX,h.le⟩ ⟨hz,le_rfl⟩ h
    · exact hD (show unconstrained_x p∈Ici (unconstrained_x p) by simp) h.le h
  refine ⟨⟨⟨unconstrained_x p,hz,rfl⟩,?_⟩,hstrict⟩
  rintro y ⟨x,hX,rfl⟩
  by_cases h : x=unconstrained_x p
  · rw [h]; rfl
  · exact (hstrict x hX h).le

theorem corner_value_maximum (p m : ℝ) (hp : 0<p) (hm : 0≤m) :
    IsGreatest (corner_utility '' budget (p,1) m) (corner_value p m) := by
  have hB := corner_bundle_budget p m hp hm
  refine ⟨⟨corner_bundle p m,hB.1,rfl⟩,?_⟩
  rintro u ⟨x,hx,rfl⟩
  by_cases he : x=corner_bundle p m
  · rw [he]; rfl
  · exact (corner_budget_comparison p m hp hm x hx he).le

theorem corner_surplus_small (p : ℝ) (hp : 0<p) (hp' : p≤1) :
    corner_surplus p=1/p+p-2 := by
  have hz := unconstrained_x_nonnegative p
  unfold corner_surplus
  rw [net_gain_square p _ hp hz,unconstrained_x_small p hp hp']
  rw [show 1+(1/p^2-1)=(1/p)^2 by ring,Real.sqrt_sq (one_div_nonneg.mpr hp.le)]
  ring

theorem corner_surplus_large (p : ℝ) (hp : 1≤p) :
    corner_surplus p=0 := by simp [corner_surplus,unconstrained_x_large p hp,net_gain,corner_v]

theorem corner_value_cases (p m : ℝ) (hp : 0<p) (hm : 0≤m) :
    (corner_cost p≤m → corner_value p m=m+corner_surplus p) ∧
    (m≤corner_cost p → corner_value p m=2*(Real.sqrt (1+m/p)-1)) := by
  constructor
  · intro h
    unfold corner_value
    rw [(corner_budget_regimes p m hp hm).2 h]
    simp [corner_utility,corner_cost,corner_surplus,net_gain]
    ring
  · intro h
    unfold corner_value
    rw [(corner_budget_regimes p m hp hm).1 h]
    simp [corner_utility,corner_v]

theorem corner_value_price_mono (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hh : p₁≤p₀) (hm : 0≤m) :
    corner_value p₀ m≤corner_value p₁ m := by
  have h₀ := h₁.trans_le hh
  have hB := (corner_bundle_budget p₀ m h₀ hm).1
  have hx : 0≤(corner_bundle p₀ m).1 := hB.1.1
  have hsp : spend (p₁,1) (corner_bundle p₀ m) ≤ spend (p₀,1) (corner_bundle p₀ m) := by
    simp [spend]
    exact mul_le_mul_of_nonneg_right hh hx
  have hy : corner_bundle p₀ m ∈ budget (p₁,1) m := ⟨hB.1,hsp.trans hB.2⟩
  exact (corner_value_maximum p₁ m h₁ hm).2 ⟨_,hy,rfl⟩

theorem reciprocal_surplus_derivative (p : ℝ) (hp : 0<p) :
    HasDerivAt (fun t : ℝ=>1/t+t-2) (1-1/p^2) p := by
  have hd := ((hasDerivAt_const p (1:ℝ)).div (hasDerivAt_id p) hp.ne').add (hasDerivAt_id p)
  convert hd.sub_const 2 using 1
  simp
  ring

theorem surplus_derivative (p : ℝ) (hp : 0<p) :
    HasDerivAt corner_surplus (-unconstrained_x p) p := by
  rcases lt_trichotomy p 1 with hl|he|hg
  · rw [unconstrained_x_small p hp hl.le]
    have h := reciprocal_surplus_derivative p hp
    have H : HasDerivAt corner_surplus (1-1/p^2) p := by
      apply h.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp,Iio_mem_nhds hl] with t ht htl
      exact corner_surplus_small t ht htl.le
    convert H using 1
    ring
  · subst p
    rw [unconstrained_x_large 1 le_rfl,neg_zero]
    have h1 : HasDerivAt (fun t : ℝ=>1/t+t-2) 0 1 := by convert reciprocal_surplus_derivative 1 (by norm_num) using 1; norm_num
    have hL : HasDerivWithinAt corner_surplus 0 (Iic 1) 1 := by
      refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by norm_num [corner_surplus_large 1 le_rfl])
      have hA : ∀ᶠ t : ℝ in 𝓝[≤] (1:ℝ), 0<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
      have hB : ∀ᶠ t : ℝ in 𝓝[≤] (1:ℝ), t≤1 := self_mem_nhdsWithin
      filter_upwards [hA,hB] with t ht htl
      exact corner_surplus_small t ht htl
    have hR : HasDerivWithinAt corner_surplus 0 (Ici 1) 1 :=
      (hasDerivAt_const (1:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun t ht => corner_surplus_large t ht) (corner_surplus_large 1 le_rfl)
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hU.hasDerivAt (by simp)
  · rw [unconstrained_x_large p hg.le,neg_zero]
    apply (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hg] with t ht
    exact corner_surplus_large t ht.le

theorem affordable_peak (p m : ℝ) (hp : 0<p) (h : corner_cost p≤m) :
    corner_x p m=unconstrained_x p := by
  unfold corner_x
  apply min_eq_left
  exact (le_div_iff₀ hp).mpr (by simpa [corner_cost,mul_comm] using h)

theorem actual_demand_area (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hP : p₁≤p₀)
    (hm : 0≤m) (hcost : corner_cost p₁≤m) :
    (∀ t∈Icc p₁ p₀, corner_x t m=unconstrained_x t) ∧
    (∫ t in p₁..p₀, corner_x t m)=corner_surplus p₁-corner_surplus p₀ ∧
    corner_value p₁ m-corner_value p₀ m=corner_surplus p₁-corner_surplus p₀ := by
  have H : ∀ t∈Icc p₁ p₀, corner_x t m=unconstrained_x t := by
    intro t ht
    have hpos : 0<t := h₁.trans_le ht.1
    exact affordable_peak t m hpos ((corner_cost_nonincreasing h₁ hpos ht.1).trans hcost)
  have h₀ := h₁.trans_le hP
  have hu : uIcc p₁ p₀=Icc p₁ p₀ := uIcc_of_le hP
  have hcon : ContinuousOn unconstrained_x (uIcc p₁ p₀) := by
    intro x hx
    rw [hu] at hx
    have hp : 0<x := h₁.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    unfold unconstrained_x
    fun_prop (disch := positivity)
  have hder : ∀ x∈uIcc p₁ p₀, HasDerivAt (fun p => -corner_surplus p) (unconstrained_x x) x := by
    intro x hx
    rw [hu] at hx
    simpa using (surplus_derivative x (h₁.trans_le hx.1)).neg
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcon.intervalIntegrable
  refine ⟨H,?_,?_⟩
  · rw [intervalIntegral.integral_congr (show EqOn (fun t=>corner_x t m) unconstrained_x (uIcc p₁ p₀) by rw [hu]; exact H)]
    linarith
  · rw [(corner_value_cases p₁ m h₁ hm).1 hcost,
      (corner_value_cases p₀ m h₀ hm).1 ((corner_cost_nonincreasing h₁ h₀ hP).trans hcost)]
    ring

/-- Math Workspace anchor: h-82538738d007eeec 最大效用与需求面积. -/
theorem corner_indirect_value (p m : ℝ) (hp : 0<p) (hm : 0≤m) :
    IsGreatest (net_gain p '' Ici 0) (corner_surplus p) ∧
    IsGreatest (corner_utility '' budget (p,1) m) (corner_value p m) ∧
    (p<1 → corner_surplus p=1/p+p-2) ∧ (1≤p → corner_surplus p=0) ∧
    (corner_cost p≤m → corner_value p m=m+corner_surplus p) ∧
    (m<corner_cost p → corner_value p m=2*(Real.sqrt (1+m/p)-1)) ∧
    ∀ p₁>0, p₁≤p →
      corner_value p m≤corner_value p₁ m ∧
      (corner_cost p₁≤m → corner_value p₁ m-corner_value p m=corner_surplus p₁-corner_surplus p ∧
        corner_surplus p₁-corner_surplus p=(∫ t in p₁..p, corner_x t m)) := by
  have hS := unconstrained_gain_maximum p hp
  have hV := corner_value_maximum p m hp hm
  have h := corner_value_cases p m hp hm
  refine ⟨hS.1,hV,fun hh => corner_surplus_small p hp hh.le,corner_surplus_large p,
    h.1,fun hh=>h.2 hh.le,?_⟩
  intro p₁ h₁ hP
  refine ⟨corner_value_price_mono p₁ p m h₁ hP hm,?_⟩
  intro hc
  have H := actual_demand_area p₁ p m h₁ hP hm hc
  exact ⟨H.2.2,H.2.1.symm⟩

theorem nominal_budget_eq (Px Py M : ℝ) (hPy : 0<Py) :
    budget (Px,Py) M=budget (Px/Py,1) (M/Py) := by
  ext x
  change (Nonnegative x ∧ Px*x.1+Py*x.2≤M) ↔
    (Nonnegative x ∧ (Px/Py)*x.1+1*x.2≤M/Py)
  rw [le_div_iff₀ hPy]
  have he : ((Px/Py)*x.1+1*x.2)*Py=Px*x.1+Py*x.2 := by field_simp
  rw [he]

theorem nominal_demand_eq (Px Py M : ℝ) (hPy : 0<Py) :
    demand corner_utility (Px,Py) M=demand corner_utility (Px/Py,1) (M/Py) := by
  ext x
  change (_ ∧ ∀ y∈budget (Px,Py) M, corner_utility y≤corner_utility x) ↔
    (_ ∧ ∀ y∈budget (Px/Py,1) (M/Py), corner_utility y≤corner_utility x)
  rw [nominal_budget_eq Px Py M hPy]

theorem nominal_threshold_value : price_threshold (5/6)=2/3 := by
  have hc : corner_cost (2/3)=5/6 := by rw [corner_cost_small _ (by norm_num) (by norm_num)]; norm_num
  exact ((threshold_cost (5/6) (by norm_num)).2 (2/3) (by norm_num)).mp hc |>.symm

/-- Math Workspace anchor: h-fcf8095443d273cd 用原标价找阈值. -/
theorem nominal_corner_exercise :
    6*price_threshold (5/6)=4 ∧ 6*(1:ℝ)=6 ∧
    (∀ P>0, demand corner_utility (P,6) 5={corner_bundle (P/6) (5/6)} ∧
      (P≤4 → corner_bundle (P/6) (5/6)=(5/P,0)) ∧
      (4<P → P<6 → corner_bundle (P/6) (5/6)=((1/(P/6)^2-1),5/6-6/P+P/6)) ∧
      (6≤P → corner_bundle (P/6) (5/6)=(0,5/6))) ∧
    demand corner_utility (3,6) 5={(5/3,0)} ∧ spend (3,6) (5/3,0)=5 ∧
    demand corner_utility (4,6) 5={(5/4,0)} ∧ spend (4,6) (5/4,0)=5 ∧
    demand corner_utility (5,6) 5={(11/25,7/15)} ∧ spend (5,6) (11/25,7/15)=5 ∧
    demand corner_utility (6,6) 5={(0,5/6)} ∧ spend (6,6) (0,5/6)=5 ∧
    demand corner_utility (0,6) 5=∅ := by
  have hD : ∀ P>0, demand corner_utility (P,6) 5={corner_bundle (P/6) (5/6)} := by
    intro P hP
    rw [nominal_demand_eq P 6 5 (by norm_num)]
    exact (truncated_corner_demand (P/6) (5/6) (by positivity) (by norm_num)).1
  refine ⟨by rw [nominal_threshold_value]; norm_num,by norm_num,?_,?_,by norm_num [spend],?_,
    by norm_num [spend],?_,by norm_num [spend],?_,by norm_num [spend],?_⟩
  · intro P hP
    have hp : 0<P/6 := by positivity
    have H := (corner_threshold_demand (5/6) (by norm_num)).2.2.2.2.1 (P/6) hp
    rw [nominal_threshold_value] at H
    refine ⟨hD P hP,?_,?_,?_⟩
    · intro h
      rw [H.1 (by linarith)]
      congr 1
      field_simp
    · intro h h'
      rw [H.2.1 (by linarith) (by linarith)]
      congr 1
      field_simp
    · intro h
      exact H.2.2 (by linarith)
  · rw [hD 3 (by norm_num)]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [hD 4 (by norm_num)]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [hD 5 (by norm_num)]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [hD 6 (by norm_num)]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [nominal_demand_eq 0 6 5 (by norm_num)]
    simpa using (corner_free_x (5/6) (by norm_num)).1

theorem half_price_constants :
    unconstrained_x (1/2)=3 ∧ corner_cost (1/2)=3/2 ∧ corner_surplus (1/2)=1/2 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [unconstrained_x]
  · rw [corner_cost_small _ (by norm_num) (by norm_num)]; norm_num
  · rw [corner_surplus_small _ (by norm_num) (by norm_num)]; norm_num

theorem half_price_budget_formulas (m : ℝ) (hm : 0≤m) :
    (m≤3/2 → corner_bundle (1/2) m=(2*m,0) ∧
      corner_value (1/2) m=2*(Real.sqrt (1+2*m)-1)) ∧
    (3/2≤m → corner_bundle (1/2) m=(3,m-3/2) ∧ corner_value (1/2) m=m+1/2) := by
  obtain ⟨hX,hK,hS⟩ := half_price_constants
  have hr := corner_budget_regimes (1/2) m (by norm_num) hm
  have hv := corner_value_cases (1/2) m (by norm_num) hm
  constructor
  · intro h
    have h' : m≤corner_cost (1/2) := hK ▸ h
    have H := hr.1 h'
    have H' := hv.2 h'
    rw [H,H']
    ring_nf
    simp
  · intro h
    have h' : corner_cost (1/2)≤m := hK ▸ h
    rw [hr.2 h',hv.1 h',hX,hK,hS]
    exact ⟨rfl,rfl⟩

theorem half_price_left_derivative (m : ℝ) (hm : 0≤m) :
    HasDerivAt (fun t : ℝ=>2*(Real.sqrt (1+2*t)-1)) (2/Real.sqrt (1+2*m)) m := by
  have hNa : 0<1+2*m := by linarith
  have H := (((((hasDerivAt_id m).const_mul (2:ℝ)).const_add 1).sqrt hNa.ne').sub_const 1).const_mul 2
  convert H using 1
  simp
  field_simp

/-- Math Workspace anchor: h-832070a34641ff1e 多给一点预算. -/
theorem half_price_budget_exercise :
    unconstrained_x (1/2)=3 ∧ corner_cost (1/2)=3/2 ∧ corner_surplus (1/2)=1/2 ∧
    (∀ m≥0, demand corner_utility (1/2,1) m={corner_bundle (1/2) m} ∧
      (m≤3/2 → corner_bundle (1/2) m=(2*m,0) ∧ corner_value (1/2) m=2*(Real.sqrt (1+2*m)-1)) ∧
      (3/2≤m → corner_bundle (1/2) m=(3,m-3/2) ∧ corner_value (1/2) m=m+1/2)) ∧
    corner_value (1/2) (3/2)=2 ∧
    HasDerivWithinAt (corner_value (1/2)) 1 (Iic (3/2)) (3/2) ∧
    HasDerivWithinAt (corner_value (1/2)) 1 (Ici (3/2)) (3/2) ∧
    HasDerivAt (corner_value (1/2)) 1 (3/2) ∧
    (∀ m, 0<m → m<3/2 → HasDerivAt (corner_value (1/2)) (2/Real.sqrt (1+2*m)) m ∧
      1<2/Real.sqrt (1+2*m)) ∧
    (∀ m>3/2, HasDerivAt (corner_value (1/2)) 1 m) := by
  obtain ⟨hX,hK,hS⟩ := half_price_constants
  have hval : corner_value (1/2) (3/2)=2 := by
    have H := (half_price_budget_formulas (3/2) (by norm_num)).2 le_rfl
    rw [H.2]
    norm_num
  have hSq : Real.sqrt (1+2*(3/2:ℝ))=2 := by
    rw [show 1+2*(3/2:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have hL : HasDerivWithinAt (corner_value (1/2)) 1 (Iic (3/2)) (3/2) := by
    have h := half_price_left_derivative (3/2) (by norm_num)
    rw [hSq] at h
    have h' : HasDerivAt (fun t : ℝ=>2*(Real.sqrt (1+2*t)-1)) 1 (3/2) := by norm_num at h ⊢; exact h
    refine h'.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hval,hSq]; norm_num)
    have hA : ∀ᶠ t : ℝ in 𝓝[≤] (3/2:ℝ), 0<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ t : ℝ in 𝓝[≤] (3/2:ℝ), t≤3/2 := self_mem_nhdsWithin
    filter_upwards [hA,hB] with t ht htl
    exact ((half_price_budget_formulas t ht.le).1 htl).2
  have hR : HasDerivWithinAt (corner_value (1/2)) 1 (Ici (3/2)) (3/2) := by
    refine ((hasDerivAt_id (3/2:ℝ)).add_const (1/2)).hasDerivWithinAt.congr
      (fun t ht => ((half_price_budget_formulas t (by have H : (3/2:ℝ)≤t := ht; linarith)).2 ht).2)
      (by rw [hval]; norm_num)
  have hU := hL.union hR
  rw [Iic_union_Ici] at hU
  refine ⟨hX,hK,hS,fun m hm => ⟨(truncated_corner_demand _ _ (by norm_num) hm).1,
    half_price_budget_formulas m hm⟩,hval,hL,hR,hU.hasDerivAt (by simp),?_,?_⟩
  · intro m hm hml
    refine ⟨?_,?_⟩
    · apply (half_price_left_derivative m hm.le).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hm,Iio_mem_nhds hml] with t ht ht'
      exact ((half_price_budget_formulas t ht.le).1 ht'.le).2
    · have hs : Real.sqrt (1+2*m)<2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
      linarith
  · intro m hm
    apply ((hasDerivAt_id m).add_const (1/2)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hm] with t ht
    change (3/2:ℝ)<t at ht
    exact ((half_price_budget_formulas t (by linarith : 0≤t)).2 ht.le).2

end MathLibrary.MathematicalEconomics
