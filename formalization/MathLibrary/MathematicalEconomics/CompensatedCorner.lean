import MathLibrary.MathematicalEconomics.CornerDemand

open Set Filter Topology MeasureTheory

namespace MathLibrary.MathematicalEconomics

def target_bundles (u : ℝ) : Set Bundle :=
  {x | Nonnegative x ∧ u≤corner_utility x}

noncomputable def corner_expenditure (p u : ℝ) : ℝ :=
  sInf ((spend (p,1)) '' target_bundles u)

noncomputable def target_x (u : ℝ) : ℝ := (1+u/2)^2-1
noncomputable def target_threshold (p : ℝ) : ℝ := corner_v (unconstrained_x p)
noncomputable def compensated_x (p u : ℝ) : ℝ := min (unconstrained_x p) (target_x u)
noncomputable def compensated_bundle (p u : ℝ) : Bundle :=
  (compensated_x p u,u-corner_v (compensated_x p u))
noncomputable def recoverable (p₁ p₀ m : ℝ) : ℝ :=
  m-corner_expenditure p₁ (corner_value p₀ m)

theorem target_x_nonneg (u : ℝ) (hu : 0≤u) : 0≤target_x u := by
  unfold target_x
  nlinarith [sq_nonneg u]

theorem target_x_right_inverse (u : ℝ) (hu : 0≤u) : corner_v (target_x u)=u := by
  unfold corner_v target_x
  rw [show 1+((1+u/2)^2-1)=(1+u/2)^2 by ring,Real.sqrt_sq (by linarith)]
  ring

theorem target_x_left_inverse (x : ℝ) (hx : 0≤x) : target_x (corner_v x)=x := by
  unfold target_x corner_v
  rw [show 1+2*(Real.sqrt (1+x)-1)/2=Real.sqrt (1+x) by ring,
    Real.sq_sqrt (by linarith)]
  ring

theorem corner_v_nonnegative (x : ℝ) (hx : 0≤x) : 0≤corner_v x := by
  have H := corner_v_mono.monotoneOn (show (0:ℝ)∈Ici 0 by simp) hx hx
  simpa [corner_v] using H

theorem threshold_target_iff (p u : ℝ) (hu : 0≤u) :
    target_threshold p≤u ↔ unconstrained_x p≤target_x u := by
  unfold target_threshold
  have H := corner_v_mono.le_iff_le (unconstrained_x_nonnegative p) (target_x_nonneg u hu)
  rw [target_x_right_inverse u hu] at H
  exact H

theorem compensated_bundle_target (p u : ℝ) (hu : 0≤u) :
    compensated_bundle p u∈target_bundles u ∧
    corner_utility (compensated_bundle p u)=u := by
  have hX : 0≤compensated_x p u := le_min (unconstrained_x_nonnegative p) (target_x_nonneg u hu)
  have hY : corner_v (compensated_x p u)≤u := by
    have H := corner_v_mono.monotoneOn hX (target_x_nonneg u hu) (min_le_right (unconstrained_x p) (target_x u))
    rw [target_x_right_inverse u hu] at H
    exact H
  have hv : corner_utility (compensated_bundle p u)=u := by
    simp [corner_utility,compensated_bundle]
  exact ⟨⟨⟨hX,sub_nonneg.mpr hY⟩,hv.ge⟩,hv⟩

theorem compensated_spend_formula (p u : ℝ) :
    spend (p,1) (compensated_bundle p u)=u-net_gain p (compensated_x p u) := by
  simp [spend,compensated_bundle,net_gain]
  ring

theorem compensated_minimum (p u : ℝ) (hp : 0<p) (hu : 0≤u) :
    (∀ x∈target_bundles u, x≠compensated_bundle p u →
      spend (p,1) (compensated_bundle p u)<spend (p,1) x) ∧
    IsLeast ((spend (p,1)) '' target_bundles u) (spend (p,1) (compensated_bundle p u)) := by
  have ha := target_x_nonneg u hu
  have hV := target_x_right_inverse u hu
  have H := (net_gain_truncation p (target_x u) hp ha).2
  have hstrict : ∀ x∈target_bundles u, x≠compensated_bundle p u →
      spend (p,1) (compensated_bundle p u)<spend (p,1) x := by
    intro x hx hne
    have hx₁ : 0≤x.1 := hx.1.1
    have hx₂ : 0≤x.2 := hx.1.2
    have hxu : u≤corner_v x.1+x.2 := hx.2
    rw [compensated_spend_formula p u]
    simp only [spend,one_mul]
    by_cases h₁ : x.1≤target_x u
    · by_cases he : x.1=compensated_x p u
      · have hn : x.2≠u-corner_v (compensated_x p u) := by
          intro h
          exact hne (Prod.ext he h)
        have ht : u-corner_v (compensated_x p u)<x.2 := lt_of_le_of_ne
          (by rw [he] at hxu; linarith) hn.symm
        rw [he]
        unfold net_gain
        linarith
      · have hm := H x.1 ⟨hx₁,h₁⟩ he
        change corner_v x.1-p*x.1 < corner_v (compensated_x p u)-p*compensated_x p u at hm
        unfold net_gain
        linarith
    · have hgt : target_x u<x.1 := lt_of_not_ge h₁
      have hG : net_gain p (target_x u)≤net_gain p (compensated_x p u) := by
        by_cases he : target_x u=compensated_x p u
        · rw [he]
        · exact (H (target_x u) ⟨ha,le_rfl⟩ he).le
      change corner_v (target_x u)-p*target_x u≤corner_v (compensated_x p u)-p*compensated_x p u at hG
      rw [hV] at hG
      unfold net_gain
      linarith [mul_lt_mul_of_pos_left hgt hp]
  refine ⟨hstrict,⟨⟨compensated_bundle p u,(compensated_bundle_target p u hu).1,rfl⟩,?_⟩⟩
  rintro a ⟨x,hx,rfl⟩
  by_cases he : x=compensated_bundle p u
  · rw [he]
  · exact (hstrict x hx he).le

theorem expenditure_attained (p u : ℝ) (hp : 0<p) (hu : 0≤u) :
    corner_expenditure p u=spend (p,1) (compensated_bundle p u) :=
  (compensated_minimum p u hp hu).2.csInf_eq

theorem expenditure_unique (p u : ℝ) (hp : 0<p) (hu : 0≤u) :
    {x∈target_bundles u | spend (p,1) x=corner_expenditure p u} =
      {compensated_bundle p u} := by
  ext x
  constructor
  · rintro ⟨hx,hsp⟩
    apply Set.mem_singleton_iff.mpr
    by_contra he
    have H := (compensated_minimum p u hp hu).1 x hx he
    rw [←expenditure_attained p u hp hu,hsp] at H
    exact (lt_irrefl _ H)
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst x
    exact ⟨(compensated_bundle_target p u hu).1,(expenditure_attained p u hp hu).symm⟩

theorem compensated_regimes (p u : ℝ) (hp : 0<p) (hu : 0≤u) :
    (target_threshold p≤u →
      compensated_bundle p u=(unconstrained_x p,u-target_threshold p) ∧
      corner_expenditure p u=u-corner_surplus p) ∧
    (u≤target_threshold p →
      compensated_bundle p u=(target_x u,0) ∧ corner_expenditure p u=p*target_x u) ∧
    (u<target_threshold p → u-corner_surplus p<corner_expenditure p u) ∧
    u-corner_surplus p≤corner_expenditure p u ∧
    (corner_expenditure p u=u-corner_surplus p ↔ target_threshold p≤u) := by
  have hV := target_x_right_inverse u hu
  have hE := expenditure_attained p u hp hu
  have hsp := compensated_spend_formula p u
  have A : target_threshold p≤u →
      compensated_bundle p u=(unconstrained_x p,u-target_threshold p) ∧
      corner_expenditure p u=u-corner_surplus p := by
    intro h
    have H := (threshold_target_iff p u hu).mp h
    have he : compensated_x p u=unconstrained_x p := min_eq_left H
    refine ⟨by simp [compensated_bundle,he,target_threshold],?_⟩
    rw [hE,hsp,he,corner_surplus]
  have B : u≤target_threshold p →
      compensated_bundle p u=(target_x u,0) ∧ corner_expenditure p u=p*target_x u := by
    intro h
    have h' : target_x u≤unconstrained_x p := by
      rw [←hV,target_threshold] at h
      exact corner_v_mono.le_iff_le (target_x_nonneg u hu) (unconstrained_x_nonnegative p) |>.mp h
    have he : compensated_x p u=target_x u := min_eq_right h'
    have hB : compensated_bundle p u=(target_x u,0) := by simp [compensated_bundle,he,hV]
    refine ⟨hB,?_⟩
    rw [hE,hB]
    simp [spend]
  have C : u<target_threshold p → u-corner_surplus p<corner_expenditure p u := by
    intro h
    obtain ⟨hB,hE'⟩ := B h.le
    have hX : target_x u<unconstrained_x p := by
      rw [←hV,target_threshold] at h
      exact (corner_v_mono.lt_iff_lt (target_x_nonneg u hu) (unconstrained_x_nonnegative p)).mp h
    have H := (unconstrained_gain_maximum p hp).2 (target_x u) (target_x_nonneg u hu) hX.ne
    unfold net_gain at H
    rw [hV] at H
    rw [hE']
    linarith
  refine ⟨A,B,C,?_,?_⟩
  · rcases le_or_gt (target_threshold p) u with h|h
    · rw [(A h).2]
    · exact (C h).le
  · constructor
    · intro h
      by_contra! H
      have h' := C H
      linarith
    · intro h
      exact (A h).2

theorem corner_value_nonnegative (p m : ℝ) (hp : 0<p) (hm : 0≤m) :
    0≤corner_value p m := by
  have hB := (corner_bundle_budget p m hp hm).1
  have hv := corner_v_nonnegative _ hB.1.1
  exact add_nonneg hv hB.1.2

theorem recovery_feasible_max (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hP : p₁<p₀) (hm : 0≤m) :
    let u₀ := corner_value p₀ m;
    let C := recoverable p₁ p₀ m;
    0≤C ∧ C≤m ∧
    (∀ a, (∃ x∈budget (p₁,1) (m-a), u₀≤corner_utility x) ↔ a≤C) := by
  dsimp only
  let u₀ := corner_value p₀ m
  have h₀ := h₁.trans hP
  have hu := corner_value_nonnegative p₀ m h₀ hm
  have hX := (corner_bundle_budget p₀ m h₀ hm).1
  have hB := compensated_bundle_target p₁ u₀ hu
  have hE := expenditure_attained p₁ u₀ h₁ hu
  have hpos : 0≤corner_expenditure p₁ u₀ := by
    rw [hE]
    exact add_nonneg (mul_nonneg h₁.le hB.1.1.1) (mul_nonneg zero_le_one hB.1.1.2)
  have hOld : corner_bundle p₀ m∈target_bundles u₀ := ⟨hX.1,le_rfl⟩
  have hs : spend (p₁,1) (corner_bundle p₀ m)≤m := by
    have H := mul_le_mul_of_nonneg_right hP.le hX.1.1
    have hh := hX.2
    simp [spend] at hh ⊢
    linarith
  have hMin : corner_expenditure p₁ u₀≤m := by
    rw [hE]
    exact ((compensated_minimum p₁ u₀ h₁ hu).2.2 ⟨_,hOld,rfl⟩).trans hs
  refine ⟨sub_nonneg.mpr hMin,by unfold recoverable; linarith,?_⟩
  intro a
  constructor
  · rintro ⟨x,hx,hxu⟩
    have htar : x∈target_bundles u₀ := ⟨hx.1,hxu⟩
    have hMin' : corner_expenditure p₁ u₀≤spend (p₁,1) x := by
      rw [hE]
      exact (compensated_minimum p₁ u₀ h₁ hu).2.2 ⟨_,htar,rfl⟩
    change a≤m-corner_expenditure p₁ u₀
    linarith [hx.2]
  · intro ha
    change a≤m-corner_expenditure p₁ u₀ at ha
    refine ⟨compensated_bundle p₁ u₀,⟨hB.1.1,?_⟩,hB.1.2⟩
    rw [←hE]
    linarith

theorem compensation_area_equivalence (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hP : p₁<p₀)
    (hm : 0≤m) (hK : corner_cost p₁≤m) :
    let u₀ := corner_value p₀ m;
    let area := ∫ t in p₁..p₀, corner_x t m;
    (recoverable p₁ p₀ m=area ↔ target_threshold p₁≤u₀) ∧
    (u₀<target_threshold p₁ → recoverable p₁ p₀ m<area) := by
  dsimp only
  let u₀ := corner_value p₀ m
  have h₀ := h₁.trans hP
  have hu := corner_value_nonnegative p₀ m h₀ hm
  have hM := actual_demand_area p₁ p₀ m h₁ hP.le hm hK
  have hV := (corner_value_cases p₁ m h₁ hm).1 hK
  have hArea : (∫ t in p₁..p₀, corner_x t m)=m+corner_surplus p₁-u₀ := by
    linarith [hM.2.1,hM.2.2]
  have H := compensated_regimes p₁ u₀ h₁ hu
  rw [hArea]
  change (m-corner_expenditure p₁ u₀=m+corner_surplus p₁-u₀ ↔ target_threshold p₁≤u₀) ∧ _
  refine ⟨?_,?_⟩
  · rw [←H.2.2.2.2]
    constructor <;> intro h <;> linarith
  · intro h
    change m-corner_expenditure p₁ u₀<m+corner_surplus p₁-u₀
    linarith [H.2.2.1 h]

/-- Math Workspace anchor: h-a4129c8f6f08c0b3 补偿后的角点. -/
theorem compensated_corner_theorem (p u : ℝ) (hp : 0<p) (hu : 0≤u) :
    compensated_bundle p u∈target_bundles u ∧
    corner_utility (compensated_bundle p u)=u ∧
    corner_expenditure p u=spend (p,1) (compensated_bundle p u) ∧
    {x∈target_bundles u | spend (p,1) x=corner_expenditure p u}={compensated_bundle p u} ∧
    (target_threshold p≤u → corner_expenditure p u=u-corner_surplus p) ∧
    (u<target_threshold p → corner_expenditure p u=p*target_x u ∧
      u-corner_surplus p<corner_expenditure p u) ∧
    u-corner_surplus p≤corner_expenditure p u ∧
    (corner_expenditure p u=u-corner_surplus p ↔ target_threshold p≤u) ∧
    (∀ p₀>p, ∀ m≥0, corner_cost p≤m →
      (recoverable p p₀ m=(∫ t in p..p₀,corner_x t m) ↔
        target_threshold p≤corner_value p₀ m) ∧
      (corner_value p₀ m<target_threshold p → recoverable p p₀ m<(∫ t in p..p₀,corner_x t m))) := by
  have ⟨hB,hU⟩ := compensated_bundle_target p u hu
  have hR := compensated_regimes p u hp hu
  refine ⟨hB,hU,expenditure_attained p u hp hu,expenditure_unique p u hp hu,
    fun h=>(hR.1 h).2,fun h=>⟨(hR.2.1 h.le).2,hR.2.2.1 h⟩,
    hR.2.2.2.1,hR.2.2.2.2,?_⟩
  intro p₀ hP m hm hK
  exact compensation_area_equivalence p p₀ m hp hP hm hK

theorem four_quotes_threshold : price_threshold (3/2)=1/2 := by
  have h := (threshold_cost (3/2) (by norm_num)).2 (1/2) (by norm_num)
  exact (h.mp half_price_constants.2.1).symm

/-- Math Workspace anchor: h-b844e98c20b63c13 同一笔预算，四个报价. -/
theorem four_quotes_example :
    price_threshold (3/2)=1/2 ∧
    unconstrained_x 1=0 ∧ unconstrained_x (2/3)=5/4 ∧
    unconstrained_x (1/2)=3 ∧ unconstrained_x (1/3)=8 ∧
    demand corner_utility (1,1) (3/2)={(0,3/2)} ∧
    spend (1,1) (0,3/2)=3/2 ∧ 1*(0:ℝ)=0 ∧
    demand corner_utility (2/3,1) (3/2)={(5/4,2/3)} ∧
    spend (2/3,1) (5/4,2/3)=3/2 ∧ (2/3:ℝ)*(5/4)=5/6 ∧
    demand corner_utility (1/2,1) (3/2)={(3,0)} ∧
    spend (1/2,1) (3,0)=3/2 ∧ (1/2:ℝ)*3=3/2 ∧
    demand corner_utility (1/3,1) (3/2)={(9/2,0)} ∧
    spend (1/3,1) (9/2,0)=3/2 ∧ (1/3:ℝ)*(9/2)=3/2 ∧
    corner_cost (1/2)=3/2 ∧ corner_cost (1/3)=8/3 ∧ 3/2<corner_cost (1/3) := by
  refine ⟨four_quotes_threshold,?_,?_,?_,?_,?_,by norm_num [spend],by norm_num,
    ?_,by norm_num [spend],by norm_num,?_,by norm_num [spend],by norm_num,
    ?_,by norm_num [spend],by norm_num,?_,?_,?_⟩
  · norm_num [unconstrained_x]
  · norm_num [unconstrained_x]
  · exact half_price_constants.1
  · norm_num [unconstrained_x]
  · rw [(truncated_corner_demand 1 (3/2) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [(truncated_corner_demand (2/3) (3/2) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [(truncated_corner_demand (1/2) (3/2) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [(truncated_corner_demand (1/3) (3/2) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · exact half_price_constants.2.1
  · norm_num [corner_cost,unconstrained_x,max_def]
  · norm_num [corner_cost,unconstrained_x,max_def]

theorem target_threshold_half : target_threshold (1/2)=2 := by
  unfold target_threshold
  rw [half_price_constants.1]
  unfold corner_v
  rw [show (1:ℝ)+3=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem target_threshold_two_thirds : target_threshold (2/3)=1 := by
  unfold target_threshold
  rw [show unconstrained_x (2/3)=5/4 by norm_num [unconstrained_x]]
  unfold corner_v
  rw [show (1:ℝ)+5/4=(3/2)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤3/2)]
  norm_num

/-- Math Workspace anchor: h-c5366ad6d668f3ef 两次都买两种物品，面积仍会高估. -/
theorem area_overestimates_example :
    demand corner_utility (4/5,1) (31/20)={(9/16,11/10)} ∧
    demand corner_utility (1/2,1) (31/20)={(3,1/20)} ∧
    spend (4/5,1) (9/16,11/10)=31/20 ∧ spend (1/2,1) (3,1/20)=31/20 ∧
    (0:ℝ)<9/16 ∧ (0:ℝ)<11/10 ∧ (0:ℝ)<3 ∧ (0:ℝ)<1/20 ∧
    corner_cost (1/2)=3/2 ∧ corner_surplus (4/5)=1/20 ∧ corner_surplus (1/2)=1/2 ∧
    corner_value (4/5) (31/20)=8/5 ∧
    (∫ t in (1/2:ℝ)..(4/5:ℝ),corner_x t (31/20))=9/20 ∧
    target_threshold (1/2)=2 ∧ target_x (8/5)=56/25 ∧
    compensated_bundle (1/2) (8/5)=(56/25,0) ∧
    corner_expenditure (1/2) (8/5)=28/25 ∧
    recoverable (1/2) (4/5) (31/20)=43/100 ∧
    recoverable (1/2) (4/5) (31/20)<(∫ t in (1/2:ℝ)..(4/5:ℝ),corner_x t (31/20)) ∧
    (∀ x∈budget (1/2,1) (11/10), corner_utility x<8/5) := by
  have hK := half_price_constants.2.1
  have hS := half_price_constants.2.2
  have hs₀ : corner_surplus (4/5)=1/20 := by
    rw [corner_surplus_small _ (by norm_num) (by norm_num)]
    norm_num
  have hk₀ : corner_cost (4/5)≤31/20 := by
    rw [corner_cost_small _ (by norm_num) (by norm_num)]
    norm_num
  have hV := (corner_value_cases (4/5) (31/20) (by norm_num) (by norm_num)).1 hk₀
  rw [hs₀] at hV
  have hV' : corner_value (4/5) (31/20)=8/5 := by norm_num at hV ⊢; exact hV
  have hArea := (actual_demand_area (1/2) (4/5) (31/20) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hK]; norm_num)).2.1
  rw [hS,hs₀] at hArea
  have hA : (∫ t in (1/2:ℝ)..(4/5:ℝ),corner_x t (31/20))=9/20 := by norm_num at hArea ⊢; exact hArea
  have hX : target_x (8/5)=56/25 := by norm_num [target_x]
  have hreg := (compensated_regimes (1/2) (8/5) (by norm_num) (by norm_num)).2.1
    (by rw [target_threshold_half]; norm_num)
  rw [hX] at hreg
  have hE : corner_expenditure (1/2) (8/5)=28/25 := by norm_num at hreg; exact hreg.2
  have hC : recoverable (1/2) (4/5) (31/20)=43/100 := by
    unfold recoverable
    rw [hV',hE]
    norm_num
  refine ⟨?_,?_,by norm_num [spend],by norm_num [spend],by norm_num,by norm_num,by norm_num,
    by norm_num,hK,hs₀,hS,hV',hA,target_threshold_half,hX,hreg.1,hE,hC,by rw [hC,hA]; norm_num,?_⟩
  · rw [(truncated_corner_demand (4/5) (31/20) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [(truncated_corner_demand (1/2) (31/20) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · intro x hx
    by_contra! h
    have ht : x∈target_bundles (8/5) := ⟨hx.1,h⟩
    have H := (compensated_minimum (1/2) (8/5) (by norm_num) (by norm_num)).2.2
      ⟨x,ht,rfl⟩
    rw [←expenditure_attained (1/2) (8/5) (by norm_num) (by norm_num),hE] at H
    linarith [hx.2]

/-- Math Workspace anchor: h-bf7bcf00e63d37a5 补偿恰好碰到边界. -/
theorem boundary_compensation_exercise :
    demand corner_utility (5/4,1) 1={(0,1)} ∧
    demand corner_utility (2/3,1) 1={(5/4,1/6)} ∧
    corner_value (5/4) 1=1 ∧ corner_value (2/3) 1=7/6 ∧
    corner_value (2/3) 1-corner_value (5/4) 1=1/6 ∧
    (∫ t in (2/3:ℝ)..(5/4:ℝ),corner_x t 1)=1/6 ∧
    target_threshold (2/3)=1 ∧
    compensated_bundle (2/3) 1=(5/4,0) ∧
    corner_expenditure (2/3) 1=5/6 ∧ recoverable (2/3) (5/4) 1=1/6 ∧
    demand corner_utility (2/3,1) (1-recoverable (2/3) (5/4) 1)={(5/4,0)} ∧
    (∀ m≥5/6, recoverable (2/3) (5/4) m=(∫ t in (2/3:ℝ)..(5/4:ℝ),corner_x t m) ↔ 1≤m) := by
  have hK : corner_cost (2/3)=5/6 := by norm_num [corner_cost,unconstrained_x,max_def]
  have hS : corner_surplus (2/3)=1/6 := by rw [corner_surplus_small _ (by norm_num) (by norm_num)]; norm_num
  have hs₀ : corner_surplus (5/4)=0 := corner_surplus_large _ (by norm_num)
  have hValue : ∀ m≥0, corner_value (5/4) m=m := by
    intro m hm
    rw [(corner_value_cases (5/4) m (by norm_num) hm).1 (by rw [corner_cost_large _ (by norm_num)]; exact hm),
      hs₀,add_zero]
  have hV := (corner_value_cases (2/3) 1 (by norm_num) (by norm_num)).1 (by rw [hK]; norm_num)
  rw [hS] at hV
  have hV' : corner_value (2/3) 1=7/6 := by norm_num at hV ⊢; exact hV
  have hArea := (actual_demand_area (2/3) (5/4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hK]; norm_num)).2.1
  rw [hS,hs₀,sub_zero] at hArea
  have hR := (compensated_regimes (2/3) 1 (by norm_num) (by norm_num)).2.1 (by rw [target_threshold_two_thirds])
  have hX : target_x 1=5/4 := by norm_num [target_x]
  rw [hX] at hR
  have hE : corner_expenditure (2/3) 1=5/6 := by norm_num at hR; exact hR.2
  have hC : recoverable (2/3) (5/4) 1=1/6 := by unfold recoverable; rw [hValue 1 (by norm_num),hE]; norm_num
  refine ⟨?_,?_,hValue 1 (by norm_num),hV',by rw [hV',hValue 1 (by norm_num)]; norm_num,
    hArea,target_threshold_two_thirds,hR.1,hE,hC,?_,?_⟩
  · rw [(truncated_corner_demand (5/4) 1 (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [(truncated_corner_demand (2/3) 1 (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · rw [hC,show (1:ℝ)-1/6=5/6 by norm_num,
      (truncated_corner_demand (2/3) (5/6) (by norm_num) (by norm_num)).1]
    congr
    norm_num [corner_bundle,corner_x,unconstrained_x,max_def,min_def]
  · intro m hm
    have hm' : 0≤m := by linarith
    have H := (compensation_area_equivalence (2/3) (5/4) m (by norm_num) (by norm_num) hm'
      (by rw [hK]; exact hm)).1
    rw [target_threshold_two_thirds,hValue m hm'] at H
    exact H

theorem corner_only_x_path (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hP : p₁<p₀) (hm : 0<m)
    (hK : m≤corner_cost p₀) :
    p₀<1 ∧ (∀ t∈Icc p₁ p₀,
      corner_bundle t m=(m/t,0) ∧ corner_value t m=corner_v (m/t)) ∧
    (∀ t∈Ioo p₁ p₀, m<corner_cost t) := by
  have h₀ := h₁.trans hP
  have hp : p₀<1 := by
    by_contra! H
    rw [corner_cost_large p₀ H] at hK
    linarith
  refine ⟨hp,?_,?_⟩
  · intro t ht
    have ht' : 0<t := h₁.trans_le ht.1
    have hK' := hK.trans (corner_cost_nonincreasing ht' h₀ ht.2)
    have H := (corner_budget_regimes t m ht' hm.le).1 hK'
    have H' : corner_value t m=corner_v (m/t) := by
      unfold corner_value
      rw [H]
      simp [corner_utility]
    exact ⟨H,H'⟩
  · intro t ht
    have ht' := h₁.trans ht.1
    exact hK.trans_lt (corner_cost_anti ⟨ht',ht.2.trans hp⟩ ⟨h₀,hp⟩ ht.2)

theorem only_x_recovery (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hP : p₁<p₀) (hm : 0<m)
    (hK : m≤corner_cost p₀) :
    compensated_bundle p₁ (corner_value p₀ m)=(m/p₀,0) ∧
    corner_expenditure p₁ (corner_value p₀ m)=p₁*m/p₀ ∧
    recoverable p₁ p₀ m=m*(1-p₁/p₀) := by
  have h₀ := h₁.trans hP
  obtain ⟨hp,hpath,_⟩ := corner_only_x_path p₁ p₀ m h₁ hP hm hK
  have hV := (hpath p₀ ⟨hP.le,le_rfl⟩).2
  have hX : target_x (corner_value p₀ m)=m/p₀ := by
    rw [hV,target_x_left_inverse _ (div_nonneg hm.le h₀.le)]
  have hLim : m/p₀≤unconstrained_x p₀ := (div_le_iff₀ h₀).mpr (by simpa [corner_cost,mul_comm] using hK)
  have hlt := hLim.trans_lt (unconstrained_x_strictAnti ⟨h₁,hP.trans hp⟩ ⟨h₀,hp⟩ hP)
  have hu := corner_value_nonnegative p₀ m h₀ hm.le
  have hthr : corner_value p₀ m<target_threshold p₁ := by
    have H := corner_v_mono (target_x_nonneg (corner_value p₀ m) hu)
      (unconstrained_x_nonnegative p₁) (show target_x (corner_value p₀ m)<unconstrained_x p₁ by rwa [hX])
    rw [target_x_right_inverse _ hu] at H
    exact H
  have H := (compensated_regimes p₁ (corner_value p₀ m) h₁ hu).2.1 hthr.le
  rw [hX] at H
  refine ⟨H.1,?_,?_⟩
  · rw [H.2]; ring
  · unfold recoverable
    rw [H.2]
    ring

noncomputable def only_x_value (m t : ℝ) : ℝ := corner_v (m/t)
noncomputable def only_x_value_slope (m t : ℝ) : ℝ :=
  (m/t)/(t*Real.sqrt (1+m/t))

theorem only_x_value_derivative (m t : ℝ) (hm : 0<m) (ht : 0<t) :
    HasDerivAt (only_x_value m) (-only_x_value_slope m t) t := by
  have h := (corner_v_derivative (m/t) (div_nonneg hm.le ht.le)).comp t
    ((hasDerivAt_const t m).div (hasDerivAt_id t) ht.ne')
  convert h using 1
  simp
  unfold only_x_value_slope
  have hs : 0<Real.sqrt (1+m/t) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem only_x_slope_bound (m t : ℝ) (hm : 0<m) (ht : 0<t) (ht' : t≤1)
    (hK : m≤corner_cost t) :
    m/t≤only_x_value_slope m t ∧
    (m<corner_cost t → m/t<only_x_value_slope m t) := by
  have htK := corner_cost_small t ht ht'
  have hmD : m/t≤1/t^2-1 := by
    have H' : m/t≤unconstrained_x t := (div_le_iff₀ ht).mpr (by simpa [corner_cost,mul_comm] using hK)
    rwa [unconstrained_x_small t ht ht'] at H'
  have hS : Real.sqrt (1+m/t)≤1/t := Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [show (1/t)^2=1/t^2 by ring]
    linarith⟩
  have hD : 0<t*Real.sqrt (1+m/t) := mul_pos ht (Real.sqrt_pos.mpr (by positivity))
  have hD' : t*Real.sqrt (1+m/t)≤1 := by
    simpa [mul_comm] using (le_div_iff₀ ht).mp hS
  have hq : 0<m/t := div_pos hm ht
  refine ⟨(le_div_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_left hD' hq.le]),?_⟩
  intro h
  have hstrict : m/t<unconstrained_x t := (div_lt_iff₀ ht).mpr (by simpa [corner_cost,mul_comm] using h)
  rw [unconstrained_x_small t ht ht'] at hstrict
  have hS' : Real.sqrt (1+m/t)<1/t := (Real.sqrt_lt' (by positivity)).mpr (by
    rw [show (1/t)^2=1/t^2 by ring]
    linarith)
  have hD'' : t*Real.sqrt (1+m/t)<1 := by
    simpa [mul_comm] using (lt_div_iff₀ ht).mp hS'
  exact (lt_div_iff₀ hD).mpr (by nlinarith [mul_lt_mul_of_pos_left hD'' hq])

/-- Math Workspace anchor: h-38e5d399570587c7 全程只买一种物品. -/
theorem only_x_area_exercise (p₁ p₀ m : ℝ) (h₁ : 0<p₁) (hP : p₁<p₀) (hm : 0<m)
    (hK : m≤corner_cost p₀) :
    p₀<1 ∧
    (∀ t∈Icc p₁ p₀, demand corner_utility (t,1) m={(m/t,0)} ∧ corner_value t m=only_x_value m t) ∧
    compensated_bundle p₁ (corner_value p₀ m)=(m/p₀,0) ∧
    corner_expenditure p₁ (corner_value p₀ m)=p₁*m/p₀ ∧
    recoverable p₁ p₀ m=m*(1-p₁/p₀) ∧
    recoverable p₁ p₀ m<(∫ t in p₁..p₀,corner_x t m) ∧
    (∫ t in p₁..p₀,corner_x t m)<corner_value p₁ m-corner_value p₀ m := by
  obtain ⟨hp,hpath,hKstrict⟩ := corner_only_x_path p₁ p₀ m h₁ hP hm hK
  obtain ⟨hB,hE,hC⟩ := only_x_recovery p₁ p₀ m h₁ hP hm hK
  have h₀ := h₁.trans hP
  have hD : ∀ t∈Icc p₁ p₀, corner_x t m=m/t := by
    intro t ht
    exact congrArg Prod.fst (hpath t ht).1
  have hu := uIcc_of_le hP.le
  have hcon : ContinuousOn (fun t : ℝ=>m/t) (Icc p₁ p₀) := by
    intro t ht
    have hpos := h₁.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hslope : ContinuousOn (only_x_value_slope m) (Icc p₁ p₀) := by
    intro t ht
    have hpos := h₁.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    unfold only_x_value_slope
    fun_prop (disch := positivity)
  let c := (p₁+p₀)/2
  have hc : c∈Ioo p₁ p₀ := by constructor <;> dsimp [c] <;> linarith
  have hcl : (∫ t in p₁..p₀, (m/p₀)) < (∫ t in p₁..p₀,m/t) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hP continuousOn_const hcon
    · intro t ht
      have hpos := h₁.trans ht.1
      exact (div_le_div_iff_of_pos_left hm h₀ hpos).mpr ht.2
    · exact ⟨c,⟨hc.1.le,hc.2.le⟩,(div_lt_div_iff_of_pos_left hm h₀ (h₁.trans hc.1)).mpr hc.2⟩
  have hcu : (∫ t in p₁..p₀,m/t)<(∫ t in p₁..p₀,only_x_value_slope m t) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hP hcon hslope
    · intro t ht
      have hpos := h₁.trans ht.1
      exact (only_x_slope_bound m t hm hpos (ht.2.trans hp.le)
        (hK.trans (corner_cost_nonincreasing hpos h₀ ht.2))).1
    · have hpos := h₁.trans hc.1
      exact ⟨c,⟨hc.1.le,hc.2.le⟩,(only_x_slope_bound m c hm hpos (hc.2.trans hp).le
        (hKstrict c hc).le).2 (hKstrict c hc)⟩
  have hI : (∫ t in p₁..p₀,corner_x t m)=(∫ t in p₁..p₀,m/t) := by
    apply intervalIntegral.integral_congr
    rw [hu]
    exact hD
  have hIc : (∫ t in p₁..p₀, (m/p₀))=recoverable p₁ p₀ m := by
    rw [intervalIntegral.integral_const,hC]
    simp only [smul_eq_mul]
    field_simp
  have hFTC : (∫ t in p₁..p₀,only_x_value_slope m t)=corner_value p₁ m-corner_value p₀ m := by
    have hder : ∀ t∈uIcc p₁ p₀, HasDerivAt (fun t=> -only_x_value m t) (only_x_value_slope m t) t := by
      intro t ht
      rw [hu] at ht
      simpa using (only_x_value_derivative m t hm (h₁.trans_le ht.1)).neg
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hslope.intervalIntegrable_of_Icc hP.le)
    have hV₁ := (hpath p₁ ⟨le_rfl,hP.le⟩).2
    have hV₀ := (hpath p₀ ⟨hP.le,le_rfl⟩).2
    change corner_value p₁ m=only_x_value m p₁ at hV₁
    change corner_value p₀ m=only_x_value m p₀ at hV₀
    rw [hV₁,hV₀]
    linarith
  refine ⟨hp,?_,hB,hE,hC,?_,?_⟩
  · intro t ht
    have ht' := h₁.trans_le ht.1
    have H := (truncated_corner_demand t m ht' hm.le).1
    rw [(hpath t ht).1] at H
    exact ⟨H,(hpath t ht).2⟩
  · rwa [hIc,←hI] at hcl
  · rwa [←hI,hFTC] at hcu

end MathLibrary.MathematicalEconomics
