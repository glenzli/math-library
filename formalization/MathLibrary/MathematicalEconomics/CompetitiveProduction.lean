import MathLibrary.MathematicalEconomics.PowerProduction

open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

def activity_plan {n k : ℕ} (v : Fin (k+1)→Goods n) (t : Fin (k+1)→ℝ) : Goods n :=
  ∑ j,t j • v j

def activity_cone {n k : ℕ} (v : Fin (k+1)→Goods n) : Set (Goods n) :=
  {y | ∃ t : Fin (k+1)→ℝ,0≤t ∧ activity_plan v t=y}

def firm_profit_maximal {n : ℕ} (Y : Set (Goods n)) (p y : Goods n) : Prop :=
  y∈Y ∧ ∀ z∈Y,finite_spend p z≤finite_spend p y

theorem activity_plan_spend {n k : ℕ} (v : Fin (k+1)→Goods n) (t : Fin (k+1)→ℝ) (p : Goods n) :
    finite_spend p (activity_plan v t)=∑ i,t i*finite_spend p (v i) := by
  change finite_spend p (total_goods (fun i=>t i • v i))=_
  rw [finite_spend_total]
  simp [finite_spend_xscale]

theorem activity_zero_feasible {n k : ℕ} (v : Fin (k+1)→Goods n) : (0:Goods n)∈activity_cone v := by
  refine ⟨0,le_rfl,?_⟩
  simp [activity_plan]

theorem single_activity_feasible {n k : ℕ} (v : Fin (k+1)→Goods n)
    (i : Fin (k+1)) (a : ℝ) (ha : 0≤a) : a • v i∈activity_cone v := by
  refine ⟨Pi.single i a,?_,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j; simpa using ha
    · simp [Pi.single_eq_of_ne hj]
  · unfold activity_plan
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

theorem positive_activity_unbounded {n k : ℕ} (v : Fin (k+1)→Goods n) (p : Goods n)
    (i : Fin (k+1)) (hi : 0<finite_spend p (v i)) :
    ∀ M : ℝ,∃ y∈activity_cone v,M<finite_spend p y := by
  intro M
  let a := (max M 0+1)/finite_spend p (v i)
  have ha : 0<a := div_pos (by linarith [le_max_right M 0]) hi
  refine ⟨a • v i,single_activity_feasible v i a ha.le,?_⟩
  rw [finite_spend_xscale]
  have h : a*finite_spend p (v i)=max M 0+1 := by dsimp [a]; field_simp [hi.ne']
  rw [h]
  linarith [le_max_left M 0]

theorem activity_nonpositive_profit {n k : ℕ} (v : Fin (k+1)→Goods n) (p : Goods n)
    (h : ∀ i,finite_spend p (v i)≤0) (y : Goods n) (hy : y∈activity_cone v) :
    finite_spend p y≤0 := by
  obtain ⟨t,ht,rfl⟩ := hy
  rw [activity_plan_spend]
  exact Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (ht i) (h i))

/-- Math Workspace anchor: h-2d8d92a1cb35e77d 可复制活动的零利润条件. -/
theorem replicable_activity_profit {n k : ℕ} (v : Fin (k+1)→Goods n) (p : Goods n) :
    ((∃ y,firm_profit_maximal (activity_cone v) p y) ↔ ∀ i,finite_spend p (v i)≤0) ∧
    ((∀ i,finite_spend p (v i)≤0) →
      IsGreatest (finite_spend p '' activity_cone v) 0 ∧
      ∀ t : Fin (k+1)→ℝ,0≤t →
        (firm_profit_maximal (activity_cone v) p (activity_plan v t) ↔
        ∀ i,0<t i → finite_spend p (v i)=0)) ∧
    ((∃ i,0<finite_spend p (v i)) → ∀ M : ℝ,∃ y∈activity_cone v,M<finite_spend p y) := by
  have h0 : finite_spend p 0=0 := by simp [finite_spend]
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro ⟨y,hy⟩ i
      by_contra hn
      obtain ⟨z,hz,hgt⟩ := positive_activity_unbounded v p i (lt_of_not_ge hn) (finite_spend p y)
      exact not_lt_of_ge (hy.2 z hz) hgt
    · intro h
      refine ⟨0,activity_zero_feasible v,?_⟩
      rw [h0]
      exact activity_nonpositive_profit v p h
  · intro h
    have hmax : IsGreatest (finite_spend p '' activity_cone v) 0 :=
      ⟨⟨0,activity_zero_feasible v,h0⟩,by rintro _ ⟨y,hy,rfl⟩; exact activity_nonpositive_profit v p h y hy⟩
    refine ⟨hmax,?_⟩
    intro t ht
    have hfeas : activity_plan v t∈activity_cone v := ⟨t,ht,rfl⟩
    constructor
    · intro hy i hi
      have hn : finite_spend p (activity_plan v t)=0 := by
        have hL := hy.2 0 (activity_zero_feasible v)
        rw [h0] at hL
        exact le_antisymm (activity_nonpositive_profit v p h _ hfeas) hL
      rw [activity_plan_spend] at hn
      have hsum : ∑ j, -(t j*finite_spend p (v j))=0 := by rw [Finset.sum_neg_distrib,hn,neg_zero]
      have H := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (ht j) (h j)))).mp hsum
      exact (mul_eq_zero.mp (neg_eq_zero.mp (H i (Finset.mem_univ i)))).resolve_left hi.ne'
    · intro hz
      have hsum : finite_spend p (activity_plan v t)=0 := by
        rw [activity_plan_spend]
        apply Finset.sum_eq_zero
        intro i _
        rcases eq_or_lt_of_le (ht i) with hi|hi
        · change (0:ℝ)=t i at hi
          rw [←hi,zero_mul]
        · rw [hz i hi,mul_zero]
      refine ⟨hfeas,?_⟩
      rw [hsum]
      exact activity_nonpositive_profit v p h
  · rintro ⟨i,hi⟩ M
    exact positive_activity_unbounded v p i hi M


def firm_total {n f : ℕ} (y : Fin f→Goods n) : Goods n := ∑ j,y j

theorem firm_total_spend {n f : ℕ} (p : Goods n) (y : Fin f→Goods n) :
    finite_spend p (firm_total y)=∑ j,finite_spend p (y j) := by
  unfold finite_spend firm_total
  simp only [Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

def profit_shares_valid {k f : ℕ} (θ : Fin (k+1)→Fin f→ℝ) : Prop :=
  (∀ i j,0≤θ i j) ∧ (∀ j,∑ i,θ i j=1)

def household_income {n k f : ℕ} (p : Goods n) (e : Fin (k+1)→Goods n)
    (y : Fin f→Goods n) (θ : Fin (k+1)→Fin f→ℝ) (i : Fin (k+1)) : ℝ :=
  finite_spend p (e i)+∑ j,θ i j*finite_spend p (y j)

theorem household_income_total {n k f : ℕ} (p : Goods n) (e : Fin (k+1)→Goods n)
    (y : Fin f→Goods n) (θ : Fin (k+1)→Fin f→ℝ) (hθ : profit_shares_valid θ) :
    (∑ i,household_income p e y θ i)=finite_spend p (total_goods e)+finite_spend p (firm_total y) := by
  unfold household_income
  rw [Finset.sum_add_distrib,←finite_spend_total,firm_total_spend]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,hθ.2 j,one_mul]

def production_resource_feasible {n k f : ℕ} (Y : Fin f→Set (Goods n)) (e : Fin (k+1)→Goods n)
    (x : Fin (k+1)→Goods n) (y : Fin f→Goods n) : Prop :=
  (∀ i,0≤x i) ∧ (∀ j,y j∈Y j) ∧ total_goods x≤total_goods e+firm_total y

def competitive_production_equilibrium {n k f : ℕ}
    (U : Fin (k+1)→Goods n→ℝ) (Y : Fin f→Set (Goods n)) (e : Fin (k+1)→Goods n)
    (θ : Fin (k+1)→Fin f→ℝ) (p : Goods n) (x : Fin (k+1)→Goods n) (y : Fin f→Goods n) : Prop :=
  p≠0 ∧ 0≤p ∧ (∀ i,0≤e i) ∧ profit_shares_valid θ ∧
  (∀ j,firm_profit_maximal (Y j) p (y j)) ∧
  (∀ i,supported_bundle (U i) p (household_income p e y θ i) (x i)) ∧
  production_resource_feasible Y e x y ∧
  finite_spend p (total_goods e+firm_total y-total_goods x)=0

def production_pareto_improvement {n k f : ℕ}
    (U : Fin (k+1)→Goods n→ℝ) (Y : Fin f→Set (Goods n)) (e : Fin (k+1)→Goods n)
    (x x' : Fin (k+1)→Goods n) (y' : Fin f→Goods n) : Prop :=
  production_resource_feasible Y e x' y' ∧
  (∀ i,U i (x i)≤U i (x' i)) ∧ ∃ i,U i (x i)<U i (x' i)

def production_pareto_efficient {n k f : ℕ}
    (U : Fin (k+1)→Goods n→ℝ) (Y : Fin f→Set (Goods n)) (e : Fin (k+1)→Goods n)
    (x : Fin (k+1)→Goods n) (y : Fin f→Goods n) : Prop :=
  production_resource_feasible Y e x y ∧ ¬∃ x' y',production_pareto_improvement U Y e x x' y'

def locally_nonsatiated {n : ℕ} (U : Goods n→ℝ) : Prop :=
  ∀ x : Goods n,0≤x → ∃ᶠ y in 𝓝[Ici (0:Goods n)] x,U x<U y

theorem weak_better_cost_lns {n : ℕ} (U : Goods n→ℝ) (p x z : Goods n) (m : ℝ)
    (hU : locally_nonsatiated U) (hs : supported_bundle U p m x) (hz : 0≤z)
    (h : U x≤U z) : m≤finite_spend p z := by
  by_contra hh
  have hslack : finite_spend p z<m := lt_of_not_ge hh
  have hcont := (finite_spend_continuous p).continuousWithinAt (s:=Ici 0) (x:=z)
  have hnear : ∀ᶠ y in 𝓝[Ici (0:Goods n)] z,finite_spend p y<m :=
    hcont.tendsto.eventually_lt tendsto_const_nhds hslack
  have hdom : ∀ᶠ y in 𝓝[Ici (0:Goods n)] z,0≤y := self_mem_nhdsWithin
  obtain ⟨y,hstrict,hy,hycost⟩ := ((hU z hz).and_eventually (hdom.and hnear)).exists
  exact not_lt_of_ge (hs.2 y ⟨hy,hycost.le⟩) (h.trans_lt hstrict)

theorem nonnegative_price_spend_mono {n : ℕ} (p x y : Goods n)
    (hp : 0≤p) (hxy : x≤y) : finite_spend p x≤finite_spend p y :=
  Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hxy i) (hp i))

theorem production_value_upper_bound {n k f : ℕ} (Y : Fin f→Set (Goods n))
    (e : Fin (k+1)→Goods n) (p : Goods n) (θ : Fin (k+1)→Fin f→ℝ)
    (x' : Fin (k+1)→Goods n) (y y' : Fin f→Goods n)
    (hp : 0≤p) (hθ : profit_shares_valid θ)
    (hfirm : ∀ j,firm_profit_maximal (Y j) p (y j))
    (hfeas : production_resource_feasible Y e x' y') :
    finite_spend p (total_goods x')≤∑ i,household_income p e y θ i := by
  calc
    finite_spend p (total_goods x')≤finite_spend p (total_goods e+firm_total y') :=
      nonnegative_price_spend_mono p _ _ hp hfeas.2.2
    _=finite_spend p (total_goods e)+∑ j,finite_spend p (y' j) := by
      rw [finite_spend_xadd,firm_total_spend]
    _≤finite_spend p (total_goods e)+∑ j,finite_spend p (y j) :=
      add_le_add le_rfl (Finset.sum_le_sum fun j _ =>(hfirm j).2 (y' j) (hfeas.2.1 j))
    _=∑ i,household_income p e y θ i := by rw [household_income_total p e y θ hθ,firm_total_spend]

/-- Math Workspace anchor: h-e31723546fd4ac02 含生产第一福利定理. -/
theorem competitive_first_welfare {n k f : ℕ}
    (U : Fin (k+1)→Goods n→ℝ) (Y : Fin f→Set (Goods n)) (e : Fin (k+1)→Goods n)
    (θ : Fin (k+1)→Fin f→ℝ) (p : Goods n) (x : Fin (k+1)→Goods n) (y : Fin f→Goods n)
    (hU : ∀ i,locally_nonsatiated (U i))
    (he : competitive_production_equilibrium U Y e θ p x y) :
    production_pareto_efficient U Y e x y := by
  obtain ⟨_,hp,_,hθ,hfirm,hhouse,hfeas,_⟩ := he
  refine ⟨hfeas,?_⟩
  rintro ⟨x',y',hfeas',hweak,i,hstrict⟩
  have Hweak (j:Fin (k+1)) : household_income p e y θ j≤finite_spend p (x' j) :=
    weak_better_cost_lns (U j) p (x j) (x' j) _ (hU j) (hhouse j) (hfeas'.1 j) (hweak j)
  have Hstrict : household_income p e y θ i<finite_spend p (x' i) :=
    better_cost_strict (U i) p (x i) (x' i) _ (hhouse i) (hfeas'.1 i) hstrict
  have H := Finset.sum_lt_sum (fun j _=>Hweak j) ⟨i,Finset.mem_univ i,Hstrict⟩
  rw [←finite_spend_total] at H
  exact not_lt_of_ge (production_value_upper_bound Y e p θ x' y y' hp hθ hfirm hfeas') H

theorem positive_price_resource_clearing {n k f : ℕ}
    (U : Fin (k+1)→Goods n→ℝ) (Y : Fin f→Set (Goods n)) (e : Fin (k+1)→Goods n)
    (θ : Fin (k+1)→Fin f→ℝ) (p : Goods n) (x : Fin (k+1)→Goods n) (y : Fin f→Goods n)
    (he : competitive_production_equilibrium U Y e θ p x y)
    (j : Fin (n+1)) (hj : 0<p j) :
    total_goods x j=(total_goods e+firm_total y) j := by
  obtain ⟨_,hp,_,_,_,_,hfeas,hclear⟩ := he
  let z := total_goods e+firm_total y-total_goods x
  have hz : 0≤z := sub_nonneg.mpr hfeas.2.2
  have hs : ∑ i,p i*z i=0 := hclear
  have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>mul_nonneg (hp i) (hz i))).mp hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp (H j (Finset.mem_univ j))).resolve_left hj.ne') |>.symm


noncomputable def conversion_price (κ : ℝ) : Goods 1 := two_goods 1 (1/κ)

def conversion_activity (κ : ℝ) : Goods 1 := two_goods (-1) κ

noncomputable def conversion_utility (θ : ℝ) (x : Goods 1) : ℝ :=
  (x 0)^θ*(x 1)^(1-θ)

def conversion_consumption (E κ θ : ℝ) : Goods 1 :=
  two_goods (θ*E) (κ*(1-θ)*E)

def conversion_net_plan (E κ θ : ℝ) : Goods 1 :=
  ((1-θ)*E) • conversion_activity κ

theorem conversion_unit_value_zero (κ : ℝ) (hκ : 0<κ) :
    finite_spend (conversion_price κ) (conversion_activity κ)=0 := by
  unfold conversion_price conversion_activity
  rw [two_goods_spend,two_goods_zero,two_goods_zero,two_goods_one,two_goods_one]
  field_simp [hκ.ne']
  norm_num

theorem conversion_firm_zero_optimal (κ t : ℝ) (hκ : 0<κ) (ht : 0≤t) :
    firm_profit_maximal (activity_cone (fun _ : Fin 1=>conversion_activity κ))
      (conversion_price κ) (t • conversion_activity κ) ∧
    finite_spend (conversion_price κ) (t • conversion_activity κ)=0 := by
  have hf : t • conversion_activity κ∈activity_cone (fun _ : Fin 1=>conversion_activity κ) :=
    single_activity_feasible (fun _ : Fin 1=>conversion_activity κ) 0 t ht
  have hzero := conversion_unit_value_zero κ hκ
  have hc : finite_spend (conversion_price κ) (t • conversion_activity κ)=0 := by
    rw [finite_spend_xscale,hzero,mul_zero]
  refine ⟨⟨hf,?_⟩,hc⟩
  rw [hc]
  exact activity_nonpositive_profit _ _ (fun _=>hzero.le)

theorem conversion_household_optimal (E κ θ : ℝ) (hE : 0<E) (hκ : 0<κ)
    (hθ : 0<θ) (hθ' : θ<1) :
    supported_bundle (conversion_utility θ) (conversion_price κ) E (conversion_consumption E κ θ) := by
  let p := conversion_price κ
  let x := conversion_consumption E κ θ
  let η := 1-θ
  have hη : 0<η := sub_pos.mpr hθ'
  have hsum : θ+η=1 := by dsimp [η]; ring
  have hκi : 0<1/κ := by positivity
  have hx0 : 0≤x := two_goods_nonnegative _ _ (by positivity) (by positivity)
  have hsp : finite_spend p x=E := by
    unfold p x conversion_price conversion_consumption
    simp only [two_goods_spend,two_goods_zero,two_goods_one]
    field_simp [hκ.ne']
    ring
  have hnormalized : 1*x 0/θ=(1/κ)*x 1/η := by
    simp only [x,conversion_consumption,two_goods_zero,two_goods_one,η]
    field_simp [hθ.ne',hκ.ne',show (1-θ:ℝ)≠0 from hη.ne']
  let D := (1/θ)^θ*((1/κ)/η)^η
  have hD : 0<D := by dsimp [D]; positivity
  have Hx := (weighted_power_cost_bound θ η 1 (1/κ) (x 0) (x 1)
    hθ hη hsum zero_lt_one hκi (hx0 0) (hx0 1)).2.mpr hnormalized
  have hxval : D*conversion_utility θ x=E := by
    change D*((x 0)^θ*(x 1)^η)=E
    rw [Hx]
    simpa [p,conversion_price,two_goods_spend] using hsp
  refine ⟨⟨hx0,hsp.le⟩,?_⟩
  intro y hy
  have H := (weighted_power_cost_bound θ η 1 (1/κ) (y 0) (y 1)
    hθ hη hsum zero_lt_one hκi (hy.1 0) (hy.1 1)).1
  have hpY : 1*y 0+(1/κ)*y 1≤E := by
    simpa [p,conversion_price,two_goods_spend] using hy.2
  have H' : D*conversion_utility θ y≤D*conversion_utility θ x := by
    rw [hxval]
    exact H.trans hpY
  exact le_of_mul_le_mul_left H' hD

/-- Math Workspace anchor: h-875bb7e974b986f4 一个家庭、一项可复制技术. -/
theorem competitive_production_example (E κ θ : ℝ) (hE : 0<E) (hκ : 0<κ)
    (hθ : 0<θ) (hθ' : θ<1) :
    let p := conversion_price κ
    let U := fun _ : Fin 1=>conversion_utility θ
    let Y := fun _ : Fin 1=>activity_cone (fun _ : Fin 1=>conversion_activity κ)
    let e := fun _ : Fin 1=>two_goods E 0
    let own := fun (_ : Fin 1) (_ : Fin 1)=>(1:ℝ)
    let x := fun _ : Fin 1=>conversion_consumption E κ θ
    let y := fun _ : Fin 1=>conversion_net_plan E κ θ
    competitive_production_equilibrium U Y e own p x y ∧
    household_income p e y own 0=E ∧ finite_spend p (y 0)=0 ∧
    total_goods x=total_goods e+firm_total y := by
  dsimp only
  let p := conversion_price κ
  let U := fun _ : Fin 1=>conversion_utility θ
  let Y := fun _ : Fin 1=>activity_cone (fun _ : Fin 1=>conversion_activity κ)
  let e := fun _ : Fin 1=>two_goods E 0
  let x := fun _ : Fin 1=>conversion_consumption E κ θ
  let y := fun _ : Fin 1=>conversion_net_plan E κ θ
  let own := fun (_ : Fin 1) (_ : Fin 1)=>(1:ℝ)
  have hp : 0≤p := two_goods_nonnegative _ _ zero_le_one (by positivity)
  have hn : p≠0 := by
    intro he
    have H := congrFun he 0
    norm_num [p,conversion_price] at H
  have hθs : 0≤(1-θ)*E := mul_nonneg (sub_nonneg.mpr hθ'.le) hE.le
  have hfirm : ∀ j,firm_profit_maximal (Y j) p (y j) := fun _=>
    (conversion_firm_zero_optimal κ ((1-θ)*E) hκ hθs).1
  have hzero (j:Fin 1) : finite_spend p (y j)=0 :=
    (conversion_firm_zero_optimal κ ((1-θ)*E) hκ hθs).2
  have hinc (i:Fin 1) : household_income p e y own i=E := by
    unfold household_income
    rw [Fin.sum_univ_one,hzero 0]
    simp [p,e,conversion_price,two_goods_spend]
  have hhouse (i:Fin 1) : supported_bundle (U i) p (household_income p e y own i) (x i) := by
    rw [hinc]
    exact conversion_household_optimal E κ θ hE hκ hθ hθ'
  have hclearing : total_goods x=total_goods e+firm_total y := by
    simp only [total_goods,firm_total,Fin.sum_univ_one]
    funext j
    fin_cases j <;> simp [x,e,y,conversion_consumption,conversion_net_plan,conversion_activity] <;> ring
  have hshares : profit_shares_valid own :=
    ⟨fun _ _=>zero_le_one,by intro j; simp [own]⟩
  have hfeas : production_resource_feasible Y e x y :=
    ⟨fun i=>(hhouse i).1.1,fun j=>(hfirm j).1,hclearing.le⟩
  refine ⟨⟨hn,hp,fun _=>two_goods_nonnegative _ _ hE.le le_rfl,hshares,hfirm,hhouse,hfeas,?_⟩,
    hinc 0,hzero 0,hclearing⟩
  rw [hclearing,sub_self]
  simp [finite_spend]

/-- Math Workspace anchor: h-0e137bda0be9cfba 练习11.1. -/
theorem activity_exercise_11_1 :
    let p := two_goods 2 1
    let v := two_consumers (two_goods (-2) 4) (two_goods (-1) 1)
    finite_spend p (v 0)=0 ∧ finite_spend p (v 1)= -1 ∧
    IsGreatest (finite_spend p '' activity_cone v) 0 ∧
    ∀ t : Fin 2→ℝ,0≤t → (firm_profit_maximal (activity_cone v) p (activity_plan v t) ↔ t 1=0) := by
  dsimp only
  let p := two_goods 2 1
  let v := two_consumers (two_goods (-2) 4) (two_goods (-1) 1)
  have h0 : finite_spend p (v 0)=0 := by norm_num [p,v,two_goods_spend]
  have h1 : finite_spend p (v 1)= -1 := by norm_num [p,v,two_goods_spend]
  have hnon (i:Fin 2) : finite_spend p (v i)≤0 := by
    fin_cases i
    · exact h0.le
    · exact h1.trans_le (by norm_num)
  have H := (replicable_activity_profit v p).2.1 hnon
  refine ⟨h0,h1,H.1,?_⟩
  intro t ht
  rw [H.2 t ht]
  constructor
  · intro h
    by_contra hn
    have E := h 1 (lt_of_le_of_ne (ht 1) (Ne.symm hn))
    rw [h1] at E
    norm_num at E
  · intro h i hi
    fin_cases i
    · exact h0
    · change 0<t 1 at hi
      rw [h] at hi
      exact False.elim (lt_irrefl _ hi)

/-- Math Workspace anchor: h-eb484169f2968723 练习11.2. -/
theorem activity_exercise_11_2 :
    let p := two_goods 1 1
    let v := two_consumers (two_goods (-2) 4) (two_goods (-1) 1)
    finite_spend p (v 0)=2 ∧
    (∀ t : ℝ,0≤t → t • v 0∈activity_cone v ∧ finite_spend p (t • v 0)=2*t) ∧
    (∀ M : ℝ,∃ y∈activity_cone v,M<finite_spend p y) ∧
    ¬∃ y,firm_profit_maximal (activity_cone v) p y := by
  dsimp only
  let p := two_goods 1 1
  let v := two_consumers (two_goods (-2) 4) (two_goods (-1) 1)
  have h0 : finite_spend p (v 0)=2 := by norm_num [p,v,two_goods_spend]
  have hpos : 0<finite_spend p (v 0) := h0.symm ▸ (by norm_num : 0<(2:ℝ))
  have Hunb := positive_activity_unbounded v p 0 hpos
  refine ⟨h0,?_ ,Hunb,?_⟩
  · intro t ht
    refine ⟨single_activity_feasible v 0 t ht,?_⟩
    rw [finite_spend_xscale,h0,mul_comm]
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,hgt⟩ := Hunb (finite_spend p y)
    exact not_lt_of_ge (hy.2 z hz) hgt


/-- Math Workspace anchor: h-64f0b4e15a58ca0f 练习11.3. -/
theorem activity_exercise_11_3 :
    let p := two_goods 1 (1/2)
    let U := fun _ : Fin 1=>conversion_utility (1/3)
    let Y := fun _ : Fin 1=>activity_cone (fun _ : Fin 1=>conversion_activity 2)
    let e := fun _ : Fin 1=>two_goods 9 0
    let own := fun (_ : Fin 1) (_ : Fin 1)=>(1:ℝ)
    let x := fun _ : Fin 1=>two_goods 3 12
    let y := fun _ : Fin 1=>two_goods (-6) 12
    competitive_production_equilibrium U Y e own p x y ∧
    household_income p e y own 0=9 ∧ finite_spend p (y 0)=0 ∧
    total_goods x=total_goods e+firm_total y ∧ finite_spend p (total_goods x)=9 := by
  have H := competitive_production_example 9 2 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx : conversion_consumption 9 2 (1/3)=two_goods 3 12 := by norm_num [conversion_consumption]
  have hy : conversion_net_plan 9 2 (1/3)=two_goods (-6) 12 := by
    funext j
    fin_cases j <;> norm_num [conversion_net_plan,conversion_activity]
  dsimp only at H ⊢
  rw [hx,hy] at H
  unfold conversion_price at H
  refine ⟨H.1,H.2.1,H.2.2.1,H.2.2.2,?_⟩
  norm_num [total_goods,Fin.sum_univ_one,two_goods_spend]

def two_household_shares (a b : ℝ) : Fin 2→Fin 1→ℝ :=
  fun i _=>two_consumers a b i

/-- Math Workspace anchor: h-2305112b76bddafa 练习11.4. -/
theorem activity_exercise_11_4 (Y₀ : Set (Goods 1))
    (hfirm : firm_profit_maximal Y₀ (two_goods 1 2) (two_goods (-1) 2)) :
    let p := two_goods 1 2
    let e := two_consumers (two_goods 3 1) (two_goods 1 2)
    let y := fun _ : Fin 1=>two_goods (-1) 2
    let θ := two_household_shares (1/3) (2/3)
    let Y := fun _ : Fin 1=>Y₀
    profit_shares_valid θ ∧
    finite_spend p (e 0)=5 ∧ finite_spend p (e 1)=5 ∧ finite_spend p (y 0)=3 ∧
    household_income p e y θ 0=6 ∧ household_income p e y θ 1=7 ∧
    (∀ x' y',production_resource_feasible Y e x' y' → finite_spend p (total_goods x')≤13) := by
  dsimp only
  let p := two_goods 1 2
  let e := two_consumers (two_goods 3 1) (two_goods 1 2)
  let y := fun _ : Fin 1=>two_goods (-1) 2
  let θ := two_household_shares (1/3) (2/3)
  let Y := fun _ : Fin 1=>Y₀
  have hθ : profit_shares_valid θ := by
    refine ⟨?_,?_⟩
    · intro i j; fin_cases i <;> norm_num [θ,two_household_shares]
    · intro j; rw [Fin.sum_univ_two]; norm_num [θ,two_household_shares]
  have he0 : finite_spend p (e 0)=5 := by norm_num [p,e,two_goods_spend]
  have he1 : finite_spend p (e 1)=5 := by norm_num [p,e,two_goods_spend]
  have hy0 : finite_spend p (y 0)=3 := by norm_num [p,y,two_goods_spend]
  have hinc0 : household_income p e y θ 0=6 := by
    unfold household_income
    rw [Fin.sum_univ_one,he0,hy0]
    norm_num [θ,two_household_shares]
  have hinc1 : household_income p e y θ 1=7 := by
    unfold household_income
    rw [Fin.sum_univ_one,he1,hy0]
    norm_num [θ,two_household_shares]
  refine ⟨hθ,he0,he1,hy0,hinc0,hinc1,?_⟩
  intro x' y' hfeas
  have H := production_value_upper_bound Y e p θ x' y y'
    (two_goods_nonnegative _ _ (by norm_num) (by norm_num)) hθ (fun _=>hfirm) hfeas
  rw [Fin.sum_univ_two,hinc0,hinc1] at H
  linarith

def no_firm_technologies (n : ℕ) : Fin 0→Set (Goods n) := Fin.elim0

def no_firm_ownership (k : ℕ) : Fin (k+1)→Fin 0→ℝ := fun _=>Fin.elim0

def no_firm_plans (n : ℕ) : Fin 0→Goods n := Fin.elim0

theorem no_firm_total (n : ℕ) : firm_total (no_firm_plans n)=0 := by simp [firm_total]

theorem no_firm_household_income {n k : ℕ} (p : Goods n) (e : Fin (k+1)→Goods n)
    (i : Fin (k+1)) :
    household_income p e (no_firm_plans n) (no_firm_ownership k) i=finite_spend p (e i) := by
  simp [household_income]

/-- Math Workspace anchor: h-b9858ca76462e349 练习11.5. -/
theorem activity_exercise_11_5 :
    let U := two_consumers (fun _ : Goods 0=>0) (fun z=>z 0)
    let p := one_good 1
    let e := fun _ : Fin 2=>one_good 1
    let x := fun _ : Fin 2=>one_good 1
    let x' := two_consumers (one_good 0) (one_good 2)
    let Y := no_firm_technologies 0
    let θ := no_firm_ownership 1
    let y := no_firm_plans 0
    competitive_production_equilibrium U Y e θ p x y ∧
    production_pareto_improvement U Y e x x' y ∧
    ¬production_pareto_efficient U Y e x y ∧ ¬locally_nonsatiated (U 0) := by
  dsimp only
  let U := two_consumers (fun _ : Goods 0=>0) (fun z=>z 0)
  let p := one_good 1
  let e := fun _ : Fin 2=>one_good 1
  let x := fun _ : Fin 2=>one_good 1
  let x' := two_consumers (one_good 0) (one_good 2)
  let Y := no_firm_technologies 0
  let θ := no_firm_ownership 1
  let y := no_firm_plans 0
  have hp : 0≤p := fun _=>by norm_num [p,one_good]
  have hn : p≠0 := by intro h; have H := congrFun h 0; norm_num [p,one_good] at H
  have hθ : profit_shares_valid θ := ⟨fun _ j=>Fin.elim0 j,fun j=>Fin.elim0 j⟩
  have hfirm : ∀ j,firm_profit_maximal (Y j) p (y j) := fun j=>Fin.elim0 j
  have hinc (i:Fin 2) : household_income p e y θ i=1 := by
    rw [no_firm_household_income]
    norm_num [p,e,one_good_spend,one_good]
  have hhouse (i:Fin 2) : supported_bundle (U i) p (household_income p e y θ i) (x i) := by
    rw [hinc]
    fin_cases i
    · refine ⟨(one_good_support 1 (by norm_num)).1,?_⟩
      intro z _
      exact le_rfl
    · exact one_good_support 1 (by norm_num)
  have hfeas : production_resource_feasible Y e x y := by
    refine ⟨fun i=>(hhouse i).1.1,fun j=>Fin.elim0 j,?_⟩
    rw [no_firm_total,add_zero]
  have hfeas' : production_resource_feasible Y e x' y := by
    refine ⟨?_,fun j=>Fin.elim0 j,?_⟩
    · intro i j; fin_cases i <;> norm_num [x',one_good]
    · rw [no_firm_total,add_zero]
      intro j
      rw [total_goods_coord,total_goods_coord,Fin.sum_univ_two,Fin.sum_univ_two]
      norm_num [x',e,one_good]
  have hclear : finite_spend p (total_goods e+firm_total y-total_goods x)=0 := by
    rw [no_firm_total,add_zero,show x=e from rfl,sub_self]
    simp [finite_spend]
  have he : competitive_production_equilibrium U Y e θ p x y :=
    ⟨hn,hp,fun _ _=>by norm_num [e,one_good],hθ,hfirm,hhouse,hfeas,hclear⟩
  have himp : production_pareto_improvement U Y e x x' y := by
    refine ⟨hfeas',?_,1,?_⟩
    · intro i; fin_cases i <;> norm_num [U,x,x',one_good]
    · norm_num [U,x,x',one_good]
  refine ⟨he,himp,fun hn=>hn.2 ⟨x',y,himp⟩,?_⟩
  intro h
  obtain ⟨z,hz⟩ := (h (0:Goods 0) le_rfl).exists
  norm_num [U] at hz

end MathLibrary.MathematicalEconomics
