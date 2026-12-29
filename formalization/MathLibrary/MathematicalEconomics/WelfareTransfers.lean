import MathLibrary.MathematicalEconomics.FiniteExchange
import Mathlib.Analysis.LocallyConvex.Separation

open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

def feasible_allocation {n k : ℕ} (Ω : Goods n) (x : Fin (k+1)→Goods n) : Prop :=
  (∀ i,0≤x i) ∧ total_goods x=Ω

def pareto_improvement {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (Ω : Goods n) (x y : Fin (k+1)→Goods n) : Prop :=
  feasible_allocation Ω y ∧ (∀ i,U i (x i)≤U i (y i)) ∧ ∃ i,U i (x i)<U i (y i)

def pareto_efficient {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (Ω : Goods n) (x : Fin (k+1)→Goods n) : Prop :=
  feasible_allocation Ω x ∧ ¬ ∃ y,pareto_improvement U Ω x y

def strict_goods_mono {n : ℕ} (U : Goods n→ℝ) : Prop :=
  ∀ x y : Goods n,0≤x → x≤y → x≠y → U x<U y

def supported_bundle {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ) (x : Goods n) : Prop :=
  x∈finite_budget p m ∧ ∀ y∈finite_budget p m,U y≤U x

def transferred_equilibrium {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (p : Goods n) (x : Fin (k+1)→Goods n)
    (τ : Fin (k+1)→ℝ) : Prop :=
  p≠0 ∧ 0≤p ∧ (∑ i,τ i)=0 ∧
  (∀ i,supported_bundle (U i) p (finite_spend p (w i)+τ i) (x i)) ∧
  total_goods x=total_goods w

theorem nonzero_nonnegative_price_coord {n : ℕ} (p : Goods n) (hp : 0≤p) (hn : p≠0) :
    ∃ j,0<p j := by
  by_contra hn'
  push Not at hn'
  apply hn
  funext j
  exact le_antisymm (hn' j) (hp j)

theorem nonzero_nonnegative_price_income {n : ℕ} (p x : Goods n)
    (hp : 0≤p) (hn : p≠0) (hx : positive_prices x) :
    0<finite_spend p x := by
  obtain ⟨j,hj⟩ := nonzero_nonnegative_price_coord p hp hn
  exact (mul_pos hj (hx j)).trans_le
    (Finset.single_le_sum (fun i _=>mul_nonneg (hp i) (hx i).le) (Finset.mem_univ j))

theorem price_spend_single {n : ℕ} (p : Goods n) (j : Fin (n+1)) (a : ℝ) :
    finite_spend p (Pi.single j a)=p j*a := by
  unfold finite_spend
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem better_cost_strict {n : ℕ} (U : Goods n→ℝ) (p x y : Goods n) (m : ℝ)
    (hs : supported_bundle U p m x) (hy : 0≤y) (h : U x<U y) :
    m<finite_spend p y := by
  by_contra hn
  exact (not_lt_of_ge (hs.2 y ⟨hy,not_lt.mp hn⟩)) h

theorem weak_better_cost {n : ℕ} (U : Goods n→ℝ) (p x y : Goods n) (m : ℝ)
    (hp : 0≤p) (hn : p≠0) (hm : strict_goods_mono U)
    (hs : supported_bundle U p m x) (hy : 0≤y) (h : U x≤U y) :
    m≤finite_spend p y := by
  by_contra hh
  have hslack : finite_spend p y<m := lt_of_not_ge hh
  obtain ⟨j,hj⟩ := nonzero_nonnegative_price_coord p hp hn
  let a := (m-finite_spend p y)/p j
  have ha : 0<a := div_pos (sub_pos.mpr hslack) hj
  let z := y+Pi.single j a
  have hyz : y≤z := by
    intro i
    by_cases hi : i=j <;> simp [z,hi,ha.le]
  have hne : y≠z := by
    intro H
    have E := congrFun H j
    change y j=y j+(Pi.single j a : Goods n) j at E
    rw [Pi.single_eq_same] at E
    linarith
  have hsp : finite_spend p z=m := by
    rw [show z=y+Pi.single j a from rfl,finite_spend_xadd,price_spend_single]
    dsimp [a]
    field_simp [hj.ne']
    ring
  exact (not_lt_of_ge (hs.2 z ⟨hy.trans hyz,hsp.le⟩)) (h.trans_lt (hm y z hy hyz hne))

/-- Math Workspace anchor: h-cc34b0da0707d0d2 第一福利定理. -/
theorem first_welfare_theorem {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (p : Goods n) (x : Fin (k+1)→Goods n)
    (hm : ∀ i,strict_goods_mono (U i)) (he : exchange_equilibrium U w p x) :
    pareto_efficient U (total_goods w) x := by
  refine ⟨⟨fun i=>(he.2.2.1 i).1.1,he.2.2.2⟩,?_⟩
  rintro ⟨y,hy,hweak,i,hstrict⟩
  have hc (j : Fin (k+1)) : finite_spend p (w j)≤finite_spend p (y j) :=
    weak_better_cost (U j) p (x j) (y j) _ he.2.1 he.1 (hm j) (he.2.2.1 j) (hy.1 j) (hweak j)
  have hi : finite_spend p (w i)<finite_spend p (y i) :=
    better_cost_strict (U i) p (x i) (y i) _ (he.2.2.1 i) (hy.1 i) hstrict
  have H := Finset.sum_lt_sum (s:=Finset.univ) (fun j _=>hc j) ⟨i,Finset.mem_univ i,hi⟩
  rw [←finite_spend_total,←finite_spend_total,hy.2] at H
  exact lt_irrefl _ H

theorem total_single_consumer {n k : ℕ} (i : Fin (k+1)) (v : Goods n) :
    total_goods (Pi.single i v)=v := by
  unfold total_goods
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact Pi.single_eq_of_ne hj _
  · simp

theorem total_add_allocation {n k : ℕ} (x y : Fin (k+1)→Goods n) :
    total_goods (x+y)=total_goods x+total_goods y := by
  exact Finset.sum_add_distrib

theorem total_scale_allocation {n k : ℕ} (a : ℝ) (x : Fin (k+1)→Goods n) :
    total_goods (a • x)=a • total_goods x := by
  unfold total_goods
  rw [Finset.smul_sum]
  rfl

theorem positive_orthant_open (n : ℕ) : IsOpen {x : Goods n | positive_prices x} := by
  have H : {x : Goods n | positive_prices x}=⋂ j : Fin (n+1),{x : Goods n | 0<x j} := by
    ext x
    simp [positive_prices]
  rw [H]
  exact isOpen_iInter_of_finite (fun j=>isOpen_lt continuous_const (continuous_apply j))

def strict_better_positive {n : ℕ} (U : Goods n→ℝ) (x : Goods n) : Set (Goods n) :=
  {y | positive_prices y ∧ U x<U y}

theorem strict_better_open {n : ℕ} (U : Goods n→ℝ) (x : Goods n)
    (hU : ContinuousOn U (Ici 0)) : IsOpen (strict_better_positive U x) := by
  have hP : ContinuousOn U {y : Goods n | positive_prices y} := hU.mono (fun y hy j=>(hy j).le)
  exact hP.isOpen_inter_preimage (positive_orthant_open n) isOpen_Ioi

theorem strict_better_convex {n : ℕ} (U : Goods n→ℝ) (x : Goods n)
    (hC : ConcaveOn ℝ (Ici 0) U) : Convex ℝ (strict_better_positive U x) := by
  intro y hy z hz a b ha hb hab
  have hp (j : Fin (n+1)) : 0<(a • y+b • z) j := by
    change 0<a*y j+b*z j
    rcases eq_or_lt_of_le ha with h|h
    · rw [←h,zero_mul,zero_add]
      have he : b=1 := by linarith
      rw [he,one_mul]
      exact hz.1 j
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hy.1 j)) (mul_nonneg hb (hz.1 j).le)
  refine ⟨hp,?_⟩
  have H := hC.2 (fun j=>(hy.1 j).le) (fun j=>(hz.1 j).le) ha hb hab
  change a*U y+b*U z≤U (a • y+b • z) at H
  have H' : U x<a*U y+b*U z := by
    rcases eq_or_lt_of_le ha with h|h
    · rw [←h,zero_mul,zero_add]
      have he : b=1 := by linarith
      rw [he,one_mul]
      exact hz.2
    · calc
        U x = a*U x+b*U x := by rw [←add_mul,hab,one_mul]
        _ < a*U y+b*U z := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy.2 h) (mul_le_mul_of_nonneg_left hz.2.le hb)
  exact H'.trans_le H

def all_strict_better_sums {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) : Set (Goods n) :=
  {z | ∃ y : Fin (k+1)→Goods n,(∀ i,y i∈strict_better_positive (U i) (x i)) ∧ total_goods y=z}

theorem all_strict_better_nonempty {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) (hx : ∀ i,positive_prices (x i))
    (hm : ∀ i,strict_goods_mono (U i)) :
    (all_strict_better_sums U x).Nonempty := by
  let y : Fin (k+1)→Goods n := fun i=>x i+fun _=>1
  refine ⟨total_goods y,y,?_,rfl⟩
  intro i
  refine ⟨fun j=>by change 0<x i j+1; linarith [hx i j],?_⟩
  apply hm i (x i) (y i) (fun j=>(hx i j).le) (fun j=>by change x i j≤x i j+1; linarith)
  intro he
  have H:=congrFun he 0
  change x i 0=x i 0+1 at H
  linarith

theorem all_strict_better_convex {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) (hC : ∀ i,ConcaveOn ℝ (Ici 0) (U i)) :
    Convex ℝ (all_strict_better_sums U x) := by
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
  refine ⟨a • y+b • z,fun i=>strict_better_convex (U i) (x i) (hC i) (hy i) (hz i) ha hb hab,?_⟩
  rw [total_add_allocation,total_scale_allocation,total_scale_allocation]

theorem all_strict_better_open {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) (hU : ∀ i,ContinuousOn (U i) (Ici 0)) :
    IsOpen (all_strict_better_sums U x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨y,hy,rfl⟩
  let f : Goods n→Goods n := fun v=>y 0+(v-total_goods y)
  have hf : Continuous f := by fun_prop
  have hO := (strict_better_open (U 0) (x 0) (hU 0)).preimage hf
  have hmem : total_goods y∈f ⁻¹' strict_better_positive (U 0) (x 0) := by simpa [f] using hy 0
  apply Filter.mem_of_superset (hO.mem_nhds hmem)
  intro v hv
  let y' := y+Pi.single 0 (v-total_goods y)
  refine ⟨y',?_,?_⟩
  · intro i
    by_cases hi : i=0
    · subst i; simpa [y',f] using hv
    · simpa [y',Pi.single_eq_of_ne hi] using hy i
  · rw [show y'=y+Pi.single 0 (v-total_goods y) from rfl,total_add_allocation,total_single_consumer]
    abel

theorem all_strict_better_not_feasible {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (Ω : Goods n) (x : Fin (k+1)→Goods n) (he : pareto_efficient U Ω x) :
    Ω∉all_strict_better_sums U x := by
  rintro ⟨y,hy,hΩ⟩
  exact he.2 ⟨y,⟨fun i j=>(hy i).1 j |>.le,hΩ⟩,fun i=>(hy i).2.le,0,(hy 0).2⟩

theorem finite_dual_spend {n : ℕ} (f : StrongDual ℝ (Goods n)) (x : Goods n) :
    f x=finite_spend (fun j=>f (Pi.single j 1)) x := by
  have hx : x=∑ j : Fin (n+1),x j • (Pi.single j 1 : Goods n) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  calc
    f x = f (∑ j:Fin (n+1),x j • (Pi.single j 1 : Goods n)) := congrArg f hx
    _ = _ := by
      rw [map_sum]
      unfold finite_spend
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm]

theorem finite_open_convex_separation {n : ℕ} (C : Set (Goods n)) (z₀ : Goods n)
    (hne : C.Nonempty) (hc : Convex ℝ C) (ho : IsOpen C) (hz : z₀∉C) :
    ∃ p : Goods n,p≠0 ∧ ∀ z∈C,finite_spend p z₀<finite_spend p z := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hz
  let p : Goods n := fun j=>f (Pi.single j 1)
  have H (z : Goods n) : f z=finite_spend p z := finite_dual_spend f z
  refine ⟨p,?_,fun z hz' => by rw [←H,←H]; exact hf z hz'⟩
  intro hn
  obtain ⟨z,hz'⟩ := hne
  have hh := hf z hz'
  rw [H,H,hn] at hh
  simp [finite_spend] at hh


theorem strict_better_sums_upward {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) (hm : ∀ i,strict_goods_mono (U i))
    (z v : Goods n) (hz : z∈all_strict_better_sums U x) (hv : 0≤v) :
    z+v∈all_strict_better_sums U x := by
  obtain ⟨y,hy,rfl⟩ := hz
  let y' := y+Pi.single 0 v
  refine ⟨y',?_,?_⟩
  · intro i
    by_cases hi : i=0
    · subst i
      change y 0+v∈strict_better_positive (U 0) (x 0)
      have hle : y 0≤y 0+v := fun j=>by
        change y 0 j≤y 0 j+v j
        exact le_add_of_nonneg_right (hv j)
      refine ⟨fun j=>lt_of_lt_of_le ((hy 0).1 j) (hle j),?_⟩
      rcases eq_or_ne (y 0) (y 0+v) with h|h
      · rw [←h]
        exact (hy 0).2
      · exact (hy 0).2.trans (hm 0 _ _ (fun j=>(hy 0).1 j |>.le) hle h)
    · simpa [y',Pi.single_eq_of_ne hi] using hy i
  · rw [show y'=y+Pi.single 0 v from rfl,total_add_allocation,total_single_consumer]

theorem separating_price_nonnegative {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) (Ω p : Goods n)
    (hm : ∀ i,strict_goods_mono (U i))
    (hne : (all_strict_better_sums U x).Nonempty)
    (hp : ∀ z∈all_strict_better_sums U x,finite_spend p Ω<finite_spend p z) :
    0≤p := by
  intro j
  by_contra hn
  have hj : p j<0 := lt_of_not_ge hn
  obtain ⟨z,hz⟩ := hne
  let t := (finite_spend p z-finite_spend p Ω+1)/(-p j)
  have ht : 0<t := div_pos (by linarith [hp z hz]) (neg_pos.mpr hj)
  let v : Goods n := Pi.single j t
  have hv : 0≤v := by
    intro l
    by_cases h : l=j <;> simp [v,h,ht.le]
  have H := hp (z+v) (strict_better_sums_upward U x hm z v hz hv)
  rw [finite_spend_xadd,show v=Pi.single j t from rfl,price_spend_single] at H
  have he : (-p j)*t=finite_spend p z-finite_spend p Ω+1 := by
    dsimp [t]
    field_simp [hj.ne]
  nlinarith

def all_ones_bundle (n k : ℕ) : Fin (k+1)→Goods n := fun _ _=>1

theorem strict_better_individual_cost_weak {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n) (Ω p : Goods n)
    (hx : feasible_allocation Ω x) (hm : ∀ i,strict_goods_mono (U i))
    (hsep : ∀ z∈all_strict_better_sums U x,finite_spend p Ω<finite_spend p z)
    (i : Fin (k+1)) (y : Goods n) (hy : 0≤y) (hbetter : U i (x i)<U i y) :
    finite_spend p (x i)≤finite_spend p y := by
  let v := x+Pi.single i (y-x i)
  have hvi : v i=y := by simp [v]
  have hvother (j : Fin (k+1)) (hj : j≠i) : v j=x j := by simp [v,Pi.single_eq_of_ne hj]
  have hv (j : Fin (k+1)) : 0≤v j := by
    by_cases h : j=i
    · subst j; rw [hvi]; exact hy
    · rw [hvother j h]; exact hx.1 j
  have htot : total_goods v=Ω+y-x i := by
    rw [show v=x+Pi.single i (y-x i) from rfl,total_add_allocation,total_single_consumer,hx.2]
    abel
  have hpos (e : ℝ) (he : 0<e) : total_goods (v+e • all_ones_bundle n k)∈all_strict_better_sums U x := by
    refine ⟨v+e • all_ones_bundle n k,?_,rfl⟩
    intro j
    let z := (v+e • all_ones_bundle n k) j
    have hle : v j≤z := fun l=>by change v j l≤v j l+e*1; linarith
    have hne : v j≠z := by
      intro h
      have E := congrFun h 0
      change v j 0=v j 0+e*1 at E
      linarith
    refine ⟨fun l=>by change 0<v j l+e*1; exact add_pos_of_nonneg_of_pos (hv j l) (mul_pos he zero_lt_one),?_⟩
    have h := hm j (v j) z (hv j) hle hne
    by_cases hj : j=i
    · subst j
      rw [hvi] at h
      exact hbetter.trans h
    · rw [hvother j hj] at h
      exact h
  have hsp (e : ℝ) (he : 0<e) :
      finite_spend p Ω < finite_spend p (total_goods v+e • total_goods (all_ones_bundle n k)) := by
    have H := hsep _ (hpos e he)
    rwa [total_add_allocation,total_scale_allocation] at H
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  letI : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hc : Continuous (fun e:ℝ=>finite_spend p (total_goods v+e • total_goods (all_ones_bundle n k))) :=
    (finite_spend_continuous p).comp (by fun_prop)
  have ht : Tendsto (fun e:ℝ=>finite_spend p (total_goods v+e • total_goods (all_ones_bundle n k)))
      l (𝓝 (finite_spend p (total_goods v))) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hpos_ev : ∀ᶠ e in l,0<e := self_mem_nhdsWithin
  have hweak : finite_spend p Ω≤finite_spend p (total_goods v) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht (hpos_ev.mono fun e he=>(hsp e he).le)
  rw [htot,finite_spend_xsub,finite_spend_xadd] at hweak
  linarith

theorem strictly_better_cost_support {n : ℕ} (U : Goods n→ℝ) (p x : Goods n)
    (hp : 0≤p) (hn : p≠0) (hx : positive_prices x)
    (hU : ContinuousOn U (Ici 0))
    (hweak : ∀ y : Goods n,0≤y → U x<U y → finite_spend p x≤finite_spend p y) :
    ∀ y : Goods n,0≤y → U x<U y → finite_spend p x<finite_spend p y := by
  intro y hy h
  apply lt_of_le_of_ne (hweak y hy h)
  intro heq
  have hxp := nonzero_nonnegative_price_income p x hp hn hx
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  letI : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have ht : Tendsto (fun t:ℝ=>(1-t) • y) l (𝓝 y) := by
    have hc : Continuous (fun t:ℝ=>(1-t) • y) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hlt : ∀ᶠ t in l,t<1 := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  have hpos : ∀ᶠ t in l,0<t := self_mem_nhdsWithin
  have hnonneg : ∀ᶠ t in l,0≤(1-t) • y := hlt.mono fun t ht j=>mul_nonneg (by linarith) (hy j)
  have hT : Tendsto (fun t:ℝ=>U ((1-t) • y)) l (𝓝 (U y)) :=
    (hU y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hnonneg⟩)
  have hnear : ∀ᶠ t in l,U x<U ((1-t) • y) := tendsto_const_nhds.eventually_lt hT h
  obtain ⟨t,⟨ht0,ht1⟩,hb⟩ := ((hpos.and hlt).and hnear).exists
  have hnew := hweak ((1-t) • y) (fun j=>mul_nonneg (by linarith) (hy j)) hb
  rw [finite_spend_xscale,←heq] at hnew
  nlinarith [mul_pos ht0 hxp]

/-- Math Workspace anchor: h-4b2db9ea21ade5dc 带转移的第二福利定理. -/
theorem second_welfare_theorem {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w x : Fin (k+1)→Goods n)
    (he : pareto_efficient U (total_goods w) x) (hx : ∀ i,positive_prices (x i))
    (hU : ∀ i,ContinuousOn (U i) (Ici 0)) (hC : ∀ i,ConcaveOn ℝ (Ici 0) (U i))
    (hm : ∀ i,strict_goods_mono (U i)) :
    ∃ p : Goods n,positive_prices p ∧
      (∀ i,supported_bundle (U i) p (finite_spend p (x i)) (x i)) ∧
      transferred_equilibrium U w p x (fun i=>finite_spend p (x i-w i)) := by
  let Ω := total_goods w
  let C := all_strict_better_sums U x
  have hne : C.Nonempty := all_strict_better_nonempty U x hx hm
  have hc : Convex ℝ C := all_strict_better_convex U x hC
  have ho : IsOpen C := all_strict_better_open U x hU
  have hz : Ω∉C := all_strict_better_not_feasible U Ω x he
  obtain ⟨p,hn,hsep⟩ := finite_open_convex_separation C Ω hne hc ho hz
  have hp : 0≤p := separating_price_nonnegative U x Ω p hm hne hsep
  have hcost (i : Fin (k+1)) (y : Goods n) (hy : 0≤y) (h : U i (x i)<U i y) :
      finite_spend p (x i)<finite_spend p y :=
    strictly_better_cost_support (U i) p (x i) hp hn (hx i) (hU i)
      (strict_better_individual_cost_weak U x Ω p he.1 hm hsep i) y hy h
  have hsup (i : Fin (k+1)) : supported_bundle (U i) p (finite_spend p (x i)) (x i) := by
    refine ⟨⟨he.1.1 i,le_rfl⟩,?_⟩
    intro y hy
    by_contra h
    exact not_lt_of_ge hy.2 (hcost i y hy.1 (lt_of_not_ge h))
  have hstrict : positive_prices p := by
    intro j
    by_contra hn'
    have hj : p j=0 := le_antisymm (not_lt.mp hn') (hp j)
    let y : Goods n := x 0+Pi.single j 1
    have hle : x 0≤y := by
      intro l
      by_cases hl : l=j <;> simp [y,hl]
    have hneq : x 0≠y := by
      intro h
      have H := congrFun h j
      change x 0 j=x 0 j+(Pi.single j 1 : Goods n) j at H
      simp at H
    have h := hcost 0 y ((he.1.1 0).trans hle) (hm 0 (x 0) y (he.1.1 0) hle hneq)
    rw [show y=x 0+Pi.single j 1 from rfl,finite_spend_xadd,price_spend_single,hj,zero_mul,add_zero] at h
    exact lt_irrefl _ h
  have ht : (∑ i,finite_spend p (x i-w i))=0 := by
    simp only [finite_spend_xsub,Finset.sum_sub_distrib,←finite_spend_total,he.1.2,sub_self]
  refine ⟨p,hstrict,hsup,hn,hp,ht,?_,he.1.2⟩
  intro i
  have hbudget : finite_spend p (w i)+finite_spend p (x i-w i)=finite_spend p (x i) := by
    rw [finite_spend_xsub]
    ring
  rw [hbudget]
  exact hsup i


theorem root_strict_goods_mono {n : ℕ} (a : Goods n) (ha : positive_prices a) :
    strict_goods_mono (sqrt_utility a) := by
  intro x y hx hxy hn
  have H (j : Fin (n+1)) : a j*Real.sqrt (x j)≤a j*Real.sqrt (y j) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hxy j)) (ha j).le
  have H' : ∃ j,x j<y j := by
    by_contra h
    push Not at h
    exact hn (funext fun j=>le_antisymm (hxy j) (h j))
  obtain ⟨j,hj⟩ := H'
  exact Finset.sum_lt_sum (fun i _=>H i)
    ⟨j,Finset.mem_univ j,mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hx j) hj) (ha j)⟩

theorem equal_price_root_support (m : ℝ) (hm : 0≤m) :
    Marshall (sqrt_utility (two_goods 1 1)) (two_goods (1/2) (1/2)) m={two_goods m m} ∧
    supported_bundle (sqrt_utility (two_goods 1 1)) (two_goods (1/2) (1/2)) m (two_goods m m) := by
  let a := two_goods 1 1
  let p := two_goods (1/2) (1/2)
  let x := two_goods m m
  have hp := two_goods_positive (1/2) (1/2) (by norm_num) (by norm_num)
  have hM : Marshall (sqrt_utility a) p m={x} := by
    have H := root_equal_price_formula 1 1 m (by norm_num) (by norm_num) hm
    have he : 2*m*(1:ℝ)^2/(1^2+1^2)=m := by ring
    rwa [he] at H
  have hx : x∈Marshall (sqrt_utility a) p m := by rw [hM]; exact mem_singleton _
  refine ⟨hM,hx.1,?_⟩
  intro y hy
  rw [hx.2]
  exact (Marshall_exists (sqrt_utility a) p m hp hm (root_utility_continuous a).continuousOn).2.2 ⟨y,hy,rfl⟩

theorem transferred_support_efficiency {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (x : Fin (k+1)→Goods n)
    (p : Goods n) (hp : 0≤p) (hn : p≠0)
    (hm : ∀ i,strict_goods_mono (U i))
    (hs : ∀ i,supported_bundle (U i) p (finite_spend p (x i)) (x i)) :
    pareto_efficient U (total_goods x) x :=
  first_welfare_theorem U x p x hm ⟨hn,hp,hs,rfl⟩

/-- Math Workspace anchor: h-e783fcc2f27ebba4 同一组价格支持不同份额. -/
theorem welfare_example_9_3 :
    let U := fun _ : Fin 2=>sqrt_utility (two_goods 1 1)
    let p := two_goods (1/2) (1/2)
    let w := fun _:Fin 2=>two_goods 1 1
    let x := two_consumers (two_goods (3/2) (3/2)) (two_goods (1/2) (1/2))
    let m := two_consumers (3/2:ℝ) (1/2)
    (∀ i,Marshall (U i) p (m i)={x i} ∧ supported_bundle (U i) p (m i) (x i)) ∧
    total_goods x=two_goods 2 2 ∧
    pareto_efficient U (total_goods w) x ∧ pareto_efficient U (total_goods w) w ∧
    exchange_equilibrium U w p w ∧
    (∀ i,Marshall (U i) p (finite_spend p (w i))={w i}) := by
  dsimp only
  let U := fun _ : Fin 2=>sqrt_utility (two_goods 1 1)
  let p := two_goods (1/2) (1/2)
  let w := fun _:Fin 2=>two_goods 1 1
  let x := two_consumers (two_goods (3/2) (3/2)) (two_goods (1/2) (1/2))
  let m := two_consumers (3/2:ℝ) (1/2)
  have hp := two_goods_positive (1/2) (1/2) (by norm_num) (by norm_num)
  have hn : p≠0 := by
    intro he
    have H := congrFun he 0
    norm_num [p] at H
  have xm (i : Fin 2) : finite_spend p (x i)=m i := by fin_cases i <;> norm_num [p,x,m,two_goods_spend]
  have w1 (i : Fin 2) : finite_spend p (w i)=1 := by norm_num [p,w,two_goods_spend]
  have hX (i : Fin 2) : Marshall (U i) p (m i)={x i} ∧ supported_bundle (U i) p (m i) (x i) := by
    fin_cases i
    · exact equal_price_root_support (3/2) (by norm_num)
    · exact equal_price_root_support (1/2) (by norm_num)
  have hx : total_goods x=two_goods 2 2 := by
    funext j
    rw [total_goods_coord,Fin.sum_univ_two]
    fin_cases j <;> norm_num [x]
  have hw : total_goods w=two_goods 2 2 := by
    funext j
    rw [total_goods_coord,Fin.sum_univ_two]
    fin_cases j <;> norm_num [w]
  have hP : pareto_efficient U (total_goods x) x :=
    transferred_support_efficiency U x p (fun j=>(hp j).le) hn
      (fun _=>root_strict_goods_mono _ (two_goods_positive _ _ (by norm_num) (by norm_num)))
      (fun i=>by rw [xm]; exact (hX i).2)
  have hW (i : Fin 2) : Marshall (U i) p (finite_spend p (w i))={w i} ∧
      supported_bundle (U i) p (finite_spend p (w i)) (w i) := by
    rw [w1 i]
    exact equal_price_root_support 1 (by norm_num)
  have he : exchange_equilibrium U w p w := ⟨hn,fun j=>(hp j).le,fun i=>(hW i).2,rfl⟩
  refine ⟨hX,hx,?_,first_welfare_theorem U w p w
    (fun _=>root_strict_goods_mono _ (two_goods_positive _ _ (by norm_num) (by norm_num))) he,he,
    fun i=>(hW i).1⟩
  rwa [hx,←hw] at hP

/-- Math Workspace anchor: h-fea78feb10057e36 练习9.1. -/
theorem welfare_exercise_9_1 :
    let U := fun _ : Fin 2=>sqrt_utility (two_goods 1 1)
    let p := two_goods (1/2) (1/2)
    let w := fun _:Fin 2=>two_goods 1 1
    let x := two_consumers (two_goods (3/2) (3/2)) (two_goods (1/2) (1/2))
    let τ := two_consumers (1/2:ℝ) (-1/2)
    transferred_equilibrium U w p x τ ∧
    (∀ q : Goods 1,positive_prices q → finite_spend q (w 0)<finite_spend q (x 0) ∧
      ¬exchange_equilibrium U w q x) := by
  dsimp only
  let U := fun _ : Fin 2=>sqrt_utility (two_goods 1 1)
  let p := two_goods (1/2) (1/2)
  let w := fun _:Fin 2=>two_goods 1 1
  let x := two_consumers (two_goods (3/2) (3/2)) (two_goods (1/2) (1/2))
  let τ := two_consumers (1/2:ℝ) (-1/2)
  have hp := two_goods_positive (1/2) (1/2) (by norm_num) (by norm_num)
  have hn : p≠0 := by intro h; have H:=congrFun h 0; norm_num [p] at H
  have hτ : (∑ i,τ i)=0 := by rw [Fin.sum_univ_two]; norm_num [τ]
  have hclear : total_goods x=total_goods w := by
    funext j
    rw [total_goods_coord,total_goods_coord,Fin.sum_univ_two,Fin.sum_univ_two]
    fin_cases j <;> norm_num [x,w]
  have hs (i : Fin 2) : supported_bundle (U i) p (finite_spend p (w i)+τ i) (x i) := by
    have h1 : finite_spend p (w i)=1 := by norm_num [p,w,two_goods_spend]
    rw [h1]
    fin_cases i
    · have H := (equal_price_root_support (3/2) (by norm_num)).2
      change supported_bundle (U 0) p (1+τ 0) (x 0)
      rw [show 1+τ 0=(3/2:ℝ) by norm_num [τ]]
      exact H
    · have H := (equal_price_root_support (1/2) (by norm_num)).2
      change supported_bundle (U 1) p (1+τ 1) (x 1)
      rw [show 1+τ 1=(1/2:ℝ) by norm_num [τ]]
      exact H
  refine ⟨⟨hn,fun j=>(hp j).le,hτ,hs,hclear⟩,?_⟩
  intro q hq
  have hcost : finite_spend q (w 0)<finite_spend q (x 0) := by
    simp [x,w,two_goods_spend]
    linarith [hq 0,hq 1]
  exact ⟨hcost,fun he=>not_lt_of_ge (he.2.2.1 0).1.2 hcost⟩

def one_good (a : ℝ) : Goods 0 := fun _=>a

theorem one_good_every (x : Goods 0) : x=one_good (x 0) := by
  funext j
  fin_cases j
  rfl

theorem one_good_spend (p x : Goods 0) : finite_spend p x=p 0*x 0 := by
  simp [finite_spend]

theorem one_good_linear_mono : strict_goods_mono (fun x : Goods 0=>x 0) := by
  intro x y _ hxy hn
  refine lt_of_le_of_ne (hxy 0) ?_
  intro he
  change x 0=y 0 at he
  exact hn (by rw [one_good_every x,one_good_every y,he])

theorem one_good_support (m : ℝ) (hm : 0≤m) :
    supported_bundle (fun x : Goods 0=>x 0) (one_good 1) m (one_good m) := by
  refine ⟨⟨fun j=>hm,?_⟩,?_⟩
  · simp [one_good,one_good_spend]
  · intro y hy
    have H := hy.2
    change finite_spend (one_good 1) y≤m at H
    simpa [one_good,one_good_spend] using H

/-- Math Workspace anchor: h-e42f338033b22a0a 练习9.2. -/
theorem welfare_exercise_9_2 :
    let U := fun (_:Fin 2) (x:Goods 0)=>x 0
    let w := two_consumers (one_good 1) (one_good 9)
    let x := fun _ : Fin 2=>one_good 5
    let p := one_good 1
    let τ := two_consumers (4:ℝ) (-4)
    p∈simplex_price 0 ∧ (∀ q∈simplex_price 0,q=p) ∧
    exchange_equilibrium U w p w ∧
    (∀ y,exchange_equilibrium U w p y → y=w) ∧
    pareto_efficient U (total_goods w) x ∧
    ¬exchange_equilibrium U w p x ∧ transferred_equilibrium U w p x τ := by
  dsimp only
  let U := fun (_:Fin 2) (x:Goods 0)=>x 0
  let w := two_consumers (one_good 1) (one_good 9)
  let x := fun _ : Fin 2=>one_good 5
  let p := one_good 1
  let τ := two_consumers (4:ℝ) (-4)
  have hn : p≠0 := by intro h; have H:=congrFun h 0; norm_num [p,one_good] at H
  have hp : 0≤p := fun _=>by norm_num [p,one_good]
  have hclear : total_goods x=total_goods w := by
    funext j
    rw [total_goods_coord,total_goods_coord,Fin.sum_univ_two,Fin.sum_univ_two]
    norm_num [w,x,one_good]
  have hs (i : Fin 2) : supported_bundle (U i) p (finite_spend p (w i)) (w i) := by
    fin_cases i
    · have hw1 : finite_spend p (w 0)=1 := by norm_num [p,w,one_good,one_good_spend]
      change supported_bundle (U 0) p (finite_spend p (w 0)) (w 0)
      rw [hw1]
      exact one_good_support 1 (by norm_num)
    · have hw9 : finite_spend p (w 1)=9 := by norm_num [p,w,one_good,one_good_spend]
      change supported_bundle (U 1) p (finite_spend p (w 1)) (w 1)
      rw [hw9]
      exact one_good_support 9 (by norm_num)
  have he : exchange_equilibrium U w p w := ⟨hn,hp,hs,rfl⟩
  have hs5 (i:Fin 2) : supported_bundle (U i) p (finite_spend p (x i)) (x i) := by
    have hx5 : finite_spend p (x i)=5 := by norm_num [p,x,one_good,one_good_spend]
    rw [hx5]
    exact one_good_support 5 (by norm_num)
  have hP := transferred_support_efficiency U x p hp hn (fun _=>one_good_linear_mono) hs5
  rw [hclear] at hP
  have hτ : (∑ i,τ i)=0 := by rw [Fin.sum_univ_two]; norm_num [τ]
  have htrans (i:Fin 2) : finite_spend p (w i)+τ i=finite_spend p (x i) := by
    fin_cases i <;> norm_num [p,w,τ,x,one_good,one_good_spend]
  refine ⟨⟨hp,by simp [one_good]⟩,?_,he,?_,hP,?_,⟨hn,hp,hτ,fun i=>by rw [htrans]; exact hs5 i,hclear⟩⟩
  · intro q hq
    have H:=hq.2
    rw [Fin.sum_univ_one] at H
    funext j
    fin_cases j
    exact H
  · intro y hey
    funext i
    have hc := (hey.2.2.1 i).1.2
    change finite_spend p (y i)≤finite_spend p (w i) at hc
    simp [p,one_good,one_good_spend] at hc
    have hr : U i (w i)≤U i (y i) := (hey.2.2.1 i).2 (w i) (hs i).1
    funext j
    fin_cases j
    exact le_antisymm hc hr
  · intro h
    have hc := (h.2.2.1 0).1.2
    change finite_spend p (x 0)≤finite_spend p (w 0) at hc
    norm_num [p,w,x,one_good_spend,one_good] at hc

end MathLibrary.MathematicalEconomics
