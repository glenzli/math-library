import MathLibrary.MathematicalEconomics.GiffenRoy

open Set Filter Topology BigOperators Asymptotics
namespace MathLibrary.MathematicalEconomics

def simplex_price (n : ℕ) : Set (Goods n) := {p | 0≤p ∧ ∑ j,p j=1}

theorem simplex_price_pos_some {n : ℕ} {p : Goods n} (hp : p∈simplex_price n) :
    ∃ j,0<p j := by
  by_contra hn
  push Not at hn
  have he : ∀ j, p j=0 := fun j=>le_antisymm (hn j) (hp.1 j)
  have hs := hp.2
  simp [he] at hs

theorem simplex_income_positive {n : ℕ} {p w : Goods n} (hp : p∈simplex_price n)
    (hw : positive_prices w) : 0<finite_spend p w := by
  obtain ⟨j,hj⟩ := simplex_price_pos_some hp
  exact (mul_pos hj (hw j)).trans_le (Finset.single_le_sum (fun i _=>mul_nonneg (hp.1 i) (hw i).le) (Finset.mem_univ j))

theorem simplex_cap_cost {n : ℕ} (p w M : Goods n) (hp : p∈simplex_price n)
    (hM : ∀ i, w i<M i) : finite_spend p w<finite_spend p M := by
  obtain ⟨j,hj⟩ := simplex_price_pos_some hp
  rw [←sub_pos,←finite_spend_xsub]
  exact (mul_pos hj (sub_pos.mpr (hM j))).trans_le
    (Finset.single_le_sum (fun i _=>mul_nonneg (hp.1 i) (sub_nonneg.mpr (hM i).le)) (Finset.mem_univ j))

def boxed_budget {n : ℕ} (p w M : Goods n) : Set (Goods n) :=
  Icc 0 M ∩ {x|finite_spend p x≤finite_spend p w}

noncomputable def boxed_value {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n) : ℝ :=
  sSup (U '' boxed_budget p w M)

noncomputable def boxed_optimum {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n) : Set (Goods n) :=
  {x∈boxed_budget p w M | U x=boxed_value U p w M}

noncomputable def boxed_choice {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n) : Goods n := by
  classical
  exact if h : (boxed_optimum U p w M).Nonempty then Classical.choose h else 0

theorem boxed_budget_compact {n : ℕ} (p w M : Goods n) :
    IsCompact (boxed_budget p w M) :=
  isCompact_Icc.inter_right (isClosed_Iic.preimage (finite_spend_continuous p))

theorem boxed_budget_convex {n : ℕ} (p w M : Goods n) :
    Convex ℝ (boxed_budget p w M) := by
  intro x hx y hy a b ha hb hab
  have H := (convex_Icc 0 M) hx.1 hy.1 ha hb hab
  refine ⟨H,?_⟩
  change finite_spend p (a • x+b • y)≤finite_spend p w
  rw [finite_spend_xadd,finite_spend_xscale,finite_spend_xscale]
  calc
    _ ≤ a*finite_spend p w+b*finite_spend p w :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _=finite_spend p w := by rw [←add_mul,hab,one_mul]

theorem boxed_exists {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0)) :
    (boxed_optimum U p w M).Nonempty ∧ IsGreatest (U '' boxed_budget p w M) (boxed_value U p w M) := by
  have h₀ : (0:Goods n)∈boxed_budget p w M := by
    refine ⟨⟨le_rfl,fun i=>(hw i).le.trans (hM i).le⟩,?_⟩
    change finite_spend p 0≤finite_spend p w
    simpa [finite_spend] using (simplex_income_positive hp hw).le
  obtain ⟨x,hx,hmax⟩ := (boxed_budget_compact p w M).exists_isMaxOn ⟨0,h₀⟩ (hU.mono fun y hy=>hy.1.1)
  have H : IsGreatest (U '' boxed_budget p w M) (U x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  have hV : boxed_value U p w M=U x := H.csSup_eq
  exact ⟨⟨x,hx,hV.symm⟩,hV.symm ▸ H⟩

theorem boxed_choice_mem {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0)) : boxed_choice U p w M∈boxed_optimum U p w M := by
  classical
  unfold boxed_choice
  rw [dif_pos (boxed_exists U p w M hp hw hM hU).1]
  exact Classical.choose_spec (boxed_exists U p w M hp hw hM hU).1

theorem boxed_choice_unique {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0)) (hC : StrictConcaveOn ℝ (Ici 0) U) :
    boxed_optimum U p w M={boxed_choice U p w M} := by
  let x := boxed_choice U p w M
  have hx := boxed_choice_mem U p w M hp hw hM hU
  have hv := (boxed_exists U p w M hp hw hM hU).2
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    by_contra hn
    have hmid := boxed_budget_convex p w M hy.1 hx.1 (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    have H₀ := hC.2 hy.1.1.1 hx.1.1.1 hn
    have H := H₀ (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [hy.2,hx.2] at H
    have hb := hv.2 ⟨_,hmid,rfl⟩
    change (1/2:ℝ)*boxed_value U p w M+1/2*boxed_value U p w M<U ((1/2:ℝ) • y+(1/2:ℝ) • x) at H
    linarith
  · intro hy
    rw [mem_singleton_iff] at hy
    rwa [hy]

theorem boxed_choice_max {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0)) (y : Goods n) (hy : y∈boxed_budget p w M) :
    U y≤U (boxed_choice U p w M) := by
  rw [(boxed_choice_mem U p w M hp hw hM hU).2]
  exact (boxed_exists U p w M hp hw hM hU).2.2 ⟨y,hy,rfl⟩

theorem boxed_choice_tight {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y) :
    finite_spend p (boxed_choice U p w M)=finite_spend p w := by
  let x := boxed_choice U p w M
  have hx := boxed_choice_mem U p w M hp hw hM hU
  apply le_antisymm hx.1.2
  by_contra h
  have hslack : finite_spend p x<finite_spend p w := lt_of_not_ge h
  have hcap := simplex_cap_cost p w M hp hM
  let t := (finite_spend p w-finite_spend p x)/(2*(finite_spend p M-finite_spend p x))
  have hD : 0<finite_spend p M-finite_spend p x := sub_pos.mpr (hslack.trans hcap)
  have ht : 0<t := div_pos (sub_pos.mpr hslack) (by positivity)
  have hsmall : t<1 := (div_lt_iff₀ (by positivity : 0<2*(finite_spend p M-finite_spend p x))).mpr (by linarith)
  let y := (1-t) • x+t • M
  have hbox : y∈Icc (0:Goods n) M :=
    (convex_Icc 0 M) hx.1.1 ⟨hx.1.1.1.trans hx.1.1.2,le_rfl⟩ (by linarith) ht.le (by ring)
  have hyC : finite_spend p y=finite_spend p x+(finite_spend p w-finite_spend p x)/2 := by
    unfold y t
    rw [finite_spend_xadd,finite_spend_xscale,finite_spend_xscale]
    field_simp [hD.ne']
    ring
  have hy : y∈boxed_budget p w M := ⟨hbox,by change finite_spend p y≤finite_spend p w; rw [hyC]; linarith⟩
  have hxy : x≤y := by
    intro i
    change x i≤(1-t)*x i+t*M i
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hx.1.1.2 i))]
  have hne : x≠y := by
    intro he
    rw [←he] at hyC
    linarith
  exact (not_lt_of_ge (boxed_choice_max U p w M hp hw hM hU y hy)) (hmono x y hx.1.1.1 hxy hne)

theorem boxed_choice_zero_price {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (j : Fin (n+1)) (hj : p j=0) :
    boxed_choice U p w M j=M j := by
  let x := boxed_choice U p w M
  have hx := boxed_choice_mem U p w M hp hw hM hU
  have hle : x j≤M j := hx.1.1.2 j
  by_contra h
  let y : Goods n := Function.update x j (M j)
  have hxy : x≤y := by
    intro i
    by_cases hij : i=j
    · subst i; simpa [y] using hle
    · simp [y,Function.update_of_ne hij]
  have hbox : y∈Icc (0:Goods n) M := by
    refine ⟨hx.1.1.1.trans hxy,?_⟩
    intro i
    by_cases hij : i=j
    · subst i; simp [y]
    · simpa [y,Function.update_of_ne hij] using hx.1.1.2 i
  have heq : finite_spend p y=finite_spend p x := by
    unfold finite_spend
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i=j
    · subst i; simp [hj]
    · simp [y,Function.update_of_ne hij]
  have hy : y∈boxed_budget p w M := ⟨hbox,heq.trans_le hx.1.2⟩
  have hne : x≠y := by intro he; exact h (by simpa [y] using congrFun he j)
  exact (not_lt_of_ge (boxed_choice_max U p w M hp hw hM hU y hy)) (hmono x y hx.1.1.1 hxy hne)


theorem boxed_choice_continuous {n : ℕ} (U : Goods n→ℝ) (w M : Goods n)
    (hw : positive_prices w) (hM : ∀ i, w i<M i)
    (hU : ContinuousOn U (Ici 0)) (hC : StrictConcaveOn ℝ (Ici 0) U) :
    ContinuousOn (fun p=>boxed_choice U p w M) (simplex_price n) := by
  intro p hp
  let f : Goods n→Goods n := fun q=>boxed_choice U q w M
  let l := 𝓝[simplex_price n] p
  have hdom : ∀ᶠ q in l, q∈simplex_price n := self_mem_nhdsWithin
  have hfbox : ∀ᶠ q in l, f q∈Icc 0 M := hdom.mono fun q hq=>(boxed_choice_mem U q w M hq hw hM hU).1.1
  change Tendsto f l (𝓝 (f p))
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hfbox
  intro y hy hcl
  obtain ⟨F,hFl,hFy⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hpF : Tendsto (fun q : Goods n=>q) (F:Filter (Goods n)) (𝓝 p) := hFl.trans nhdsWithin_le_nhds
  have hFdom := hdom.filter_mono hFl
  have hFbudget : ∀ᶠ q in (F:Filter (Goods n)), finite_spend q (f q)≤finite_spend q w :=
    hFdom.mono fun q hq=>(boxed_choice_mem U q w M hq hw hM hU).1.2
  have hyB : y∈boxed_budget p w M :=
    ⟨hy,le_of_tendsto_of_tendsto (finite_spend_tendsto hpF hFy) (finite_spend_tendsto hpF tendsto_const_nhds) hFbudget⟩
  have hyU : Tendsto (fun q=>U (f q)) (F:Filter (Goods n)) (𝓝 (U y)) :=
    (hU y hy.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hFy,(hfbox.filter_mono hFl).mono fun q hq=>hq.1⟩)
  have hmax (z : Goods n) (hz : z∈boxed_budget p w M) : U z≤U y := by
    have hsm (e : ℝ) (he : 0<e) (he' : e<1) : U ((1-e) • z)≤U y := by
      let z' := (1-e) • z
      have hzbox : z'∈Icc (0:Goods n) M := by
        have hb := (convex_Icc 0 M) hz.1 ⟨le_rfl,fun i=>(hw i).le.trans (hM i).le⟩
          (a:=1-e) (b:=e) (by linarith) he.le (by ring)
        simpa [z'] using hb
      have hsp : finite_spend p z'<finite_spend p w := by
        rw [show z'=(1-e) • z from rfl,finite_spend_xscale]
        exact (mul_le_mul_of_nonneg_left hz.2 (by linarith)).trans_lt
          (by nlinarith only [mul_pos he (simplex_income_positive hp hw)])
      have hZ : Tendsto (fun q : Goods n=>finite_spend q z') (F:Filter (Goods n))
          (𝓝 (finite_spend p z')) := finite_spend_tendsto hpF tendsto_const_nhds
      have hW : Tendsto (fun q : Goods n=>finite_spend q w) (F:Filter (Goods n))
          (𝓝 (finite_spend p w)) := finite_spend_tendsto hpF tendsto_const_nhds
      have hnear : ∀ᶠ q in (F:Filter (Goods n)), finite_spend q z'<finite_spend q w := hZ.eventually_lt hW hsp
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hyU
        ((hFdom.and hnear).mono fun q ⟨hq,hc⟩=>boxed_choice_max U q w M hq hw hM hU z' ⟨hzbox,hc.le⟩)
    let k : Filter ℝ := 𝓝[>] (0:ℝ)
    letI : k.NeBot := nhdsWithin_Ioi_neBot le_rfl
    have ht : Tendsto (fun e : ℝ=>(1-e) • z) k (𝓝 z) := by
      have h : Continuous (fun e : ℝ=>(1-e) • z) := by fun_prop
      simpa using h.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have hpos : ∀ᶠ e in k, 0<e := self_mem_nhdsWithin
    have hlt₀ : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), e<1 := Iio_mem_nhds (by norm_num)
    have hlt : ∀ᶠ e in k, e<1 := hlt₀.filter_mono nhdsWithin_le_nhds
    have hu' : Tendsto (fun e : ℝ=>U ((1-e) • z)) k (𝓝 (U z)) := by
      apply (hU z hz.1.1).tendsto.comp
      refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
      exact hlt.mono fun e he i=>mul_nonneg (by linarith) (hz.1.1 i)
    exact le_of_tendsto hu' ((hpos.and hlt).mono fun e he=>hsm e he.1 he.2)
  have hx := boxed_choice_mem U p w M hp hw hM hU
  have hyUge : U (f p)≤U y := hmax _ hx.1
  have hyUle := boxed_choice_max U p w M hp hw hM hU y hyB
  have hyopt : y∈boxed_optimum U p w M := ⟨hyB,(le_antisymm hyUle hyUge).trans hx.2⟩
  rw [boxed_choice_unique U p w M hp hw hM hU hC,mem_singleton_iff] at hyopt
  exact hyopt


/-- Math Workspace anchor: h-99be0c501ca15226 盒内需求存在、唯一且连续. -/
theorem boxed_demand_lemma {n : ℕ} (U : Goods n → ℝ) (w M : Goods n)
    (hw : positive_prices w) (hM : ∀ i, w i < M i)
    (hU : ContinuousOn U (Ici 0)) (hC : StrictConcaveOn ℝ (Ici 0) U)
    (hm : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y) :
    ContinuousOn (fun p=>boxed_choice U p w M) (simplex_price n) ∧
    ∀ p ∈ simplex_price n,
      boxed_optimum U p w M={boxed_choice U p w M} ∧
      finite_spend p (boxed_choice U p w M)=finite_spend p w ∧
      ∀ j, p j=0 → boxed_choice U p w M j=M j := by
  exact ⟨boxed_choice_continuous U w M hw hM hU hC,fun p hp => ⟨
    boxed_choice_unique U p w M hp hw hM hU hC,boxed_choice_tight U p w M hp hw hM hU hm,
    boxed_choice_zero_price U p w M hp hw hM hU hm⟩⟩

def total_goods {n k : ℕ} (w : Fin (k+1)→Goods n) : Goods n := ∑ i,w i

theorem total_goods_coord {n k : ℕ} (w : Fin (k+1)→Goods n) (j : Fin (n+1)) :
    total_goods w j=∑ i,w i j := Finset.sum_apply j Finset.univ w

theorem total_goods_ge {n k : ℕ} (w : Fin (k+1)→Goods n)
    (hw : ∀ i, 0≤w i) (i : Fin (k+1)) : w i≤total_goods w := by
  intro j
  rw [total_goods_coord]
  exact Finset.single_le_sum (fun a _=>hw a j) (Finset.mem_univ i)

theorem finite_spend_total {n k : ℕ} (p : Goods n) (w : Fin (k+1)→Goods n) :
    finite_spend p (total_goods w)=∑ i,finite_spend p (w i) := by
  unfold finite_spend
  simp only [total_goods_coord,Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def exchange_demand {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (M p : Goods n) : Fin (k+1)→Goods n :=
  fun i=>boxed_choice (U i) p (w i) M

noncomputable def exchange_excess {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (M p : Goods n) : Goods n :=
  total_goods (exchange_demand U w M p) - total_goods w

noncomputable def excess_mass {n : ℕ} (Z : Goods n) : ℝ := ∑ j, max (Z j) 0

noncomputable def price_update {n : ℕ} (p Z : Goods n) : Goods n :=
  fun j => (p j+max (Z j) 0)/(1+excess_mass Z)

theorem excess_mass_nonnegative {n : ℕ} (Z : Goods n) : 0≤excess_mass Z :=
  Finset.sum_nonneg (fun _ _=>le_max_right _ _)

theorem price_update_simplex {n : ℕ} (p Z : Goods n) (hp : p∈simplex_price n) :
    price_update p Z∈simplex_price n := by
  have hd : 0<1+excess_mass Z := by linarith [excess_mass_nonnegative Z]
  refine ⟨fun j=>div_nonneg (add_nonneg (hp.1 j) (le_max_right _ _)) hd.le,?_⟩
  change (∑ j,(p j+max (Z j) 0)/(1+excess_mass Z))=1
  rw [←Finset.sum_div,Finset.sum_add_distrib,hp.2]
  exact div_self hd.ne'

theorem exchange_walras {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ) (w : Fin (k+1)→Goods n)
    (M p : Goods n) (hp : p∈simplex_price n)
    (hw : ∀ i,positive_prices (w i)) (hM : ∀ i j,w i j<M j)
    (hU : ∀ i,ContinuousOn (U i) (Ici 0))
    (hm : ∀ i,∀ x y : Goods n,0≤x → x≤y → x≠y → U i x<U i y) :
    finite_spend p (exchange_excess U w M p)=0 := by
  rw [exchange_excess,finite_spend_xsub,finite_spend_total,finite_spend_total]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i _
  exact boxed_choice_tight (U i) p (w i) M hp (hw i) (hM i) (hU i) (hm i)

theorem exchange_excess_continuous {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (M : Goods n)
    (hw : ∀ i,positive_prices (w i)) (hM : ∀ i j,w i j<M j)
    (hU : ∀ i,ContinuousOn (U i) (Ici 0)) (hC : ∀ i,StrictConcaveOn ℝ (Ici 0) (U i)) :
    ContinuousOn (exchange_excess U w M) (simplex_price n) := by
  apply ContinuousOn.sub
  exact continuousOn_finset_sum _ (fun i _=>boxed_choice_continuous (U i) (w i) M (hw i) (hM i) (hU i) (hC i))
  exact continuousOn_const

theorem price_update_continuous {n : ℕ} (Z : Goods n→Goods n)
    (hZ : ContinuousOn Z (simplex_price n)) :
    ContinuousOn (fun p=>price_update p (Z p)) (simplex_price n) := by
  have hplus : ∀ j : Fin (n+1), ContinuousOn (fun p=>max (Z p j) 0) (simplex_price n) := by
    intro j
    have hj := continuousOn_pi.mp hZ j
    exact (continuous_max.comp_continuousOn (hj.prodMk continuousOn_const))
  have hden : ContinuousOn (fun p=>1+excess_mass (Z p)) (simplex_price n) :=
    continuousOn_const.add (continuousOn_finset_sum _ (fun i _=>hplus i))
  apply continuousOn_pi.mpr
  intro j
  have hj : ContinuousOn (fun p : Goods n=>p j) (simplex_price n) := (continuous_apply j).continuousOn
  exact (hj.add (hplus j)).div hden (fun p _=>by linarith [excess_mass_nonnegative (Z p)])

theorem price_update_fixed_nonpositive {n : ℕ} (p Z : Goods n)
    (hp : p∈simplex_price n) (hW : finite_spend p Z≤0)
    (hfix : price_update p Z=p) : Z≤0 := by
  let S := excess_mass Z
  have hS : 0≤S := excess_mass_nonnegative Z
  have hd : 0<1+S := by linarith
  have hcoord (j : Fin (n+1)) : p j*S=max (Z j) 0 := by
    have h := congrFun hfix j
    change (p j+max (Z j) 0)/(1+S)=p j at h
    have he := (div_eq_iff hd.ne').mp h
    linarith [he]
  have hzero : S=0 := by
    by_contra hn
    have hs : 0<S := lt_of_le_of_ne hS (Ne.symm hn)
    have hzpos (j : Fin (n+1)) (hj : 0<p j) : 0<Z j := by
      have H : 0<max (Z j) 0 := (hcoord j) ▸ mul_pos hj hs
      exact (lt_max_iff.mp H).resolve_right (lt_irrefl _)
    have hprod (j : Fin (n+1)) : 0≤p j*Z j := by
      rcases eq_or_lt_of_le (hp.1 j) with h | h
      · simp [←h]
      · exact mul_nonneg h.le (hzpos j h).le
    obtain ⟨j,hj⟩ := simplex_price_pos_some hp
    have hpos : 0<finite_spend p Z :=
      (mul_pos hj (hzpos j hj)).trans_le (Finset.single_le_sum (fun i _=>hprod i) (Finset.mem_univ j))
    exact (not_lt_of_ge hW) hpos
  intro j
  have hm : max (Z j) 0=0 := by rw [←hcoord j,hzero,mul_zero]
  change Z j≤0
  calc Z j ≤ max (Z j) 0 := le_max_left _ _
       _ = 0 := hm

def exchange_equilibrium {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (p : Goods n) (x : Fin (k+1)→Goods n) : Prop :=
  p≠0 ∧ 0≤p ∧
  (∀ i, x i∈finite_budget p (finite_spend p (w i)) ∧
    ∀ y∈finite_budget p (finite_spend p (w i)),U i y≤U i (x i)) ∧
  total_goods x=total_goods w

theorem boxed_remove_cap {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hp : p∈simplex_price n) (hw : positive_prices w) (hM : ∀ i,w i<M i)
    (hU : ContinuousOn U (Ici 0)) (hC : StrictConcaveOn ℝ (Ici 0) U)
    (hinside : ∀ j,boxed_choice U p w M j<M j) :
    ∀ y∈finite_budget p (finite_spend p w), U y≤U (boxed_choice U p w M) := by
  intro y hy
  let x := boxed_choice U p w M
  have hx := boxed_choice_mem U p w M hp hw hM hU
  by_contra hn
  have hbetter : U x<U y := lt_of_not_ge hn
  have hcap : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∀ j, ((1-t) • x+t • y) j<M j := by
    have h : Continuous (fun t:ℝ => (1-t) • x+t • y) := by fun_prop
    have h₀ : ∀ j, ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ((1-t) • x+t • y) j<M j := by
      intro j
      have hc := (continuous_apply j).comp h
      have ht := hc.tendsto 0
      simp at ht
      exact ht.eventually_lt tendsto_const_nhds (hinside j)
    exact Filter.eventually_all.mpr h₀
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  letI : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ t in l, 0<t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t in l, t<1 := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨t,⟨ht,ht'⟩,htcap⟩ := ((hpos.and hlt).and (hcap.filter_mono (nhdsWithin_le_nhds : l≤𝓝 0))).exists
  let z := (1-t) • x+t • y
  have hne : x≠y := fun h=>by rw [h] at hbetter; exact (lt_irrefl _ hbetter)
  have hbox : z∈Icc (0:Goods n) M := ⟨
    fun j=>add_nonneg (mul_nonneg (by linarith) (hx.1.1.1 j)) (mul_nonneg ht.le (hy.1 j)),
    fun j=>(htcap j).le⟩
  have hzB : z∈boxed_budget p w M := by
    refine ⟨hbox,?_⟩
    change finite_spend p z≤finite_spend p w
    unfold z
    rw [finite_spend_xadd,finite_spend_xscale,finite_spend_xscale]
    calc
      _ ≤ (1-t)*finite_spend p w+t*finite_spend p w :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1.2 (by linarith)) (mul_le_mul_of_nonneg_left hy.2 ht.le)
      _ = _ := by ring
  have H := (hC.2 hx.1.1.1 hy.1 hne) (a:=1-t) (b:=t) (by linarith) ht (by ring)
  change (1-t)*U x+t*U y<U z at H
  have hstrict : U x<U z := by nlinarith [mul_pos ht (sub_pos.mpr hbetter)]
  exact (not_lt_of_ge (boxed_choice_max U p w M hp hw hM hU z hzB)) hstrict

/-- Explicit input corresponding to the manuscript's external Brouwer fixed-point theorem. -/
def SimplexBrouwer (n : ℕ) : Prop :=
  ∀ f : Goods n→Goods n, ContinuousOn f (simplex_price n) →
    MapsTo f (simplex_price n) (simplex_price n) → ∃ p∈simplex_price n,f p=p

/-- Math Workspace anchor: h-5a7b1e1100d02e88 有限纯交换均衡存在，条件版. -/
theorem exchange_exists_conditional {n k : ℕ} (U : Fin (k+1)→Goods n→ℝ)
    (w : Fin (k+1)→Goods n) (hw : ∀ i,positive_prices (w i))
    (hU : ∀ i,ContinuousOn (U i) (Ici 0)) (hC : ∀ i,StrictConcaveOn ℝ (Ici 0) (U i))
    (hm : ∀ i,∀ x y : Goods n,0≤x → x≤y → x≠y → U i x<U i y)
    (hB : SimplexBrouwer n) :
    ∃ p∈simplex_price n, ∃ x, positive_prices p ∧ exchange_equilibrium U w p x := by
  let Ω := total_goods w
  let M : Goods n := fun j=>Ω j+1
  have hbound (i : Fin (k+1)) (j : Fin (n+1)) : w i j<M j := by
    have h := total_goods_ge w (fun i j=>(hw i j).le) i j
    change w i j<Ω j+1
    linarith
  let Z := exchange_excess U w M
  let T := fun p=>price_update p (Z p)
  have hT : ContinuousOn T (simplex_price n) :=
    price_update_continuous Z (exchange_excess_continuous U w M hw hbound hU hC)
  obtain ⟨p,hp,hfix⟩ := hB T hT (fun p hp=>price_update_simplex p (Z p) hp)
  have hW : finite_spend p (Z p)=0 := exchange_walras U w M p hp hw hbound hU hm
  have hnonpos : Z p≤0 := price_update_fixed_nonpositive p (Z p) hp hW.le hfix
  let x := exchange_demand U w M p
  have hx (i : Fin (k+1)) : x i∈boxed_optimum (U i) p (w i) M :=
    boxed_choice_mem (U i) p (w i) M hp (hw i) (hbound i) (hU i)
  have hxnonneg (i : Fin (k+1)) : 0≤x i := (hx i).1.1.1
  have hpstrict : positive_prices p := by
    intro j
    by_contra hn
    have hp0 : p j=0 := le_antisymm (not_lt.mp hn) (hp.1 j)
    have hcap (i : Fin (k+1)) : x i j=M j :=
      boxed_choice_zero_price (U i) p (w i) M hp (hw i) (hbound i) (hU i) (hm i) j hp0
    have ht : M j≤total_goods x j := by
      rw [←hcap 0]
      exact total_goods_ge x hxnonneg 0 j
    have hz := hnonpos j
    change total_goods x j-Ω j≤0 at hz
    change Ω j+1≤total_goods x j at ht
    linarith
  have hclearing : Z p=0 := by
    have hs : ∑ j, -(p j*Z p j)=0 := by
      rw [Finset.sum_neg_distrib]
      exact neg_eq_zero.mpr hW
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp.1 j) (hnonpos j)))).mp hs
    funext j
    have h := neg_eq_zero.mp (hh j (Finset.mem_univ j))
    exact (mul_eq_zero.mp h).resolve_left (hpstrict j).ne'
  have hsupply : total_goods x=Ω := sub_eq_zero.mp hclearing
  refine ⟨p,hp,x,hpstrict,?_,hp.1,?_,hsupply⟩
  · intro hn
    have h := hpstrict 0
    rw [hn] at h
    exact lt_irrefl _ h
  · intro i
    refine ⟨⟨(hx i).1.1.1,(hx i).1.2⟩,boxed_remove_cap (U i) p (w i) M hp (hw i) (hbound i)
      (hU i) (hC i) ?_⟩
    intro j
    have h := total_goods_ge x hxnonneg i j
    rw [hsupply] at h
    change x i j<Ω j+1
    linarith


def two_consumers {α : Type} (a b : α) : Fin 2 → α := fun i => if i=0 then a else b
@[simp] theorem two_consumers_zero {α : Type} (a b : α) : two_consumers a b 0=a := by simp [two_consumers]
@[simp] theorem two_consumers_one {α : Type} (a b : α) : two_consumers a b 1=b := by simp [two_consumers]

theorem root_utility_continuous {n : ℕ} (a : Goods n) : Continuous (sqrt_utility a) := by
  unfold sqrt_utility
  exact continuous_finset_sum _ fun i _=>continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply i))

theorem root_equal_price_formula (a b m : ℝ) (ha : 0<a) (hb : 0<b) (hm : 0≤m) :
    Marshall (sqrt_utility (two_goods a b)) (two_goods (1/2) (1/2)) m=
      {two_goods (2*m*a^2/(a^2+b^2)) (2*m*b^2/(a^2+b^2))} := by
  have hp := two_goods_positive (1/2) (1/2) (by norm_num) (by norm_num)
  have H := (sqrt_consumer_solution (two_goods a b) (two_goods (1/2) (1/2)) m 0
    (two_goods_positive a b ha hb) hp hm le_rfl).2.1
  rw [H]
  congr 1
  funext i
  have hD : 0<a^2+b^2 := by positivity
  fin_cases i <;> simp [sqrt_H,Fin.sum_univ_two] <;> field_simp [hD.ne']

theorem root_max_of_Marshall {n : ℕ} (a p w x : Goods n)
    (ha : positive_prices a) (hp : positive_prices p) (hw : 0≤w)
    (hx : x∈Marshall (sqrt_utility a) p (finite_spend p w)) :
    x∈finite_budget p (finite_spend p w) ∧
      ∀ y∈finite_budget p (finite_spend p w),sqrt_utility a y≤sqrt_utility a x := by
  have _ := ha
  refine ⟨hx.1,?_⟩
  intro y hy
  rw [hx.2]
  exact (Marshall_exists (sqrt_utility a) p (finite_spend p w) hp
    (finite_spend_nonnegative p w hp hw) (root_utility_continuous a).continuousOn).2.2 ⟨y,hy,rfl⟩

theorem equal_price_simplex : two_goods (1/2) (1/2)∈simplex_price 1 := by
  refine ⟨two_goods_nonnegative _ _ (by norm_num) (by norm_num),?_⟩
  rw [Fin.sum_univ_two]
  norm_num

/-- Math Workspace anchor: h-359a3865cd465e64 有均衡不等于证明调价收敛. -/
theorem exchange_example_8_4 :
    let p := two_goods (1/2) (1/2)
    let a := two_goods 1 1
    let U := fun _ : Fin 2=>sqrt_utility a
    let w := two_consumers (two_goods 2 1) (two_goods 1 2)
    let x := fun _ : Fin 2 => two_goods (3/2) (3/2)
    exchange_equilibrium U w p x ∧ p∈simplex_price 1 ∧
    (∀ i,Marshall (U i) p (finite_spend p (w i))={x i}) := by
  dsimp only
  let p := two_goods (1/2) (1/2)
  let a := two_goods 1 1
  let w := two_consumers (two_goods 2 1) (two_goods 1 2)
  let x := fun _ : Fin 2=>two_goods (3/2) (3/2)
  have hp := two_goods_positive (1/2) (1/2) (by norm_num) (by norm_num)
  have ha := two_goods_positive 1 1 (by norm_num) (by norm_num)
  have hw : ∀ i,0≤w i := by
    intro i
    fin_cases i <;> simp [w] <;> exact two_goods_nonnegative _ _ (by norm_num) (by norm_num)
  have hM (i : Fin 2) : Marshall (sqrt_utility a) p (finite_spend p (w i))={x i} := by
    have he : finite_spend p (w i)=3/2 := by fin_cases i <;> norm_num [p,w,two_goods_spend]
    rw [he]
    have h := root_equal_price_formula 1 1 (3/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hclear : total_goods x=total_goods w := by
    funext j
    rw [total_goods_coord,total_goods_coord,Fin.sum_univ_two,Fin.sum_univ_two]
    fin_cases j <;> norm_num [x,w]
  refine ⟨⟨?_,fun j=>(hp j).le,?_,hclear⟩,equal_price_simplex,hM⟩
  · intro hn
    have h := congrFun hn 0
    norm_num [p] at h
  · intro i
    apply root_max_of_Marshall a p (w i) (x i) ha hp (hw i)
    rw [hM]
    exact mem_singleton _

/-- Math Workspace anchor: h-e0cc39b41e9712d6 练习8.1. -/
theorem exchange_exercise_8_1 :
    let p := two_goods (1/2) (1/2)
    let U := fun _ : Fin 2=>sqrt_utility (two_goods 1 1)
    let w := two_consumers (two_goods 2 1) (two_goods 1 3)
    let x := two_consumers (two_goods (3/2) (3/2)) (two_goods 2 2)
    (∀ i, Marshall (U i) p (finite_spend p (w i))={x i}) ∧
    total_goods x=two_goods (7/2) (7/2) ∧ total_goods w=two_goods 3 4 ∧
    total_goods x-total_goods w=two_goods (1/2) (-1/2) ∧
    finite_spend p (total_goods x-total_goods w)=0 ∧
    ¬exchange_equilibrium U w p x := by
  dsimp only
  let p := two_goods (1/2) (1/2)
  let w := two_consumers (two_goods 2 1) (two_goods 1 3)
  let x := two_consumers (two_goods (3/2) (3/2)) (two_goods 2 2)
  have hx : total_goods x=two_goods (7/2) (7/2) := by
    funext j
    rw [total_goods_coord,Fin.sum_univ_two]
    fin_cases j <;> norm_num [x]
  have hw : total_goods w=two_goods 3 4 := by
    funext j
    rw [total_goods_coord,Fin.sum_univ_two]
    fin_cases j <;> norm_num [w]
  have he : total_goods x-total_goods w=two_goods (1/2) (-1/2) := by
    rw [hx,hw]
    funext j
    fin_cases j <;> norm_num
  refine ⟨?_,hx,hw,he,?_,?_⟩
  · intro i
    change Marshall (sqrt_utility (two_goods 1 1)) p (finite_spend p (w i))={x i}
    fin_cases i
    · have hn : finite_spend p (w 0)=3/2 := by norm_num [p,w,two_goods_spend]
      change Marshall (sqrt_utility (two_goods 1 1)) p (finite_spend p (w 0))={x 0}
      rw [hn]
      have h := root_equal_price_formula 1 1 (3/2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have hn : finite_spend p (w 1)=2 := by norm_num [p,w,two_goods_spend]
      change Marshall (sqrt_utility (two_goods 1 1)) p (finite_spend p (w 1))={x 1}
      rw [hn]
      have h := root_equal_price_formula 1 1 2 (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
  · rw [he]
    norm_num [p,two_goods_spend]
  · intro h
    have H := congrFun (h.2.2.2) 0
    rw [hx,hw] at H
    norm_num at H

/-- Math Workspace anchor: h-5e40e27eb1c15a9c 练习8.4. -/
theorem exchange_exercise_8_4 :
    (∀ {n : ℕ} (p Z : Goods n), p∈simplex_price n → finite_spend p Z≤0 →
      price_update p Z=p → Z≤0) ∧
    let p := two_goods (1/2) (1/2)
    let Z := two_goods (-1) 0
    p∈simplex_price 1 ∧ positive_prices p ∧ price_update p Z=p ∧
    finite_spend p Z= -1/2 ∧ Z≠0 := by
  refine ⟨fun p Z hp hW hfix=>price_update_fixed_nonpositive p Z hp hW hfix,?_⟩
  dsimp only
  refine ⟨equal_price_simplex,two_goods_positive _ _ (by norm_num) (by norm_num),?_,by norm_num [two_goods_spend],?_⟩
  · funext j
    have hs : excess_mass (two_goods (-1) 0)=0 := by
      unfold excess_mass
      rw [Fin.sum_univ_two]
      norm_num
    fin_cases j <;> norm_num [price_update,hs]
  · intro hn
    have E := congrFun hn 0
    norm_num at E

/-- Math Workspace anchor: h-a238ca5bece43ce0 练习8.5. -/
theorem exchange_exercise_8_5 :
    let p := two_goods (1/2) (1/2)
    let a := two_consumers (two_goods 1 2) (two_goods 1 (1/2))
    let U := fun i=>sqrt_utility (a i)
    let w := fun _ : Fin 2=>two_goods (5/2) (5/2)
    let x := two_consumers (two_goods 1 4) (two_goods 4 1)
    exchange_equilibrium U w p x ∧
    (∀ i,Marshall (U i) p (finite_spend p (w i))={x i}) := by
  dsimp only
  let p := two_goods (1/2) (1/2)
  let a := two_consumers (two_goods 1 2) (two_goods 1 (1/2))
  let w := fun _ : Fin 2=>two_goods (5/2) (5/2)
  let x := two_consumers (two_goods 1 4) (two_goods 4 1)
  have hp := two_goods_positive (1/2) (1/2) (by norm_num) (by norm_num)
  have ha (i : Fin 2) : positive_prices (a i) := by
    fin_cases i <;> simp [a] <;> exact two_goods_positive _ _ (by norm_num) (by norm_num)
  have hM (i:Fin 2) : Marshall (sqrt_utility (a i)) p (finite_spend p (w i))={x i} := by
    have he : finite_spend p (w i)=5/2 := by norm_num [p,w,two_goods_spend]
    rw [he]
    fin_cases i
    · have h := root_equal_price_formula 1 2 (5/2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    · have h := root_equal_price_formula 1 (1/2) (5/2) (by norm_num) (by norm_num) (by norm_num)
      norm_num at h
      exact h
  have hclear : total_goods x=total_goods w := by
    funext j
    rw [total_goods_coord,total_goods_coord,Fin.sum_univ_two,Fin.sum_univ_two]
    fin_cases j <;> norm_num [x,w]
  refine ⟨⟨?_,?_,?_,hclear⟩,hM⟩
  · intro hn
    have E := congrFun hn 0
    norm_num [p] at E
  · exact fun j=>(hp j).le
  · intro i
    apply root_max_of_Marshall (a i) p (w i) (x i) (ha i) hp (two_goods_nonnegative _ _ (by norm_num) (by norm_num))
    rw [hM]
    exact mem_singleton _


noncomputable def root_two (x : Goods 1) : ℝ := Real.sqrt (x 0)+Real.sqrt (x 1)

theorem root_two_weight_ones : root_two=sqrt_utility (two_goods 1 1) := by
  funext x
  simp [root_two,sqrt_utility,Fin.sum_univ_two]

theorem boxed_choice_of_singleton {n : ℕ} (U : Goods n→ℝ) (p w M x : Goods n)
    (h : boxed_optimum U p w M={x}) : boxed_choice U p w M=x := by
  classical
  have hne : (boxed_optimum U p w M).Nonempty := by rw [h]; exact singleton_nonempty _
  unfold boxed_choice
  rw [dif_pos hne]
  have H := Classical.choose_spec hne
  exact mem_singleton_iff.mp (h ▸ H : Classical.choose hne ∈ ({x}:Set (Goods n)))

theorem root_two_zero_price_box (m : ℝ) (hm : 0≤m) (hm4 : m≤4) :
    boxed_optimum root_two (two_goods 1 0) (two_goods m 1) (two_goods 4 4)={two_goods m 4} := by
  let p := two_goods 1 0
  let w := two_goods m 1
  let M := two_goods 4 4
  let x := two_goods m 4
  have hX : x∈boxed_budget p w M := by
    refine ⟨⟨two_goods_nonnegative _ _ hm (by norm_num),?_⟩,?_⟩
    · intro i
      fin_cases i <;> simp [x,M,hm4]
    · change finite_spend p x≤finite_spend p w
      simp [p,x,w,two_goods_spend]
  have hle (y : Goods 1) (hy : y∈boxed_budget p w M) : y≤x := by
    have hb := hy.2
    change finite_spend p y≤finite_spend p w at hb
    simp [p,w,two_goods_spend] at hb
    intro i
    fin_cases i
    · exact hb
    · exact hy.1.2 1
  have hmax (y : Goods 1) (hy : y∈boxed_budget p w M) : root_two y≤root_two x :=
    add_le_add (Real.sqrt_le_sqrt (hle y hy 0)) (Real.sqrt_le_sqrt (hle y hy 1))
  have hstrict (y : Goods 1) (hy : y∈boxed_budget p w M) (hn : y≠x) : root_two y<root_two x := by
    have H := hle y hy
    by_cases h : y 0=x 0
    · have h' : y 1<x 1 := by
        apply lt_of_le_of_ne (H 1)
        intro he
        exact hn (by funext j; fin_cases j; exact h; exact he)
      exact add_lt_add_of_le_of_lt (Real.sqrt_le_sqrt (H 0)) (Real.sqrt_lt_sqrt (hy.1.1 1) h')
    · exact add_lt_add_of_lt_of_le (Real.sqrt_lt_sqrt (hy.1.1 0) (lt_of_le_of_ne (H 0) h)) (Real.sqrt_le_sqrt (H 1))
  have hV : boxed_value root_two p w M=root_two x :=
    IsGreatest.csSup_eq ⟨⟨x,hX,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmax y hy⟩
  change boxed_optimum root_two p w M={x}
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    by_contra hn
    have h := hstrict y hy.1 hn
    rw [hy.2,hV] at h
    exact lt_irrefl _ h
  · intro hy
    rw [mem_singleton_iff] at hy
    rw [hy]
    exact ⟨hX,hV.symm⟩

/-- Math Workspace anchor: h-45c58b78b2b95c56 练习8.2. -/
theorem exchange_exercise_8_2 :
    let p := two_goods 1 0
    let w := two_goods 1 1
    let M := two_goods 4 4
    boxed_optimum root_two p w M={two_goods 1 4} ∧
    ∀ x∈finite_budget p (finite_spend p w),
      ∃ y∈finite_budget p (finite_spend p w),root_two x<root_two y := by
  dsimp only
  refine ⟨root_two_zero_price_box 1 (by norm_num) (by norm_num),?_⟩
  intro x hx
  let y := two_goods (x 0) (x 1+1)
  refine ⟨y,⟨two_goods_nonnegative _ _ (hx.1 0) (add_nonneg (hx.1 1) (by norm_num)),?_⟩,?_⟩
  · have h := hx.2
    change finite_spend (two_goods 1 0) x≤finite_spend (two_goods 1 0) (two_goods 1 1) at h
    simpa [two_goods_spend,y] using h
  · unfold root_two
    simp [y]
    exact Real.sqrt_lt_sqrt (hx.1 1) (by linarith)

theorem boxed_optimum_nonnegative_income {n : ℕ} (U : Goods n→ℝ) (p w M : Goods n)
    (hM : 0≤M) (hW : 0≤finite_spend p w) (hU : ContinuousOn U (Ici 0)) :
    (boxed_optimum U p w M).Nonempty := by
  have h0 : (0:Goods n)∈boxed_budget p w M := by
    refine ⟨⟨le_rfl,hM⟩,?_⟩
    change finite_spend p 0≤finite_spend p w
    simpa [finite_spend] using hW
  obtain ⟨x,hx,hmax⟩ := (boxed_budget_compact p w M).exists_isMaxOn ⟨0,h0⟩
    (hU.mono fun y hy=>hy.1.1)
  have H : IsGreatest (U '' boxed_budget p w M) (U x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  exact ⟨x,hx,H.csSup_eq.symm⟩

theorem zero_income_near_box_bound (e : ℝ) (he : 0<e) (he1 : e<1) :
    let p := two_goods (1-e) e
    let w := two_goods 0 1
    let M := two_goods 4 4
    boxed_choice root_two p w M∈boxed_optimum root_two p w M ∧
    boxed_choice root_two p w M 1≤1 := by
  dsimp only
  let p := two_goods (1-e) e
  let w := two_goods 0 1
  let M := two_goods 4 4
  have hU : Continuous root_two := root_two_weight_ones ▸ root_utility_continuous (two_goods 1 1)
  have hincome : finite_spend p w=e := by simp [p,w,two_goods_spend]
  have hne : (boxed_optimum root_two p w M).Nonempty :=
    boxed_optimum_nonnegative_income root_two p w M (two_goods_nonnegative _ _ (by norm_num) (by norm_num))
      (hincome.symm ▸ he.le) hU.continuousOn
  have hx : boxed_choice root_two p w M∈boxed_optimum root_two p w M := by
    classical
    unfold boxed_choice
    rw [dif_pos hne]
    exact Classical.choose_spec hne
  refine ⟨hx,?_⟩
  have h := hx.1.2
  change finite_spend p (boxed_choice root_two p w M)≤finite_spend p w at h
  rw [hincome,two_goods_spend] at h
  simp [p] at h
  have hn : 0≤(1-e)*boxed_choice root_two p w M 0 :=
    mul_nonneg (by linarith) (hx.1.1.1 0)
  exact le_of_mul_le_mul_left (by linarith : e*boxed_choice root_two p w M 1≤e*1) he

/-- Math Workspace anchor: h-7307b09cc7062a36 练习8.3. -/
theorem exchange_exercise_8_3 :
    let w := two_goods 0 1
    let M := two_goods 4 4
    let p := two_goods 1 0
    let f := fun q=>boxed_choice root_two q w M
    boxed_optimum root_two p w M={two_goods 0 4} ∧ f p=two_goods 0 4 ∧
    (∀ e : ℝ, 0<e → e<1 → f (two_goods (1-e) e)∈boxed_optimum root_two (two_goods (1-e) e) w M ∧
      f (two_goods (1-e) e) 1≤1) ∧
    ¬ContinuousWithinAt f (simplex_price 1) p := by
  dsimp only
  let p := two_goods 1 0
  let w := two_goods 0 1
  let M := two_goods 4 4
  let f := fun q=>boxed_choice root_two q w M
  have hn := root_two_zero_price_box 0 le_rfl (by norm_num)
  have hf : f p=two_goods 0 4 := boxed_choice_of_singleton root_two p w M _ hn
  refine ⟨hn,hf,fun e he he1=>zero_income_near_box_bound e he he1,?_⟩
  intro hc
  let q := fun e:ℝ=>two_goods (1-e) e
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  letI : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ e in l,0<e := self_mem_nhdsWithin
  have hlt : ∀ᶠ e in l,e<1 := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  have hnear := hpos.and hlt
  have hq : Continuous q := by
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun e:ℝ=>1-e)
      fun_prop
    · exact continuous_id
  have ht : Tendsto q l (𝓝 p) := by
    have h0 : q 0=p := by simp [q,p]
    rw [←h0]
    exact (hq.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdom : ∀ᶠ e in l,q e∈simplex_price 1 := hnear.mono fun e ⟨he,he'⟩=>by
    refine ⟨two_goods_nonnegative _ _ (by linarith) he.le,?_⟩
    rw [Fin.sum_univ_two]
    simp [q]
  have htf : Tendsto (f ∘ q) l (𝓝 (f p)) := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hdom⟩)
  have htf1 : Tendsto (fun e=>f (q e) 1) l (𝓝 (f p 1)) :=
    ((continuous_apply 1).tendsto (f p)).comp htf
  have H : f p 1≤1 := le_of_tendsto htf1 (hnear.mono fun e ⟨he,he'⟩=>(zero_income_near_box_bound e he he').2)
  rw [hf] at H
  norm_num at H

end MathLibrary.MathematicalEconomics
