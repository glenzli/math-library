import MathLibrary.MathematicalEconomics.CompensatedCorner

open Set Filter Topology BigOperators

namespace MathLibrary.MathematicalEconomics

noncomputable def endowment_income (p : ℝ) : ℝ := spend (p,1) (3,5/3)
noncomputable def endowment_value (p : ℝ) : ℝ := corner_value p (endowment_income p)

theorem endowment_income_formula (p : ℝ) : endowment_income p=3*p+5/3 := by
  unfold endowment_income spend
  simp
  ring

theorem endowment_income_gap (p : ℝ) (hp : 0<p) (hp' : p≤1) :
    endowment_income p-corner_cost p=(3*p-1)*(4*p+3)/(3*p) := by
  rw [endowment_income_formula,corner_cost_small p hp hp']
  field_simp
  ring

theorem endowment_cases (p : ℝ) (hp : 0<p) :
    (p≤1/3 → corner_bundle p (endowment_income p)=(3+5/(3*p),0) ∧
      endowment_value p=2*(Real.sqrt (4+5/(3*p))-1)) ∧
    (1/3≤p → p≤1 → corner_bundle p (endowment_income p)=(1/p^2-1,4*p+5/3-1/p) ∧
      endowment_value p=4*p+1/p-1/3) ∧
    (1≤p → corner_bundle p (endowment_income p)=(0,3*p+5/3) ∧
      endowment_value p=3*p+5/3) := by
  have hm : 0≤endowment_income p := by rw [endowment_income_formula]; positivity
  have hR := corner_budget_regimes p (endowment_income p) hp hm
  have hV := corner_value_cases p (endowment_income p) hp hm
  refine ⟨?_,?_,?_⟩
  · intro h
    have hGap := endowment_income_gap p hp (by linarith)
    have hsign : (3*p-1)*(4*p+3)/(3*p)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
    have hc : endowment_income p≤corner_cost p := by linarith
    have H := hR.1 hc
    have HV := hV.2 hc
    rw [endowment_income_formula] at H HV
    have he : (3*p+5/3)/p=3+5/(3*p) := by field_simp
    rw [he] at H HV
    refine ⟨by rw [endowment_income_formula]; exact H,?_⟩
    unfold endowment_value
    rw [endowment_income_formula,HV]
    ring_nf
  · intro h h'
    have hGap := endowment_income_gap p hp h'
    have hsign : 0≤(3*p-1)*(4*p+3)/(3*p) :=
      div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    have hc : corner_cost p≤endowment_income p := by linarith
    have H := hR.2 hc
    have HV := hV.1 hc
    rw [endowment_income_formula,unconstrained_x_small p hp h',corner_cost_small p hp h'] at H
    rw [endowment_income_formula,corner_surplus_small p hp h'] at HV
    refine ⟨?_,?_⟩
    · rw [endowment_income_formula,H]
      apply Prod.ext
      · rfl
      · change 3*p+5/3-(1/p-p)=4*p+5/3-1/p
        ring
    · unfold endowment_value
      rw [endowment_income_formula]
      linarith
  · intro h
    have hc : corner_cost p≤endowment_income p := by rw [corner_cost_large p h]; exact hm
    have H := hR.2 hc
    have HV := hV.1 hc
    rw [endowment_income_formula,unconstrained_x_large p h,corner_cost_large p h,sub_zero] at H
    rw [endowment_income_formula,corner_surplus_large p h,add_zero] at HV
    exact ⟨by rw [endowment_income_formula]; exact H,by unfold endowment_value; rw [endowment_income_formula]; exact HV⟩

theorem endowment_middle_derivative (p : ℝ) (hp : 1/3<p) (hp' : p<1) :
    HasDerivAt endowment_value (4-1/p^2) p := by
  have hpos : 0<p := by linarith
  have H := ((hasDerivAt_id p).const_mul (4:ℝ)).add
    ((hasDerivAt_const p (1:ℝ)).div (hasDerivAt_id p) hpos.ne')
  have D : HasDerivAt (fun t : ℝ=>4*t+1/t-1/3) (4-1/p^2) p := by
    convert H.sub_const (1/3) using 1
    simp
    ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hp,Iio_mem_nhds hp'] with t h₁ h₂
  exact ((endowment_cases t (by have ht : (1/3:ℝ)<t := h₁; linarith)).2.1 h₁.le h₂.le).2

theorem endowment_middle_difference (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (ha : 1/3≤p) (hb : p≤1) (hc : 1/3≤q) (hd : q≤1) :
    endowment_value q-endowment_value p=(q-p)*(4-1/(p*q)) := by
  rw [((endowment_cases p hp).2.1 ha hb).2,((endowment_cases q hq).2.1 hc hd).2]
  field_simp
  ring

theorem endowment_value_monotone :
    StrictAntiOn endowment_value (Ioc 0 (1/2)) ∧
    StrictMonoOn endowment_value (Ici (1/2)) := by
  have low : ∀ p q : ℝ, 0<p → p<q → q≤1/3 → endowment_value q<endowment_value p := by
    intro p q hp hPQ hq
    have hq' : 0<q := hp.trans hPQ
    rw [((endowment_cases p hp).1 (hPQ.le.trans hq)).2,((endowment_cases q hq').1 hq).2]
    have H := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<5) (by positivity : 0<3*q) (by positivity : 0<3*p)).mpr
      (show 3*p<3*q by linarith)
    have hS := Real.sqrt_lt_sqrt (by positivity : 0≤4+5/(3*q)) (show 4+5/(3*q)<4+5/(3*p) by linarith)
    linarith
  have middle_low : ∀ p q : ℝ, 1/3≤p → p<q → q≤1/2 →
      endowment_value q<endowment_value p := by
    intro p q hp hPQ hq
    have hp' : 0<p := by linarith
    have hq' : 0<q := hp'.trans hPQ
    have he := endowment_middle_difference p q hp' hq' hp (by linarith) (by linarith) (by linarith)
    have hmul : p*q<1/4 := by
      have H := mul_lt_mul_of_pos_right hPQ hq'
      nlinarith [mul_nonneg hq'.le (show 0≤1/2-q by linarith)]
    have hD : 4<1/(p*q) := (lt_div_iff₀ (mul_pos hp' hq')).mpr (by linarith)
    have H := mul_neg_of_pos_of_neg (sub_pos.mpr hPQ) (sub_neg.mpr hD)
    linarith
  have middle_high : ∀ p q : ℝ, 1/2≤p → p<q → q≤1 →
      endowment_value p<endowment_value q := by
    intro p q hp hPQ hq
    have hp' : 0<p := by linarith
    have hq' : 0<q := hp'.trans hPQ
    have he := endowment_middle_difference p q hp' hq' (by linarith) (by linarith) (by linarith) hq
    have hmul : 1/4<p*q := by
      nlinarith [mul_lt_mul_of_pos_left hPQ hp',mul_nonneg hp'.le (show 0≤p-1/2 by linarith)]
    have hD : 1/(p*q)<4 := (div_lt_iff₀ (mul_pos hp' hq')).mpr (by linarith)
    exact sub_pos.mp (show 0<endowment_value q-endowment_value p by rw [he]; exact mul_pos (sub_pos.mpr hPQ) (sub_pos.mpr hD))
  have high : ∀ p q : ℝ, 1≤p → p<q → endowment_value p<endowment_value q := by
    intro p q hp hPQ
    rw [((endowment_cases p (by linarith)).2.2 hp).2,
      ((endowment_cases q (by linarith)).2.2 (by linarith)).2]
    linarith
  constructor
  · intro p hp q hq hPQ
    by_cases h : q≤1/3
    · exact low p q hp.1 hPQ h
    · by_cases h' : 1/3≤p
      · exact middle_low p q h' hPQ hq.2
      · exact (middle_low (1/3) q le_rfl (by linarith) hq.2).trans
          (low p (1/3) hp.1 (by linarith) le_rfl)
  · intro p hp q hq hPQ
    change (1/2:ℝ)≤p at hp
    by_cases h : q≤1
    · exact middle_high p q hp hPQ h
    · by_cases h' : 1≤p
      · exact high p q h' hPQ
      · exact (middle_high p 1 hp (by linarith) le_rfl).trans (high 1 q le_rfl (by linarith))

/-- Math Workspace anchor: h-4db8f48c95979008 价格也改变预算. -/
theorem variable_income_exercise :
    (∀ p>0, demand corner_utility (p,1) (endowment_income p)={corner_bundle p (endowment_income p)} ∧
      spend (p,1) (corner_bundle p (endowment_income p))=endowment_income p ∧
      (p≤1/3 → corner_bundle p (endowment_income p)=(3+5/(3*p),0) ∧
        endowment_value p=2*(Real.sqrt (4+5/(3*p))-1)) ∧
      (1/3≤p → p≤1 → corner_bundle p (endowment_income p)=(1/p^2-1,4*p+5/3-1/p) ∧
        endowment_value p=4*p+1/p-1/3) ∧
      (1≤p → corner_bundle p (endowment_income p)=(0,3*p+5/3) ∧ endowment_value p=3*p+5/3)) ∧
    StrictAntiOn endowment_value (Ioc 0 (1/2)) ∧ StrictMonoOn endowment_value (Ici (1/2)) ∧
    (∀ p>0, endowment_value (1/2)≤endowment_value p ∧
      (endowment_value (1/2)=endowment_value p ↔ p=1/2)) ∧
    endowment_value (1/3)=4 ∧ endowment_value 1=14/3 ∧ endowment_value (1/2)=11/3 ∧
    corner_bundle (1/2) (endowment_income (1/2))=(3,5/3) ∧
    (0,14/3)∈budget (1,1) (endowment_income 1) ∧
    (0,14/3)∉budget (1/2,1) (endowment_income (1/2)) := by
  have ⟨hA,hM⟩ := endowment_value_monotone
  refine ⟨?_,hA,hM,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have hm : 0≤endowment_income p := by rw [endowment_income_formula]; positivity
    have h := truncated_corner_demand p (endowment_income p) hp hm
    exact ⟨h.1,h.2.1,endowment_cases p hp⟩
  · intro p hp
    have he : p≠1/2 → endowment_value (1/2)<endowment_value p := by
      intro h
      rcases lt_or_gt_of_ne h with H|H
      · exact hA ⟨hp,H.le⟩ ⟨by norm_num,le_rfl⟩ H
      · exact hM (show (1/2:ℝ)∈Ici (1/2) by simp) H.le H
    refine ⟨?_,⟨fun h=>?_,fun h=>by rw [h]⟩⟩
    · by_cases H : p=1/2
      · rw [H]
      · exact (he H).le
    · by_contra H
      exact (he H).ne h
  · rw [((endowment_cases (1/3) (by norm_num)).2.1 le_rfl (by norm_num)).2]
    norm_num
  · rw [((endowment_cases 1 (by norm_num)).2.2 le_rfl).2]
    norm_num
  · rw [((endowment_cases (1/2) (by norm_num)).2.1 (by norm_num) (by norm_num)).2]
    norm_num
  · rw [((endowment_cases (1/2) (by norm_num)).2.1 (by norm_num) (by norm_num)).1]
    norm_num
  · norm_num [budget,spend,Nonnegative,endowment_income_formula]
  · norm_num [budget,spend,Nonnegative,endowment_income_formula]

abbrev Goods (n : ℕ) := Fin (n+1) → ℝ

def positive_prices {n : ℕ} (p : Goods n) : Prop := ∀ i, 0<p i

def finite_spend {n : ℕ} (p x : Goods n) : ℝ := ∑ i, p i*x i

def finite_budget {n : ℕ} (p : Goods n) (m : ℝ) : Set (Goods n) :=
  {x | 0≤x ∧ finite_spend p x≤m}

def finite_target {n : ℕ} (U : Goods n→ℝ) (u : ℝ) : Set (Goods n) :=
  {x | 0≤x ∧ u≤U x}

noncomputable def indirect_value {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ) : ℝ :=
  sSup (U '' finite_budget p m)

noncomputable def expenditure_value {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ) : ℝ :=
  sInf (finite_spend p '' finite_target U u)

noncomputable def Marshall {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ) : Set (Goods n) :=
  {x∈finite_budget p m | U x=indirect_value U p m}

noncomputable def Hicks {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ) : Set (Goods n) :=
  {x∈finite_target U u | finite_spend p x=expenditure_value U p u}

def strictly_quasiconcave {n : ℕ} (U : Goods n→ℝ) : Prop :=
  ∀ x y : Goods n, 0≤x → 0≤y → x≠y → ∀ a : ℝ, 0<a → a<1 →
    min (U x) (U y)<U (a • x+(1-a) • y)

theorem finite_spend_continuous {n : ℕ} (p : Goods n) : Continuous (finite_spend p) := by
  unfold finite_spend
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (continuous_apply i)

theorem finite_spend_nonnegative {n : ℕ} (p x : Goods n) (hp : positive_prices p) (hx : 0≤x) :
    0≤finite_spend p x := Finset.sum_nonneg (fun i _=>mul_nonneg (hp i).le (hx i))

theorem finite_spend_zero {n : ℕ} (p x : Goods n) (hp : positive_prices p) (hx : 0≤x) :
    finite_spend p x=0 ↔ x=0 := by
  constructor
  · intro h
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>mul_nonneg (hp i).le (hx i))).mp h
    ext i
    exact (mul_eq_zero.mp (H i (Finset.mem_univ i))).resolve_left (hp i).ne'
  · rintro rfl
    simp [finite_spend]

theorem finite_spend_xadd {n : ℕ} (p x y : Goods n) :
    finite_spend p (x+y)=finite_spend p x+finite_spend p y := by
  simp [finite_spend,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem finite_spend_xscale {n : ℕ} (p x : Goods n) (a : ℝ) :
    finite_spend p (a • x)=a*finite_spend p x := by
  simp [finite_spend,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finite_spend_pscale {n : ℕ} (p x : Goods n) (a : ℝ) :
    finite_spend (a • p) x=a*finite_spend p x := by
  simp [finite_spend,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem finite_spend_padd {n : ℕ} (p q x : Goods n) :
    finite_spend (p+q) x=finite_spend p x+finite_spend q x := by
  simp [finite_spend,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem finite_spend_psub {n : ℕ} (p q x : Goods n) :
    finite_spend (p-q) x=finite_spend p x-finite_spend q x := by
  simp [finite_spend,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem finite_spend_xsub {n : ℕ} (p x y : Goods n) :
    finite_spend p (x-y)=finite_spend p x-finite_spend p y := by
  simp [finite_spend,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem finite_budget_coordinate_bound {n : ℕ} (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (x : Goods n) (hx : x∈finite_budget p m) :
    ∀ i, x i≤m/p i := by
  intro i
  have H : p i*x i≤finite_spend p x :=
    Finset.single_le_sum (fun j _=>mul_nonneg (hp j).le (hx.1 j)) (Finset.mem_univ i)
  exact (le_div_iff₀ (hp i)).mpr (by linarith [H.trans hx.2,mul_comm (x i) (p i)])

theorem finite_budget_closed {n : ℕ} (p : Goods n) (m : ℝ) : IsClosed (finite_budget p m) :=
  isClosed_Ici.inter (isClosed_Iic.preimage (finite_spend_continuous p))

theorem finite_budget_compact {n : ℕ} (p : Goods n) (m : ℝ) (hp : positive_prices p) :
    IsCompact (finite_budget p m) := by
  have H : finite_budget p m ⊆ Icc (0:Goods n) (fun i=>m/p i) :=
    fun x hx=>⟨hx.1,finite_budget_coordinate_bound p m hp x hx⟩
  exact isCompact_Icc.of_isClosed_subset (finite_budget_closed p m) H

theorem finite_target_closed {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (hU : ContinuousOn U (Ici 0)) :
    IsClosed (finite_target U u) :=
  hU.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici

theorem finite_budget_nonempty {n : ℕ} (p : Goods n) (m : ℝ) (hm : 0≤m) :
    (finite_budget p m).Nonempty := ⟨0,⟨le_rfl,by simpa [finite_spend] using hm⟩⟩

theorem Marshall_exists {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0)) :
    (Marshall U p m).Nonempty ∧ IsGreatest (U '' finite_budget p m) (indirect_value U p m) := by
  obtain ⟨x,hx,hmax⟩ := (finite_budget_compact p m hp).exists_isMaxOn
    (finite_budget_nonempty p m hm) (hU.mono (fun _ h=>h.1))
  have H : IsGreatest (U '' finite_budget p m) (U x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hmax hz
  have hV : indirect_value U p m=U x := H.csSup_eq
  exact ⟨⟨x,hx,hV.symm⟩,hV.symm ▸ H⟩

theorem Hicks_exists {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty) :
    (Hicks U p u).Nonempty ∧ IsLeast (finite_spend p '' finite_target U u) (expenditure_value U p u) := by
  obtain ⟨y,hy⟩ := hu
  let K := finite_budget p (finite_spend p y) ∩ finite_target U u
  have hK : IsCompact K := (finite_budget_compact p (finite_spend p y) hp).inter_right
    (finite_target_closed U u hU)
  have hY : y∈K := ⟨⟨hy.1,le_rfl⟩,hy⟩
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn ⟨y,hY⟩ (finite_spend_continuous p).continuousOn
  have H : IsLeast (finite_spend p '' finite_target U u) (finite_spend p x) := by
    refine ⟨⟨x,hx.2,rfl⟩,?_⟩
    rintro v ⟨z,hz,rfl⟩
    by_cases H : finite_spend p z≤finite_spend p y
    · exact hmin (show z∈K from ⟨⟨hz.1,H⟩,hz⟩)
    · exact hx.1.2.trans (le_of_not_ge H)
  have hE : expenditure_value U p u=finite_spend p x := H.csInf_eq
  exact ⟨⟨x,hx.2,hE.symm⟩,hE.symm ▸ H⟩

theorem finite_budget_convex {n : ℕ} (p : Goods n) (m : ℝ) :
    Convex ℝ (finite_budget p m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · intro i
    change 0≤a*x i+b*y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · rw [finite_spend_xadd,finite_spend_xscale,finite_spend_xscale]
    have H₁ := mul_le_mul_of_nonneg_left hx.2 ha
    have H₂ := mul_le_mul_of_nonneg_left hy.2 hb
    nlinarith [congrArg (fun t => t*m) hab]

theorem Marshall_tight {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    {x : Goods n} (hx : x∈Marshall U p m) :
    finite_spend p x=m := by
  have hx₀ := hx.1.1
  have hxB := hx.1.2
  have hValue := (Marshall_exists U p m hp hm hU).2
  by_contra hn
  have hgap : finite_spend p x<m := lt_of_le_of_ne hxB hn
  let C : ℝ := finite_spend p (fun _ : Fin (n+1)=> (1:ℝ))
  have hC : 0<C := by
    unfold C finite_spend
    apply Finset.sum_pos
    · intro i _
      simpa using hp i
    · exact ⟨0,Finset.mem_univ _⟩
  let δ := (m-finite_spend p x)/(2*C)
  have hδ : 0<δ := div_pos (sub_pos.mpr hgap) (by positivity)
  let y : Goods n := x+δ • (fun _ : Fin (n+1)=> (1:ℝ))
  have hxy : x≤y := fun i => by change x i≤x i+δ*1; linarith
  have hne : x≠y := by
    intro h
    have H := congrFun h (0:Fin (n+1))
    change x 0=x 0+δ*1 at H
    linarith
  have hY : y∈finite_budget p m := by
    refine ⟨hx₀.trans hxy,?_⟩
    change finite_spend p (x+δ • (fun _ : Fin (n+1)=> (1:ℝ)))≤m
    rw [finite_spend_xadd,finite_spend_xscale]
    change finite_spend p x+δ*C≤m
    have hδC : δ*C=(m-finite_spend p x)/2 := by dsimp [δ]; field_simp
    linarith
  have h := hmono x y hx₀ hxy hne
  have H := hValue.2 ⟨y,hY,rfl⟩
  rw [←hx.2] at H
  exact (not_lt_of_ge H) h

theorem Hicks_tight {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty)
    {x : Goods n} (hx : x∈Hicks U p u) :
    U x=u := by
  have hX := hx.1.1
  have hXu := hx.1.2
  have hE := (Hicks_exists U p u hp hU hu).2
  by_contra hn
  have hgt := lt_of_le_of_ne hXu (Ne.symm hn)
  have hxne : x≠0 := by
    intro h
    rw [h] at hgt
    linarith
  have hpos : 0<finite_spend p x := lt_of_le_of_ne (finite_spend_nonnegative p x hp hX)
    (Ne.symm (fun h=>hxne ((finite_spend_zero p x hp hX).mp h)))
  let f : ℝ→ℝ := fun t=>U (t • x)
  have hc : ContinuousOn f (Icc 0 1) := by
    apply hU.comp (continuous_id.smul continuous_const).continuousOn
    intro t ht
    change 0≤t • x
    intro i
    exact mul_nonneg ht.1 (hX i)
  have hU0 : f 0=U 0 := by simp [f]
  have hU1 : f 1=U x := by simp [f]
  have hmem : u∈Icc (f 0) (f 1) := by rw [hU0,hU1]; exact ⟨h₀,hXu⟩
  obtain ⟨t,ht,hte⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc hmem
  have ht' : t<1 := by
    apply lt_of_le_of_ne ht.2
    intro h
    rw [h,hU1] at hte
    exact hn hte
  have hY : t • x∈finite_target U u := by
    refine ⟨?_,hte.ge⟩
    intro i
    exact mul_nonneg ht.1 (hX i)
  have H := hE.2 ⟨t • x,hY,rfl⟩
  rw [finite_spend_xscale,←hx.2] at H
  nlinarith [mul_pos (sub_pos.mpr ht') hpos]

theorem Marshall_reaches_goal {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0)) :
    U 0≤ indirect_value U p m ∧ (finite_target U (indirect_value U p m)).Nonempty := by
  have ⟨hM,hV⟩ := Marshall_exists U p m hp hm hU
  obtain ⟨x,hx⟩ := hM
  exact ⟨hV.2 ⟨0,⟨le_rfl,by simpa [finite_spend] using hm⟩,rfl⟩,
    ⟨x,⟨hx.1.1,hx.2.ge⟩⟩⟩

theorem consumer_dual_inverse {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m u : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) :
    expenditure_value U p (indirect_value U p m)=m ∧
    indirect_value U p (expenditure_value U p u)=u := by
  obtain ⟨⟨x,hx⟩,hV⟩ := Marshall_exists U p m hp hm hU
  obtain ⟨hbase,hReach⟩ := Marshall_reaches_goal U p m hp hm hU
  obtain ⟨⟨y,hy⟩,hE'⟩ := Hicks_exists U p (indirect_value U p m) hp hU hReach
  have hxCost := Marshall_tight U p m hp hm hU hmono hx
  have hxReach : x∈finite_target U (indirect_value U p m) := ⟨hx.1.1,hx.2.ge⟩
  have hEbound := hE'.2 ⟨x,hxReach,rfl⟩
  rw [hxCost] at hEbound
  have hyBound : y∈finite_budget p m := ⟨hy.1.1,hy.2.trans_le hEbound⟩
  have hyMax : U y=indirect_value U p m := le_antisymm (hV.2 ⟨y,hyBound,rfl⟩) hy.1.2
  have hyT := Marshall_tight U p m hp hm hU hmono (show y∈Marshall U p m from ⟨hyBound,hyMax⟩)
  refine ⟨hy.2.symm.trans hyT,?_⟩
  obtain ⟨⟨z,hz⟩,hE⟩ := Hicks_exists U p u hp hU hu
  have hEpos : 0≤ expenditure_value U p u := hz.2 ▸ finite_spend_nonnegative p z hp hz.1.1
  obtain ⟨⟨w,hw⟩,hWV⟩ := Marshall_exists U p (expenditure_value U p u) hp hEpos hU
  have hzB : z∈finite_budget p (expenditure_value U p u) := ⟨hz.1.1,hz.2.le⟩
  have hwV : u≤ indirect_value U p (expenditure_value U p u) := hz.1.2.trans (hWV.2 ⟨z,hzB,rfl⟩)
  have hwCost := Marshall_tight U p (expenditure_value U p u) hp hEpos hU hmono hw
  have hwH : w∈Hicks U p u := ⟨⟨hw.1.1,by rw [hw.2]; exact hwV⟩,hwCost⟩
  exact hw.2.symm.trans (Hicks_tight U p u hp hU h₀ hu hwH)

theorem Marshall_eq_Hicks {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y) :
    Marshall U p m=Hicks U p (indirect_value U p m) := by
  have hu : (finite_target U (U 0)).Nonempty := ⟨0,le_rfl,le_rfl⟩
  have hInv := (consumer_dual_inverse U p m (U 0) hp hm hU hmono le_rfl hu).1
  obtain ⟨hBase,hReach⟩ := Marshall_reaches_goal U p m hp hm hU
  ext x
  constructor
  · intro hx
    exact ⟨⟨hx.1.1,hx.2.ge⟩,(Marshall_tight U p m hp hm hU hmono hx).trans hInv.symm⟩
  · intro hx
    exact ⟨⟨hx.1.1,(hx.2.trans hInv).le⟩,Hicks_tight U p (indirect_value U p m) hp hU hBase hReach hx⟩

theorem Hicks_eq_Marshall {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) :
    Hicks U p u=Marshall U p (expenditure_value U p u) := by
  obtain ⟨⟨x,hx⟩,_⟩ := Hicks_exists U p u hp hU hu
  have hM : 0≤ expenditure_value U p u := hx.2 ▸ finite_spend_nonnegative p x hp hx.1.1
  have he := (consumer_dual_inverse U p (expenditure_value U p u) u hp hM hU hmono h₀ hu).2
  rw [Marshall_eq_Hicks U p (expenditure_value U p u) hp hM hU hmono,he]

theorem Marshall_unique_of_quasiconcave {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0))
    (hq : strictly_quasiconcave U) :
    ∃ x, Marshall U p m={x} := by
  obtain ⟨⟨x,hx⟩,hV⟩ := Marshall_exists U p m hp hm hU
  refine ⟨x,?_⟩
  ext y
  constructor
  · intro hy
    apply Set.mem_singleton_iff.mpr
    by_contra hn
    have hmid := finite_budget_convex p m hy.1 hx.1 (a:=1/2) (b:=1/2)
      (by norm_num) (by norm_num) (by norm_num)
    have H := hq y x hy.1.1 hx.1.1 hn (1/2) (by norm_num) (by norm_num)
    rw [hy.2,hx.2,min_self,show (1:ℝ)-1/2=1/2 by norm_num] at H
    exact (not_lt_of_ge (hV.2 ⟨_,hmid,rfl⟩)) H
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    rwa [hy]

/-- Math Workspace anchor: h-0b66c402cc77b0de 确实有最优，且互逆. -/
theorem finite_consumer_duality {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m u : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) :
    (Marshall U p m).Nonempty ∧ (Hicks U p u).Nonempty ∧
    IsGreatest (U '' finite_budget p m) (indirect_value U p m) ∧
    IsLeast (finite_spend p '' finite_target U u) (expenditure_value U p u) ∧
    (∀ x∈Marshall U p m, finite_spend p x=m) ∧
    (∀ x∈Hicks U p u, U x=u) ∧
    expenditure_value U p (indirect_value U p m)=m ∧
    indirect_value U p (expenditure_value U p u)=u ∧
    Marshall U p m=Hicks U p (indirect_value U p m) ∧
    Hicks U p u=Marshall U p (expenditure_value U p u) ∧
    (strictly_quasiconcave U → (∃ x, Marshall U p m={x}) ∧ (∃ x, Hicks U p u={x})) := by
  obtain ⟨hM,hV⟩ := Marshall_exists U p m hp hm hU
  obtain ⟨hH,hE⟩ := Hicks_exists U p u hp hU hu
  obtain ⟨hI,hJ⟩ := consumer_dual_inverse U p m u hp hm hU hmono h₀ hu
  have hEq := Marshall_eq_Hicks U p m hp hm hU hmono
  have hEq' := Hicks_eq_Marshall U p u hp hU hmono h₀ hu
  refine ⟨hM,hH,hV,hE,fun _ hx=>Marshall_tight U p m hp hm hU hmono hx,
    fun _ hx=>Hicks_tight U p u hp hU h₀ hu hx,hI,hJ,hEq,hEq',?_⟩
  intro hQ
  refine ⟨Marshall_unique_of_quasiconcave U p m hp hm hU hQ,?_⟩
  rw [hEq']
  obtain ⟨x,hx⟩ := hH
  have hEpos : 0≤ expenditure_value U p u := hx.2 ▸ finite_spend_nonnegative p x hp hx.1.1
  exact Marshall_unique_of_quasiconcave U p (expenditure_value U p u) hp hEpos hU hQ

theorem positive_price_convex (n : ℕ) : Convex ℝ {p : Goods n | positive_prices p} := by
  intro p hp q hq a b ha hb hab i
  change 0<a*p i+b*q i
  have hp' := hp i
  have hq' := hq i
  by_cases h : 0<a
  · exact add_pos_of_pos_of_nonneg (mul_pos h hp') (mul_nonneg hb hq'.le)
  · have hb' : 0<b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp'.le) (mul_pos hb' hq')

theorem expenditure_scale {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u a : ℝ)
    (hp : positive_prices p) (ha : 0<a) (hU : ContinuousOn U (Ici 0))
    (hu : (finite_target U u).Nonempty) :
    expenditure_value U (a • p) u=a*expenditure_value U p u ∧
    Hicks U (a • p) u=Hicks U p u := by
  have hp' : positive_prices (a • p) := fun i=>mul_pos ha (hp i)
  obtain ⟨⟨x,hx⟩,hE⟩ := Hicks_exists U p u hp hU hu
  obtain ⟨⟨y,hy⟩,hE'⟩ := Hicks_exists U (a • p) u hp' hU hu
  have h₁ := hE'.2 ⟨x,hx.1,rfl⟩
  have h₂ := hE.2 ⟨y,hy.1,rfl⟩
  rw [finite_spend_pscale,hx.2] at h₁
  have hyEq := hy.2
  rw [finite_spend_pscale] at hyEq
  have hEq : expenditure_value U (a • p) u=a*expenditure_value U p u := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ ha.le]
  refine ⟨hEq,?_⟩
  ext z
  change (z∈finite_target U u ∧ finite_spend (a • p) z=expenditure_value U (a • p) u) ↔
     (z∈finite_target U u ∧ finite_spend p z=expenditure_value U p u)
  rw [finite_spend_pscale,hEq,mul_right_inj' ha.ne']

theorem expenditure_concave {n : ℕ} (U : Goods n→ℝ) (u : ℝ)
    (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty) :
    ConcaveOn ℝ {p : Goods n | positive_prices p} (fun p=>expenditure_value U p u) := by
  refine ⟨positive_price_convex n,?_⟩
  intro p hp q hq a b ha hb hab
  have hP : positive_prices (a • p+b • q) := positive_price_convex n hp hq ha hb hab
  obtain ⟨⟨x,hx⟩,_⟩ := Hicks_exists U (a • p+b • q) u hP hU hu
  have h₁ := (Hicks_exists U p u hp hU hu).2.2 ⟨x,hx.1,rfl⟩
  have h₂ := (Hicks_exists U q u hq hU hu).2.2 ⟨x,hx.1,rfl⟩
  change a*expenditure_value U p u+b*expenditure_value U q u≤expenditure_value U (a • p+b • q) u
  rw [←hx.2,finite_spend_padd,finite_spend_pscale,finite_spend_pscale]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

theorem Hicks_price_bounds {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (p q h h' : Goods n)
    (hp : positive_prices p) (hq : positive_prices q)
    (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (hh : h∈Hicks U p u) (hh' : h'∈Hicks U q u) :
    finite_spend (q-p) h'≤expenditure_value U q u-expenditure_value U p u ∧
    expenditure_value U q u-expenditure_value U p u≤finite_spend (q-p) h ∧
    finite_spend (q-p) (h'-h)≤0 := by
  have h₁ := (Hicks_exists U p u hp hU hu).2.2 ⟨h',hh'.1,rfl⟩
  have h₂ := (Hicks_exists U q u hq hU hu).2.2 ⟨h,hh.1,rfl⟩
  have hp' := hh.2
  have hq' := hh'.2
  rw [finite_spend_psub,finite_spend_psub,finite_spend_xsub,finite_spend_psub,finite_spend_psub,
    hp',hq']
  exact ⟨by linarith,by linarith,by linarith⟩

theorem single_price_component {n : ℕ} (p q z : Goods n) (j : Fin (n+1))
    (h : ∀ i≠j, q i=p i) :
    finite_spend (q-p) z=(q j-p j)*z j := by
  unfold finite_spend
  rw [Finset.sum_eq_single j]
  · rfl
  · intro i _ hij
    simp [Pi.sub_apply,h i hij]
  · simp

/-- Math Workspace anchor: h-b02c0a80ba123f74 支出的凹性及补偿需求的价格定律. -/
theorem finite_expenditure_price_law {n : ℕ} (U : Goods n→ℝ) (u : ℝ)
    (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty) :
    ConcaveOn ℝ {p : Goods n | positive_prices p} (fun p=>expenditure_value U p u) ∧
    (∀ p : Goods n, positive_prices p → ∀ a>0, expenditure_value U (a • p) u=a*expenditure_value U p u ∧
      Hicks U (a • p) u=Hicks U p u) ∧
    ∀ p q h h' : Goods n, positive_prices p → positive_prices q →
      h∈Hicks U p u → h'∈Hicks U q u →
      finite_spend (q-p) h'≤expenditure_value U q u-expenditure_value U p u ∧
      expenditure_value U q u-expenditure_value U p u≤finite_spend (q-p) h ∧
      finite_spend (q-p) (h'-h)≤0 ∧
      (∀ j : Fin (n+1), p j<q j → (∀ i≠j,q i=p i) → h' j≤h j) := by
  refine ⟨expenditure_concave U u hU hu,fun p hp a ha=>expenditure_scale U p u a hp ha hU hu,?_⟩
  intro p q h h' hp hq hH hH'
  obtain ⟨h₁,h₂,h₃⟩ := Hicks_price_bounds U u p q h h' hp hq hU hu hH hH'
  refine ⟨h₁,h₂,h₃,?_⟩
  intro j hj ho
  rw [single_price_component p q (h'-h) j ho] at h₃
  change (q j-p j)*(h' j-h j)≤0 at h₃
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₃ (sub_pos.mpr hj))

def two_goods (a b : ℝ) : Goods 1 := fun i => if i=0 then a else b
def substitute_utility (x : Goods 1) : ℝ := x 0+x 1

@[simp] theorem two_goods_zero (a b : ℝ) : two_goods a b 0=a := by simp [two_goods]
@[simp] theorem two_goods_one (a b : ℝ) : two_goods a b 1=b := by simp [two_goods]

theorem two_goods_ext (x y : Goods 1) (h₀ : x 0=y 0) (h₁ : x 1=y 1) : x=y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem two_goods_nonnegative (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : 0≤two_goods a b := by
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem two_goods_positive (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    positive_prices (two_goods a b) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem two_goods_spend (p x : Goods 1) :
    finite_spend p x=p 0*x 0+p 1*x 1 := by
  unfold finite_spend
  rw [Fin.sum_univ_two]

theorem substitute_continuous : Continuous substitute_utility := by
  unfold substitute_utility
  exact (continuous_apply 0).add (continuous_apply 1)

theorem substitute_target_nonempty (u : ℝ) (hu : 0≤u) :
    (finite_target substitute_utility u).Nonempty :=
  ⟨two_goods u 0,two_goods_nonnegative u 0 hu le_rfl,by simp [substitute_utility]⟩

theorem substitute_expenditure (p : Goods 1) (u : ℝ) (hp : positive_prices p) (hu : 0≤u) :
    expenditure_value substitute_utility p u=u*min (p 0) (p 1) := by
  have hpmin : 0<min (p 0) (p 1) := lt_min (hp 0) (hp 1)
  have H : IsLeast (finite_spend p '' finite_target substitute_utility u) (u*min (p 0) (p 1)) := by
    constructor
    · rcases le_total (p 0) (p 1) with h|h
      · refine ⟨two_goods u 0,⟨two_goods_nonnegative u 0 hu le_rfl,by simp [substitute_utility]⟩,?_⟩
        rw [two_goods_spend,min_eq_left h]
        simp
        ring
      · refine ⟨two_goods 0 u,⟨two_goods_nonnegative 0 u le_rfl hu,by simp [substitute_utility]⟩,?_⟩
        rw [two_goods_spend,min_eq_right h]
        simp
        ring
    · rintro v ⟨x,hx,rfl⟩
      have hxs : u≤x 0+x 1 := hx.2
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (p 0) (p 1)) (hx.1 0)
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right (p 0) (p 1)) (hx.1 1)
      rw [two_goods_spend]
      nlinarith [mul_le_mul_of_nonneg_left hxs hpmin.le]
  exact H.csInf_eq

theorem substitute_Hicks_first (p : Goods 1) (u : ℝ) (hp : positive_prices p) (hu : 0≤u)
    (h : p 0<p 1) :
    Hicks substitute_utility p u={two_goods u 0} := by
  have hE := substitute_expenditure p u hp hu
  rw [min_eq_left h.le] at hE
  ext x
  constructor
  · intro hx
    have hA : 0≤x 0 := hx.1.1 0
    have hB : 0≤x 1 := hx.1.1 1
    have hU : u≤x 0+x 1 := hx.1.2
    have hsp := hx.2
    rw [two_goods_spend,hE] at hsp
    have hx₁ : x 1=0 := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_left hU (hp 0).le,
        mul_pos (sub_pos.mpr h) (lt_of_le_of_ne hB (Ne.symm hn))]
    have hx₀ : x 0=u := by
      have hh : p 0*(x 0-u)=0 := by rw [hx₁] at hsp; nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hp 0).ne')
    exact Set.mem_singleton_iff.mpr (two_goods_ext x _ (by simpa using hx₀) (by simpa using hx₁))
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨⟨two_goods_nonnegative u 0 hu le_rfl,by simp [substitute_utility]⟩,?_⟩
    rw [two_goods_spend,hE]
    simp
    ring

theorem substitute_Hicks_second (p : Goods 1) (u : ℝ) (hp : positive_prices p) (hu : 0≤u)
    (h : p 1<p 0) :
    Hicks substitute_utility p u={two_goods 0 u} := by
  have hE := substitute_expenditure p u hp hu
  rw [min_eq_right h.le] at hE
  ext x
  constructor
  · intro hx
    have hA : 0≤x 0 := hx.1.1 0
    have hB : 0≤x 1 := hx.1.1 1
    have hU : u≤x 0+x 1 := hx.1.2
    have hsp := hx.2
    rw [two_goods_spend,hE] at hsp
    have hx₀ : x 0=0 := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_left hU (hp 1).le,
        mul_pos (sub_pos.mpr h) (lt_of_le_of_ne hA (Ne.symm hn))]
    have hx₁ : x 1=u := by
      have hh : p 1*(x 1-u)=0 := by rw [hx₀] at hsp; nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hp 1).ne')
    exact Set.mem_singleton_iff.mpr (two_goods_ext x _ (by simpa using hx₀) (by simpa using hx₁))
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨⟨two_goods_nonnegative 0 u le_rfl hu,by simp [substitute_utility]⟩,?_⟩
    rw [two_goods_spend,hE]
    simp
    ring

theorem substitute_Hicks_equal (p : Goods 1) (u : ℝ) (hp : positive_prices p) (hu : 0≤u)
    (h : p 0=p 1) :
    Hicks substitute_utility p u={x | 0≤x ∧ x 0+x 1=u} := by
  have hE := substitute_expenditure p u hp hu
  rw [min_eq_left h.le] at hE
  ext x
  constructor
  · intro hx
    refine ⟨hx.1.1,?_⟩
    have hsp := hx.2
    rw [two_goods_spend,hE,←h] at hsp
    have H : p 0*(x 0+x 1-u)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (hp 0).ne')
  · rintro ⟨hx,hx'⟩
    refine ⟨⟨hx,by change u≤x 0+x 1; rw [hx']⟩,?_⟩
    rw [two_goods_spend,hE,←h]
    nlinarith [congrArg (fun t=>p 0*t) hx']

noncomputable def substitute_price_slice (u a t : ℝ) : ℝ :=
  expenditure_value substitute_utility (two_goods t a) u

theorem substitute_slice_derivatives (u a : ℝ) (hu : 0<u) (ha : 0<a) :
    HasDerivWithinAt (substitute_price_slice u a) u (Iic a) a ∧
    HasDerivWithinAt (substitute_price_slice u a) 0 (Ici a) a := by
  have formula : ∀ t>0, substitute_price_slice u a t=u*min t a := by
    intro t ht
    unfold substitute_price_slice
    rw [substitute_expenditure _ _ (two_goods_positive t a ht ha) hu.le]
    simp
  have hL : HasDerivWithinAt (substitute_price_slice u a) u (Iic a) a := by
    have H : HasDerivAt (fun t : ℝ=>u*t) u a := by simpa using (hasDerivAt_id a).const_mul u
    refine H.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [formula a ha,min_self])
    have h₁ : ∀ᶠ t : ℝ in 𝓝[≤] a, 0<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    have h₂ : ∀ᶠ t : ℝ in 𝓝[≤] a, t≤a := self_mem_nhdsWithin
    filter_upwards [h₁,h₂] with t ht ht'
    rw [formula t ht,min_eq_left ht']
  have hR : HasDerivWithinAt (substitute_price_slice u a) 0 (Ici a) a := by
    refine (hasDerivAt_const a (u*a)).hasDerivWithinAt.congr ?_ (by rw [formula a ha,min_self])
    intro t ht
    rw [formula t (ha.trans_le ht),min_eq_right ht]
  exact ⟨hL,hR⟩

theorem substitute_no_gradient (u a : ℝ) (hu : 0<u) (ha : 0<a) :
    ¬DifferentiableAt ℝ (fun p=>expenditure_value substitute_utility p u) (two_goods a a) := by
  intro h
  have hline : DifferentiableAt ℝ (fun t : ℝ=>two_goods t a) a := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · simp
    · simp
  have H : DifferentiableAt ℝ (substitute_price_slice u a) a :=
    DifferentiableAt.comp a (f:=fun t=>two_goods t a) h hline
  have hD := H.hasDerivAt
  obtain ⟨hL,hR⟩ := substitute_slice_derivatives u a hu ha
  have hL' := hL.derivWithin (uniqueDiffWithinAt_Iic a)
  have hR' := hR.derivWithin (uniqueDiffWithinAt_Ici a)
  rw [hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic a)] at hL'
  rw [hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)] at hR'
  linarith

/-- Math Workspace anchor: h-633b0c6f795dba09 完全替代的支出与不可微. -/
theorem substitute_price_exercise (u : ℝ) (hu : 0<u) :
    (∀ p : Goods 1, positive_prices p →
      expenditure_value substitute_utility p u=u*min (p 0) (p 1) ∧
      (p 0<p 1 → Hicks substitute_utility p u={two_goods u 0}) ∧
      (p 1<p 0 → Hicks substitute_utility p u={two_goods 0 u}) ∧
      (p 0=p 1 → Hicks substitute_utility p u={x|0≤x ∧ x 0+x 1=u})) ∧
    (∀ a>0, HasDerivWithinAt (substitute_price_slice u a) u (Iic a) a ∧
      HasDerivWithinAt (substitute_price_slice u a) 0 (Ici a) a ∧
      ¬DifferentiableAt ℝ (fun p=>expenditure_value substitute_utility p u) (two_goods a a)) ∧
    (∀ p q h h' : Goods 1, positive_prices p → positive_prices q →
      h∈Hicks substitute_utility p u → h'∈Hicks substitute_utility q u →
      finite_spend (q-p) h'≤expenditure_value substitute_utility q u-expenditure_value substitute_utility p u ∧
      expenditure_value substitute_utility q u-expenditure_value substitute_utility p u≤finite_spend (q-p) h ∧
      finite_spend (q-p) (h'-h)≤0) := by
  refine ⟨fun p hp=>⟨substitute_expenditure p u hp hu.le,substitute_Hicks_first p u hp hu.le,
    substitute_Hicks_second p u hp hu.le,substitute_Hicks_equal p u hp hu.le⟩,?_,?_⟩
  · intro a ha
    have ⟨hL,hR⟩ := substitute_slice_derivatives u a hu ha
    exact ⟨hL,hR,substitute_no_gradient u a hu ha⟩
  · intro p q h h' hp hq hh hh'
    exact Hicks_price_bounds substitute_utility u p q h h' hp hq substitute_continuous.continuousOn
      (substitute_target_nonempty u hu.le) hh hh'

/-- Math Workspace anchor: h-d3b0e0c1013e319d 任取多值最优束的补偿价格定律. -/
theorem substitute_change_both_prices_exercise (u : ℝ) (hu : 0<u) :
    (∀ (U : Goods 1→ℝ) (p q h h' : Goods 1), ContinuousOn U (Ici 0) →
      (finite_target U u).Nonempty → positive_prices p → positive_prices q →
      h∈Hicks U p u → h'∈Hicks U q u → p 0<q 0 → q 1=p 1 → h' 0≤h 0) ∧
    Hicks substitute_utility (two_goods 1 (1/2)) u={two_goods 0 u} ∧
    Hicks substitute_utility (two_goods 2 3) u={two_goods u 0} ∧
    (two_goods 1 (1/2)) 0<(two_goods 2 3) 0 ∧ (two_goods 0 u) 0<(two_goods u 0) 0 ∧
    finite_spend (two_goods 2 3-two_goods 1 (1/2)) (two_goods u 0-two_goods 0 u)= -(3/2)*u ∧
    finite_spend (two_goods 2 3-two_goods 1 (1/2)) (two_goods u 0-two_goods 0 u)<0 := by
  have H : finite_spend (two_goods 2 3-two_goods 1 (1/2)) (two_goods u 0-two_goods 0 u)= -(3/2)*u := by
    rw [two_goods_spend]
    simp [Pi.sub_apply,two_goods]
    ring
  refine ⟨?_,substitute_Hicks_second _ _ (two_goods_positive 1 (1/2) (by norm_num) (by norm_num)) hu.le (by simp; norm_num),
    substitute_Hicks_first _ _ (two_goods_positive 2 3 (by norm_num) (by norm_num)) hu.le (by simp; norm_num),
    by simp,by simp [hu],H,by rw [H]; linarith⟩
  intro U p q h h' hU hR hp hq hh hh' hP hq'
  have H' := (finite_expenditure_price_law U u hU hR).2.2 p q h h' hp hq hh hh'
  apply H'.2.2.2 0 hP
  intro i hi
  fin_cases i
  · contradiction
  · exact hq'

end MathLibrary.MathematicalEconomics
