import MathLibrary.MathematicalEconomics.FixedStartup
import Mathlib.NumberTheory.Real.Irrational
open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

def equal_factory_caps {n:ℕ} (K:ℝ) : Goods n := fun _=>K

theorem equal_factory_caps_sum {n:ℕ} (K:ℝ) :
    quantity_sum (equal_factory_caps (n:=n) K)=(n+1:ℕ)*K := by
  simp [equal_factory_caps,quantity_sum,nsmul_eq_mul]

noncomputable def factory_active_count {n:ℕ} (x:Goods n) : ℕ :=
    (Finset.univ.filter fun i=>0<x i).card

theorem total_fixed_cost_count {n:ℕ} (F κ : ℝ) (x:Goods n) (hx:0≤x) :
    allocation_objective (fun _=>fixed_line_cost F κ) x =
      κ*quantity_sum x+F*(factory_active_count x:ℝ) := by
  unfold allocation_objective quantity_sum factory_active_count
  have h (i:Fin (n+1)) : fixed_line_cost F κ (x i) =
      κ*x i + (if 0<x i then F else 0) := by
    rcases eq_or_lt_of_le (show 0≤x i from hx i) with h|h
    · simp [←h,fixed_line_cost]
    · simp [fixed_line_cost,h.ne',h]; ring
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul,mul_comm]

theorem factory_quantity_count_le {n:ℕ} (K:ℝ) (x:Goods n)
    (hx:x∈Icc 0 (equal_factory_caps K)) :
    quantity_sum x≤(factory_active_count x:ℝ)*K := by
  unfold quantity_sum factory_active_count
  have H (i:Fin (n+1)) : x i≤(if 0<x i then K else 0) := by
    split
    · exact hx.2 i
    · exact le_of_not_gt ‹¬0<x i›
  have HH : (∑ i,x i)≤∑ i,(if 0<x i then K else 0) := Finset.sum_le_sum (fun i _=>H i)
  rw [←Finset.sum_filter] at HH
  simpa [nsmul_eq_mul] using HH

noncomputable def filled_factory_plan {n:ℕ} (K Q : ℝ) : Goods n :=
  fun i=>min Q (((i.val+1:ℕ):ℝ)*K)-min Q ((i.val:ℝ)*K)

theorem filled_factory_plan_box {n:ℕ} (K Q:ℝ) (hK:0≤K) :
    filled_factory_plan (n:=n) K Q∈Icc 0 (equal_factory_caps K) := by
  constructor
  · intro i
    change 0≤min Q (((i.val+1:ℕ):ℝ)*K)-min Q ((i.val:ℝ)*K)
    apply sub_nonneg.mpr
    apply min_le_min_left
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) hK
  · intro i
    change min Q (((i.val+1:ℕ):ℝ)*K)-min Q ((i.val:ℝ)*K)≤K
    push_cast
    rcases le_total Q ((i.val:ℝ)*K) with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h]
      linarith [min_le_right Q (((i.val:ℝ)+1)*K)]

theorem filled_factory_plan_sum {n:ℕ} (K Q:ℝ) (hQ:Q∈Icc 0 ((n+1:ℕ)*K)) :
    quantity_sum (filled_factory_plan (n:=n) K Q)=Q := by
  unfold quantity_sum filled_factory_plan
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>min Q (((i+1:ℕ):ℝ)*K)-min Q ((i:ℝ)*K))]
  rw [Finset.sum_range_sub (fun i:ℕ=>min Q ((i:ℝ)*K))]
  have H : Q≤((n:ℝ)+1)*K := by exact_mod_cast hQ.2
  simp [min_eq_left H,min_eq_right hQ.1]

theorem filled_factory_plan_active_iff {n:ℕ} (K Q:ℝ) (hK:0<K) (i:Fin (n+1)) :
    0<filled_factory_plan (n:=n) K Q i ↔ i.val<⌈Q/K⌉₊ := by
  unfold filled_factory_plan
  rw [Nat.lt_ceil]
  push_cast
  rw [lt_div_iff₀ hK]
  constructor
  · intro h
    by_contra! hn
    rw [min_eq_left hn,min_eq_left (by linarith)] at h
    linarith
  · intro h
    rw [min_eq_right h.le]
    exact sub_pos.mpr (lt_min h (by linarith))

theorem filled_factory_plan_active_count {n:ℕ} (K Q:ℝ) (hK:0<K) (hQ:Q∈Icc 0 ((n+1:ℕ)*K)) :
    factory_active_count (filled_factory_plan (n:=n) K Q)=⌈Q/K⌉₊ := by
  unfold factory_active_count
  have H : (Finset.univ.filter fun i:Fin (n+1)=>0<filled_factory_plan K Q i)=
      (Finset.univ.filter fun i:Fin (n+1)=>i.val<⌈Q/K⌉₊) := by
    ext i
    simp [filled_factory_plan_active_iff K Q hK i]
  rw [H,Fin.card_filter_val_lt,min_eq_right]
  exact Nat.ceil_le.mpr ((div_le_iff₀ hK).mpr hQ.2)

theorem many_firms_actual_cost {n:ℕ} (K F κ Q:ℝ) (hK:0<K) (hF:0<F) (_hκ:0≤κ)
    (hQ:Q∈Icc 0 ((n+1:ℕ)*K)) :
    let cap : Goods n := equal_factory_caps K
    let y := filled_factory_plan (n:=n) K Q
    let C := κ*Q+F*(⌈Q/K⌉₊:ℝ)
    y∈capacity_fiber cap Q ∧ allocation_objective (fun _=>fixed_line_cost F κ) y=C ∧
    aggregate_cost (fun _=>fixed_line_cost F κ) cap Q=C ∧
    IsLeast (allocation_objective (fun _=>fixed_line_cost F κ) '' capacity_fiber cap Q) C ∧
    0≤C-fixed_line_threshold K F κ*Q ∧ C-fixed_line_threshold K F κ*Q<F := by
  dsimp only
  let cap : Goods n := equal_factory_caps K
  let y := filled_factory_plan (n:=n) K Q
  let C := κ*Q+F*(⌈Q/K⌉₊:ℝ)
  have hy : y∈capacity_fiber cap Q :=
    ⟨filled_factory_plan_box K Q hK.le,filled_factory_plan_sum K Q hQ⟩
  have hval : allocation_objective (fun _=>fixed_line_cost F κ) y=C := by
    rw [total_fixed_cost_count F κ y hy.1.1,filled_factory_plan_active_count K Q hK hQ,
      filled_factory_plan_sum K Q hQ]
  have H : IsLeast (allocation_objective (fun _=>fixed_line_cost F κ) '' capacity_fiber cap Q) C := by
    refine ⟨⟨y,hy,hval⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [total_fixed_cost_count F κ z hz.1.1]
    have hzsum : quantity_sum z=Q := hz.2
    rw [hzsum]
    have H := factory_quantity_count_le K z hz.1
    rw [hzsum] at H
    have he : ⌈Q/K⌉₊≤factory_active_count z := Nat.ceil_le.mpr ((div_le_iff₀ hK).mpr H)
    have he' : (⌈Q/K⌉₊:ℝ)≤(factory_active_count z:ℝ) := by exact_mod_cast he
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he' hF.le)
  have hlt := Nat.ceil_lt_add_one (show 0≤Q/K from div_nonneg hQ.1 hK.le)
  have hle := Nat.le_ceil (Q/K)
  have hd : C-fixed_line_threshold K F κ*Q=F*((⌈Q/K⌉₊:ℝ)-Q/K) := by
    unfold C fixed_line_threshold
    ring
  refine ⟨hy,hval,H.csInf_eq,H,?_,?_⟩
  · rw [hd]
    exact mul_nonneg hF.le (sub_nonneg.mpr hle)
  · rw [hd]
    have HH := mul_lt_mul_of_pos_left (show (⌈Q/K⌉₊:ℝ)-Q/K<1 by linarith) hF
    simpa using HH


theorem many_firms_convexified {n:ℕ} (K F κ Q:ℝ) (hK:0<K)
    (hQ:Q∈Icc 0 ((n+1:ℕ)*K)) :
    let cap : Goods n:=equal_factory_caps K
    (∀ y∈capacity_fiber cap Q, allocation_objective (fun _=>convexified_line_cost K F κ) y =
      fixed_line_threshold K F κ*Q) ∧
    aggregate_cost (fun _=>convexified_line_cost K F κ) cap Q=fixed_line_threshold K F κ*Q := by
  dsimp only
  let cap : Goods n:=equal_factory_caps K
  have hEq (y:Goods n) (hy:y∈capacity_fiber cap Q) :
      allocation_objective (fun _=>convexified_line_cost K F κ) y=fixed_line_threshold K F κ*Q := by
    unfold allocation_objective convexified_line_cost
    rw [←Finset.mul_sum]
    change fixed_line_threshold K F κ*quantity_sum y=fixed_line_threshold K F κ*Q
    rw [show quantity_sum y=Q from hy.2]
  have hy : filled_factory_plan (n:=n) K Q∈capacity_fiber cap Q :=
    ⟨filled_factory_plan_box K Q hK.le,filled_factory_plan_sum K Q hQ⟩
  have H : IsLeast (allocation_objective (fun _=>convexified_line_cost K F κ) '' capacity_fiber cap Q)
      (fixed_line_threshold K F κ*Q) := by
    refine ⟨⟨filled_factory_plan K Q,hy,hEq _ hy⟩,?_⟩
    rintro _ ⟨y,hy',rfl⟩
    rw [hEq y hy']
  exact ⟨hEq,H.csInf_eq⟩

theorem many_firms_gap_identity {n:ℕ} (K F κ Q:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ)
    (hQ:Q∈Icc 0 ((n+1:ℕ)*K)) :
    let cap : Goods n:=equal_factory_caps K
    let C:=aggregate_cost (fun _=>fixed_line_cost F κ) cap Q
    let D:=aggregate_cost (fun _=>convexified_line_cost K F κ) cap Q
    C-D=F*((⌈Q/K⌉₊:ℝ)-Q/K) ∧ C-D∈Ico 0 F := by
  dsimp only
  obtain ⟨_,_,hC,_,hl,hu⟩ := many_firms_actual_cost (n:=n) K F κ Q hK hF hκ hQ
  have hD := (many_firms_convexified (n:=n) K F κ Q hK hQ).2
  rw [hC,hD]
  refine ⟨?_,hl,hu⟩
  unfold fixed_line_threshold
  ring

def factory_total_supply (n:ℕ) (K F κ p:ℝ) : Set ℝ :=
  {Q|∃ y:Goods n, quantity_sum y=Q ∧
    ∀ i, y i∈profit_maximizers (fixed_line_profit F κ p) (Icc 0 K)}

theorem threshold_factory_vector_sum {n:ℕ} (K:ℝ) (hK:0<K) (x:Goods n)
    (hx:∀ i,x i=0 ∨ x i=K) :
    quantity_sum x=(factory_active_count x:ℝ)*K := by
  unfold quantity_sum factory_active_count
  have h (i:Fin (n+1)) : x i=(if 0<x i then K else 0) := by
    rcases hx i with h|h
    · simp [h]
    · simp [h,hK]
  conv_lhs => arg 2; ext i; rw [h i]
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem threshold_factory_supply_exact (n:ℕ) (K F κ:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) :
    factory_total_supply n K F κ (fixed_line_threshold K F κ)=
      {Q|∃ m:ℕ,m≤n+1 ∧ Q=(m:ℝ)*K} := by
  have H := (fixed_line_supply_jump K F κ (fixed_line_threshold K F κ) hK hF hκ).2.2 rfl
  ext Q
  constructor
  · rintro ⟨x,hx,hopt⟩
    have hvec : ∀ i,x i=0 ∨ x i=K := by
      intro i
      have hh := hopt i
      rw [H] at hh
      simpa using hh
    have hc : factory_active_count x≤n+1 := by
      unfold factory_active_count
      simpa using Finset.card_filter_le (Finset.univ:Finset (Fin (n+1))) (fun i=>0<x i)
    exact ⟨factory_active_count x,hc,hx.symm.trans (threshold_factory_vector_sum K hK x hvec)⟩
  · rintro ⟨m,hm,rfl⟩
    let x : Goods n := fun i=>if i.val<m then K else 0
    have hvec : ∀ i,x i=0 ∨ x i=K := by
      intro i
      unfold x
      split <;> simp
    have hc : factory_active_count x=m := by
      unfold factory_active_count
      have he : (Finset.univ.filter fun i:Fin (n+1)=>0<x i) =
          (Finset.univ.filter fun i:Fin (n+1)=>i.val<m) := by
        ext i
        by_cases hi:i.val<m <;> simp [x,hi,hK]
      rw [he,Fin.card_filter_val_lt,min_eq_right hm]
    refine ⟨x,?_,?_⟩
    · rw [threshold_factory_vector_sum K hK x hvec,hc]
    · intro i
      rw [H]
      simpa using hvec i

theorem all_factory_supply_prices (n:ℕ) (K F κ p:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) :
    (p<fixed_line_threshold K F κ→factory_total_supply n K F κ p={0}) ∧
    (fixed_line_threshold K F κ<p→factory_total_supply n K F κ p={(n+1:ℕ)*K}) ∧
    (p=fixed_line_threshold K F κ→factory_total_supply n K F κ p=
      {Q|∃ m:ℕ,m≤n+1 ∧ Q=(m:ℝ)*K}) := by
  refine ⟨?_,?_,?_⟩
  · intro hp
    have H := (fixed_line_supply_jump K F κ p hK hF hκ).1 hp
    ext Q
    constructor
    · rintro ⟨x,hx,ho⟩
      have he:x=0 := by
        funext i
        have hh:=ho i
        rwa [H,mem_singleton_iff] at hh
      subst x
      simpa [quantity_sum] using hx.symm
    · rintro rfl
      refine ⟨0,by simp [quantity_sum],?_⟩
      intro i
      rw [H]
      simp
  · intro hp
    have H := (fixed_line_supply_jump K F κ p hK hF hκ).2.1 hp
    ext Q
    constructor
    · rintro ⟨x,hx,ho⟩
      have he:x=equal_factory_caps K := by
        funext i
        have hh:=ho i
        rw [H,mem_singleton_iff] at hh
        exact hh
      subst x
      simpa [equal_factory_caps_sum] using hx.symm
    · intro hQ
      rw [mem_singleton_iff] at hQ
      subst Q
      refine ⟨equal_factory_caps K,equal_factory_caps_sum K,?_⟩
      intro i
      rw [H]
      simp [equal_factory_caps]
  · rintro rfl
    exact threshold_factory_supply_exact n K F κ hK hF hκ

/-- Math Workspace anchor: h-61c8bc21d6d2838e — many_firms_exact_ceiling. -/
theorem many_firms_exact_ceiling {n:ℕ} (K F κ Q:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ)
    (hQ:Q∈Icc 0 ((n+1:ℕ)*K)) :
    let cap : Goods n:=equal_factory_caps K
    let C:=aggregate_cost (fun _=>fixed_line_cost F κ) cap Q
    let D:=aggregate_cost (fun _=>convexified_line_cost K F κ) cap Q
    C=κ*Q+F*(⌈Q/K⌉₊:ℝ) ∧ D=fixed_line_threshold K F κ*Q ∧
    C-D=F*((⌈Q/K⌉₊:ℝ)-Q/K) ∧ C-D∈Ico 0 F ∧
    (∃ y∈capacity_fiber cap Q, allocation_objective (fun _=>fixed_line_cost F κ) y=C) ∧
    (Q∈factory_total_supply n K F κ (fixed_line_threshold K F κ) ↔
      ∃ m:ℕ,m≤n+1 ∧ Q=(m:ℝ)*K) := by
  dsimp only
  obtain ⟨hy,hval,hC,_,_,_⟩ := many_firms_actual_cost (n:=n) K F κ Q hK hF hκ hQ
  have hD := (many_firms_convexified (n:=n) K F κ Q hK hQ).2
  obtain ⟨hgap,hbound⟩ := many_firms_gap_identity (n:=n) K F κ Q hK hF hκ hQ
  refine ⟨hC,hD,hgap,hbound,⟨filled_factory_plan K Q,hy,hval.trans hC.symm⟩,?_⟩
  rw [threshold_factory_supply_exact n K F κ hK hF hκ]
  rfl


noncomputable def per_factory_gap_arbitrary (K F κ : ℝ) (Q:ℕ→ℝ) (n:ℕ) : ℝ :=
    (aggregate_cost (fun _=>fixed_line_cost F κ) (equal_factory_caps (n:=n) K) (Q n)-
      aggregate_cost (fun _=>convexified_line_cost K F κ) (equal_factory_caps (n:=n) K) (Q n)) /
    (n+1:ℕ)

theorem per_factory_gap_uniform_limit (K F κ : ℝ) (Q:ℕ→ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ)
    (hQ:∀ n,Q n∈Icc 0 ((n+1:ℕ)*K)) :
    (∀ n,per_factory_gap_arbitrary K F κ Q n∈Ico 0 (F/(n+1:ℕ))) ∧
    Tendsto (per_factory_gap_arbitrary K F κ Q) atTop (𝓝 0) := by
  have H (n:ℕ) : per_factory_gap_arbitrary K F κ Q n∈Ico 0 (F/(n+1:ℕ)) := by
    obtain ⟨_,hb⟩ := many_firms_gap_identity (n:=n) K F κ (Q n) hK hF hκ (hQ n)
    unfold per_factory_gap_arbitrary
    exact ⟨div_nonneg hb.1 (by positivity),div_lt_div_of_pos_right hb.2 (by positivity)⟩
  refine ⟨H,?_⟩
  have HT := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) F
  have HT' : Tendsto (fun n:ℕ=>F/(n+1:ℕ)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 HT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT'
    (fun n=>(H n).1) (fun n=>(H n).2.le)

/-- Math Workspace anchor: h-5d41c404687591af — many_factory_exercise_13_3. -/
theorem many_factory_exercise_13_3 :
    aggregate_cost (fun _=>fixed_line_cost 2 2) (equal_factory_caps (n:=2) 4) 9=24 ∧
    aggregate_cost (fun _=>convexified_line_cost 4 2 2) (equal_factory_caps (n:=2) 4) 9=45/2 ∧
    aggregate_cost (fun _=>fixed_line_cost 2 2) (equal_factory_caps (n:=2) 4) 8=20 ∧
    aggregate_cost (fun _=>convexified_line_cost 4 2 2) (equal_factory_caps (n:=2) 4) 8=20 ∧
    factory_total_supply 2 4 2 2 (5/2)={0,4,8,12} ∧
    (8:ℝ)∈factory_total_supply 2 4 2 2 (5/2) ∧
    (9:ℝ)∉factory_total_supply 2 4 2 2 (5/2) := by
  have H9 := many_firms_exact_ceiling (n:=2) 4 2 2 9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have H8 := many_firms_exact_ceiling (n:=2) 4 2 2 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hTh : fixed_line_threshold 4 2 2=5/2 := by norm_num [fixed_line_threshold]
  have hset := threshold_factory_supply_exact 2 4 2 2
    (by norm_num) (by norm_num) (by norm_num)
  rw [hTh] at hset
  have hSet : factory_total_supply 2 4 2 2 (5/2)={0,4,8,12} := by
    rw [hset]
    ext Q
    constructor
    · rintro ⟨m,hm,rfl⟩
      interval_cases m <;> norm_num
    · intro h
      have hh : Q=0 ∨ Q=4 ∨ Q=8 ∨ Q=12 := by simpa using h
      rcases hh with rfl|rfl|rfl|rfl
      · exact ⟨0,by norm_num,by norm_num⟩
      · exact ⟨1,by norm_num,by norm_num⟩
      · exact ⟨2,by norm_num,by norm_num⟩
      · exact ⟨3,by norm_num,by norm_num⟩
  refine ⟨?_,?_,?_,?_,hSet,?_,?_⟩
  · have h9ceil : ⌈(9:ℝ)/4⌉₊=3 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by norm_num)
      · exact Nat.succ_le_iff.mpr (Nat.lt_ceil.mpr (by norm_num : (2:ℝ)<9/4))
    rw [H9.1,h9ceil]
    norm_num
  · rw [H9.2.1,hTh]; norm_num
  · have h8ceil : ⌈(8:ℝ)/4⌉₊=2 := by norm_num
    rw [H8.1,h8ceil]
    norm_num
  · rw [H8.2.1,hTh]; norm_num
  · rw [hSet]; norm_num
  · rw [hSet]; norm_num

theorem factory_three_example_witness :
    (![4,4,1] : Goods 2)∈capacity_fiber (equal_factory_caps 4) 9 ∧
    allocation_objective (fun _=>fixed_line_cost 2 2) (![4,4,1] : Goods 2)=24 ∧
    (![4,4,0] : Goods 2)∈capacity_fiber (equal_factory_caps 4) 8 ∧
    allocation_objective (fun _=>fixed_line_cost 2 2) (![4,4,0] : Goods 2)=20 ∧
    aggregate_cost (fun _=>fixed_line_cost 2 2) (equal_factory_caps (n:=2) 4) 9-
      aggregate_cost (fun _=>convexified_line_cost 4 2 2) (equal_factory_caps (n:=2) 4) 9=3/2 ∧
    aggregate_cost (fun _=>fixed_line_cost 2 2) (equal_factory_caps (n:=2) 4) 8-
      aggregate_cost (fun _=>convexified_line_cost 4 2 2) (equal_factory_caps (n:=2) 4) 8=0 := by
  have h9 : (![4,4,1] : Goods 2) 2=1 := rfl
  have h8 : (![4,4,0] : Goods 2) 2=0 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [equal_factory_caps]
    · change quantity_sum (![4,4,1] : Goods 2)=9
      unfold quantity_sum
      rw [Fin.sum_univ_three]
      norm_num [h9,h8]
  · unfold allocation_objective
    rw [Fin.sum_univ_three]
    norm_num [fixed_line_cost,h9,h8]
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [equal_factory_caps]
    · change quantity_sum (![4,4,0] : Goods 2)=8
      unfold quantity_sum
      rw [Fin.sum_univ_three]
      norm_num [h9,h8]
  · unfold allocation_objective
    rw [Fin.sum_univ_three]
    norm_num [fixed_line_cost,h9,h8]
  · rw [many_factory_exercise_13_3.1,many_factory_exercise_13_3.2.1]
    norm_num
  · rw [many_factory_exercise_13_3.2.2.1,many_factory_exercise_13_3.2.2.2.1]
    norm_num

theorem repeated_factory_quantity_mem (n:ℕ) (K q:ℝ) (h:q∈Ioo 0 K) :
    (n+1:ℕ)*q∈Icc 0 ((n+1:ℕ)*K) := by
  refine ⟨mul_nonneg (by positivity) h.1.le,?_⟩
  exact mul_le_mul_of_nonneg_left h.2.le (by positivity)

noncomputable def per_factory_convexification_gap (K F κ q:ℝ) (n:ℕ) : ℝ :=
    (aggregate_cost (fun _=>fixed_line_cost F κ) (equal_factory_caps (n:=n) K) ((n+1:ℕ)*q)-
      aggregate_cost (fun _=>convexified_line_cost K F κ) (equal_factory_caps (n:=n) K) ((n+1:ℕ)*q)) /
    (n+1:ℕ)

theorem per_factory_gap_bound (K F κ q:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) (hq:q∈Ioo 0 K) (n:ℕ) :
    per_factory_convexification_gap K F κ q n =
      F*((⌈((n+1:ℕ)*q)/K⌉₊:ℝ)-((n+1:ℕ)*q)/K)/(n+1:ℕ) ∧
    per_factory_convexification_gap K F κ q n∈Ico 0 (F/(n+1:ℕ)) := by
  obtain ⟨he,hb⟩ := many_firms_gap_identity (n:=n) K F κ ((n+1:ℕ)*q) hK hF hκ
    (repeated_factory_quantity_mem n K q hq)
  unfold per_factory_convexification_gap
  refine ⟨by rw [he],div_nonneg hb.1 (by positivity),?_⟩
  exact div_lt_div_of_pos_right hb.2 (by positivity)

theorem irrational_quantity_not_supplied (K F κ q:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ)
    (hq:q∈Ioo 0 K) (hirr:Irrational (q/K)) (n:ℕ) (p:ℝ) :
    (n+1:ℕ)*q∉factory_total_supply n K F κ p := by
  have hn : 0<((n+1:ℕ):ℝ) := by positivity
  have hq0 : 0<(n+1:ℕ)*q := mul_pos hn hq.1
  have hqK : (n+1:ℕ)*q<(n+1:ℕ)*K := mul_lt_mul_of_pos_left hq.2 hn
  obtain ⟨hl,hu,he⟩ := all_factory_supply_prices n K F κ p hK hF hκ
  rcases lt_trichotomy p (fixed_line_threshold K F κ) with h|h|h
  · rw [hl h,mem_singleton_iff]
    exact hq0.ne'
  · rw [he h]
    rintro ⟨m,_,hm⟩
    have hh : (n+1:ℕ)*(q/K)=(m:ℝ) := by
      rw [←mul_div_assoc,hm,mul_div_cancel_right₀ _ hK.ne']
    have H := (irrational_natCast_mul_iff (n:=n+1) (x:=q/K)).mpr ⟨by omega,hirr⟩
    exact H.ne_nat m hh
  · rw [hu h,mem_singleton_iff]
    exact hqK.ne

theorem per_factory_gap_tendsto_zero (K F κ q:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) (hq:q∈Ioo 0 K) :
    Tendsto (per_factory_convexification_gap K F κ q) atTop (𝓝 0) := by
  have H := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) F
  have HH : Tendsto (fun n:ℕ=>F/(n+1:ℕ)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HH ?_ ?_
  · intro n
    exact (per_factory_gap_bound K F κ q hK hF hκ hq n).2.1
  · intro n
    exact (per_factory_gap_bound K F κ q hK hF hκ hq n).2.2.le

/-- Math Workspace anchor: h-6a433221881e3852 — many_factory_exercise_13_5. -/
theorem many_factory_exercise_13_5 (K F κ q:ℝ) (hK:0<K) (hF:0<F) (hκ:0≤κ) (hq:q∈Ioo 0 K) :
    (∀ n:ℕ,per_factory_convexification_gap K F κ q n =
      F*((⌈((n+1:ℕ)*q)/K⌉₊:ℝ)-((n+1:ℕ)*q)/K)/(n+1:ℕ) ∧
      per_factory_convexification_gap K F κ q n∈Ico 0 (F/(n+1:ℕ))) ∧
    Tendsto (per_factory_convexification_gap K F κ q) atTop (𝓝 0) ∧
    (Irrational (q/K)→∀ n:ℕ,∀ p:ℝ,(n+1:ℕ)*q∉factory_total_supply n K F κ p) := by
  exact ⟨per_factory_gap_bound K F κ q hK hF hκ hq,
    per_factory_gap_tendsto_zero K F κ q hK hF hκ hq,
    fun hi=>irrational_quantity_not_supplied K F κ q hK hF hκ hq hi⟩

end MathLibrary.MathematicalEconomics
