import MathLibrary.MathematicalEconomics.WelfareTransfers
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

theorem line_utility_derivative {n : ℕ} (U : Goods n→ℝ) (x v : Goods n)
    (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (fun t : ℝ=>U (x+t • v)) (fderiv ℝ U x v) 0 := by
  have hf : HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt U (fderiv ℝ U x) (x+(0:ℝ) • v) := by simpa using hU.hasFDerivAt
  exact hd.comp_hasDerivAt 0 hf

theorem support_direction_stationary {n : ℕ} (U : Goods n→ℝ) (p x v : Goods n)
    (hx : positive_prices x) (hU : DifferentiableAt ℝ U x)
    (hs : supported_bundle U p (finite_spend p x) x) (hv : finite_spend p v=0) :
    fderiv ℝ U x v=0 := by
  have hc : Continuous (fun t : ℝ=>x+t • v) := by fun_prop
  have hO := (positive_orthant_open n).preimage hc
  have hmem : (0:ℝ)∈(fun t : ℝ=>x+t • v) ⁻¹' {z : Goods n | positive_prices z} := by
    simpa using hx
  have hN := hO.mem_nhds hmem
  have hmax : IsLocalMax (fun t : ℝ=>U (x+t • v)) 0 := by
    apply eventually_of_mem hN
    intro t ht
    have hpos : positive_prices (x+t • v) := ht
    have hcost : finite_spend p (x+t • v)=finite_spend p x := by
      rw [finite_spend_xadd,finite_spend_xscale,hv,mul_zero,add_zero]
    simpa using hs.2 (x+t • v) ⟨fun j=>(hpos j).le,hcost.le⟩
  exact hmax.hasDerivAt_eq_zero (line_utility_derivative U x v hU)

theorem supported_gradient_parallel {n : ℕ} (U : Goods n→ℝ) (p x : Goods n)
    (hx : positive_prices x) (hp : positive_prices p) (hU : DifferentiableAt ℝ U x)
    (hgrad : ∀ j,0<fderiv ℝ U x (Pi.single j 1))
    (hs : supported_bundle U p (finite_spend p x) x) :
    ∃ lam : ℝ,0<lam ∧ ∀ j,fderiv ℝ U x (Pi.single j 1)=lam*p j := by
  let d := fderiv ℝ U x
  let lam := d (Pi.single 0 1)/p 0
  have hlam : 0<lam := div_pos (hgrad 0) (hp 0)
  refine ⟨lam,hlam,?_⟩
  intro j
  let v : Goods n := (Pi.single j 1 : Goods n)-(p j/p 0) • (Pi.single 0 1 : Goods n)
  have hv : finite_spend p v=0 := by
    rw [show v=(Pi.single j 1 : Goods n)-(p j/p 0) • (Pi.single 0 1 : Goods n) from rfl,finite_spend_xsub,finite_spend_xscale,price_spend_single,price_spend_single]
    field_simp [(hp 0).ne']
    ring
  have H : d v=0 := support_direction_stationary U p x v hx hU hs hv
  rw [show v=(Pi.single j 1 : Goods n)-(p j/p 0) • (Pi.single 0 1 : Goods n) from rfl,map_sub,d.map_smul] at H
  change d (Pi.single j 1)-p j/p 0*d (Pi.single 0 1)=0 at H
  dsimp [lam]
  field_simp [(hp 0).ne'] at H ⊢
  linarith

theorem concave_true_gradient_upper_support {n : ℕ} (U : Goods n→ℝ) (x y : Goods n)
    (hx : 0≤x) (hy : 0≤y) (hU : DifferentiableAt ℝ U x)
    (hC : ConcaveOn ℝ (Ici 0) U) :
    U y-U x≤fderiv ℝ U x (y-x) := by
  let v := y-x
  let μ : Filter ℝ := 𝓝[>] (0:ℝ)
  letI : μ.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hd := line_utility_derivative U x v hU
  have ht : Tendsto (fun t:ℝ=>t⁻¹*(U (x+t • v)-U x)) μ (𝓝 (fderiv ℝ U x v)) := by
    simpa using hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in μ,0<t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t in μ,t<1 := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  refine (hpos.and hlt).mono fun t ⟨ht0,ht1⟩=>?_
  have H := (hC.2 hx hy) (a:=1-t) (b:=t) (by linarith) ht0.le (by ring)
  have E : (1-t) • x+t • y=x+t • v := by
    dsimp [v]
    module
  rw [E] at H
  change (1-t)*U x+t*U y≤U (x+t • v) at H
  have H' : U y-U x≤(U (x+t • v)-U x)/t := (le_div_iff₀ ht0).mpr (by linarith)
  simpa [div_eq_mul_inv,mul_comm] using H'

theorem supported_gradient_sufficient {n : ℕ} (U : Goods n→ℝ) (p x : Goods n)
    (hx : 0≤x) (hU : DifferentiableAt ℝ U x)
    (hC : ConcaveOn ℝ (Ici 0) U) (m lam : ℝ) (hlam : 0<lam)
    (hgrad : ∀ j,fderiv ℝ U x (Pi.single j 1)=lam*p j)
    (hbudget : finite_spend p x=m) :
    supported_bundle U p m x := by
  refine ⟨⟨hx,hbudget.le⟩,?_⟩
  intro y hy
  have H := concave_true_gradient_upper_support U x y hx hy.1 hU hC
  have hd := finite_dual_spend (fderiv ℝ U x) (y-x)
  have hsp : finite_spend (fun j=>fderiv ℝ U x (Pi.single j 1)) (y-x)=
      lam*finite_spend p (y-x) := by
    have E : (fun j=>fderiv ℝ U x (Pi.single j 1))=lam • p := funext hgrad
    rw [E,finite_spend_pscale]
  rw [hd,hsp,finite_spend_xsub,hbudget] at H
  exact sub_nonpos.mp (H.trans (mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hy.2)))

/-- Math Workspace anchor: h-2aa825ad4bbfd21d 练习9.3. -/
theorem welfare_exercise_9_3 {n : ℕ} (U : Goods n→ℝ) (p x : Goods n)
    (hx : positive_prices x) (hp : positive_prices p) (hU : DifferentiableAt ℝ U x)
    (hgrad : ∀ j,0<fderiv ℝ U x (Pi.single j 1)) :
    (supported_bundle U p (finite_spend p x) x →
      ∃ lam : ℝ,0<lam ∧ ∀ j,fderiv ℝ U x (Pi.single j 1)=lam*p j) ∧
    (ConcaveOn ℝ (Ici 0) U → ∀ m lam : ℝ,0<lam →
      (∀ j,fderiv ℝ U x (Pi.single j 1)=lam*p j) →
      finite_spend p x=m → supported_bundle U p m x) :=
  ⟨supported_gradient_parallel U p x hx hp hU hgrad,
    fun hC=>supported_gradient_sufficient U p x (fun j=>(hx j).le) hU hC⟩


def weighted_welfare {n k : ℕ} (a : Fin (k+1)→ℝ)
    (U : Fin (k+1)→Goods n→ℝ) (x : Fin (k+1)→Goods n) : ℝ :=
  ∑ i,a i*U i (x i)

def weighted_welfare_maximizer {n k : ℕ} (a : Fin (k+1)→ℝ)
    (U : Fin (k+1)→Goods n→ℝ) (Ω : Goods n) (x : Fin (k+1)→Goods n) : Prop :=
  feasible_allocation Ω x ∧
    ∀ y,feasible_allocation Ω y → weighted_welfare a U y≤weighted_welfare a U x

theorem positive_weight_welfare_efficiency {n k : ℕ} (a : Fin (k+1)→ℝ)
    (U : Fin (k+1)→Goods n→ℝ) (Ω : Goods n) (x : Fin (k+1)→Goods n)
    (ha : ∀ i,0<a i) (hx : weighted_welfare_maximizer a U Ω x) :
    pareto_efficient U Ω x := by
  refine ⟨hx.1,?_⟩
  rintro ⟨y,hy,hweak,i,hstrict⟩
  have H : weighted_welfare a U x < weighted_welfare a U y :=
    Finset.sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_left (hweak j) (ha j).le)
      ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left hstrict (ha i)⟩
  exact (not_lt_of_ge (hx.2 y hy)) H

theorem total_sub_allocation {n k : ℕ} (x y : Fin (k+1)→Goods n) :
    total_goods (x-y)=total_goods x-total_goods y := Finset.sum_sub_distrib x y

theorem zero_weight_no_goods {n k : ℕ} (a : Fin (k+1)→ℝ)
    (U : Fin (k+1)→Goods n→ℝ) (Ω : Goods n) (x : Fin (k+1)→Goods n)
    (ha : ∃ j,0<a j) (hm : ∀ j,strict_goods_mono (U j))
    (hx : weighted_welfare_maximizer a U Ω x) (i : Fin (k+1)) (hi : a i=0) :
    x i=0 := by
  obtain ⟨j,hj⟩ := ha
  have hji : j≠i := by intro h; rw [h,hi] at hj; exact lt_irrefl _ hj
  by_contra hn
  let y := x+Pi.single j (x i)-Pi.single i (x i)
  have hyi : y i=0 := by simp [y,Pi.single_eq_of_ne (Ne.symm hji)]
  have hyj : y j=x j+x i := by simp [y,Pi.single_eq_of_ne hji]
  have hother (l : Fin (k+1)) (hli : l≠i) (hlj : l≠j) : y l=x l := by
    simp [y,Pi.single_eq_of_ne hli,Pi.single_eq_of_ne hlj]
  have hy : feasible_allocation Ω y := by
    refine ⟨?_,?_⟩
    · intro l
      by_cases hli : l=i
      · subst l; rw [hyi]
      · by_cases hlj : l=j
        · subst l; rw [hyj]; exact add_nonneg (hx.1.1 j) (hx.1.1 i)
        · rw [hother l hli hlj]; exact hx.1.1 l
    · rw [show y=x+Pi.single j (x i)-Pi.single i (x i) from rfl,total_sub_allocation,total_add_allocation,
        total_single_consumer,total_single_consumer,hx.1.2,add_sub_cancel_right]
  have hle : x j≤y j := by rw [hyj]; exact le_add_of_nonneg_right (hx.1.1 i)
  have hne : x j≠y j := by
    intro h
    rw [hyj] at h
    have E : x j+0=x j+x i := by simpa using h
    exact hn (add_left_cancel E).symm
  have hstrict := hm j (x j) (y j) (hx.1.1 j) hle hne
  have H : weighted_welfare a U x<weighted_welfare a U y := by
    apply Finset.sum_lt_sum
    · intro l _
      by_cases hli : l=i
      · subst l; simp [hi]
      · by_cases hlj : l=j
        · subst l; exact mul_le_mul_of_nonneg_left hstrict.le hj.le
        · rw [hother l hli hlj]
    · exact ⟨j,Finset.mem_univ j,mul_lt_mul_of_pos_left hstrict hj⟩
  exact not_lt_of_ge (hx.2 y hy) H

theorem nonnegative_weight_welfare_efficiency {n k : ℕ} (a : Fin (k+1)→ℝ)
    (U : Fin (k+1)→Goods n→ℝ) (Ω : Goods n) (x : Fin (k+1)→Goods n)
    (ha : ∀ i,0≤a i) (hapos : ∃ i,0<a i) (hm : ∀ i,strict_goods_mono (U i))
    (hx : weighted_welfare_maximizer a U Ω x) :
    pareto_efficient U Ω x := by
  refine ⟨hx.1,?_⟩
  rintro ⟨y,hy,hweak,i,hi⟩
  have Hle : weighted_welfare a U x≤weighted_welfare a U y :=
    Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hweak j) (ha j))
  have Heq := le_antisymm (hx.2 y hy) Hle
  have hyMax : weighted_welfare_maximizer a U Ω y := ⟨hy,fun z hz=>Heq ▸ hx.2 z hz⟩
  rcases eq_or_lt_of_le (ha i) with h|h
  · have hzero : a i=0 := h.symm
    have hx0 := zero_weight_no_goods a U Ω x hapos hm hx i hzero
    have hy0 := zero_weight_no_goods a U Ω y hapos hm hyMax i hzero
    rw [hx0,hy0] at hi
    exact lt_irrefl _ hi
  · have H : weighted_welfare a U x<weighted_welfare a U y :=
      Finset.sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_left (hweak j) (ha j))
        ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left hi h⟩
    exact (not_lt_of_ge (hx.2 y hy)) H

theorem zero_weight_counterexample :
    let U := two_consumers (fun _ : Goods 0=>0) (fun z=>z 0)
    let a := two_consumers (1:ℝ) 0
    let Ω := one_good 1
    let x := two_consumers (one_good 1) (one_good 0)
    let y := two_consumers (one_good 0) (one_good 1)
    (∀ i,0≤a i) ∧ (∃ i,0<a i) ∧ weighted_welfare_maximizer a U Ω x ∧
    pareto_improvement U Ω x y ∧ ¬pareto_efficient U Ω x := by
  dsimp only
  let U := two_consumers (fun _ : Goods 0=>0) (fun z=>z 0)
  let a := two_consumers (1:ℝ) 0
  let Ω := one_good 1
  let x := two_consumers (one_good 1) (one_good 0)
  let y := two_consumers (one_good 0) (one_good 1)
  have ha : ∀ i,0≤a i := by intro i; fin_cases i <;> norm_num [a]
  have hwa (z : Fin 2→Goods 0) : weighted_welfare a U z=0 := by
    unfold weighted_welfare
    rw [Fin.sum_univ_two]
    norm_num [a,U]
  have hx : feasible_allocation Ω x := by
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> norm_num [x,one_good]
    · funext j
      rw [total_goods_coord,Fin.sum_univ_two]
      norm_num [x,Ω,one_good]
  have hy : feasible_allocation Ω y := by
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> norm_num [y,one_good]
    · funext j
      rw [total_goods_coord,Fin.sum_univ_two]
      norm_num [y,Ω,one_good]
  have himp : pareto_improvement U Ω x y := by
    refine ⟨hy,?_,1,?_⟩
    · intro i
      fin_cases i <;> norm_num [U,x,y,one_good]
    · norm_num [U,x,y,one_good]
  refine ⟨ha,⟨0,by norm_num [a]⟩,⟨hx,?_⟩,himp,fun he=>he.2 ⟨y,himp⟩⟩
  intro z _
  rw [hwa,hwa]

/-- Math Workspace anchor: h-ce081fb904ef0757 练习9.4. -/
theorem welfare_exercise_9_4 :
    (∀ {n k : ℕ} (a : Fin (k+1)→ℝ) (U : Fin (k+1)→Goods n→ℝ) (Ω : Goods n)
      (x : Fin (k+1)→Goods n), (∀ i,0<a i) →
      weighted_welfare_maximizer a U Ω x → pareto_efficient U Ω x) ∧
    (∀ {n k : ℕ} (a : Fin (k+1)→ℝ) (U : Fin (k+1)→Goods n→ℝ) (Ω : Goods n)
      (x : Fin (k+1)→Goods n), (∀ i,0≤a i) → (∃ i,0<a i) →
      (∀ i,strict_goods_mono (U i)) → weighted_welfare_maximizer a U Ω x → pareto_efficient U Ω x) ∧
    let U := two_consumers (fun _ : Goods 0=>0) (fun z=>z 0)
    let a := two_consumers (1:ℝ) 0
    let Ω := one_good 1
    let x := two_consumers (one_good 1) (one_good 0)
    let y := two_consumers (one_good 0) (one_good 1)
    (∀ i,0≤a i) ∧ (∃ i,0<a i) ∧ weighted_welfare_maximizer a U Ω x ∧
    pareto_improvement U Ω x y ∧ ¬pareto_efficient U Ω x :=
  ⟨fun a U Ω x=>positive_weight_welfare_efficiency a U Ω x,
    fun a U Ω x=>nonnegative_weight_welfare_efficiency a U Ω x,zero_weight_counterexample⟩

def nonconcave_utility (x : Goods 1) : ℝ := x 0^2+x 1^2+x 0+x 1

theorem nonconcave_utility_continuous : Continuous nonconcave_utility := by
  unfold nonconcave_utility
  fun_prop

theorem nonconcave_utility_monotone : strict_goods_mono nonconcave_utility := by
  intro x y hx hxy hn
  have h0 : x 0≤y 0 := hxy 0
  have h1 : x 1≤y 1 := hxy 1
  have hx0 : 0≤x 0 := hx 0
  have hx1 : 0≤x 1 := hx 1
  have H0 : x 0^2≤y 0^2 := pow_le_pow_left₀ hx0 h0 2
  have H1 : x 1^2≤y 1^2 := pow_le_pow_left₀ hx1 h1 2
  have he : x 0<y 0 ∨ x 1<y 1 := by
    by_contra h
    push Not at h
    exact hn (by funext j; fin_cases j; exact le_antisymm h0 h.1; exact le_antisymm h1 h.2)
  unfold nonconcave_utility
  rcases he with he|he <;> linarith

theorem nonconcave_utility_not_concave :
    ¬ConcaveOn ℝ (Ici 0) nonconcave_utility := by
  intro h
  let x := two_goods 0 0
  let y := two_goods 2 2
  have hx : x∈Ici (0:Goods 1) := two_goods_nonnegative _ _ (by norm_num) (by norm_num)
  have hy : y∈Ici (0:Goods 1) := two_goods_nonnegative _ _ (by norm_num) (by norm_num)
  have H := (h.2 hx hy) (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  change (1/2:ℝ)*nonconcave_utility x+(1/2)*nonconcave_utility y≤
    nonconcave_utility ((1/2:ℝ) • x+(1/2:ℝ) • y) at H
  norm_num [nonconcave_utility,x,y] at H

theorem nonconcave_no_support (p : Goods 1) (hp : 0≤p) (hn : p≠0) :
    ¬supported_bundle nonconcave_utility p (finite_spend p (two_goods 1 1)) (two_goods 1 1) := by
  intro hs
  let x := two_goods 1 1
  have hsum : 0<p 0+p 1 := by
    obtain ⟨j,hj⟩ := nonzero_nonnegative_price_coord p hp hn
    fin_cases j
    · exact add_pos_of_pos_of_nonneg hj (hp 1)
    · exact add_pos_of_nonneg_of_pos (hp 0) hj
  let e := 1/(2*(p 0+p 1))
  have he : 0<e := by positivity
  have hbound (j : Fin 2) : e*p j≤1/2 := by
    have hpos : 0<2*(p 0+p 1) := by positivity
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).mpr
    fin_cases j
    · change (1:ℝ)*p 0≤(1/2)*(2*(p 0+p 1))
      calc
        (1:ℝ)*p 0=p 0 := one_mul _
        _≤p 0+p 1 := le_add_of_nonneg_right (hp 1)
        _=_ := by ring
    · change (1:ℝ)*p 1≤(1/2)*(2*(p 0+p 1))
      calc
        (1:ℝ)*p 1=p 1 := one_mul _
        _≤p 0+p 1 := le_add_of_nonneg_left (hp 0)
        _=_ := by ring
  let v := two_goods (p 1) (-p 0)
  let y := x+e • v
  let z := x-e • v
  have hy : 0≤y := by
    intro j
    fin_cases j
    · change 0<=(1:ℝ)+e*p 1
      exact add_nonneg zero_le_one (mul_nonneg he.le (hp 1))
    · change 0<=(1:ℝ)+e*(-p 0)
      linarith [hbound 0]
  have hz : 0≤z := by
    intro j
    fin_cases j
    · change 0<=(1:ℝ)-e*p 1
      linarith [hbound 1]
    · change 0<=(1:ℝ)-e*(-p 0)
      nlinarith [mul_nonneg he.le (hp 0)]
  have hv : finite_spend p v=0 := by simp [v,two_goods_spend]; ring
  have hyC : finite_spend p y=finite_spend p x := by rw [show y=x+e • v from rfl,finite_spend_xadd,finite_spend_xscale,hv,mul_zero,add_zero]
  have hzC : finite_spend p z=finite_spend p x := by rw [show z=x-e • v from rfl,finite_spend_xsub,finite_spend_xscale,hv,mul_zero,sub_zero]
  have hys := hs.2 y ⟨hy,hyC.le⟩
  have hzs := hs.2 z ⟨hz,hzC.le⟩
  have H : (nonconcave_utility y+nonconcave_utility z)/2-nonconcave_utility x=e^2*(p 0^2+p 1^2) := by
    simp [nonconcave_utility,x,y,z,v]
    ring
  have hsquares : 0<p 0^2+p 1^2 := by
    by_contra h
    have h0 : p 0=0 := by nlinarith [sq_nonneg (p 1)]
    have h1 : p 1=0 := by nlinarith [sq_nonneg (p 0)]
    linarith
  have hpos : 0<e^2*(p 0^2+p 1^2) := mul_pos (by positivity) hsquares
  change nonconcave_utility y≤nonconcave_utility x at hys
  change nonconcave_utility z≤nonconcave_utility x at hzs
  linarith

/-- Math Workspace anchor: h-4bdb368ae6b35e4d 练习9.5. -/
theorem welfare_exercise_9_5 :
    let U := fun _ : Fin 1=>nonconcave_utility
    let w := fun _ : Fin 1=>two_goods 1 1
    (∀ x : Fin 1→Goods 1,feasible_allocation (total_goods w) x ↔ x=w) ∧
    pareto_efficient U (total_goods w) w ∧
    (∀ p:Goods 1,0≤p → p≠0 → ¬exchange_equilibrium U w p w) ∧
    Continuous nonconcave_utility ∧ strict_goods_mono nonconcave_utility ∧
    positive_prices (w 0) ∧ ¬ConcaveOn ℝ (Ici 0) nonconcave_utility := by
  dsimp only
  let w := fun _ : Fin 1=>two_goods 1 1
  let U := fun _ : Fin 1=>nonconcave_utility
  have hW : feasible_allocation (total_goods w) w :=
    ⟨fun _=>two_goods_nonnegative 1 1 (by norm_num) (by norm_num),rfl⟩
  have huniq (x : Fin 1→Goods 1) : feasible_allocation (total_goods w) x ↔ x=w := by
    constructor
    · intro h
      have H := h.2
      simp [total_goods] at H
      funext i
      fin_cases i
      exact H
    · intro h
      rw [h]
      exact hW
  refine ⟨huniq,⟨hW,?_⟩,?_,nonconcave_utility_continuous,nonconcave_utility_monotone,
    two_goods_positive 1 1 (by norm_num) (by norm_num),nonconcave_utility_not_concave⟩
  · rintro ⟨y,hy,_,i,hi⟩
    rw [(huniq y).mp hy] at hi
    exact lt_irrefl _ hi
  · intro p hp hn he
    exact nonconcave_no_support p hp hn (he.2.2.1 0)

end MathLibrary.MathematicalEconomics
