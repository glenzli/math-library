import MathLibrary.MathematicalEconomics.FiniteConsumerDuality

open Set Filter Topology BigOperators Asymptotics
namespace MathLibrary.MathematicalEconomics

noncomputable def hicks_choice {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ) : Goods n := by
  classical
  exact if h : (Hicks U p u).Nonempty then Classical.choose h else 0

theorem hicks_choice_mem {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (hu : (finite_target U u).Nonempty) : hicks_choice U p u∈Hicks U p u := by
  classical
  unfold hicks_choice
  rw [dif_pos (Hicks_exists U p u hp hU hu).1]
  exact Classical.choose_spec (Hicks_exists U p u hp hU hu).1

theorem hicks_choice_unique {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty)
    (hQ : strictly_quasiconcave U) :
    Hicks U p u={hicks_choice U p u} := by
  obtain ⟨x,hx⟩ := ((finite_consumer_duality U p 0 u hp le_rfl hU hmono h₀ hu).2.2.2.2.2.2.2.2.2.2 hQ).2
  have hm := hicks_choice_mem U p u hp hU hu
  rw [hx,mem_singleton_iff] at hm
  rw [hm,hx]

theorem hicks_choice_minimum {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (z : Goods n) (hz : z∈finite_target U u) :
    finite_spend p (hicks_choice U p u)≤finite_spend p z := by
  rw [(hicks_choice_mem U p u hp hU hu).2]
  exact (Hicks_exists U p u hp hU hu).2.2 ⟨z,hz,rfl⟩

theorem finite_spend_joint_continuous {n : ℕ} :
    Continuous (fun z : Goods n × Goods n=>finite_spend z.1 z.2) := by
  unfold finite_spend
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

theorem finite_spend_tendsto {n : ℕ} {α : Type*} {l : Filter α}
    {p x : α→Goods n} {q y : Goods n}
    (hp : Tendsto p l (𝓝 q)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun t=>finite_spend (p t) (x t)) l (𝓝 (finite_spend q y)) :=
  (finite_spend_joint_continuous.continuousAt.tendsto).comp (hp.prodMk_nhds hx)

theorem target_push {n : ℕ} (U : Goods n→ℝ)
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (u : ℝ) (x : Goods n) (hx : x∈finite_target U u) (ε : ℝ) (hε : 0<ε) :
    0≤x+(fun _=>ε) ∧ u<U (x+(fun _=>ε)) := by
  have hle : x≤x+(fun _=>ε) := by intro i; change x i≤x i+ε; linarith
  have hne : x≠x+(fun _=>ε) := by
    intro e
    have hh := congrFun e (0:Fin (n+1))
    change x 0=x 0+ε at hh
    linarith
  exact ⟨hx.1.trans hle,hx.2.trans_lt (hmono x _ hx.1 hle hne)⟩

theorem hicks_joint_tendsto {n : ℕ} {α : Type*} {l : Filter α}
    (U : Goods n→ℝ) {p : α→Goods n} {u : α→ℝ} {q : Goods n} {v : ℝ}
    (hq : positive_prices q) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤v) (hv : (finite_target U v).Nonempty) (hQ : strictly_quasiconcave U)
    (hp : Tendsto p l (𝓝 q)) (hu : Tendsto u l (𝓝 v))
    (hdom : ∀ᶠ t in l, positive_prices (p t) ∧ (finite_target U (u t)).Nonempty) :
    Tendsto (fun t=>hicks_choice U (p t) (u t)) l (𝓝 (hicks_choice U q v)) := by
  let x := hicks_choice U q v
  let z : Goods n := x+(fun _=>1)
  let f : α→Goods n := fun t=>hicks_choice U (p t) (u t)
  have hx := hicks_choice_mem U q v hq hU hv
  have hz := target_push U hmono v x hx.1 1 (by norm_num)
  let C := finite_spend q z+1
  have hc : 0<C := by dsimp [C]; linarith [finite_spend_nonnegative q z hq hz.1]
  have price_bound : ∀ᶠ t in l, ∀ i, q i/2≤p t i := eventually_all.mpr (fun i=>
    ((tendsto_pi_nhds.mp hp) i).eventually_const_le (by linarith [hq i]))
  have hb : ∀ᶠ t in l, f t∈Icc (0:Goods n) (fun i=>C/(q i/2)) := by
    have hu' : ∀ᶠ t in l, u t<U z := hu.eventually_lt_const hz.2
    have hp' : ∀ᶠ t in l, finite_spend (p t) z≤C :=
      (finite_spend_tendsto hp tendsto_const_nhds).eventually_le_const (by dsimp [C]; linarith)
    filter_upwards [hdom,price_bound,hu',hp'] with t ht hlow hutil hcost
    have hf := hicks_choice_mem U (p t) (u t) ht.1 hU ht.2
    have hmin := hicks_choice_minimum U (p t) (u t) ht.1 hU ht.2 z ⟨hz.1,hutil.le⟩
    refine ⟨hf.1.1,?_⟩
    intro i
    have H : p t i*f t i≤finite_spend (p t) (f t) :=
      Finset.single_le_sum (fun j _=>mul_nonneg (ht.1 j).le (hf.1.1 j)) (Finset.mem_univ i)
    apply (le_div_iff₀ (show 0<q i/2 by linarith [hq i])).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hlow i) (hf.1.1 i)).trans (H.trans (hmin.trans hcost))
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb
  intro y hy hcl
  obtain ⟨F,hFl,hFy⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hFdom := hdom.filter_mono hFl
  have hfnonneg : ∀ᶠ t in (F:Filter α), f t∈Ici 0 :=
    hFdom.mono fun t ht=>(hicks_choice_mem U (p t) (u t) ht.1 hU ht.2).1.1
  have hFU : Tendsto (fun t=>U (f t)) (F:Filter α) (𝓝 (U y)) :=
    (hU y hy.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hFy,hfnonneg⟩)
  have hygoal : y∈finite_target U v :=
    ⟨hy.1,le_of_tendsto_of_tendsto (hu.mono_left hFl) hFU
      (hFdom.mono fun t ht=>(hicks_choice_mem U (p t) (u t) ht.1 hU ht.2).1.2)⟩
  have hFyCost := finite_spend_tendsto (hp.mono_left hFl) hFy
  have ybound : finite_spend q y≤finite_spend q x := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let S := finite_spend q (fun _=>1)
    have hS : 0≤S := finite_spend_nonnegative q _ hq (fun _=>by norm_num)
    let ε := δ/(S+1)
    have he : 0<ε := div_pos hδ (by linarith)
    let x' := x+(fun _=>ε)
    have hpush := target_push U hmono v x hx.1 ε he
    have hgoal : ∀ᶠ t in (F:Filter α), u t<U x' := (hu.mono_left hFl).eventually_lt_const hpush.2
    have hle : finite_spend q y≤finite_spend q x' :=
      le_of_tendsto_of_tendsto hFyCost (finite_spend_tendsto (hp.mono_left hFl) tendsto_const_nhds)
        ((hFdom.and hgoal).mono fun t ⟨ht,hg⟩=>hicks_choice_minimum U (p t) (u t) ht.1 hU ht.2 x' ⟨hpush.1,hg.le⟩)
    have hcost : finite_spend q x'=finite_spend q x+ε*S := by
      change finite_spend q (x+(fun _=>ε))=_
      rw [finite_spend_xadd]
      congr 1
      have heq : (fun _ : Fin (n+1)=>ε) = ε • (fun _ : Fin (n+1)=>(1:ℝ)) := by ext i; simp
      rw [heq,finite_spend_xscale]
    have hsmall : ε*S≤δ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (show 0<S+1 by linarith)).mpr (by nlinarith)
    linarith
  have hlow := hicks_choice_minimum U q v hq hU hv y hygoal
  have hY : y∈Hicks U q v := ⟨hygoal,(le_antisymm ybound hlow).trans hx.2⟩
  rw [hicks_choice_unique U q v hq hU hmono h₀ hv hQ,mem_singleton_iff] at hY
  exact hY

theorem hicks_price_continuous {n : ℕ} (U : Goods n→ℝ) (u : ℝ)
    (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) (hQ : strictly_quasiconcave U) :
    ∀ p : Goods n, positive_prices p → ContinuousAt (fun q=>hicks_choice U q u) p := by
  intro p hp
  apply hicks_joint_tendsto U hp hU hmono h₀ hu hQ tendsto_id tendsto_const_nhds
  have H : ∀ᶠ q : Goods n in 𝓝 p, ∀ i, 0<q i :=
    eventually_all.mpr fun i=>((continuous_apply i).continuousAt.tendsto).eventually_const_lt (hp i)
  exact H.mono fun q hq=>⟨hq,hu⟩

noncomputable def spend_linear {n : ℕ} (h : Goods n) : Goods n →L[ℝ] ℝ :=
  ∑ i, (h i) • (ContinuousLinearMap.proj i)

@[simp] theorem spend_linear_apply {n : ℕ} (h v : Goods n) :
    spend_linear h v=finite_spend v h := by
  simp [spend_linear,finite_spend,ContinuousLinearMap.sum_apply,mul_comm]

theorem finite_spend_norm_bound {n : ℕ} (v h : Goods n) :
    ‖finite_spend v h‖≤(n+1:ℝ)*‖v‖*‖h‖ := by
  unfold finite_spend
  calc
    ‖∑ i, v i*h i‖ ≤ ∑ i, ‖v i*h i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n+1), ‖v‖*‖h‖ := Finset.sum_le_sum (fun i _=>by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

theorem shephard_derivative {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (p : Goods n)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) (hQ : strictly_quasiconcave U) :
    HasFDerivAt (fun q=>expenditure_value U q u) (spend_linear (hicks_choice U p u)) p := by
  apply HasFDerivAt.of_isLittleO
  apply isLittleO_iff.mpr
  intro c hc
  have hd : 0<c/(n+1:ℝ) := div_pos hc (by positivity)
  have hh := hicks_price_continuous U u hU hmono h₀ hu hQ p hp
  have hnear : ∀ᶠ q in 𝓝 p, ‖hicks_choice U q u-hicks_choice U p u‖<c/(n+1:ℝ) := by
    have H := Metric.tendsto_nhds.mp hh.tendsto _ hd
    simpa [dist_eq_norm] using H
  have hpos : ∀ᶠ q : Goods n in 𝓝 p, ∀ i, 0<q i :=
    eventually_all.mpr fun i=>((continuous_apply i).continuousAt.tendsto).eventually_const_lt (hp i)
  filter_upwards [hnear,hpos] with q hclose hq
  have H := Hicks_price_bounds U u p q (hicks_choice U p u) (hicks_choice U q u) hp hq hU hu
    (hicks_choice_mem U p u hp hU hu) (hicks_choice_mem U q u hq hU hu)
  let R := expenditure_value U q u-expenditure_value U p u-finite_spend (q-p) (hicks_choice U p u)
  have hR : R≤0 := by dsimp [R]; linarith [H.2.1]
  have hR' : -R≤ -finite_spend (q-p) (hicks_choice U q u-hicks_choice U p u) := by
    dsimp [R]
    rw [finite_spend_xsub]
    linarith [H.1]
  have hn := finite_spend_norm_bound (q-p) (hicks_choice U q u-hicks_choice U p u)
  have hb : (n+1:ℝ)*‖q-p‖*‖hicks_choice U q u-hicks_choice U p u‖≤c*‖q-p‖ := by
    have h := mul_le_mul_of_nonneg_left hclose.le (show 0≤(n+1:ℝ)*‖q-p‖ by positivity)
    convert h using 1
    field_simp
  rw [spend_linear_apply]
  change ‖R‖≤_
  rw [Real.norm_eq_abs,abs_of_nonpos hR]
  exact hR'.trans ((neg_le_abs _).trans (by rw [←Real.norm_eq_abs]; exact hn.trans hb))

/-- Math Workspace anchor: h-143cea6d3070cbcf Shephard 引理. -/
theorem finite_shephard {n : ℕ} (U : Goods n→ℝ) (u : ℝ)
    (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) (hQ : strictly_quasiconcave U) :
    ContinuousOn (fun p=>hicks_choice U p u) {p | positive_prices p} ∧
    ∀ p : Goods n, positive_prices p → Hicks U p u={hicks_choice U p u} ∧
      HasFDerivAt (fun q=>expenditure_value U q u) (spend_linear (hicks_choice U p u)) p ∧
      (∀ v, fderiv ℝ (fun q=>expenditure_value U q u) p v=finite_spend v (hicks_choice U p u)) := by
  refine ⟨fun p hp=>(hicks_price_continuous U u hU hmono h₀ hu hQ p hp).continuousWithinAt,?_⟩
  intro p hp
  have H := shephard_derivative U u p hp hU hmono h₀ hu hQ
  refine ⟨hicks_choice_unique U p u hp hU hmono h₀ hu hQ,H,?_⟩
  intro v
  rw [H.fderiv,spend_linear_apply]

/-- Math Workspace anchor: h-9cc38ef955247edc 固定价格的目标连续性. -/
theorem hicks_target_continuity_exercise {n : ℕ} (U : Goods n→ℝ) (p : Goods n)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (hQ : strictly_quasiconcave U) :
    ContinuousOn (fun u=>hicks_choice U p u) {u|U 0≤u ∧ (finite_target U u).Nonempty} ∧
    hicks_choice U p (U 0)=0 ∧
    Tendsto (fun u=>hicks_choice U p u) (𝓝[{u|U 0≤u ∧ (finite_target U u).Nonempty}] (U 0)) (𝓝 0) := by
  have H : ContinuousOn (fun u=>hicks_choice U p u) {u|U 0≤u ∧ (finite_target U u).Nonempty} := by
    intro v hv
    apply hicks_joint_tendsto U hp hU hmono hv.1 hv.2 hQ tendsto_const_nhds (tendsto_id.mono_right nhdsWithin_le_nhds)
    have hh : ∀ᶠ t in 𝓝[{u|U 0≤u ∧ (finite_target U u).Nonempty}] v, t∈{u|U 0≤u ∧ (finite_target U u).Nonempty} := self_mem_nhdsWithin
    exact hh.mono fun t ht=>⟨hp,ht.2⟩
  have hR : (finite_target U (U 0)).Nonempty := ⟨0,le_rfl,le_rfl⟩
  have hx := hicks_choice_mem U p (U 0) hp hU hR
  have h := hicks_choice_minimum U p (U 0) hp hU hR 0 ⟨le_rfl,le_rfl⟩
  have hzero : finite_spend p (hicks_choice U p (U 0))=0 := by
    have hh := finite_spend_nonnegative p _ hp hx.1.1
    simpa [finite_spend] using (le_antisymm h (by simpa [finite_spend] using hh))
  have hbase := (finite_spend_zero p _ hp hx.1.1).mp hzero
  refine ⟨H,hbase,?_⟩
  have ht := (H (U 0) ⟨le_rfl,hR⟩).tendsto
  rw [hbase] at ht
  exact ht


noncomputable def sqrt_utility {n : ℕ} (a x : Goods n) : ℝ := ∑ i, a i*Real.sqrt (x i)
noncomputable def sqrt_H {n : ℕ} (a p : Goods n) : ℝ := ∑ i, (a i)^2/p i
noncomputable def sqrt_bundle {n : ℕ} (a p : Goods n) (t : ℝ) : Goods n := fun i=>(t*a i/p i)^2
noncomputable def sqrt_gap {n : ℕ} (a p x : Goods n) (t : ℝ) : ℝ :=
  ∑ i, p i*(Real.sqrt (x i)-t*a i/p i)^2

theorem sqrt_H_positive {n : ℕ} (a p : Goods n) (ha : positive_prices a) (hp : positive_prices p) :
    0<sqrt_H a p := by
  unfold sqrt_H
  have H : 0<(a 0)^2/p 0 := by positivity [ha 0,hp 0]
  exact H.trans_le (Finset.single_le_sum (f:=fun i : Fin (n+1)=>(a i)^2/p i) (fun i _=>by positivity [hp i]) (Finset.mem_univ (0:Fin (n+1))))

theorem sqrt_utility_nonnegative {n : ℕ} (a x : Goods n) (ha : positive_prices a) :
    0≤sqrt_utility a x := Finset.sum_nonneg fun i _=>mul_nonneg (ha i).le (Real.sqrt_nonneg _)

theorem sqrt_bundle_nonnegative {n : ℕ} (a p : Goods n) (t : ℝ) : 0≤sqrt_bundle a p t :=
  fun _=>sq_nonneg _

theorem sqrt_bundle_root {n : ℕ} (a p : Goods n) (t : ℝ)
    (ha : positive_prices a) (hp : positive_prices p) (ht : 0≤t) (i : Fin (n+1)) :
    Real.sqrt (sqrt_bundle a p t i)=t*a i/p i := by
  unfold sqrt_bundle
  rw [Real.sqrt_sq (by positivity [ha i,hp i])]

theorem sqrt_bundle_utility {n : ℕ} (a p : Goods n) (t : ℝ)
    (ha : positive_prices a) (hp : positive_prices p) (ht : 0≤t) :
    sqrt_utility a (sqrt_bundle a p t)=t*sqrt_H a p := by
  unfold sqrt_utility sqrt_H
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sqrt_bundle_root a p t ha hp ht i]
  ring

theorem sqrt_bundle_spend {n : ℕ} (a p : Goods n) (t : ℝ) (hp : positive_prices p) :
    finite_spend p (sqrt_bundle a p t)=t^2*sqrt_H a p := by
  unfold finite_spend sqrt_bundle sqrt_H
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(hp i).ne']

theorem sqrt_gap_identity {n : ℕ} (a p x : Goods n) (t : ℝ)
    (hp : positive_prices p) (hx : 0≤x) :
    sqrt_gap a p x t=finite_spend p x-2*t*sqrt_utility a x+t^2*sqrt_H a p := by
  unfold sqrt_gap finite_spend sqrt_utility sqrt_H
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := Real.sq_sqrt (hx i)
  field_simp [(hp i).ne']
  linear_combination (p i)^2*h

theorem sqrt_gap_nonnegative {n : ℕ} (a p x : Goods n) (t : ℝ) (hp : positive_prices p) :
    0≤sqrt_gap a p x t := Finset.sum_nonneg fun i _=>mul_nonneg (hp i).le (sq_nonneg _)

theorem sqrt_gap_eq_zero {n : ℕ} (a p x : Goods n) (t : ℝ)
    (_ha : positive_prices a) (hp : positive_prices p) (_hx : 0≤x) (_ht : 0≤t) :
    sqrt_gap a p x t=0 ↔ (∀ i, Real.sqrt (p i*x i)=t*(a i/Real.sqrt (p i))) := by
  constructor
  · intro h i
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hp j).le (sq_nonneg (Real.sqrt (x j)-t*a j/p j)))).mp h i (Finset.mem_univ i)
    have hsq : (Real.sqrt (x i)-t*a i/p i)^2=0 := (mul_eq_zero.mp H).resolve_left (hp i).ne'
    have hr : Real.sqrt (x i)=t*a i/p i := by
      have hh := (sq_eq_zero_iff).mp hsq
      linarith
    rw [Real.sqrt_mul (hp i).le,hr]
    have hs := Real.sq_sqrt (hp i).le
    field_simp [(hp i).ne',(Real.sqrt_pos.2 (hp i)).ne']
    linear_combination (t*a i)*hs
  · intro h
    unfold sqrt_gap
    apply Finset.sum_eq_zero
    intro i _
    have H := h i
    rw [Real.sqrt_mul (hp i).le] at H
    have hr : Real.sqrt (x i)=t*a i/p i := by
      apply (eq_div_iff (hp i).ne').mpr
      have hs := Real.sq_sqrt (hp i).le
      have H' := (eq_div_iff (Real.sqrt_pos.2 (hp i)).ne').mp (show Real.sqrt (p i)*Real.sqrt (x i)=t*a i/Real.sqrt (p i) by rw [H]; ring)
      linear_combination H'+Real.sqrt (x i)*hs*(-1)
    rw [hr,sub_self]
    ring

theorem sqrt_CS {n : ℕ} (a p x : Goods n) (ha : positive_prices a) (hp : positive_prices p) (hx : 0≤x) :
    (sqrt_utility a x)^2≤sqrt_H a p*finite_spend p x ∧
    ((sqrt_utility a x)^2=sqrt_H a p*finite_spend p x ↔
      ∃ t:ℝ, 0≤t ∧ ∀ i, Real.sqrt (p i*x i)=t*(a i/Real.sqrt (p i))) := by
  let H := sqrt_H a p
  let U := sqrt_utility a x
  have hH : 0<H := sqrt_H_positive a p ha hp
  have hU : 0≤U := sqrt_utility_nonnegative a x ha
  let t := U/H
  have ht : 0≤t := div_nonneg hU hH.le
  have hid := sqrt_gap_identity a p x t hp hx
  have heq : sqrt_gap a p x t*H=H*finite_spend p x-U^2 := by
    rw [hid]
    change (_-2*(U/H)*U+(U/H)^2*H)*H=_
    field_simp [hH.ne']
    ring
  have hgap := sqrt_gap_nonnegative a p x t hp
  refine ⟨by nlinarith [mul_nonneg hgap hH.le],?_⟩
  constructor
  · intro h
    have H0 : sqrt_gap a p x t=0 := by
      have Hmul : sqrt_gap a p x t*H=0 := by linarith
      exact (mul_eq_zero.mp Hmul).resolve_right hH.ne'
    exact ⟨t,ht,(sqrt_gap_eq_zero a p x t ha hp hx ht).mp H0⟩
  · rintro ⟨s,hs,hh⟩
    have hzero := (sqrt_gap_eq_zero a p x s ha hp hx hs).mpr hh
    have hI := sqrt_gap_identity a p x s hp hx
    rw [hzero] at hI
    have hR : ∀ i, Real.sqrt (x i)=s*a i/p i := by
      intro i
      have H' := hh i
      rw [Real.sqrt_mul (hp i).le] at H'
      apply (eq_div_iff (hp i).ne').mpr
      have hsq := Real.sq_sqrt (hp i).le
      have hprod := (eq_div_iff (Real.sqrt_pos.2 (hp i)).ne').mp (show Real.sqrt (p i)*Real.sqrt (x i)=s*a i/Real.sqrt (p i) by rw [H']; ring)
      linear_combination hprod-Real.sqrt (x i)*hsq
    have hB : U=s*H := by
      unfold U H sqrt_utility sqrt_H
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hR i]
      ring
    change U^2=H*finite_spend p x
    rw [hB]
    rw [show sqrt_utility a x=U from rfl,hB,show sqrt_H a p=H from rfl] at hI
    nlinarith [congrArg (fun w=>w*H) hI]

theorem sqrt_equality_bundle {n : ℕ} (a p x : Goods n) (t : ℝ)
    (_ha : positive_prices a) (hp : positive_prices p) (hx : 0≤x) (_ht : 0≤t)
    (he : sqrt_utility a x=t*sqrt_H a p)
    (hc : finite_spend p x=t^2*sqrt_H a p) :
    x=sqrt_bundle a p t := by
  have H : sqrt_gap a p x t=0 := by rw [sqrt_gap_identity a p x t hp hx,he,hc]; ring
  ext i
  have H' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hp j).le (sq_nonneg (Real.sqrt (x j)-t*a j/p j)))).mp H i (Finset.mem_univ i)
  have hsq : (Real.sqrt (x i)-t*a i/p i)^2=0 := (mul_eq_zero.mp H').resolve_left (hp i).ne'
  have hr : Real.sqrt (x i)=t*a i/p i := by have hh := sq_eq_zero_iff.mp hsq; linarith
  unfold sqrt_bundle
  rw [←hr,Real.sq_sqrt (hx i)]

theorem sqrt_consumer_solution {n : ℕ} (a p : Goods n) (m u : ℝ)
    (ha : positive_prices a) (hp : positive_prices p) (hm : 0≤m) (hu : 0≤u) :
    indirect_value (sqrt_utility a) p m=Real.sqrt (m*sqrt_H a p) ∧
    Marshall (sqrt_utility a) p m={fun i=>m*(a i)^2/((p i)^2*sqrt_H a p)} ∧
    expenditure_value (sqrt_utility a) p u=u^2/sqrt_H a p ∧
    Hicks (sqrt_utility a) p u={fun i=>u^2*(a i)^2/((p i)^2*(sqrt_H a p)^2)} := by
  let H := sqrt_H a p
  let t := Real.sqrt (m/H)
  let s := u/H
  have hH : 0<H := sqrt_H_positive a p ha hp
  have ht : 0≤t := Real.sqrt_nonneg _
  have hs : 0≤s := div_nonneg hu hH.le
  have ht2 : t^2=m/H := Real.sq_sqrt (div_nonneg hm hH.le)
  have htm : t^2*H=m := by rw [ht2]; field_simp [hH.ne']
  have hsu : s*H=u := by dsimp [s]; field_simp [hH.ne']
  have htu : t*H=Real.sqrt (m*H) := by
    have hL : 0≤t*H := mul_nonneg ht hH.le
    have hR : 0≤Real.sqrt (m*H) := Real.sqrt_nonneg _
    have hh : (t*H)^2=(Real.sqrt (m*H))^2 := by rw [Real.sq_sqrt (mul_nonneg hm hH.le),mul_pow,ht2]; field_simp [hH.ne']
    nlinarith [sq_nonneg (t*H-Real.sqrt (m*H))]
  have hs2 : s^2*H=u^2/H := by dsimp [s]; field_simp [hH.ne']
  have htx : sqrt_bundle a p t∈finite_budget p m :=
    ⟨sqrt_bundle_nonnegative a p t,by rw [sqrt_bundle_spend a p t hp]; exact htm.le⟩
  have hsy : sqrt_bundle a p s∈finite_target (sqrt_utility a) u :=
    ⟨sqrt_bundle_nonnegative a p s,by rw [sqrt_bundle_utility a p s ha hp hs]; exact hsu.ge⟩
  have hMax : IsGreatest (sqrt_utility a '' finite_budget p m) (t*H) := by
    refine ⟨⟨sqrt_bundle a p t,htx,sqrt_bundle_utility a p t ha hp ht⟩,?_⟩
    rintro v ⟨x,hx,rfl⟩
    have hCS := (sqrt_CS a p x ha hp hx.1).1
    have hsq : (sqrt_utility a x)^2≤(t*H)^2 := by
      calc
        _ ≤ H*finite_spend p x := hCS
        _ ≤ H*m := mul_le_mul_of_nonneg_left hx.2 hH.le
        _ = _ := by
          calc
            H*m=H*(t^2*H) := by rw [htm]
            _=_ := by ring
    nlinarith [sqrt_utility_nonnegative a x ha,mul_nonneg ht hH.le]
  have hMin : IsLeast (finite_spend p '' finite_target (sqrt_utility a) u) (s^2*H) := by
    refine ⟨⟨sqrt_bundle a p s,hsy,sqrt_bundle_spend a p s hp⟩,?_⟩
    rintro v ⟨x,hx,rfl⟩
    have hCS := (sqrt_CS a p x ha hp hx.1).1
    have hux : u≤sqrt_utility a x := hx.2
    have Hsq : u^2≤H*finite_spend p x := (by nlinarith [sq_nonneg (sqrt_utility a x-u),mul_nonneg hu (sub_nonneg.mpr hux)] : u^2≤(sqrt_utility a x)^2) |>.trans hCS
    rw [hs2]
    exact (div_le_iff₀ hH).mpr (by linarith)
  have V : indirect_value (sqrt_utility a) p m=t*H := hMax.csSup_eq
  have E : expenditure_value (sqrt_utility a) p u=s^2*H := hMin.csInf_eq
  have hMarshall : Marshall (sqrt_utility a) p m={sqrt_bundle a p t} := by
    ext x
    constructor
    · intro hx
      have hU : sqrt_utility a x=t*H := hx.2.trans V
      have hcs := (sqrt_CS a p x ha hp hx.1.1).1
      rw [hU] at hcs
      have hcost : finite_spend p x=t^2*H := by
        have H' : H*(t^2*H)≤H*finite_spend p x := by convert hcs using 1; ring
        have hle := le_of_mul_le_mul_left H' hH
        exact le_antisymm (hx.1.2.trans_eq htm.symm) hle
      exact mem_singleton_iff.mpr (sqrt_equality_bundle a p x t ha hp hx.1.1 ht hU hcost)
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨htx,(sqrt_bundle_utility a p t ha hp ht).trans V.symm⟩
  have hHicks : Hicks (sqrt_utility a) p u={sqrt_bundle a p s} := by
    ext x
    constructor
    · intro hx
      have hcost := hx.2.trans E
      have hcs := (sqrt_CS a p x ha hp hx.1.1).1
      rw [hcost] at hcs
      have hUle : sqrt_utility a x≤s*H := by
        have hsq : (sqrt_utility a x)^2≤(s*H)^2 := by convert hcs using 1; ring
        nlinarith [sqrt_utility_nonnegative a x ha,mul_nonneg hs hH.le]
      have hU : sqrt_utility a x=s*H := le_antisymm hUle (hsu ▸ hx.1.2)
      exact mem_singleton_iff.mpr (sqrt_equality_bundle a p x s ha hp hx.1.1 hs hU hcost)
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨hsy,(sqrt_bundle_spend a p s hp).trans E.symm⟩
  refine ⟨V.trans htu,?_,E.trans hs2,?_⟩
  · rw [hMarshall]
    congr 1
    ext i
    unfold sqrt_bundle
    rw [div_pow,mul_pow,ht2]
    change _ = _ / ((p i)^2*H)
    field_simp [(hp i).ne',hH.ne']
  · rw [hHicks]
    congr 1
    ext i
    unfold sqrt_bundle s
    change _ = _ / ((p i)^2*H^2)
    field_simp [(hp i).ne',hH.ne']


/-- Math Workspace anchor: h-c6fd505a761921be 从不等式直接读出需求. -/
theorem sqrt_unweighted_example (p : Goods 1) (m u : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hu : 0≤u) :
    let U := fun x : Goods 1=>Real.sqrt (x 0)+Real.sqrt (x 1)
    let H := 1/p 0+1/p 1
    (∀ x : Goods 1, 0≤x → (U x)^2≤finite_spend p x*H ∧
      ((U x)^2=finite_spend p x*H ↔ ∃ t:ℝ, 0≤t ∧ ∀ i, Real.sqrt (p i*x i)=t*(1/Real.sqrt (p i)))) ∧
    indirect_value U p m=Real.sqrt (m*H) ∧
    Marshall U p m={fun i=>m/((p i)^2*H)} ∧
    expenditure_value U p u=u^2/H ∧
    Hicks U p u={fun i=>u^2/((p i)^2*H^2)} := by
  let a : Goods 1 := fun _=>1
  have ha : positive_prices a := fun _=>by norm_num
  have hU : sqrt_utility a=(fun x : Goods 1=>Real.sqrt (x 0)+Real.sqrt (x 1)) := by
    funext x
    simp [sqrt_utility,Fin.sum_univ_two,a]
  have hH : sqrt_H a p=1/p 0+1/p 1 := by simp [sqrt_H,Fin.sum_univ_two,a]
  have hS := sqrt_consumer_solution a p m u ha hp hm hu
  rw [hU,hH] at hS
  refine ⟨?_,by simpa [a] using hS⟩
  intro x hx
  have h := sqrt_CS a p x ha hp hx
  rw [hU,hH,mul_comm (1/p 0+1/p 1)] at h
  simpa [a] using h

/-- Math Workspace anchor: h-7cd94a0b6c7149a6 加权根号效用. -/
theorem sqrt_weighted_exercise :
    (∀ {n : ℕ} (a p : Goods n) (m u : ℝ), positive_prices a → positive_prices p → 0≤m → 0≤u →
      (∀ x : Goods n, 0≤x → (sqrt_utility a x)^2≤sqrt_H a p*finite_spend p x ∧
        ((sqrt_utility a x)^2=sqrt_H a p*finite_spend p x ↔
        ∃ t:ℝ, 0≤t ∧ ∀ i, Real.sqrt (p i*x i)=t*(a i/Real.sqrt (p i)))) ∧
      indirect_value (sqrt_utility a) p m=Real.sqrt (m*sqrt_H a p) ∧
      Marshall (sqrt_utility a) p m={fun i=>m*(a i)^2/((p i)^2*sqrt_H a p)} ∧
      expenditure_value (sqrt_utility a) p u=u^2/sqrt_H a p ∧
      Hicks (sqrt_utility a) p u={fun i=>u^2*(a i)^2/((p i)^2*(sqrt_H a p)^2)}) ∧
    let a := two_goods 1 2
    let p := two_goods 2 1
    let q := two_goods 1 2
    let u := 9/Real.sqrt 2
    sqrt_H a p=9/2 ∧
    indirect_value (sqrt_utility a) p 9=u ∧
    Marshall (sqrt_utility a) p 9={two_goods (1/2) 8} ∧
    sqrt_H a q=3 ∧ expenditure_value (sqrt_utility a) q u=27/2 ∧
    Hicks (sqrt_utility a) q u={two_goods (9/2) (9/2)} ∧
    finite_spend q (two_goods (9/2) (9/2))=27/2 ∧
    sqrt_utility a (two_goods (9/2) (9/2))=u := by
  refine ⟨fun a p m u ha hp hm hu=>⟨fun x hx=>sqrt_CS a p x ha hp hx,sqrt_consumer_solution a p m u ha hp hm hu⟩,?_⟩
  dsimp only
  let U := sqrt_utility (two_goods 1 2)
  let u := 9/Real.sqrt 2
  have hu : 0≤u := by dsimp [u]; positivity
  have hu2 : u^2=81/2 := by
    dsimp [u]
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hp := two_goods_positive 2 1 (by norm_num) (by norm_num)
  have hq := two_goods_positive 1 2 (by norm_num) (by norm_num)
  have H₁ : sqrt_H (two_goods 1 2) (two_goods 2 1)=9/2 := by unfold sqrt_H; rw [Fin.sum_univ_two]; norm_num
  have H₂ : sqrt_H (two_goods 1 2) (two_goods 1 2)=3 := by unfold sqrt_H; rw [Fin.sum_univ_two]; norm_num
  have S := sqrt_consumer_solution (two_goods 1 2) (two_goods 2 1) 9 u hq hp (by norm_num) hu
  have T := sqrt_consumer_solution (two_goods 1 2) (two_goods 1 2) 9 u hq hq (by norm_num) hu
  rw [H₁] at S
  rw [H₂] at T
  have hV := S.1
  have hv : Real.sqrt (9*(9/2))=u := by
    rw [show (9:ℝ)*(9/2)=81/2 by norm_num,Real.sqrt_div (by norm_num : (0:ℝ)≤81)]
    norm_num [u]
  have hn : Marshall U (two_goods 2 1) 9={two_goods (1/2) 8} := by
    change Marshall (sqrt_utility (two_goods 1 2)) _ _=_
    rw [S.2.1]
    congr 1
    ext i
    fin_cases i <;> norm_num [two_goods]
  have hh : Hicks U (two_goods 1 2) u={two_goods (9/2) (9/2)} := by
    change Hicks (sqrt_utility (two_goods 1 2)) _ _=_
    rw [T.2.2.2]
    congr 1
    ext i
    fin_cases i <;> norm_num [two_goods,hu2]
  have hE : expenditure_value U (two_goods 1 2) u=27/2 := by
    change expenditure_value (sqrt_utility (two_goods 1 2)) _ _=_
    rw [T.2.2.1,hu2]
    norm_num
  refine ⟨H₁,hV.trans hv,hn,H₂,hE,hh,by norm_num [two_goods_spend],?_⟩
  have HH : Real.sqrt (9/2)=3/Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤9)]
    norm_num
  unfold sqrt_utility
  rw [Fin.sum_univ_two]
  simp only [two_goods_zero,two_goods_one,one_mul,HH]
  ring

def complement_utility (x : Goods 1) : ℝ := min (x 0) (2*x 1)
noncomputable def complement_bundle (u : ℝ) : Goods 1 := two_goods u (u/2)
noncomputable def complement_unit_cost (p : Goods 1) : ℝ := p 0+p 1/2

theorem complement_cost_positive (p : Goods 1) (hp : positive_prices p) :
    0<complement_unit_cost p := by unfold complement_unit_cost; linarith [hp 0,hp 1]

theorem complement_target_iff (u : ℝ) (hu : 0≤u) (x : Goods 1) :
    x∈finite_target complement_utility u ↔ u≤x 0 ∧ u/2≤x 1 := by
  change (0≤x ∧ u≤min (x 0) (2*x 1)) ↔ _
  rw [le_min_iff]
  constructor
  · rintro ⟨_,h₀,h₁⟩
    exact ⟨h₀,by linarith⟩
  · rintro ⟨h₀,h₁⟩
    refine ⟨?_,h₀,by linarith⟩
    intro i
    fin_cases i
    · exact hu.trans h₀
    · change 0≤x 1; linarith

theorem complement_bundle_cost (p : Goods 1) (u : ℝ) :
    finite_spend p (complement_bundle u)=complement_unit_cost p*u := by
  rw [two_goods_spend]
  simp [complement_bundle,complement_unit_cost]
  ring

theorem complement_bundle_value (u : ℝ) : complement_utility (complement_bundle u)=u := by
  unfold complement_utility complement_bundle
  simp; linarith

theorem complement_cost_order (p x : Goods 1) (hp : positive_prices p) (u : ℝ)
    (hx : u≤x 0 ∧ u/2≤x 1) :
    complement_unit_cost p*u≤finite_spend p x ∧
    (complement_unit_cost p*u=finite_spend p x ↔ x=complement_bundle u) := by
  rw [two_goods_spend]
  have h₀ := mul_nonneg (hp 0).le (sub_nonneg.mpr hx.1)
  have h₁ := mul_nonneg (hp 1).le (sub_nonneg.mpr hx.2)
  refine ⟨by unfold complement_unit_cost; nlinarith,?_⟩
  constructor
  · intro h
    have H₀ : p 0*(x 0-u)=0 := by unfold complement_unit_cost at h; nlinarith
    have H₁ : p 1*(x 1-u/2)=0 := by unfold complement_unit_cost at h; nlinarith
    apply two_goods_ext
    · simpa [complement_bundle] using sub_eq_zero.mp ((mul_eq_zero.mp H₀).resolve_left (hp 0).ne')
    · simpa [complement_bundle] using sub_eq_zero.mp ((mul_eq_zero.mp H₁).resolve_left (hp 1).ne')
  · rintro rfl
    simp [complement_bundle,complement_unit_cost]
    ring

theorem complement_expenditure (p : Goods 1) (hp : positive_prices p) (u : ℝ) (hu : 0≤u) :
    expenditure_value complement_utility p u=complement_unit_cost p*u ∧
    Hicks complement_utility p u={complement_bundle u} := by
  have hx : complement_bundle u∈finite_target complement_utility u :=
    (complement_target_iff u hu _).mpr (by simp [complement_bundle])
  have H : IsLeast (finite_spend p '' finite_target complement_utility u) (complement_unit_cost p*u) := by
    refine ⟨⟨_,hx,complement_bundle_cost p u⟩,?_⟩
    rintro r ⟨x,hx',rfl⟩
    exact (complement_cost_order p x hp u ((complement_target_iff u hu x).mp hx')).1
  have E : expenditure_value complement_utility p u=complement_unit_cost p*u := H.csInf_eq
  refine ⟨E,?_⟩
  ext x
  constructor
  · intro hx'
    exact mem_singleton_iff.mpr ((complement_cost_order p x hp u ((complement_target_iff u hu x).mp hx'.1)).2.mp (hx'.2.trans E).symm)
  · intro hx'
    rw [mem_singleton_iff] at hx'
    subst x
    exact ⟨hx,(complement_bundle_cost p u).trans E.symm⟩

theorem complement_indirect (p : Goods 1) (hp : positive_prices p) (m : ℝ) (hm : 0≤m) :
    indirect_value complement_utility p m=m/complement_unit_cost p ∧
    Marshall complement_utility p m={complement_bundle (m/complement_unit_cost p)} := by
  let v := m/complement_unit_cost p
  have hc := complement_cost_positive p hp
  have hv : 0≤v := div_nonneg hm hc.le
  have hm' : complement_unit_cost p*v=m := by dsimp [v]; field_simp [hc.ne']
  have hb : complement_bundle v∈finite_budget p m :=
    ⟨two_goods_nonnegative _ _ hv (by linarith),by rw [complement_bundle_cost,hm']⟩
  have H : IsGreatest (complement_utility '' finite_budget p m) v := by
    refine ⟨⟨complement_bundle v,hb,complement_bundle_value v⟩,?_⟩
    rintro r ⟨x,hx,rfl⟩
    have hv' : 0≤complement_utility x := le_min (hx.1 0) (mul_nonneg (by norm_num) (hx.1 1))
    have hcost := (complement_cost_order p x hp _ ((complement_target_iff _ hv' x).mp ⟨hx.1,le_rfl⟩)).1
    apply (le_div_iff₀ hc).mpr
    linarith [hcost.trans hx.2]
  have V : indirect_value complement_utility p m=v := H.csSup_eq
  refine ⟨V,?_⟩
  ext x
  constructor
  · intro hx
    have ht : x∈finite_target complement_utility v := ⟨hx.1.1,(hx.2.trans V).ge⟩
    have ⟨H₁,H₂⟩ := complement_cost_order p x hp v ((complement_target_iff v hv x).mp ht)
    exact mem_singleton_iff.mpr (H₂.mp (le_antisymm H₁ (hx.1.2.trans_eq hm'.symm)))
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨hb,(complement_bundle_value v).trans V.symm⟩

/-- Math Workspace anchor: h-d76d2aac682ec9cd 完全互补. -/
theorem complement_exercise (p : Goods 1) (hp : positive_prices p) (m u : ℝ) (hm : 0≤m) (hu : 0≤u) :
    expenditure_value complement_utility p u=complement_unit_cost p*u ∧
    Hicks complement_utility p u={complement_bundle u} ∧
    indirect_value complement_utility p m=m/complement_unit_cost p ∧
    Marshall complement_utility p m={complement_bundle (m/complement_unit_cost p)} ∧
    expenditure_value complement_utility p (indirect_value complement_utility p m)=m ∧
    indirect_value complement_utility p (expenditure_value complement_utility p u)=u ∧
    Marshall complement_utility p m=Hicks complement_utility p (indirect_value complement_utility p m) ∧
    Hicks complement_utility p u=Marshall complement_utility p (expenditure_value complement_utility p u) ∧
    HasFDerivAt (fun q=>expenditure_value complement_utility q u) (spend_linear (complement_bundle u)) p ∧
    StrictMonoOn (expenditure_value complement_utility p) (Ici 0) ∧
    ¬(∀ x y : Goods 1, 0≤x → x≤y → x≠y → complement_utility x<complement_utility y) := by
  have hc := complement_cost_positive p hp
  obtain ⟨E,hH⟩ := complement_expenditure p hp u hu
  obtain ⟨V,hM⟩ := complement_indirect p hp m hm
  have hv : 0≤m/complement_unit_cost p := div_nonneg hm hc.le
  have he : 0≤complement_unit_cost p*u := mul_nonneg hc.le hu
  have hI : expenditure_value complement_utility p (indirect_value complement_utility p m)=m := by
    rw [V,(complement_expenditure p hp _ hv).1]
    field_simp [hc.ne']
  have hJ : indirect_value complement_utility p (expenditure_value complement_utility p u)=u := by
    rw [E,(complement_indirect p hp _ he).1]
    field_simp [hc.ne']
  refine ⟨E,hH,V,hM,hI,hJ,?_,?_,?_,?_,?_⟩
  · rw [V,hM,(complement_expenditure p hp _ hv).2]
  · rw [E,hH,(complement_indirect p hp _ he).2]
    congr 1
    congr 1
    field_simp [hc.ne']
  · have H := (spend_linear (complement_bundle u)).hasFDerivAt (x:=p)
    apply H.congr_of_eventuallyEq
    have hpos : ∀ᶠ q : Goods 1 in 𝓝 p, ∀ i, 0<q i :=
      eventually_all.mpr fun i=>((continuous_apply i).continuousAt.tendsto).eventually_const_lt (hp i)
    filter_upwards [hpos] with q hq
    rw [(complement_expenditure q hq u hu).1,spend_linear_apply,complement_bundle_cost]
  · intro a ha b hb hab
    rw [(complement_expenditure p hp a ha).1,(complement_expenditure p hp b hb).1]
    exact mul_lt_mul_of_pos_left hab hc
  · intro H
    let x := two_goods 3 1
    let y := two_goods 4 1
    have hxy : x≤y := by intro i; fin_cases i <;> norm_num [x,y,two_goods]
    have H' := H x y (two_goods_nonnegative 3 1 (by norm_num) (by norm_num)) hxy
      (by intro e; have := congrFun e (0:Fin 2); norm_num [x,y] at this)
    norm_num [x,y,complement_utility] at H'

end MathLibrary.MathematicalEconomics
