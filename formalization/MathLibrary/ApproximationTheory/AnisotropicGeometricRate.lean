import MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping

namespace MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakLayerBound
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakRate
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicRealTail
open MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open Set Function
open scoped BigOperators Classical
noncomputable section

-- Actual remainder in each smooth axis, strictly positive under jWeights.
def qGap {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(i:↥(jSmooth s t)):ℝ:=
  s i-t*w i

def qSurplus {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(v:↥(jSmooth s t)→ℕ):ℝ:=
  (2:ℝ)^(-∑ i:↥(jSmooth s t),qGap s t w i*(v i:ℝ))

def qGeom {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=
  ∏ i:↥(jSmooth s t),(1-(2:ℝ)^(-qGap s t w i))⁻¹

def qConstant {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=
  hConst s*kConstant (jM s t) t*qGeom s t w

theorem q_gap_pos {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (ht:0<t)(hw:jWeights s t w)(i:↥(jSmooth s t)):0<qGap s t w i:=
  (j_strict_gaps ht hw i.property).2

theorem q_gap_sum {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(v:↥(jSmooth s t)→ℕ):
    (∑ i:↥(jSmooth s t),qGap s t w i*(v i:ℝ))=
      (∑ i:↥(jSmooth s t),s i*(v i:ℝ))-t*lA w v:=by
  unfold lA
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold qGap
  ring

theorem q_decay_identity {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(L:ℕ)(v:↥(jSmooth s t)→ℕ):
    lSmoothDecay s t v*(2:ℝ)^(-t*((L:ℝ)-lA w v))=
      (2:ℝ)^(-t*(L:ℝ))*qSurplus s t w v:=by
  unfold lSmoothDecay qSurplus
  rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 1
  rw [q_gap_sum]
  ring

theorem q_surplus_product {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(v:↥(jSmooth s t)→ℕ):
    (∏ i:↥(jSmooth s t),mDecay (qGap s t w i) (v i))=qSurplus s t w v:=by
  unfold mDecay qSurplus
  rw [←Real.rpow_sum_of_pos (by norm_num:0<(2:ℝ))]
  congr 1
  simp only [neg_mul,Finset.sum_neg_distrib]

theorem q_positive_geom {a:ℝ}(ha:0<a):
    Summable (mDecay a) ∧ (∑' n:ℕ,mDecay a n)=(1-(2:ℝ)^(-a))⁻¹:=by
  have hp:0≤(2:ℝ)^(-a):=Real.rpow_nonneg (by norm_num) _
  have hq:(2:ℝ)^(-a)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have he:mDecay a=(fun n:ℕ=>((2:ℝ)^(-a))^n):=funext (p_decay_power a)
  rw [he]
  exact ⟨summable_geometric_of_lt_one hp hq,tsum_geometric_of_lt_one hp hq⟩

-- Coordinate reindexing into the *existing*, precisely verified Fin n product lemma.
set_option maxHeartbeats 800000 in
theorem q_finite_product {α:Type*}[Fintype α](a:α→ℕ→ℝ)
    (hS:∀ i,Summable (a i))(h0:∀ i n,0≤a i n):
    Summable (fun v:α→ℕ=>∏ i,a i (v i)) ∧
    (∑' v:α→ℕ,∏ i,a i (v i))=∏ i,∑' n:ℕ,a i n:=by
  let e:=Fintype.equivFin α
  let E: (α→ℕ)≃(Fin (Fintype.card α)→ℕ):=
    { toFun := fun v j=>v (e.symm j)
      invFun := fun u i=>u (e i)
      left_inv := fun v=>funext (fun i=>congrArg v (e.symm_apply_apply i))
      right_inv := fun u=>funext (fun j=>congrArg u (e.apply_symm_apply j)) }
  let b:Fin (Fintype.card α)→ℕ→ℝ:=fun j=>a (e.symm j)
  have he:∀ v:α→ℕ,(∏ j,b j (E v j))=∏ i,a i (v i):=by
    intro v
    rw [←e.prod_comp (fun j=>b j (E v j))]
    apply Finset.prod_congr rfl
    intro i _
    change a (e.symm (e i)) (v (e.symm (e i)))=_
    rw [Equiv.symm_apply_apply]
  have H:=m_nat_prod_summable b (fun i=>hS (e.symm i)) (fun i n=>h0 (e.symm i) n)
  have H':Summable (fun v:α→ℕ=>∏ j,b j (E v j)):=E.summable_iff.mpr H
  refine ⟨H'.congr he,?_⟩
  calc
    _=∑' u:Fin (Fintype.card α)→ℕ,∏ j,b j (u j):=by
      rw [←E.tsum_eq (fun u=>∏ j,b j (u j))]
      exact tsum_congr (fun v=>(he v).symm)
    _=∏ j,∑' n:ℕ,b j n:=m_nat_prod_total b (fun i=>hS (e.symm i)) (fun i n=>h0 (e.symm i) n)
    _=_:=by
      rw [←e.prod_comp (fun j=>∑' n:ℕ,b j n)]
      apply Finset.prod_congr rfl
      intro i _
      change (∑' n:ℕ,a (e.symm (e i)) n) = _
      rw [Equiv.symm_apply_apply]

theorem q_surplus_sum {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(ht:0<t)(hw:jWeights s t w):
    Summable (qSurplus s t w) ∧ (∑' v:↥(jSmooth s t)→ℕ,qSurplus s t w v)=qGeom s t w:=by
  have H:=q_finite_product (fun i:↥(jSmooth s t)=>mDecay (qGap s t w i))
    (fun i=>(q_positive_geom (q_gap_pos ht hw i)).1) (fun i n=>m_decay_nonneg _ n)
  simp_rw [q_surplus_product] at H
  refine ⟨H.1,?_⟩
  rw [H.2]
  unfold qGeom
  apply Finset.prod_congr rfl
  intro i _
  exact (q_positive_geom (q_gap_pos ht hw i)).2

theorem q_geom_pos {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(ht:0<t)(hw:jWeights s t w):0<qGeom s t w:=by
  unfold qGeom
  apply Finset.prod_pos
  intro i _
  have h:(2:ℝ)^(-qGap s t w i)<1:=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (q_gap_pos ht hw i))
  exact inv_pos.mpr (sub_pos.mpr h)

theorem q_constant_pos {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(ht:0<t)(hw:jWeights s t w):0<qConstant s t w:=by
  have hC:0<hConst s:=by
    unfold hConst
    apply Finset.prod_pos
    intro i _
    unfold yC
    exact (show 0<1+2*yZeta (s i) by linarith [y_zeta_nonneg (s i)]).trans_le (le_max_left _ _)
  unfold qConstant
  exact mul_pos (mul_pos hC (k_constant_pos _ _)) (q_geom_pos ht hw)

theorem q_pointwise_bound {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(ht:1<t)(hw:jWeights s t w)(L:ℕ)(v:↥(jSmooth s t)→ℕ):
    lSmoothDecay s t v*kH (jM s t) t ((L:ℝ)-lA w v)≤
      kConstant (jM s t) t*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*(L:ℝ))*qSurplus s t w v:=by
  let T:ℝ:=(L:ℝ)-lA w v
  have hT:max T 0≤(L:ℝ):=max_le (sub_le_self _ (l_a_nonneg hw v)) (Nat.cast_nonneg L)
  have hT0:0≤max T 0:=le_max_right _ _
  have hPow:(1+max T 0)^(jM s t-1)≤(1+(L:ℝ))^(jM s t-1):=
    pow_le_pow_left₀ (add_nonneg zero_le_one hT0) (add_le_add_right hT 1) _
  have hExp:(2:ℝ)^(-t*max T 0)≤(2:ℝ)^(-t*T):=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left (le_max_left T 0) (show -t≤0 by linarith))
  have hC:0≤kConstant (jM s t) t:=(k_constant_pos _ _).le
  have hD:0≤lSmoothDecay s t v:=by unfold lSmoothDecay;positivity
  have hF: kH (jM s t) t T≤kConstant (jM s t) t*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*T):=
    (k_threshold_bound hm ht T).trans (mul_le_mul (mul_le_mul_of_nonneg_left hPow hC)
      hExp (by positivity) (by positivity))
  change lSmoothDecay s t v*kH (jM s t) t T≤_
  calc
    _≤lSmoothDecay s t v*(kConstant (jM s t) t*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*T)):=
      mul_le_mul_of_nonneg_left hF hD
    _=(kConstant (jM s t) t*(1+(L:ℝ))^(jM s t-1))*
        (lSmoothDecay s t v*(2:ℝ)^(-t*T)):=by ring
    _=_:=by dsimp [T];rw [q_decay_identity];ring

theorem q_bound {d:ℕ}{M:ℝ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(ht:1<t)(hM:0≤M)(hs:∀ i,1<s i)(hw:jWeights s t w)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(L:ℕ):
    ‖zI (zFun c)-jRule w L (zFun c)‖≤
      M*qConstant s t w*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*(L:ℝ)):=by
  have H:= (l_rest_total hm ht hs hw L).summable
  have hG:=q_surplus_sum (show 0<t by linarith) hw
  have hB:=H.tsum_le_tsum (q_pointwise_bound hm ht hw L) (hG.1.mul_left
    (kConstant (jM s t) t*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*(L:ℝ))))
  calc
    _≤M*hConst s*(∑' v:↥(jSmooth s t)→ℕ,lSmoothDecay s t v*kH (jM s t) t ((L:ℝ)-lA w v)):=
      l_weighted_error hm ht hM hs hw c hc L
    _≤M*hConst s*(∑' v:↥(jSmooth s t)→ℕ,
        kConstant (jM s t) t*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*(L:ℝ))*qSurplus s t w v):=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hM (h_const_nonneg s))
    _=_:=by rw [tsum_mul_left,hG.2];unfold qConstant;ring

-- Boundary is actual divergence, not Lean's convention 0⁻¹ = 0 or a claim about true rule error.
theorem q_zero_gap_diverges {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (i:↥(jSmooth s t))(hi:qGap s t w i=0):¬Summable (qSurplus s t w):=by
  intro H
  let v:ℕ→(↥(jSmooth s t)→ℕ):=fun n j=>if j=i then n else 0
  have hv:Injective v:=by
    intro n m h
    have hh:=congrFun h i
    simpa [v] using hh
  have he:∀ n:ℕ,qSurplus s t w (v n)=1:=by
    intro n
    unfold qSurplus
    have hsum:(∑ j:↥(jSmooth s t),qGap s t w j*(v n j:ℝ))=0:=by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj:j=i
      · subst j
        rw [hi,zero_mul]
      · simp [v,hj]
    rw [hsum,neg_zero,Real.rpow_zero]
  have H1:Summable (fun _ :ℕ=>(1:ℝ)):=(H.comp_injective hv).congr he
  exact (Set.infinite_univ : Set.Infinite (Set.univ:Set ℕ)).not_finite
    (Set.Finite.of_summable_const (by norm_num) H1)

theorem q_saturated_diverges {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (ht:0<t)(i:↥(jSmooth s t))(hi:w i=s i/t):¬Summable (qSurplus s t w):=by
  apply q_zero_gap_diverges i
  unfold qGap
  rw [hi]
  field_simp [ht.ne']; ring

/-- Math Workspace anchor: h-6452ad7849bf7204
真实各向异性误差尾部通过已验临界分组，用 T=L−a(v)、max(T,0)≤L 和严格正间隙 g_i=s_i−tw_i，得到精确剩余几何积 ∏_{i∈S}(1−2^(−g_i))⁻¹，显式正常数及实际 I−A_L^w 误差 ≤ C M (1+L)^(m−1)2^(−tL)。若某实际高平滑轴取w_i=s_i/t，该几何和非 Summable（不是将实数0⁻¹误作∞、也不是宣称真实求积误差发散）。 -/
theorem q_final_rate {d:ℕ}(hd:0<d){M:ℝ}{s w:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w)(c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    0<qConstant s (jMinimum hd s) w ∧
    Summable (qSurplus s (jMinimum hd s) w) ∧
    (∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,qSurplus s (jMinimum hd s) w v)=
      (∏ i:↥(jSmooth s (jMinimum hd s)),(1-(2:ℝ)^(-(s i-jMinimum hd s*w i)))⁻¹) ∧
    (∀ L:ℕ,‖zI (zFun c)-jRule w L (zFun c)‖≤M*qConstant s (jMinimum hd s) w*
      (1+(L:ℝ))^(jM s (jMinimum hd s)-1)*(2:ℝ)^(-jMinimum hd s*(L:ℝ))) ∧
    (∀ w':Fin d→ℝ,∀ i:↥(jSmooth s (jMinimum hd s)),
      w' i=s i/jMinimum hd s→¬Summable (qSurplus s (jMinimum hd s) w')):=by
  have ht:=j_min_gt_one hd hs
  have hp:0<jMinimum hd s:=by linarith
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  exact ⟨q_constant_pos hp hw,(q_surplus_sum hp hw).1,(q_surplus_sum hp hw).2,
    fun L=>q_bound hm ht hM hs hw c hc L,fun _ i hi=>q_saturated_diverges hp i hi⟩

-- Complete paired Exercise 2: source153–157, answer4047–4073.
/-- Math Workspace anchor: h-707980872746c814
完整配答：任意实阈值H(T)上界及可和性来源、实际临界方向分组和式与真实带权规则误差、严格余隙的真实几何积与显式正常数、实际上界。 -/
theorem q_ex2 {d:ℕ}(hd:0<d){M:ℝ}{s w:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w)(c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    (∀ T:ℝ,kH (jM s (jMinimum hd s)) (jMinimum hd s) T≤
      kConstant (jM s (jMinimum hd s)) (jMinimum hd s)*(1+max T 0)^(jM s (jMinimum hd s)-1)*
        (2:ℝ)^(-jMinimum hd s*max T 0)) ∧
    (∀ L:ℕ,HasSum (fun v:↥(jSmooth s (jMinimum hd s))→ℕ=>
      lSmoothDecay s (jMinimum hd s) v*kH (jM s (jMinimum hd s)) (jMinimum hd s) ((L:ℝ)-lA w v))
      (∑' l:↥(lRest w L),hDecay s (l:Fin d→ℕ))) ∧
    (∀ L:ℕ,‖zI (zFun c)-jRule w L (zFun c)‖≤M*hConst s*
      ∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,
        lSmoothDecay s (jMinimum hd s) v*kH (jM s (jMinimum hd s)) (jMinimum hd s) ((L:ℝ)-lA w v)) ∧
    Summable (qSurplus s (jMinimum hd s) w) ∧
    (∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,qSurplus s (jMinimum hd s) w v)=
      qGeom s (jMinimum hd s) w ∧
    0<qConstant s (jMinimum hd s) w ∧
    (∀ L:ℕ,‖zI (zFun c)-jRule w L (zFun c)‖≤M*qConstant s (jMinimum hd s) w*
      (1+(L:ℝ))^(jM s (jMinimum hd s)-1)*(2:ℝ)^(-jMinimum hd s*(L:ℝ))):=by
  have ht:=j_min_gt_one hd hs
  have ht0:0<jMinimum hd s:=by linarith
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  exact ⟨k_threshold_bound hm ht,l_rest_total hm ht hs hw,
    fun L=>l_weighted_error hm ht hM hs hw c hc L,(q_surplus_sum ht0 hw).1,(q_surplus_sum ht0 hw).2,
    q_constant_pos ht0 hw,fun L=>q_bound hm ht hM hs hw c hc L⟩

end
end MathLibrary.ApproximationTheory.AnisotropicGeometricRate
