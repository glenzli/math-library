import MathLibrary.ApproximationTheory.CircleTaylorNoise
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.CircleTaylorTruncation
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.CircleTaylorAlias MathLibrary.ApproximationTheory.CircleTaylorNoise
open scoped BigOperators Topology NNReal
noncomputable section

def wTrunc (f:ℂ→ℂ)(N m:ℕ)(r:ℝ)(η:ℕ→ℂ):ℂ[X]:=
  ∑ k∈Finset.range (m+1),C (vNoisy f N r η k)*X^k
def wTail (f:ℂ→ℂ)(R:ℝ)(m:ℕ)(z:ℂ):ℂ:=
  ∑' q:ℕ,uCoeff f R (q+(m+1))*z^(q+(m+1))
def wAlias (f:ℂ→ℂ)(N m:ℕ)(r R:ℝ)(z:ℂ):ℂ:=
  ∑ k∈Finset.range (m+1),(uCoeff f R k-uExact f N r k)*z^k
def wNoise (f:ℂ→ℂ)(N m:ℕ)(r:ℝ)(η:ℕ→ℂ)(z:ℂ):ℂ:=
  ∑ k∈Finset.range (m+1),(uExact f N r k-vNoisy f N r η k)*z^k
def wErr (f:ℂ→ℂ)(N m:ℕ)(r s:ℝ)(η:ℕ→ℂ):ℝ:=
  sSup {t | ∃ z∈closedBall (0:ℂ) s,‖f z-(wTrunc f N m r η).eval z‖=t}

def wGeo (q:ℝ)(m:ℕ):ℝ:=∑ k∈Finset.range (m+1),q^k
def wTailBound (M s R:ℝ)(m:ℕ):ℝ:=M*((s/R)^(m+1)/(1-s/R))
def wAliasBound (M r s R:ℝ)(N m:ℕ):ℝ:=M*((r/R)^N/(1-(r/R)^N))*wGeo (s/R) m
def wNoiseBound (ε s r:ℝ)(m:ℕ):ℝ:=ε*wGeo (s/r) m

theorem w_trunc_eval (f:ℂ→ℂ)(N m:ℕ)(r:ℝ)(η:ℕ→ℂ)(z:ℂ):
    (wTrunc f N m r η).eval z=∑ k∈Finset.range (m+1),vNoisy f N r η k*z^k:=by
  simp [wTrunc,Polynomial.eval_finset_sum]

theorem w_trunc_degree (f:ℂ→ℂ)(N m:ℕ)(r:ℝ)(η:ℕ→ℂ):
    (wTrunc f N m r η).natDegree≤m:=by
  unfold wTrunc
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
    have h:=Finset.mem_range.mp hk
    omega)

/-- Math Workspace anchor: h-d3cca46d77d02cf2
实际解析函数与带噪截断多项式之差严格等于 Taylor 无限尾、混叠有限和及噪声有限和，三项真实模界；s<r 噪声上界常数、s=r 线性增长、s>r 精确几何和。 -/
theorem w_decomposition (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(N m:ℕ)(r:ℝ)(η:ℕ→ℂ)(z:ℂ)(hz:‖z‖<(R:ℝ)):
    f z-(wTrunc f N m r η).eval z=wTail f R m z+wAlias f N m r R z+wNoise f N m r η z:=by
  have H:=u_taylor_hasSum f hR hf z hz
  have he:=H.summable.sum_add_tsum_nat_add (m+1)
  rw [H.tsum_eq] at he
  change (∑ k∈Finset.range (m+1),uCoeff f R k*z^k)+wTail f R m z=f z at he
  rw [←he,w_trunc_eval]
  unfold wAlias wNoise
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

theorem w_M_nonneg (f:ℂ→ℂ){R:ℝ≥0}(M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M):0≤M:=
  (norm_nonneg (f 0)).trans (hM 0 (by simp))

theorem w_geo_bound {q:ℝ}(hq:0≤q)(hq':q<1)(m:ℕ):wGeo q m≤(1-q)⁻¹:=by
  have hS:=summable_geometric_of_lt_one hq hq'
  unfold wGeo
  exact (hS.sum_le_tsum _ (fun k _=>pow_nonneg hq _)).trans_eq (tsum_geometric_of_lt_one hq hq')

theorem w_tail_bound (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M){s:ℝ}(hs:0≤s)(hsR:s<(R:ℝ))
    (m:ℕ)(z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ‖wTail f R m z‖≤wTailBound M s R m:=by
  have hM0:=w_M_nonneg f M hM
  have hRr:0<(R:ℝ):=hR
  let q:ℝ:=s/(R:ℝ)
  have hq:0≤q:=div_nonneg hs hRr.le
  have hq':q<1:=(div_lt_one hRr).mpr hsR
  have hb:∀ j:ℕ,‖uCoeff f R (j+(m+1))*z^(j+(m+1))‖≤(M*q^(m+1))*q^j:=by
    intro j
    have H:=u_term_bound f hR hf M hM0 hM hs z hz (j+(m+1))
    change _≤M*q^(j+(m+1)) at H
    refine H.trans_eq ?_
    rw [pow_add]
    ring
  have hS:Summable (fun j:ℕ=>(M*q^(m+1))*q^j):=(summable_geometric_of_lt_one hq hq').mul_left _
  have hsn:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hb hS
  unfold wTail
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hb hS).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq']
  unfold wTailBound q
  ring

theorem w_alias_bound (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M){r s:ℝ}(hr:0<r)(hrR:r<(R:ℝ))
    (_hs:0≤s){N m:ℕ}(hm:m<N)(z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ‖wAlias f N m r R z‖≤wAliasBound M r s R N m:=by
  have hM0:=w_M_nonneg f M hM
  have hRr:0<(R:ℝ):=hR
  have hN:0<N:=by omega
  have hq:0≤(r/(R:ℝ))^N:=pow_nonneg (div_nonneg hr.le hRr.le) _
  have hq':(r/(R:ℝ))^N<1:=pow_lt_one₀ (div_nonneg hr.le hRr.le) ((div_lt_one hRr).mpr hrR) hN.ne'
  let B:ℝ:=(r/(R:ℝ))^N/(1-(r/(R:ℝ))^N)
  have hB:0≤B:=div_nonneg hq (by linarith)
  have hZ:‖z‖≤s:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  unfold wAlias wAliasBound wGeo
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  have hkn:k<N:=by have h:=Finset.mem_range.mp hk;omega
  have H:=u_alias_error hN hkn hr f hR hrR hf M hM
  rw [norm_mul,norm_sub_rev,norm_pow]
  calc
    _≤(M*((R:ℝ)⁻¹)^k*B)*s^k:=mul_le_mul H
      (pow_le_pow_left₀ (norm_nonneg _) hZ _) (pow_nonneg (norm_nonneg _) _) (by positivity)
    _=_:=by rw [show s/(R:ℝ)=s*(R:ℝ)⁻¹ by rw [div_eq_mul_inv],mul_pow];unfold B;ring

theorem w_noise_bound (f:ℂ→ℂ){r s:ℝ}(hr:0<r)(hs:0≤s){N m:ℕ}(hN:0<N)
    (η:ℕ→ℂ)(ε:ℝ)(hη:∀ k<N,‖η k‖≤ε)(z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ‖wNoise f N m r η z‖≤wNoiseBound ε s r m:=by
  have hZ:‖z‖≤s:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  unfold wNoise wNoiseBound wGeo
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul,norm_sub_rev,←norm_mul]
  exact v_noise_target_term hN hr f η ε hη k hs z hZ

theorem w_point_bound (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M){r s:ℝ}(hr:0<r)(hrR:r<(R:ℝ))
    (hs:0≤s)(hsR:s<(R:ℝ)){N m:ℕ}(hm:m<N)(η:ℕ→ℂ)(ε:ℝ)
    (hη:∀ k<N,‖η k‖≤ε)(z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ‖f z-(wTrunc f N m r η).eval z‖≤wTailBound M s R m+wAliasBound M r s R N m+wNoiseBound ε s r m:=by
  have hZ:‖z‖≤s:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  rw [w_decomposition f hR hf N m r η z (hZ.trans_lt hsR)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (w_noise_bound f hr hs (by omega) η ε hη z hz))
  exact (norm_add_le _ _).trans (add_le_add (w_tail_bound f hR hf M hM hs hsR m z hz)
    (w_alias_bound f hR hf M hM hr hrR hs hm z hz))

theorem w_sup_bound (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M){r s:ℝ}(hr:0<r)(hrR:r<(R:ℝ))
    (hs:0≤s)(hsR:s<(R:ℝ)){N m:ℕ}(hm:m<N)(η:ℕ→ℂ)(ε:ℝ)
    (hη:∀ k<N,‖η k‖≤ε):
    wErr f N m r s η≤wTailBound M s R m+wAliasBound M r s R N m+wNoiseBound ε s r m:=by
  apply csSup_le
  · exact ⟨_,0,(by simpa [Metric.mem_closedBall] using hs),rfl⟩
  · rintro t ⟨z,hz,rfl⟩
    exact w_point_bound f hR hf M hM hr hrR hs hsR hm η ε hη z hz

/-- Math Workspace anchor: h-2e6f1baaeb100378
真实次数≤m的带噪 Taylor 截断多项式在实际闭目标圆盘上的 supremum 三项上界及简化几何上界；三个采样/目标半径关系下的真实噪声有限和。 -/
theorem w_sup_simplified (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M){r s:ℝ}(hr:0<r)(hrR:r<(R:ℝ))
    (hs:0≤s)(hsR:s<(R:ℝ)){N m:ℕ}(hm:m<N)(η:ℕ→ℂ)(ε:ℝ)
    (hη:∀ k<N,‖η k‖≤ε):
    wErr f N m r s η≤M/(1-s/(R:ℝ))*
      ((s/(R:ℝ))^(m+1)+(r/(R:ℝ))^N/(1-(r/(R:ℝ))^N))+wNoiseBound ε s r m:=by
  have hM0:=w_M_nonneg f M hM
  have hRr:0<(R:ℝ):=hR
  have hN:0<N:=by omega
  have hq:0≤(r/(R:ℝ))^N:=pow_nonneg (div_nonneg hr.le hRr.le) _
  have hq':(r/(R:ℝ))^N<1:=pow_lt_one₀ (div_nonneg hr.le hRr.le) ((div_lt_one hRr).mpr hrR) hN.ne'
  have hb:=w_geo_bound (div_nonneg hs hRr.le) ((div_lt_one hRr).mpr hsR) m
  refine (w_sup_bound f hR hf M hM hr hrR hs hsR hm η ε hη).trans ?_
  unfold wTailBound wAliasBound
  have H:=mul_le_mul_of_nonneg_left hb (mul_nonneg hM0 (div_nonneg hq (show 0≤1-(r/(R:ℝ))^N by linarith)))
  calc
    _≤M*((s/(R:ℝ))^(m+1)/(1-s/(R:ℝ)))+
       M*((r/(R:ℝ))^N/(1-(r/(R:ℝ))^N))*(1-s/(R:ℝ))⁻¹+wNoiseBound ε s r m:=add_le_add (add_le_add le_rfl H) le_rfl
    _=_:=by ring

theorem w_noise_inside {r s ε:ℝ}(hr:0<r)(hs:0≤s)(hsr:s<r)(he:0≤ε)(m:ℕ):
    wNoiseBound ε s r m≤ε/(1-s/r):=by
  unfold wNoiseBound
  rw [div_eq_mul_inv ε]
  exact mul_le_mul_of_nonneg_left (w_geo_bound (div_nonneg hs hr.le) ((div_lt_one hr).mpr hsr) m) he

theorem w_noise_on {r ε:ℝ}(hr:0<r)(m:ℕ):
    wNoiseBound ε r r m=ε*(m+1:ℝ):=by
  simp [wNoiseBound,wGeo,hr.ne']

theorem w_noise_outside {r s ε:ℝ}(hr:0<r)(hrs:r<s)(m:ℕ):
    wNoiseBound ε s r m=ε*((s/r)^(m+1)-1)/(s/r-1):=by
  have hq:1<s/r:=(one_lt_div hr).mpr hrs
  unfold wNoiseBound wGeo
  rw [geom_sum_eq (ne_of_gt hq)]
  ring

theorem w_numeric_terms (ε:ℝ):
    wTailBound 1 1 2 2=1/4 ∧ wAliasBound 1 (1/2) 1 2 4 2=7/1020 ∧
      wNoiseBound ε 1 (1/2) 2=7*ε:=by
  norm_num [wTailBound,wAliasBound,wNoiseBound,wGeo,Finset.sum_range_succ]
  ring

theorem w_numeric_error (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall 0 2))
    (hM:∀ z∈closedBall (0:ℂ) 2,‖f z‖≤1)(η:ℕ→ℂ)(ε:ℝ)(hη:∀ k<4,‖η k‖≤ε):
    wErr f 4 2 (1/2) 1 η≤1/4+7/1020+7*ε:=by
  have H:=w_sup_bound f (R:=(2:ℝ≥0)) (by norm_num) hf 1 hM
    (by norm_num:0<(1:ℝ)/2) (by norm_num:(1:ℝ)/2<2) (by norm_num:0≤(1:ℝ)) (by norm_num:(1:ℝ)<2)
    (by decide:2<4) η ε hη
  obtain ⟨h1,h2,h3⟩:=w_numeric_terms ε
  change wErr f 4 2 (1/2) 1 η≤wTailBound 1 1 2 2+wAliasBound 1 (1/2) 1 2 4 2+wNoiseBound ε 1 (1/2) 2 at H
  rwa [h1,h2,h3] at H

theorem w_numeric_alias_strict {N:ℕ}(hN:4<N):
    wAliasBound 1 (1/2) 1 2 N 2<wAliasBound 1 (1/2) 1 2 4 2:=by
  have hh:((1:ℝ)/4)^N<((1:ℝ)/4)^4:=pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hN
  have hp:0<1-((1:ℝ)/4)^N:=by linarith
  have hp4:0<1-((1:ℝ)/4)^4:=by norm_num
  have H:((1:ℝ)/4)^N/(1-((1:ℝ)/4)^N)<((1:ℝ)/4)^4/(1-((1:ℝ)/4)^4):=by
    apply (div_lt_div_iff₀ hp hp4).mpr
    nlinarith
  unfold wAliasBound
  norm_num only [one_mul,show (1:ℝ)/2/2=1/4 by norm_num]
  norm_num at H
  exact mul_lt_mul_of_pos_right H (by norm_num [wGeo,Finset.sum_range_succ])

/-- Math Workspace anchor: h-cd951cb24d4cb547
实例 r=1/2,R=2,s=1,N=4,m=2,M=1：真实三项分别1/4、7/1020、7ε，实际截断 supremum 统一上界为其和；固定m=2继续加N仅混叠界严格下降。 -/
theorem w_numeric_larger (f:ℂ→ℂ)(hf:DifferentiableOn ℂ f (closedBall 0 2))
    (hM:∀ z∈closedBall (0:ℂ) 2,‖f z‖≤1){N:ℕ}(hN:4<N)(η:ℕ→ℂ)(ε:ℝ)(hη:∀ k<N,‖η k‖≤ε):
    wErr f N 2 (1/2) 1 η≤1/4+wAliasBound 1 (1/2) 1 2 N 2+7*ε ∧
      wAliasBound 1 (1/2) 1 2 N 2<7/1020:=by
  have H:=w_sup_bound f (R:=(2:ℝ≥0)) (by norm_num) hf 1 hM
    (by norm_num:0<(1:ℝ)/2) (by norm_num:(1:ℝ)/2<2) (by norm_num:0≤(1:ℝ)) (by norm_num:(1:ℝ)<2)
    (by omega:2<N) η ε hη
  obtain ⟨h1,h2,h3⟩:=w_numeric_terms ε
  have hb:=w_numeric_alias_strict hN
  change wErr f N 2 (1/2) 1 η≤wTailBound 1 1 2 2+wAliasBound 1 (1/2) 1 2 N 2+wNoiseBound ε 1 (1/2) 2 at H
  rw [h1,h3] at H
  exact ⟨H,hb.trans_eq h2⟩

end
end MathLibrary.ApproximationTheory.CircleTaylorTruncation
