import MathLibrary.ApproximationTheory.CircleTaylorTruncation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.CircleTaylorInterpolation
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.CircleTaylorAlias MathLibrary.ApproximationTheory.CircleTaylorNoise
open MathLibrary.ApproximationTheory.CircleTaylorTruncation
open scoped BigOperators Topology NNReal ENNReal
noncomputable section

def xInterp (N:ℕ)(r:ℝ)(d:ℕ→ℂ):ℂ[X]:=∑ k∈Finset.range N,C (uEstimate N r d k)*X^k

theorem x_interp_eval (N:ℕ)(r:ℝ)(d:ℕ→ℂ)(z:ℂ):
    (xInterp N r d).eval z=∑ k∈Finset.range N,uEstimate N r d k*z^k:=by
  simp [xInterp,Polynomial.eval_finset_sum]

theorem x_interp_degree {N:ℕ}(hN:0<N)(r:ℝ)(d:ℕ→ℂ):
    (xInterp N r d).natDegree<N:=by
  have h:(xInterp N r d).natDegree≤N-1:=by
    unfold xInterp
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
      have h:=Finset.mem_range.mp hk
      omega)
  omega

theorem x_eval_inverse_term {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(d:ℕ→ℂ)(j k:ℕ):
    uEstimate N r d k*(uNode N r j)^k=
      (N:ℂ)⁻¹*∑ l∈Finset.range N,d l*(uRoot N^(k*j)/uRoot N^(k*l)):=by
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  have hrC:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  rw [uEstimate,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [uNode,mul_pow,←pow_mul,Nat.mul_comm j k,Nat.mul_comm l k]
  field_simp [hNC,hrC,u_root_ne hN]

theorem x_interp_node {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(d:ℕ→ℂ){j:ℕ}(hj:j<N):
    (xInterp N r d).eval (uNode N r j)=d j:=by
  rw [x_interp_eval]
  simp_rw [x_eval_inverse_term hN hr d j]
  rw [←Finset.mul_sum,Finset.sum_comm,Finset.mul_sum]
  calc
    _=∑ l∈Finset.range N,d l*((N:ℂ)⁻¹*∑ k∈Finset.range N,uRoot N^(k*j)/uRoot N^(k*l)):=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [←Finset.mul_sum]
      ring
    _=∑ l∈Finset.range N,if j=l then d l else 0:=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [u_orth hN (Finset.mem_range.mp hl) j,Nat.mod_eq_of_lt hj]
      split_ifs <;> simp
    _=_:=by simp [hj]

theorem x_node_injective {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r):
    InjOn (uNode N r) (↑(Finset.range N):Set ℕ):=by
  intro a ha b hb he
  have ha':a<N:=Finset.mem_range.mp ha
  have hb':b<N:=Finset.mem_range.mp hb
  exact (u_root_primitive hN).pow_inj ha' hb'
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he)

theorem x_interp_eq_lagrange {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(d:ℕ→ℂ):
    xInterp N r d=Lagrange.interpolate (Finset.range N) (uNode N r) d:=by
  apply Lagrange.eq_interpolate_of_eval_eq d (x_node_injective hN hr)
  · rw [Finset.card_range]
    by_cases hp:xInterp N r d=0
    · simp [hp]
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).mp (x_interp_degree hN r d)
  · intro j hj
    exact x_interp_node hN hr d (Finset.mem_range.mp hj)

theorem x_interp_unique {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(d:ℕ→ℂ)(P:ℂ[X])
    (hP:P.degree<N)(he:∀ j<N,P.eval (uNode N r j)=d j):P=xInterp N r d:=by
  rw [x_interp_eq_lagrange hN hr]
  apply Lagrange.eq_interpolate_of_eval_eq d (x_node_injective hN hr) (by simpa using hP)
  intro j hj
  exact he j (Finset.mem_range.mp hj)

/-- Math Workspace anchor: h-d86a4b0187c03374
实际 N 个互异圆周采样点的唯一完整 DFT 插值多项式（包括带任意噪声的数据），低阶截断不必逐点插值；真实解析 f(z)=1/(1−z/L) 的 Cauchy Taylor 系数及精确混叠公式。 -/
theorem x_noisy_full (f:ℂ→ℂ){N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(η:ℕ→ℂ):
    wTrunc f N (N-1) r η=xInterp N r (fun j=>f (uNode N r j)+η j) ∧
      (∀ j<N,(wTrunc f N (N-1) r η).eval (uNode N r j)=f (uNode N r j)+η j) ∧
      ∀ P:ℂ[X], P.degree<N→(∀ j<N,P.eval (uNode N r j)=f (uNode N r j)+η j)→
        P=wTrunc f N (N-1) r η:=by
  have he:wTrunc f N (N-1) r η=xInterp N r (fun j=>f (uNode N r j)+η j):=by
    simp only [wTrunc,xInterp,vNoisy,Nat.sub_add_cancel (by omega:1≤N)]
  refine ⟨he,?_,?_⟩
  · intro j hj
    rw [he]
    exact x_interp_node hN hr _ hj
  · intro P hP hE
    rw [he]
    exact x_interp_unique hN hr _ P hP hE

theorem x_short_truncation_example {N m:ℕ}(hm:m+1<N){r:ℝ}(hr:0<r):
    wTrunc (fun z:ℂ=>z^(m+1)) N m r (fun _=>0)=0 ∧
      (wTrunc (fun z:ℂ=>z^(m+1)) N m r (fun _=>0)).eval (uNode N r 0)≠(uNode N r 0)^(m+1):=by
  have hN:0<N:=by omega
  have hP:(X^(m+1):ℂ[X]).natDegree<N:=by simpa using hm
  have he:wTrunc (fun z:ℂ=>z^(m+1)) N m r (fun _=>0)=0:=by
    unfold wTrunc
    apply Finset.sum_eq_zero
    intro k hk
    have hk':k<m+1:=Finset.mem_range.mp hk
    have H:=u_alias_poly (N:=N) (k:=k) hN (hk'.trans hm) hr (X^(m+1):ℂ[X]) hP
    have H0:uExact (fun z:ℂ=>z^(m+1)) N r k=0:=by
      simpa [Polynomial.coeff_X_pow,show k≠m+1 by omega] using H
    have H1:vNoisy (fun z:ℂ=>z^(m+1)) N r (fun _=>0) k=0:=by simpa [vNoisy,uExact] using H0
    simp [H1]
  refine ⟨he,?_⟩
  rw [he,Polynomial.eval_zero,uNode,pow_zero,mul_one]
  exact (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')).symm

def xGeom (L:ℝ)(z:ℂ):ℂ:=(1-z/(L:ℂ))⁻¹
def xSeries (L:ℝ):FormalMultilinearSeries ℂ ℂ ℂ:=
  FormalMultilinearSeries.ofScalars ℂ (fun k:ℕ=>((L:ℂ)⁻¹)^k)

theorem x_geom_hasSum {L:ℝ}(hL:0<L)(z:ℂ)(hz:‖z‖<L):
    HasSum (fun k:ℕ=>((L:ℂ)⁻¹)^k*z^k) (xGeom L z):=by
  have H:‖z/(L:ℂ)‖<1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
    exact (div_lt_one hL).mpr hz
  simpa [xGeom,div_eq_mul_inv,mul_pow,mul_comm] using (hasSum_geometric_of_norm_lt_one H)

theorem x_geom_differentiable {L:ℝ}{R:ℝ≥0}(hL:0<L)(hRL:(R:ℝ)<L):
    DifferentiableOn ℂ (xGeom L) (closedBall (0:ℂ) R):=by
  unfold xGeom
  apply ((differentiable_const (1:ℂ)).sub (differentiable_id.div_const (L:ℂ))).differentiableOn.inv
  intro z hz he
  have hZ:‖z‖≤(R:ℝ):=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have h:‖z/(L:ℂ)‖<1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
    exact (div_lt_one hL).mpr (hZ.trans_lt hRL)
  change 1-z/(L:ℂ)=0 at he
  have he':z/(L:ℂ)=1:=by rw [sub_eq_zero] at he;exact he.symm
  rw [he',norm_one] at h
  exact (lt_irrefl (1:ℝ)) h

theorem x_geom_series {L:ℝ}{R:ℝ≥0}(hL:0<L)(hR:0<R)(hRL:(R:ℝ)<L):
    HasFPowerSeriesOnBall (xGeom L) (xSeries L) 0 R:=by
  constructor
  · apply (xSeries L).le_radius_of_bound 1
    intro k
    rw [xSeries,FormalMultilinearSeries.ofScalars_norm,norm_pow,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hL,←mul_pow]
    have h: L⁻¹*(R:ℝ)≤1:=by
      calc _=(R:ℝ)/L:=by ring
           _≤1:=(div_le_one hL).mpr hRL.le
    exact pow_le_one₀ (by positivity) h
  · exact ENNReal.coe_pos.mpr hR
  · intro z hz
    have hz':‖z‖<(R:ℝ):=by simpa only [←coe_nnnorm,mem_eball_zero_iff,enorm_lt_coe,NNReal.coe_lt_coe] using hz
    simpa [xSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using x_geom_hasSum hL z (hz'.trans hRL)

theorem x_geom_coeff {L:ℝ}{R:ℝ≥0}(hL:0<L)(hR:0<R)(hRL:(R:ℝ)<L)(k:ℕ):
    uCoeff (xGeom L) R k=((L:ℂ)⁻¹)^k:=by
  have h1:=((x_geom_differentiable hL hRL).hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have h2:=(x_geom_series hL hR hRL).hasFPowerSeriesAt
  have h:=h1.eq_formalMultilinearSeries h2
  simp [uCoeff,h,xSeries,smul_eq_mul]

theorem x_geom_alias {N k:ℕ}(hN:0<N)(hk:k<N){r L:ℝ}(hr:0<r)(hrL:r<L):
    uExact (xGeom L) N r k=((L:ℂ)⁻¹)^k/(1-((r:ℂ)/(L:ℂ))^N):=by
  have hL:0<L:=hr.trans hrL
  let q:ℂ:=((r:ℂ)/(L:ℂ))^N
  have hq:‖q‖<1:=by
    unfold q
    rw [norm_pow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos hL]
    exact pow_lt_one₀ (div_nonneg hr.le hL.le) ((div_lt_one hL).mpr hrL) hN.ne'
  unfold uExact
  rw [u_alias_raw hN hk hr (fun j:ℕ=>((L:ℂ)⁻¹)^j) _ (fun j _=>x_geom_hasSum hL _ (by rw [u_node_norm hN hr.le];exact hrL))]
  have H:∀ t:ℕ,((L:ℂ)⁻¹)^(t*N+k)*(r:ℂ)^(t*N)=((L:ℂ)⁻¹)^k*q^t:=by
    intro t
    rw [pow_add]
    unfold q
    rw [←pow_mul,Nat.mul_comm N t,div_eq_mul_inv,mul_pow]
    ring
  simp_rw [H]
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hq]
  rfl

theorem x_geom_common_factor {N k:ℕ}(hN:0<N)(hk:k<N){r L:ℝ}(hr:0<r)
    {R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hRL:(R:ℝ)<L):
    uExact (xGeom L) N r k=uCoeff (xGeom L) R k*(1-((r:ℂ)/(L:ℂ))^N)⁻¹:=by
  rw [x_geom_alias hN hk hr (hrR.trans hRL),x_geom_coeff (hr.trans (hrR.trans hRL)) hR hRL]
  rfl

def xP3:ℂ[X]:=C (27/26:ℂ)+C (9/26:ℂ)*X+C (3/26:ℂ)*X^2

theorem x_example_three_coeffs:
    uExact (xGeom 3) 3 1 0=(27/26:ℂ) ∧
    uExact (xGeom 3) 3 1 1=(9/26:ℂ) ∧ uExact (xGeom 3) 3 1 2=(3/26:ℂ):=by
  constructor
  · rw [x_geom_alias (by decide:0<3) (by decide:0<3) (by norm_num:0<(1:ℝ)) (by norm_num:(1:ℝ)<3)]
    norm_num
  constructor
  · rw [x_geom_alias (by decide:0<3) (by decide:1<3) (by norm_num:0<(1:ℝ)) (by norm_num:(1:ℝ)<3)]
    norm_num
  · rw [x_geom_alias (by decide:0<3) (by decide:2<3) (by norm_num:0<(1:ℝ)) (by norm_num:(1:ℝ)<3)]
    norm_num

theorem x_example_three_poly:xInterp 3 1 (fun j=>xGeom 3 (uNode 3 1 j))=xP3:=by
  obtain ⟨h0,h1,h2⟩:=x_example_three_coeffs
  unfold uExact at h0 h1 h2
  simp [xInterp,xP3,Finset.sum_range_succ,h0,h1,h2,add_assoc]

theorem x_example_three_eval (z:ℂ):xP3.eval z=(27+9*z+3*z^2)/26:=by
  simp [xP3]
  ring

theorem x_example_identity (z:ℂ):
    (1-z/3)*xP3.eval z=(1-(z/3)^3)/(1-1/27):=by
  rw [x_example_three_eval]
  ring

theorem x_example_all_roots (z:ℂ)(hz:z^3=1):xP3.eval z=xGeom 3 z:=by
  have hd:1-z/3≠0:=by
    intro he
    have H:z=3:=by linear_combination -3*he
    rw [H] at hz
    norm_num at hz
  have h:=x_example_identity z
  have H:(1-(z/3)^3)/(1-1/27)=1:=by rw [div_pow,hz];norm_num
  rw [H] at h
  change xP3.eval z=(1-z/(3:ℂ))⁻¹
  apply (mul_left_cancel₀ hd)
  rw [h,mul_inv_cancel₀ hd]

/-- Math Workspace anchor: h-482ff157baed5891
真实 f(z)=1/(1−z/3) 的 N=3,r=1 系数27/26、9/26、3/26；实际二次插值多项式 P(z)=(27+9z+3z²)/26，在任意 z³=1 处与 f 相等。 -/
theorem x_example_nodes {j:ℕ}(_hj:j<3):xP3.eval (uRoot 3^j)=xGeom 3 (uRoot 3^j):=by
  have h:(uRoot 3^j)^3=1:=by
    rw [←pow_mul,Nat.mul_comm j 3,pow_mul,(u_root_primitive (by decide:0<3)).pow_eq_one,one_pow]
  exact x_example_all_roots _ h

end
end MathLibrary.ApproximationTheory.CircleTaylorInterpolation
