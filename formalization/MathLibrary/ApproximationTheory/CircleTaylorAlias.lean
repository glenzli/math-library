import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.CircleTaylorAlias
open Set Filter Polynomial Complex Metric
open scoped BigOperators Topology NNReal ENNReal
noncomputable section

def uRoot (N:ℕ):ℂ:=Complex.exp (2*Real.pi*Complex.I/N)
def uNode (N:ℕ)(r:ℝ)(j:ℕ):ℂ:=(r:ℂ)*uRoot N^j
def uCoeff (f:ℂ→ℂ)(R:ℝ)(k:ℕ):ℂ:=cauchyPowerSeries f 0 R k (fun _=>1)
def uEstimate (N:ℕ)(r:ℝ)(d:ℕ→ℂ)(k:ℕ):ℂ:=
  ((N:ℂ)*(r:ℂ)^k)⁻¹*∑ j∈Finset.range N,d j/(uRoot N)^(j*k)
def uExact (f:ℂ→ℂ)(N:ℕ)(r:ℝ)(k:ℕ):ℂ:=uEstimate N r (fun j=>f (uNode N r j)) k

theorem u_root_primitive {N:ℕ}(hN:0<N):IsPrimitiveRoot (uRoot N) N:=Complex.isPrimitiveRoot_exp N hN.ne'

theorem u_root_norm {N:ℕ}(hN:0<N):‖uRoot N‖=1:=(u_root_primitive hN).norm'_eq_one hN.ne'

theorem u_root_ne {N:ℕ}(hN:0<N):uRoot N≠0:=by
  intro h
  have H:=u_root_norm hN
  rw [h,norm_zero] at H
  norm_num at H

theorem u_node_norm {N:ℕ}{r:ℝ}(hN:0<N)(hr:0≤r)(j:ℕ):‖uNode N r j‖=r:=by
  simp [uNode,norm_pow,u_root_norm hN,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem u_root_mod {N:ℕ}(hN:0<N)(l:ℕ):(uRoot N)^l=(uRoot N)^(l%N):=by
  calc
    _=(uRoot N)^(l%N+N*(l/N)):=by rw [Nat.mod_add_div]
    _=_:=by rw [pow_add,pow_mul,(u_root_primitive hN).pow_eq_one,one_pow,mul_one]

theorem u_orth {N k:ℕ}(hN:0<N)(hk:k<N)(l:ℕ):
    (N:ℂ)⁻¹*(∑ j∈Finset.range N,(uRoot N)^(j*l)/(uRoot N)^(j*k))=
      if l%N=k then 1 else 0:=by
  have hz:=u_root_ne hN
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  let b:ℂ:=(uRoot N)^l/(uRoot N)^k
  have hbN:b^N=1:=by
    unfold b
    rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm l N,Nat.mul_comm k N,pow_mul,pow_mul,
      (u_root_primitive hN).pow_eq_one,one_pow,one_pow,one_div_one]
  have hb:b=1↔l%N=k:=by
    unfold b
    rw [div_eq_one_iff_eq (pow_ne_zero _ hz),u_root_mod hN l]
    constructor
    · exact (u_root_primitive hN).pow_inj (Nat.mod_lt _ hN) hk
    · intro h;rw [h]
  have H:∑ j∈Finset.range N,(uRoot N)^(j*l)/(uRoot N)^(j*k)=∑ j∈Finset.range N,b^j:=by
    apply Finset.sum_congr rfl
    intro j hj
    unfold b
    rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm l j,Nat.mul_comm k j]
  rw [H]
  by_cases h:l%N=k
  · rw [if_pos h,hb.mpr h]
    simp [hNC]
  · rw [if_neg h,geom_sum_eq (fun he=>h (hb.mp he)),hbN,sub_self,zero_div,mul_zero]

theorem u_coeff_apply (f:ℂ→ℂ)(R:ℝ)(k:ℕ)(z:ℂ):
    cauchyPowerSeries f 0 R k (fun _=>z)=uCoeff f R k*z^k:=by
  simp [cauchyPowerSeries,uCoeff,ContinuousMultilinearMap.mkPiRing_apply,smul_eq_mul,mul_comm]

theorem u_taylor_hasSum (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(z:ℂ)(hz:‖z‖<(R:ℝ)):
    HasSum (fun k=>uCoeff f R k*z^k) (f z):=by
  have hball:z∈eball (0:ℂ) (R:ℝ≥0∞):=by
    simpa only [← coe_nnnorm, mem_eball_zero_iff, NNReal.coe_lt_coe, enorm_lt_coe] using hz
  have H:=(hf.hasFPowerSeriesOnBall hR).hasSum hball
  simpa only [u_coeff_apply,zero_add] using H

theorem u_coeff_factorial (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(k:ℕ):
    (k.factorial:ℂ)*uCoeff f R k=iteratedDeriv k f 0:=by
  have H:=(hf.hasFPowerSeriesOnBall hR).factorial_smul (1:ℂ) k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Finset.prod_const_one,one_smul] at H
  simpa [uCoeff,nsmul_eq_mul] using H

theorem u_coeff_bound (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R))(M:ℝ)
    (hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M)(k:ℕ):
    ‖uCoeff f R k‖≤M*((R:ℝ)⁻¹)^k:=by
  have hRr:0<(R:ℝ):=hR
  have hh:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hRr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl (fun z hz=>hM z (sphere_subset_closedBall hz))
  rw [←u_coeff_factorial f hR hf k,norm_mul] at hh
  simp only [Complex.norm_natCast] at hh
  have hp:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have H:(k.factorial:ℝ)*‖uCoeff f R k‖≤(k.factorial:ℝ)*(M/(R:ℝ)^k):=by
    simpa only [mul_div_assoc] using hh
  have H':‖uCoeff f R k‖≤M/(R:ℝ)^k:=le_of_mul_le_mul_left H hp
  simpa [div_eq_mul_inv,inv_pow] using H'

theorem u_term_bound (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM0:0≤M)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M)
    {r:ℝ}(_hr:0≤r)(z:ℂ)(hz:z∈closedBall (0:ℂ) r)(k:ℕ):
    ‖uCoeff f R k*z^k‖≤M*(r/(R:ℝ))^k:=by
  have hRr:0<(R:ℝ):=hR
  have hZ:‖z‖≤r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  rw [norm_mul,norm_pow]
  calc
    _≤(M*((R:ℝ)⁻¹)^k)*r^k:=mul_le_mul (u_coeff_bound f hR hf M hM k)
      (pow_le_pow_left₀ (norm_nonneg _) hZ _) (pow_nonneg (norm_nonneg _) _) (by positivity)
    _=_:=by rw [div_eq_mul_inv,mul_pow];ring

theorem u_uniform_taylor (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM0:0≤M)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M)
    {r:ℝ}(hr:0≤r)(hrR:r<(R:ℝ)):
    HasSumUniformlyOn (fun k z=>uCoeff f R k*z^k) f (closedBall 0 r):=by
  have hRr:0<(R:ℝ):=hR
  have hs:Summable (fun k:ℕ=>M*(r/(R:ℝ))^k):=
    (summable_geometric_of_lt_one (div_nonneg hr hRr.le) ((div_lt_one hRr).mpr hrR)).mul_left _
  have H:=HasSumUniformlyOn.of_norm_le_summable hs
    (fun k z hz=>u_term_bound f hR hf M hM0 hM hr z hz k)
  apply H.congr_right
  intro z hz
  have hZ:‖z‖≤r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  exact (u_taylor_hasSum f hR hf z (hZ.trans_lt hrR)).tsum_eq

theorem u_sum_hasSum (S:Finset ℕ)(a:ℕ→ℕ→ℂ)(d:ℕ→ℂ)
    (h:∀ j∈S,HasSum (a j) (d j)):
    HasSum (fun l=>∑ j∈S,a j l) (∑ j∈S,d j):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert j S hj ih=>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))

theorem u_filter_split {N k:ℕ}(hN:0<N)(hk:k<N)(a:ℕ→ℂ)
    (h:Summable (fun l=>if l%N=k then a l else 0)):
    (∑' l:ℕ,if l%N=k then a l else 0)=∑' q:ℕ,a (q*N+k):=by
  classical
  letI:NeZero N:=⟨hN.ne'⟩
  let g:ℕ→ℂ:=fun l=>if l%N=k then a l else 0
  let e:=Nat.divModEquiv N
  have hg:Summable g:=h
  have hh:Summable (g ∘ e.symm):=(e.symm.summable_iff (f:=g)).mpr hg
  calc
    _=(∑' p:ℕ×Fin N,g (e.symm p)):=(e.symm.tsum_eq g).symm
    _=∑' q:ℕ,∑' t:Fin N,g (e.symm (q,t)):=hh.tsum_prod
    _=_:=by
      apply tsum_congr
      intro q
      rw [tsum_fintype]
      let i:Fin N:=⟨k,hk⟩
      rw [Finset.sum_eq_single i]
      · change g (q*N+k)=a (q*N+k)
        simp [g,Nat.mul_add_mod_of_lt hk]
      · intro j hj hji
        change g (q*N+(j:ℕ))=0
        have hne:(j:ℕ)≠k:=fun he=>hji (Fin.ext he)
        simp [g,Nat.mul_add_mod_of_lt j.isLt,hne]
      · simp

theorem u_alias_raw {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)(a d:ℕ→ℂ)
    (hdata:∀ j<N,HasSum (fun l=>a l*(uNode N r j)^l) (d j)):
    uEstimate N r d k=∑' q:ℕ,a (q*N+k)*(r:ℂ)^(q*N):=by
  classical
  have hRC:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  have hTerm:∀ j∈Finset.range N,HasSum
      (fun l=>a l*(uNode N r j)^l/(uRoot N)^(j*k)) (d j/(uRoot N)^(j*k)):=by
    intro j hj
    exact (hdata j (Finset.mem_range.mp hj)).div_const _
  have H:HasSum (fun l=>(N:ℂ)⁻¹*∑ j∈Finset.range N,a l*(uNode N r j)^l/(uRoot N)^(j*k))
      ((N:ℂ)⁻¹*∑ j∈Finset.range N,d j/(uRoot N)^(j*k)):=
    (u_sum_hasSum _ _ _ hTerm).mul_left _
  have Hterm (l:ℕ):(N:ℂ)⁻¹*(∑ j∈Finset.range N,a l*(uNode N r j)^l/(uRoot N)^(j*k))=
      if l%N=k then a l*(r:ℂ)^l else 0:=by
    have H':(∑ j∈Finset.range N,a l*(uNode N r j)^l/(uRoot N)^(j*k))=
      (a l*(r:ℂ)^l)*(∑ j∈Finset.range N,(uRoot N)^(j*l)/(uRoot N)^(j*k)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [uNode,mul_pow,←pow_mul,div_eq_mul_inv,div_eq_mul_inv]
      ring
    rw [H']
    calc
      _=(a l*(r:ℂ)^l)*((N:ℂ)⁻¹*(∑ j∈Finset.range N,(uRoot N)^(j*l)/(uRoot N)^(j*k))):=by ring
      _=_:=by rw [u_orth hN hk];split_ifs <;> simp
  have HA:HasSum (fun l=>if l%N=k then a l*(r:ℂ)^l else 0)
      ((N:ℂ)⁻¹*∑ j∈Finset.range N,d j/(uRoot N)^(j*k)):=H.congr_fun (fun l=>(Hterm l).symm)
  have HB:=HA.mul_left ((r:ℂ)^k)⁻¹
  have HC:HasSum (fun l=>if l%N=k then ((r:ℂ)^k)⁻¹*(a l*(r:ℂ)^l) else 0) (uEstimate N r d k):=by
    have heq:((r:ℂ)^k)⁻¹*((N:ℂ)⁻¹*∑ j∈Finset.range N,d j/(uRoot N)^(j*k))=uEstimate N r d k:=by
      unfold uEstimate
      rw [mul_inv]
      ring
    rw [←heq]
    simpa only [mul_ite,mul_zero] using HB
  calc
    _=∑' l:ℕ,if l%N=k then ((r:ℂ)^k)⁻¹*(a l*(r:ℂ)^l) else 0:=HC.tsum_eq.symm
    _=∑' q:ℕ,((r:ℂ)^k)⁻¹*(a (q*N+k)*(r:ℂ)^(q*N+k)):=u_filter_split hN hk _ HC.summable
    _=_:=by
      apply tsum_congr
      intro q
      rw [pow_add]
      field_simp [hRC]

theorem u_alias_exact {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hf:DifferentiableOn ℂ f (closedBall 0 R)):
    uExact f N r k=∑' q:ℕ,uCoeff f R (k+q*N)*(r:ℂ)^(q*N):=by
  unfold uExact
  rw [u_alias_raw hN hk hr (uCoeff f R) _ (fun j _=>u_taylor_hasSum f hR hf _ (by rw [u_node_norm hN hr.le];exact hrR))]
  exact tsum_congr (fun q=>by rw [Nat.add_comm k])

/-- Math Workspace anchor: h-d507479573a987ce
真实单位根正交、模 N 同余项的精确级数混叠式；对次数<N的任意真实复多项式精确恢复每个系数。 -/
theorem u_alias_poly {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)(P:ℂ[X])(hP:P.natDegree<N):
    uExact (fun z=>P.eval z) N r k=P.coeff k:=by
  have hdata:∀ j<N,HasSum (fun l=>P.coeff l*(uNode N r j)^l) (P.eval (uNode N r j)):=by
    intro j hj
    rw [Polynomial.eval_eq_sum_range' hP]
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    have hn:N≤l:=by simpa using hl
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_le hn)]
  unfold uExact
  rw [u_alias_raw hN hk hr P.coeff _ hdata,tsum_eq_single 0]
  · simp
  · intro q hq
    have hp:1≤q:=by omega
    have hh:N≤q*N+k:=by
      have H:=Nat.mul_le_mul_right N hp
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_le hh)]

theorem u_alias_term_bound {N k:ℕ}{r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M)(q:ℕ):
    ‖uCoeff f R (k+q*N)*(r:ℂ)^(q*N)‖≤M*((R:ℝ)⁻¹)^k*((r/(R:ℝ))^N)^q:=by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  calc _≤(M*((R:ℝ)⁻¹)^(k+q*N))*r^(q*N):=
         mul_le_mul_of_nonneg_right (u_coeff_bound f hR hf M hM _) (pow_nonneg hr.le _)
       _=_:=by
         rw [pow_add,←pow_mul,Nat.mul_comm N q, div_eq_mul_inv,mul_pow]
         ring

theorem u_alias_tail {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M):
    uExact f N r k-uCoeff f R k=∑' q:ℕ,uCoeff f R (k+(q+1)*N)*(r:ℂ)^((q+1)*N):=by
  have hRr:0<(R:ℝ):=hR
  let q0:ℝ:=(r/(R:ℝ))^N
  have hq:0≤q0:=pow_nonneg (div_nonneg hr.le hRr.le) _
  have hq':q0<1:=pow_lt_one₀ (div_nonneg hr.le hRr.le) ((div_lt_one hRr).mpr hrR) hN.ne'
  have hs:Summable (fun q:ℕ=>M*((R:ℝ)⁻¹)^k*q0^q):=
    (summable_geometric_of_lt_one hq hq').mul_left _
  have hS:Summable (fun q:ℕ=>uCoeff f R (k+q*N)*(r:ℂ)^(q*N)):=
    (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (u_alias_term_bound hr f hR hf M hM) hs).of_norm
  rw [u_alias_exact hN hk hr f hR hrR hf,hS.tsum_eq_zero_add]
  simp

/-- Math Workspace anchor: h-cd84524530eaeae5
真实任意完整均匀圆周采样的 Cauchy–Taylor 系数及精确混叠恒等，实际解析函数系数混叠误差 MR⁻ᵏ(r/R)ᴺ/(1−(r/R)ᴺ)，固定 k 的几何衰减。 -/
theorem u_alias_error {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M):
    ‖uExact f N r k-uCoeff f R k‖≤M*((R:ℝ)⁻¹)^k*((r/(R:ℝ))^N/(1-(r/(R:ℝ))^N)):=by
  have hRr:0<(R:ℝ):=hR
  let q0:ℝ:=(r/(R:ℝ))^N
  have hq:0≤q0:=pow_nonneg (div_nonneg hr.le hRr.le) _
  have hq':q0<1:=pow_lt_one₀ (div_nonneg hr.le hRr.le) ((div_lt_one hRr).mpr hrR) hN.ne'
  have hh:∀ q:ℕ,‖uCoeff f R (k+(q+1)*N)*(r:ℂ)^((q+1)*N)‖≤
      (M*((R:ℝ)⁻¹)^k*q0)*q0^q:=by
    intro q
    have H:=u_alias_term_bound (N:=N) (k:=k) hr f hR hf M hM (q+1)
    change _≤M*((R:ℝ)⁻¹)^k*q0^(q+1) at H
    refine H.trans_eq ?_
    rw [pow_succ]
    ring
  have hS:Summable (fun q:ℕ=>(M*((R:ℝ)⁻¹)^k*q0)*q0^q):=
    (summable_geometric_of_lt_one hq hq').mul_left _
  have hsn:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hh hS
  rw [u_alias_tail hN hk hr f hR hrR hf M hM]
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hh hS).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq']
  change M*((R:ℝ)⁻¹)^k*q0*(1-q0)⁻¹=M*((R:ℝ)⁻¹)^k*(q0/(1-q0))
  ring

theorem u_alias_converges (k:ℕ){r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M):
    Tendsto (fun N:ℕ=>‖uExact f N r k-uCoeff f R k‖) atTop (𝓝 0):=by
  have hRr:0<(R:ℝ):=hR
  have hpow:=tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hRr.le) ((div_lt_one hRr).mpr hrR)
  have hden:Tendsto (fun N:ℕ=>1-(r/(R:ℝ))^N) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.sub hpow
  have hT:Tendsto (fun N:ℕ=>M*((R:ℝ)⁻¹)^k*((r/(R:ℝ))^N/(1-(r/(R:ℝ))^N))) atTop (𝓝 0):=by
    simpa using (hpow.div hden one_ne_zero).const_mul (M*((R:ℝ)⁻¹)^k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [eventually_ge_atTop (k+1)] with N hN
    exact u_alias_error (by omega) (by omega) hr f hR hrR hf M hM

end
end MathLibrary.ApproximationTheory.CircleTaylorAlias
