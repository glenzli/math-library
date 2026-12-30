import MathLibrary.ApproximationTheory.PeriodicTrapezoid
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.BilateralSpectralSampling
open Set Filter Metric Complex Function
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open scoped Topology BigOperators
noncomputable section

def dSample (N:ℕ)(k:ℤ)(f:ℂ→ℂ):ℂ:=qQ N (fun z=>f z*pExp (-k) z)
def dPoly (m:ℕ)(c:ℤ→ℂ)(z:ℂ):ℂ:=∑ k∈pCut m,c k*pExp k z
def dRecover (N m:ℕ)(f:ℂ→ℂ):ℂ→ℂ:=dPoly m (fun k=>dSample N k f)
def dErr (M a:ℝ)(N:ℕ)(k:ℤ):ℝ:=
  2*M*Real.exp (-a*((N:ℝ)-k.natAbs))/(1-Real.exp (-a*N))
def dNyquist (m:ℕ)(z:ℂ):ℂ:=pExp (m:ℤ) z-pExp (-(m:ℤ)) z

theorem d_exp_add (k l:ℤ)(z:ℂ):pExp (k+l) z=pExp k z*pExp l z:=by
  unfold pExp
  rw [←Complex.exp_add]
  congr 1;push_cast;ring

theorem d_exp_zadd (k:ℤ)(z w:ℂ):pExp k (z+w)=pExp k z*pExp k w:=by
  unfold pExp
  rw [←Complex.exp_add]
  congr 1;ring

theorem d_exp_neg_z (k:ℤ)(z:ℂ):pExp (-k) z=pExp k (-z):=by
  unfold pExp
  congr 1;push_cast;ring

theorem d_modulated_class {M a:ℝ}(hM:0≤M)(_ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ):
    pClass (M*Real.exp (a*k.natAbs)) a (fun z=>f z*pExp (-k) z):=by
  have hd:=q_mode_entire (-k)
  refine ⟨hf.1.mul hd.differentiableOn,hf.2.1.mul hd.continuous.continuousOn,?_,?_⟩
  · intro z hz
    change f (z+(2*Real.pi:ℝ))*pExp (-k) (z+(2*Real.pi:ℝ))=f z*pExp (-k) z
    rw [hf.2.2.1 z hz,p_exp_periodic]
  · intro z hz
    rw [norm_mul,p_exp_norm,Int.cast_neg,neg_neg]
    apply mul_le_mul (hf.2.2.2 z hz) _ (Real.exp_pos _).le hM
    apply Real.exp_le_exp.mpr
    have hz':|z.im|≤a:=hz
    calc
      _≤|(k:ℝ)*z.im|:=le_abs_self _
      _=|(k:ℝ)| * |z.im|:=abs_mul _ _
      _≤a*k.natAbs:=by rw [p_abs_cast];nlinarith [show 0≤(k.natAbs:ℝ) by positivity]

theorem d_modulated_coeff (f:ℂ→ℂ)(k l:ℤ):
    pCoeff (fun z=>f z*pExp (-k) z) l=pCoeff f (k+l):=by
  unfold pCoeff
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change f (x:ℂ)*pExp (-k) (x:ℂ)*pExp (-l) (x:ℂ)=f (x:ℂ)*pExp (-(k+l)) (x:ℂ)
  rw [neg_add,d_exp_add,mul_assoc]

theorem d_alias {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f){N:ℕ}(hN:0<N)(k:ℤ):
    dSample N k f=∑' l:ℤ,pCoeff f (k+l*(N:ℤ)):=by
  unfold dSample
  rw [q_alias (M:=M*Real.exp (a*k.natAbs)) (by positivity) ha _ (d_modulated_class hM ha f hf k) hN]
  simp_rw [d_modulated_coeff]

theorem d_abs_shift (k l:ℤ)(N:ℕ):
    (l.natAbs:ℝ)*N-k.natAbs≤((k+l*(N:ℤ)).natAbs:ℝ):=by
  have H:|(l:ℝ)*(N:ℝ)|≤|(k:ℝ)+(l:ℝ)*N|+|(k:ℝ)|:=by
    have H:=abs_sub_le ((k:ℝ)+(l:ℝ)*N) 0 (k:ℝ)
    rw [show (k:ℝ)+(l:ℝ)*N-(k:ℝ)=(l:ℝ)*N by ring,sub_zero,zero_sub,abs_neg] at H
    exact H
  rw [abs_mul,p_abs_cast,abs_of_nonneg (Nat.cast_nonneg N)] at H
  rw [←p_abs_cast k,←p_abs_cast (k+l*(N:ℤ))]
  push_cast
  linarith

theorem d_alias_error {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f){N:ℕ}(hN:0<N)
    (k:ℤ)(_hk:k.natAbs<N):
    ‖dSample N k f-pCoeff f k‖≤dErr M a N k:=by
  let q:=Real.exp (-a*N)
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hq:0≤q:=(Real.exp_pos _).le
  have hq1:q<1:=Real.exp_lt_one_iff.mpr (by nlinarith)
  let A:=M*Real.exp (a*k.natAbs)
  have hB:∀ l:ℤ,‖pCoeff f (k+l*(N:ℤ))‖≤A*q^l.natAbs:=by
    intro l
    refine (p_decay ha f hf _).trans ?_
    unfold A q
    rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    have H:=mul_le_mul_of_nonneg_left (d_abs_shift k l N) ha.le
    nlinarith
  have H:=p_tail_bound hq hq1 (fun l:ℤ=>pCoeff f (k+l*(N:ℤ))) hB 0
  rw [←d_alias hM ha f hf hN] at H
  have hcut:pCut 0={0}:=by ext j;simp [pCut]
  rw [hcut,Finset.sum_singleton,zero_mul,add_zero] at H
  refine H.trans_eq ?_
  unfold dErr A q
  rw [zero_add,pow_one]
  have hE:Real.exp (a*(k.natAbs:ℝ))*Real.exp (-a*N)=Real.exp (-a*((N:ℝ)-k.natAbs)):=by rw [←Real.exp_add];congr 1;ring
  rw [show 2*(M*Real.exp (a*(k.natAbs:ℝ)))*Real.exp (-a*N)=2*M*
      (Real.exp (a*(k.natAbs:ℝ))*Real.exp (-a*N)) by ring,hE]

theorem d_dvd_eq {N:ℕ}{k l:ℤ}(h:(N:ℤ)∣(k-l))(hsmall:(k-l).natAbs<N):k=l:=by
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hsmall))

theorem d_odd_distinct (m:ℕ)(k l:ℤ)(hk:k∈pCut m)(hl:l∈pCut m):
    ((2*m+1:ℕ):ℤ)∣(k-l) ↔ k=l:=by
  constructor
  · intro h
    apply d_dvd_eq h
    have hk':-(m:ℤ)≤k ∧ k≤m:=Finset.mem_Icc.mp hk
    have hl':-(m:ℤ)≤l ∧ l≤m:=Finset.mem_Icc.mp hl
    omega
  · rintro rfl
    simp

theorem d_odd_representatives (m:ℕ)(k:ℤ):
    ∃! l:ℤ,l∈pCut m ∧ ((2*m+1:ℕ):ℤ)∣(k-l):=by
  let N:ℤ:=2*(m:ℤ)+1
  have hN:0<N:=by omega
  let l:ℤ:=(k+(m:ℤ))%N-(m:ℤ)
  have hlo:0≤(k+(m:ℤ))%N:=Int.emod_nonneg _ hN.ne'
  have hhi:(k+(m:ℤ))%N<N:=Int.emod_lt_of_pos _ hN
  have hl:l∈pCut m:=by
    apply Finset.mem_Icc.mpr
    dsimp [l,N] at *
    omega
  have hd:N∣(k-l):=by
    refine ⟨(k+(m:ℤ))/N,?_⟩
    unfold l
    have H:=Int.emod_add_mul_ediv (k+(m:ℤ)) N
    linarith
  have hNcast:((2*m+1:ℕ):ℤ)=N:=by simp [N]
  refine ⟨l,⟨hl,by rwa [hNcast]⟩,?_⟩
  intro j hj
  apply (d_odd_distinct m j l hj.1 hl).mp
  have H:=dvd_sub hj.2 (show ((2*m+1:ℕ):ℤ)∣k-l by rwa [hNcast])
  convert dvd_neg.mpr H using 1; ring

theorem d_sample_mode {N:ℕ}(hN:0<N)(k l:ℤ):
    dSample N k (pExp l)=if (N:ℤ)∣(l-k) then 1 else 0:=by
  unfold dSample
  simp_rw [←d_exp_add,←sub_eq_add_neg]
  exact q_orth hN (l-k)

theorem d_sample_poly {N:ℕ}(hN:0<N)(m:ℕ)(c:ℤ→ℂ)(k:ℤ):
    dSample N k (dPoly m c)=∑ l∈pCut m,c l*(if (N:ℤ)∣(l-k) then 1 else 0):=by
  unfold dSample qQ
  simp only [dPoly,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [mul_assoc,←d_exp_add,←sub_eq_add_neg,←Finset.mul_sum]
  rw [mul_left_comm,q_orth hN]

theorem d_odd_exact (m:ℕ)(c:ℤ→ℂ)(k:ℤ)(hk:k∈pCut m):
    dSample (2*m+1) k (dPoly m c)=c k:=by
  rw [d_sample_poly (by omega)]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l hl hne
    rw [if_neg (fun hd=>hne ((d_odd_distinct m l k hl hk).mp hd)),mul_zero]
  · exact fun h=>False.elim (h hk)

theorem d_I_const_mode (n:ℤ):qI (pExp n)=if n=0 then 1 else 0:=by
  by_cases h:n=0
  · subst n
    simp only [pExp,Int.cast_zero,zero_mul,Complex.exp_zero,qI,intervalIntegral.integral_const]
    simp only [sub_zero,Complex.real_smul]
    push_cast
    have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_pos.ne'
    field_simp [hπ]
    change ((2*Real.pi:ℝ):ℂ)*1=2*(Real.pi:ℂ)
    push_cast; ring
  · rw [if_neg h,q_mode_coeff_zero h]

theorem d_I_sum (S:Finset ℤ)(g:ℤ→ℂ→ℂ)(h:∀ k,Continuous (g k)):
    qI (fun z=>∑ k∈S,g k z)=∑ k∈S,qI (g k):=by
  classical
  induction S using Finset.induction_on with
  | empty => simp [qI]
  | @insert k S hk IH =>
    simp_rw [Finset.sum_insert hk]
    rw [qI_add _ _ (h k) (continuous_finset_sum _ (fun i _=>h i)),IH]

/-- Math Workspace anchor: h-ad3e8f63dd6595e2
真实任意整数频率别名关系和误差，且对奇数点网格和任意支持 −m…m 的三角多项式，真实 Fourier 系数与样本系数都等于原系数。 -/
theorem d_true_coeff (m:ℕ)(c:ℤ→ℂ)(k:ℤ)(hk:k∈pCut m):pCoeff (dPoly m c) k=c k:=by
  change qI (fun z=>dPoly m c z*pExp (-k) z)=c k
  have hfun:(fun z=>dPoly m c z*pExp (-k) z)=(fun z=>∑ l∈pCut m,c l*pExp (l-k) z):=by
    funext z
    unfold dPoly
    rw [Finset.sum_mul]
    simp_rw [mul_assoc,←d_exp_add,←sub_eq_add_neg]
  have H:=d_I_sum (pCut m) (fun l z=>c l*pExp (l-k) z)
    (fun l=>continuous_const.mul (q_mode_entire (l-k)).continuous)
  rw [hfun,H]
  simp_rw [qI_mul,d_I_const_mode]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l hl hne
    rw [if_neg (sub_ne_zero.mpr hne),mul_zero]
  · exact fun h=>False.elim (h hk)

theorem d_odd_recovery (m:ℕ)(c:ℤ→ℂ)(z:ℂ):
    dRecover (2*m+1) m (dPoly m c) z=dPoly m c z:=by
  unfold dRecover dPoly
  apply Finset.sum_congr rfl
  intro k hk
  change dSample (2*m+1) k (dPoly m c)*pExp k z=c k*pExp k z
  rw [d_odd_exact m c k hk]

theorem d_shift_reindex (m:ℕ)(g:ℤ→ℂ):
    ∑ k∈pCut m,g k=∑ t∈Finset.range (2*m+1),g ((t:ℤ)-(m:ℤ)):=by
  symm
  apply Finset.sum_bij (fun (t:ℕ) _=>(t:ℤ)-(m:ℤ))
  · intro t ht
    have H:=Finset.mem_range.mp ht
    apply Finset.mem_Icc.mpr
    omega
  · intro x hx y hy he
    omega
  · intro k hk
    have H:=Finset.mem_Icc.mp hk
    refine ⟨(k+m).toNat,Finset.mem_range.mpr (by omega),?_⟩
    omega
  · intro t ht
    rfl

theorem d_grid_swap {N:ℕ}(hN:0<N)(t j l:ℕ):
    pExp (t:ℤ) ((qGrid N j:ℂ)-(qGrid N l:ℂ))=
      pExp ((j:ℤ)-(l:ℤ)) (qGrid N t:ℂ):=by
  unfold pExp qGrid
  congr 1
  push_cast
  have hn:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hn]

theorem d_grid_kernel (m j l:ℕ)(hj:j<2*m+1)(hl:l<2*m+1):
    ((2*m+1:ℕ):ℂ)⁻¹*(∑ k∈pCut m,pExp k ((qGrid (2*m+1) j:ℂ)-(qGrid (2*m+1) l:ℂ)))=
      if j=l then 1 else 0:=by
  let N:=2*m+1
  have hN:0<N:=by unfold N;omega
  change (N:ℂ)⁻¹*(∑ k∈pCut m,pExp k ((qGrid N j:ℂ)-(qGrid N l:ℂ)))=_
  rw [d_shift_reindex m]
  have hE:∀ t:ℕ,pExp ((t:ℤ)-(m:ℤ)) ((qGrid N j:ℂ)-(qGrid N l:ℂ))=
      pExp (-(m:ℤ)) ((qGrid N j:ℂ)-(qGrid N l:ℂ))*pExp ((j:ℤ)-(l:ℤ)) (qGrid N t:ℂ):=by
    intro t
    rw [sub_eq_add_neg,d_exp_add,d_grid_swap hN,mul_comm]
  simp_rw [hE,←Finset.mul_sum]
  rw [mul_left_comm,q_orth hN]
  by_cases he:j=l
  · subst l
    simp [pExp]
  · have hD:¬(N:ℤ)∣((j:ℤ)-(l:ℤ)):=by
      intro hd
      have hlt:((j:ℤ)-(l:ℤ)).natAbs<N:=by unfold N;omega
      exact he (by exact_mod_cast d_dvd_eq hd hlt)
    simp [he,hD]

/-- Math Workspace anchor: h-ac4bf68f1ea719b4
真实整数频率采样系数的精确双边混叠及解析误差界，奇数 N=2m+1 所有频率模 N 唯一代表，真实三角多项式系数/反演精确，任意数据奇数网格插值；偶数 N=2m 最高 ±m 同样本，对称降阶截断一般不插值。 -/
theorem d_odd_interpolates (m:ℕ)(f:ℂ→ℂ)(j:ℕ)(hj:j<2*m+1):
    dRecover (2*m+1) m f (qGrid (2*m+1) j:ℂ)=f (qGrid (2*m+1) j:ℂ):=by
  let N:=2*m+1
  change dRecover N m f (qGrid N j:ℂ)=_
  unfold dRecover dPoly dSample qQ
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he:∀ l∈Finset.range N,
      (∑ k∈pCut m,(N:ℂ)⁻¹*(f (qGrid N l:ℂ)*pExp (-k) (qGrid N l:ℂ))*pExp k (qGrid N j:ℂ))=
      f (qGrid N l:ℂ)*(if j=l then 1 else 0):=by
    intro l hl
    calc
      _=f (qGrid N l:ℂ)*((N:ℂ)⁻¹*∑ k∈pCut m,pExp k ((qGrid N j:ℂ)-(qGrid N l:ℂ))):=by
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [sub_eq_add_neg,d_exp_zadd,←d_exp_neg_z]
        ring
      _=_:=by rw [d_grid_kernel m j l hj (Finset.mem_range.mp hl)]
  rw [Finset.sum_congr rfl he,Finset.sum_eq_single j]
  · simp [N]
  · intro l _ h
    simp [Ne.symm h]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hj))

theorem d_even_phase {m:ℕ}(hm:0<m)(j:ℕ):
    pExp (m:ℤ) (qGrid (2*m) j:ℂ)=(-1:ℂ)^j ∧
    pExp (-(m:ℤ)) (qGrid (2*m) j:ℂ)=(-1:ℂ)^j:=by
  have hmc:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  have hp:pExp (m:ℤ) (qGrid (2*m) j:ℂ)=Complex.exp ((j:ℂ)*(Real.pi*I)):=by
    unfold pExp qGrid
    congr 1
    push_cast
    field_simp [hmc]
  have hn:pExp (-(m:ℤ)) (qGrid (2*m) j:ℂ)=Complex.exp ((j:ℂ)*(-(Real.pi*I))) :=by
    unfold pExp qGrid
    congr 1
    push_cast
    field_simp [hmc]
  rw [hp,hn,Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_pi_mul_I,Complex.exp_neg,Complex.exp_pi_mul_I]
  simp

theorem d_nyquist_sin (m:ℕ)(z:ℂ):dNyquist m z=2*I*Complex.sin ((m:ℂ)*z):=by
  unfold dNyquist pExp Complex.sin
  push_cast
  rw [show (m:ℂ)*I*z=(m:ℂ)*z*I by ring,show -(m:ℂ)*I*z=(-((m:ℂ)*z))*I by ring]
  rw [show 2*I*((Complex.exp (-((m:ℂ)*z)*I)-Complex.exp ((m:ℂ)*z*I))*I/2)=
      (Complex.exp (-((m:ℂ)*z)*I)-Complex.exp ((m:ℂ)*z*I))*(I*I) by ring,
      Complex.I_mul_I]
  ring

/-- Math Workspace anchor: h-aecc008ed850709a
m>0 时偶数网格 ±m 两频率均取 (−1)^j，差是 2i sin(mz) 的非零整周期函数，所有采样为零；对称保留 |k|≤m−1 的反例不插值。 -/
theorem d_even_indistinguishable {m:ℕ}(hm:0<m):
    Differentiable ℂ (dNyquist m) ∧ (∀ z:ℂ,dNyquist m (z+(2*Real.pi:ℝ))=dNyquist m z) ∧
    (∀ j:ℕ,dNyquist m (qGrid (2*m) j:ℂ)=0) ∧ ∃ z:ℂ,dNyquist m z≠0:=by
  refine ⟨(q_mode_entire _).sub (q_mode_entire _),fun z=>by unfold dNyquist;rw [p_exp_periodic,p_exp_periodic],?_,?_⟩
  · intro j
    obtain ⟨h1,h2⟩:=d_even_phase hm j
    rw [dNyquist,h1,h2,sub_self]
  · have hmc:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
    refine ⟨(Real.pi:ℂ)/(2*m),?_⟩
    rw [d_nyquist_sin,show (m:ℂ)*((Real.pi:ℂ)/(2*m))=(Real.pi:ℂ)/2 by field_simp [hmc],
      Complex.sin_pi_div_two,mul_one]
    exact mul_ne_zero (by norm_num) I_ne_zero

theorem d_even_trunc_failure {m:ℕ}(hm:0<m):
    (∀ k∈pCut (m-1),dSample (2*m) k (pExp (m:ℤ))=0) ∧
    dRecover (2*m) (m-1) (pExp (m:ℤ)) (qGrid (2*m) 0:ℂ)≠pExp (m:ℤ) (qGrid (2*m) 0:ℂ):=by
  have h:∀ k∈pCut (m-1),dSample (2*m) k (pExp (m:ℤ))=0:=by
    intro k hk
    have hk':-((m-1:ℕ):ℤ)≤k ∧ k≤(m-1:ℕ):=Finset.mem_Icc.mp hk
    have hnot:¬((2*m:ℕ):ℤ)∣((m:ℤ)-k):=by
      intro hd
      have hlt:((m:ℤ)-k).natAbs<2*m:=by omega
      have he:=d_dvd_eq hd hlt
      omega
    rw [d_sample_mode (by omega),if_neg hnot]
  refine ⟨h,?_⟩
  unfold dRecover dPoly
  have hzero:(∑ k∈pCut (m-1),dSample (2*m) k (pExp (m:ℤ))*pExp k (qGrid (2*m) 0:ℂ))=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    rw [h k hk,zero_mul]
  rw [hzero]
  simp [pExp,qGrid]

end
end MathLibrary.ApproximationTheory.BilateralSpectralSampling
