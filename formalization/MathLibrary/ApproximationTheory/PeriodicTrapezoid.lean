import MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
import MathLibrary.ApproximationTheory.CircleTaylorAlias
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.PeriodicTrapezoid
open Set Filter Complex Function MeasureTheory
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.CircleTaylorAlias
open scoped Topology BigOperators
noncomputable section

def qGrid (N j:ℕ):ℝ:=2*Real.pi*j/N
def qQ (N:ℕ)(f:ℂ→ℂ):ℂ:=(N:ℂ)⁻¹*∑ j∈Finset.range N,f (qGrid N j:ℂ)
def qI (f:ℂ→ℂ):ℂ:=(1/(2*Real.pi):ℝ) • ∫ x:ℝ in 0..2*Real.pi,f (x:ℂ)
def qTrap (N:ℕ)(f:ℂ→ℂ):ℂ:=(N:ℂ)⁻¹*
    (f 0/2+(∑ j∈Finset.range (N-1),f (qGrid N (j+1):ℂ))+f (qGrid N N:ℂ)/2)
def qBound (M a:ℝ)(N:ℕ):ℝ:=2*M*Real.exp (-a*N)/(1-Real.exp (-a*N))
def qWitness (M a:ℝ)(N:ℕ)(z:ℂ):ℂ:=(M*Real.exp (-a*N):ℝ)*pExp (N:ℤ) z
def qCosWitness (M a:ℝ)(N:ℕ)(z:ℂ):ℂ:=(M/Real.cosh (a*N):ℝ)*Complex.cos ((N:ℂ)*z)

theorem q_integral_zero_coeff (f:ℂ→ℂ):qI f=pCoeff f 0:=by
  simp [qI,pCoeff,pExp]

theorem q_trapezoid {M a:ℝ}(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f){N:ℕ}(hN:0<N):
    qTrap N f=qQ N f:=by
  have hNC:(N:ℝ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  have hG:qGrid N N=2*Real.pi:=by unfold qGrid;field_simp
  have hp:f ((2*Real.pi:ℝ):ℂ)=f 0:=by simpa using hf.2.2.1 0 (by simp [pClosed,ha.le])
  rw [qTrap,qQ,hG,hp]
  have hsum:(∑ j∈Finset.range N,f (qGrid N j:ℂ))=
      f 0+∑ j∈Finset.range (N-1),f (qGrid N (j+1):ℂ):=by
    calc
      _=∑ j∈Finset.range ((N-1)+1),f (qGrid N j:ℂ):=by rw [show N-1+1=N by omega]
      _=_:=by rw [Finset.sum_range_succ'];simp [qGrid,add_comm]
  rw [hsum]
  ring

theorem q_grid_phase {N:ℕ}(hN:0<N)(k:ℤ)(j:ℕ):
    pExp k (qGrid N j:ℂ)=(uRoot N ^ k)^j:=by
  unfold pExp uRoot qGrid
  rw [←Complex.exp_int_mul,←Complex.exp_nat_mul]
  congr 1
  push_cast
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNC]

theorem q_orth {N:ℕ}(hN:0<N)(k:ℤ):
    (N:ℂ)⁻¹*(∑ j∈Finset.range N,pExp k (qGrid N j:ℂ))=
      if (N:ℤ)∣k then 1 else 0:=by
  have hp:=u_root_primitive hN
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [q_grid_phase hN]
  by_cases hd:(N:ℤ)∣k
  · rw [if_pos hd,(hp.zpow_eq_one_iff_dvd k).mpr hd]
    simp [hNC]
  · rw [if_neg hd,geom_sum_eq (fun he=>hd ((hp.zpow_eq_one_iff_dvd k).mp he))]
    have he:(uRoot N ^ k)^N=1:=by
      rw [←zpow_natCast,←zpow_mul]
      apply (hp.zpow_eq_one_iff_dvd _).mpr
      exact dvd_mul_left _ _
    rw [he,sub_self,zero_div,mul_zero]

def qMultipleEquiv (N:ℕ)(hN:0<N):ℤ≃{k:ℤ // (N:ℤ)∣k}:=
  Equiv.ofBijective (fun l:ℤ=>⟨l*(N:ℤ),dvd_mul_left _ _⟩) (by
    constructor
    · intro x y h
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') (congrArg Subtype.val h)
    · rintro ⟨k,hk⟩
      obtain ⟨l,hl⟩:=hk
      exact ⟨l,Subtype.ext (by change l*(N:ℤ)=k;rw [hl,mul_comm])⟩)

theorem q_alias {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f){N:ℕ}(hN:0<N):
    qQ N f=∑' l:ℤ,pCoeff f (l*(N:ℤ)):=by
  have hs:∀ j:ℕ,HasSum (fun k:ℤ=>pTerm f k (qGrid N j:ℂ)) (f (qGrid N j:ℂ)):=by
    intro j
    exact p_series hM ha le_rfl ha f hf _ (by simp [pClosed])
  have H:HasSum (fun k:ℤ=>∑ j∈Finset.range N,pTerm f k (qGrid N j:ℂ))
      (∑ j∈Finset.range N,f (qGrid N j:ℂ)):=hasSum_sum (fun j _=>hs j)
  have H':=H.mul_left ((N:ℂ)⁻¹)
  have he:∀ k:ℤ,(N:ℂ)⁻¹*(∑ j∈Finset.range N,pTerm f k (qGrid N j:ℂ))=
      (if (N:ℤ)∣k then pCoeff f k else 0):=by
    intro k
    simp only [pTerm,←Finset.mul_sum]
    rw [show (N:ℂ)⁻¹*(pCoeff f k*∑ j∈Finset.range N,pExp k (qGrid N j:ℂ))=
      pCoeff f k*((N:ℂ)⁻¹*∑ j∈Finset.range N,pExp k (qGrid N j:ℂ)) by ring,q_orth hN]
    split_ifs <;> simp
  simp_rw [he] at H'
  change HasSum (fun k:ℤ=>if (N:ℤ)∣k then pCoeff f k else 0) (qQ N f) at H'
  rw [←H'.tsum_eq]
  have hsub:(∑' k:{k:ℤ // (N:ℤ)∣k},pCoeff f k.val)=
    ∑' k:ℤ,if (N:ℤ)∣k then pCoeff f k else 0:=by
    simpa only [Set.indicator_apply,Set.mem_setOf_eq] using tsum_subtype {k:ℤ | (N:ℤ)∣k} (pCoeff f)
  rw [←hsub]
  exact ((qMultipleEquiv N hN).tsum_eq (fun k=>pCoeff f k.val)).symm

/-- Math Workspace anchor: h-d3cc61c09051ad23
真实周期 N 点梯形平均、首尾折半等价、积分即 c0，整数单位根正交、双边精确 Q_N=∑ℓc_{ℓN}；实际误差≤2M exp(−aN)/(1−exp(−aN))。真实闭带有界的复指数与实轴实值 cos 函数达同一指数级。 -/
theorem q_error {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f){N:ℕ}(hN:0<N):
    ‖qQ N f-qI f‖≤qBound M a N:=by
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  let q:=Real.exp (-a*N)
  have hq:0≤q:=(Real.exp_pos _).le
  have hq1:q<1:=Real.exp_lt_one_iff.mpr (by nlinarith)
  have hb:∀ l:ℤ,‖pCoeff f (l*(N:ℤ))‖≤M*q^l.natAbs:=by
    intro l
    refine (p_decay ha f hf _).trans_eq ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,←Real.exp_nat_mul]
    congr 2
    ring
  have H:=p_tail_bound hq hq1 (fun l:ℤ=>pCoeff f (l*(N:ℤ))) hb 0
  rw [←q_alias hM ha f hf hN] at H
  have hcut:pCut 0={0}:=by ext k; simp [pCut]
  rw [hcut,Finset.sum_singleton,zero_mul,←q_integral_zero_coeff] at H
  simpa [qBound,q] using H

theorem q_mode_entire (N:ℤ):Differentiable ℂ (pExp N):=by unfold pExp;fun_prop

theorem q_mode_coeff_zero {n:ℤ}(hn:n≠0):
    qI (pExp n)=0:=by
  letI:Fact (0<2*Real.pi):=⟨by positivity⟩
  have H:=congrFun (fourierCoeff_fourier (T:=2*Real.pi) n) 0
  rw [Pi.single_eq_of_ne (Ne.symm hn),fourierCoeff_eq_intervalIntegral _ _ 0,zero_add] at H
  have hI:(∫ x:ℝ in 0..2*Real.pi, (fourier (T:=2*Real.pi) (-0)) (x:AddCircle (2*Real.pi)) •
    (fourier (T:=2*Real.pi) n) (x:AddCircle (2*Real.pi)))=
      ∫ x:ℝ in 0..2*Real.pi,pExp n (x:ℂ):=by
    apply intervalIntegral.integral_congr
    intro x _
    change fourier (-0) (x:AddCircle (2*Real.pi)) • fourier n (x:AddCircle (2*Real.pi))=pExp n (x:ℂ)
    rw [neg_zero,fourier_zero,one_smul,p_fourier_eval]
  rw [hI] at H
  exact H

theorem q_witness_norm {M a:ℝ}(hM:0≤M)(N:ℕ)(z:ℂ):
    ‖qWitness M a N z‖=M*Real.exp (-a*N-(N:ℝ)*z.im):=by
  unfold qWitness
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),p_exp_norm,Int.cast_natCast,
    mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem q_witness_class {M a:ℝ}(hM:0≤M)(_ha:0<a)(N:ℕ):
    pClass M a (qWitness M a N):=by
  have hD:Differentiable ℂ (qWitness M a N):=(differentiable_const _).mul (q_mode_entire _)
  refine ⟨hD.differentiableOn,hD.continuous.continuousOn,?_,?_⟩
  · intro z _
    simp only [qWitness,p_exp_periodic]
  · intro z hz
    have hz':-a≤z.im:=(abs_le.mp hz).1
    rw [q_witness_norm hM]
    have H:-a*(N:ℝ)-(N:ℝ)*z.im≤0:=by
      linarith only [mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg N:0≤(N:ℝ))]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr H) hM).trans_eq (mul_one _)

theorem q_witness_attains {M a:ℝ}(hM:0≤M)(ha:0<a)(N:ℕ):
    (-((a:ℂ)*I))∈pClosed a ∧ ‖qWitness M a N (-((a:ℂ)*I))‖=M:=by
  constructor
  · simp [pClosed,abs_of_pos ha]
  · rw [q_witness_norm hM]
    simp only [neg_im,mul_I_im,ofReal_re,neg_mul]
    rw [show -(a*(N:ℝ))-N*(-a)=0 by ring,Real.exp_zero,mul_one]

theorem qI_mul (c:ℂ)(f:ℂ→ℂ):qI (fun z=>c*f z)=c*qI f:=by
  unfold qI
  change (1/(2*Real.pi):ℝ) • (∫ x:ℝ in 0..2*Real.pi,c*f (x:ℂ))=
    c*((1/(2*Real.pi):ℝ) • (∫ x:ℝ in 0..2*Real.pi,f (x:ℂ)))
  have H:(∫ x:ℝ in 0..2*Real.pi,c*f (x:ℂ))=c*(∫ x:ℝ in 0..2*Real.pi,f (x:ℂ)):=
    intervalIntegral.integral_const_mul c (fun x:ℝ=>f (x:ℂ))
  rw [H]
  simp only [Complex.real_smul]
  ring

theorem qI_add (f g:ℂ→ℂ)(hf:Continuous f)(hg:Continuous g):
    qI (fun z=>f z+g z)=qI f+qI g:=by
  unfold qI
  change (1/(2*Real.pi):ℝ) • (∫ x:ℝ in 0..2*Real.pi,f (x:ℂ)+g (x:ℂ))=
    (1/(2*Real.pi):ℝ) • (∫ x:ℝ in 0..2*Real.pi,f (x:ℂ))+
    (1/(2*Real.pi):ℝ) • (∫ x:ℝ in 0..2*Real.pi,g (x:ℂ))
  have H:(∫ x:ℝ in 0..2*Real.pi,f (x:ℂ)+g (x:ℂ))=(∫ x:ℝ in 0..2*Real.pi,f (x:ℂ))+
    (∫ x:ℝ in 0..2*Real.pi,g (x:ℂ)):=
    intervalIntegral.integral_add ((hf.comp Complex.continuous_ofReal).intervalIntegrable 0 (2*Real.pi))
      ((hg.comp Complex.continuous_ofReal).intervalIntegrable 0 (2*Real.pi))
  rw [H];simp only [Complex.real_smul];ring

theorem qQ_mul (N:ℕ)(c:ℂ)(f:ℂ→ℂ):qQ N (fun z=>c*f z)=c*qQ N f:=by
  unfold qQ
  rw [←Finset.mul_sum]
  ring

theorem qQ_add (N:ℕ)(f g:ℂ→ℂ):qQ N (fun z=>f z+g z)=qQ N f+qQ N g:=by
  simp [qQ,Finset.sum_add_distrib,mul_add]

theorem q_witness_error {M a:ℝ}(hM:0≤M){N:ℕ}(hN:0<N):
    qI (qWitness M a N)=0 ∧ qQ N (qWitness M a N)=((M*Real.exp (-a*N):ℝ):ℂ) ∧
    ‖qQ N (qWitness M a N)-qI (qWitness M a N)‖=M*Real.exp (-a*N):=by
  have hNI:(N:ℤ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  have hI:qI (qWitness M a N)=0:=by
    unfold qWitness
    rw [qI_mul,q_mode_coeff_zero hNI,mul_zero]
  have hQ:qQ N (qWitness M a N)=((M*Real.exp (-a*N):ℝ):ℂ):=by
    unfold qWitness
    rw [qQ_mul]
    change ((M*Real.exp (-a*N):ℝ):ℂ)*((N:ℂ)⁻¹*∑ j∈Finset.range N,pExp (N:ℤ) (qGrid N j:ℂ))=_
    rw [q_orth hN]
    simp
  exact ⟨hI,hQ,by rw [hQ,hI,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]⟩

theorem q_cos_eq (N:ℕ)(z:ℂ):Complex.cos ((N:ℂ)*z)=(pExp (N:ℤ) z+pExp (-(N:ℤ)) z)/2:=by
  unfold Complex.cos pExp
  push_cast
  congr 2 <;> ring

theorem q_cos_norm {a:ℝ}(ha:0<a)(N:ℕ)(z:ℂ)(hz:z∈pClosed a):
    ‖Complex.cos ((N:ℂ)*z)‖≤Real.cosh (a*N):=by
  rw [q_cos_eq,norm_div]
  norm_num only [Complex.norm_ofNat]
  have H:‖pExp (N:ℤ) z+pExp (-(N:ℤ)) z‖≤
      Real.exp (-(N:ℝ)*z.im)+Real.exp ((N:ℝ)*z.im):=by
    refine (norm_add_le _ _).trans_eq ?_
    rw [p_exp_norm,p_exp_norm,Int.cast_neg,neg_neg,Int.cast_natCast]
  refine (div_le_div_of_nonneg_right H (by norm_num)).trans ?_
  rw [add_comm,neg_mul,←Real.cosh_eq]
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg N:0≤(N:ℝ)),abs_of_nonneg (by positivity:0≤a*N)]
  nlinarith [show |z.im|≤a from hz,Nat.cast_nonneg (α:=ℝ) N]

theorem q_cos_class {M a:ℝ}(hM:0≤M)(ha:0<a)(N:ℕ):
    pClass M a (qCosWitness M a N) ∧ ∀ x:ℝ,(qCosWitness M a N (x:ℂ)).im=0:=by
  have hD:Differentiable ℂ (qCosWitness M a N):=by
    unfold qCosWitness
    simp_rw [q_cos_eq]
    exact (differentiable_const _).mul (((q_mode_entire _).add (q_mode_entire _)).div_const _)
  have hc:0<Real.cosh (a*N):=Real.cosh_pos _
  refine ⟨⟨hD.differentiableOn,hD.continuous.continuousOn,?_,?_⟩,?_⟩
  · intro z _
    simp only [qCosWitness,q_cos_eq,p_exp_periodic]
  · intro z hz
    unfold qCosWitness
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hM hc.le)]
    calc
      _≤M/Real.cosh (a*N)*Real.cosh (a*N):=mul_le_mul_of_nonneg_left (q_cos_norm ha N z hz) (div_nonneg hM hc.le)
      _=_:=by field_simp
  · intro x
    rw [qCosWitness,show (N:ℂ)*(x:ℂ)=(((N:ℝ)*x:ℝ):ℂ) by push_cast;ring,
      ←Complex.ofReal_cos,←Complex.ofReal_mul,Complex.ofReal_im]

theorem q_cos_error {M a:ℝ}(hM:0≤M)(ha:0<a){N:ℕ}(hN:0<N):
    qI (qCosWitness M a N)=0 ∧ qQ N (qCosWitness M a N)=(M/Real.cosh (a*N):ℝ) ∧
      M*Real.exp (-a*N)≤‖qQ N (qCosWitness M a N)-qI (qCosWitness M a N)‖:=by
  have hNI:(N:ℤ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  have hc:0<Real.cosh (a*N):=Real.cosh_pos _
  have hi1:=q_mode_coeff_zero hNI
  have hi2:=q_mode_coeff_zero (neg_ne_zero.mpr hNI)
  have hfun:qCosWitness M a N=(fun z=>((M/Real.cosh (a*N):ℝ):ℂ)/2*(pExp (N:ℤ) z+pExp (-(N:ℤ)) z)):=by
    funext z
    rw [qCosWitness,q_cos_eq]
    ring
  have hI:qI (qCosWitness M a N)=0:=by
    rw [hfun,qI_mul,qI_add _ _ (q_mode_entire _).continuous (q_mode_entire _).continuous,
      hi1,hi2,add_zero,mul_zero]
  have hQ:qQ N (qCosWitness M a N)=(M/Real.cosh (a*N):ℝ):=by
    rw [hfun,qQ_mul,qQ_add]
    change ((M/Real.cosh (a*N):ℝ):ℂ)/2*
      (((N:ℂ)⁻¹*∑ j∈Finset.range N,pExp (N:ℤ) (qGrid N j:ℂ))+
        ((N:ℂ)⁻¹*∑ j∈Finset.range N,pExp (-(N:ℤ)) (qGrid N j:ℂ)))=_
    rw [q_orth hN,q_orth hN]
    simp; ring
  refine ⟨hI,hQ,?_⟩
  rw [hI,hQ,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hM hc.le)]
  have haN:0≤a*N:=by positivity
  have hh:Real.cosh (a*N)≤Real.exp (a*N):=by
    rw [Real.cosh_eq]
    have h:=Real.exp_le_exp.mpr (show -(a*N)≤a*N by linarith)
    linarith
  rw [show -a*(N:ℝ)=-(a*N) by ring,Real.exp_neg,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hM hc hh

/-- Math Workspace anchor: h-9e61197af9361789
精确网格单位根/混叠及误差界复用主定理；实际 f_N=M e^(−aN)e^(iNz) 是整个解析周期函数，闭带上界且达到 M，积分精确零、每点采样为 M e^(−aN)、误差精确 M e^(−aN)；固定 a,M>0 无统一 o(e^(−aN))。 -/
theorem q_no_uniform_little_o {M a:ℝ}(hM:0<M)(ha:0<a):
    ¬ ∃ B:ℕ→ℝ,Tendsto (fun N=>B N/Real.exp (-a*N)) atTop (𝓝 0) ∧
      ∀ N>0,∀ f:ℂ→ℂ,pClass M a f→‖qQ N f-qI f‖≤B N:=by
  rintro ⟨B,hLim,hB⟩
  obtain ⟨n,hn⟩:=eventually_atTop.mp (hLim.eventually_lt_const hM)
  let N:=max n 1
  have hN:0<N:=zero_lt_one.trans_le (le_max_right _ _)
  have hb:=hB N hN (qWitness M a N) (q_witness_class hM.le ha N)
  rw [(q_witness_error hM.le hN).2.2] at hb
  exact (not_lt_of_ge ((le_div_iff₀ (Real.exp_pos _)).mpr hb)) (hn N (le_max_left _ _))

end
end MathLibrary.ApproximationTheory.PeriodicTrapezoid
