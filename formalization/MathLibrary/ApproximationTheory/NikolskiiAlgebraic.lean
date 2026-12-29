import MathLibrary.ApproximationTheory.NikolskiiTrig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace MathLibrary.ApproximationTheory.NikolskiiAlgebraic
open NikolskiiTrig HigherJackson DyadicInverse Set Filter MeasureTheory Polynomial
open scoped BigOperators ENNReal Topology Interval Polynomial
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev AInterval := Icc (-1:ℝ) 1
def aEval (P:ℂ[X]) (x:ℝ):ℂ:=P.eval (x:ℂ)
def aCont (f:ℝ→ℂ)(hf:Continuous f):C(AInterval,ℂ):=⟨fun x=>f x,hf.comp continuous_subtype_val⟩
def aSup (f:ℝ→ℂ)(hf:Continuous f):ℝ:=‖aCont f hf‖

theorem a_eval_continuous (P:ℂ[X]):Continuous (aEval P):=P.continuous.comp Complex.continuous_ofReal
theorem a_pointwise (f:ℝ→ℂ)(hf:Continuous f)(x:ℝ)(hx:x∈AInterval): ‖f x‖≤aSup f hf:=
  (aCont f hf).norm_coe_le_norm ⟨x,hx⟩
theorem a_sup_le (f:ℝ→ℂ)(hf:Continuous f)(M:ℝ)(hM:0≤M)
    (h:∀ x∈AInterval,‖f x‖≤M):aSup f hf≤M:=
  (ContinuousMap.norm_le _ hM).mpr (fun x=>h x x.property)
theorem a_sup_exists (f:ℝ→ℂ)(hf:Continuous f):∃ x∈AInterval,‖f x‖=aSup f hf:=by
  let g:=aCont f hf
  have hn:Nonempty AInterval:=⟨⟨0,by constructor <;> norm_num⟩⟩
  obtain ⟨x,hx,hmax⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty) g.continuous.norm.continuousOn
  exact ⟨x,x.property,le_antisymm (g.norm_coe_le_norm x) ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y=>hmax (mem_univ y))⟩

def aMass (p:ℝ)(f:ℝ→ℂ):ℝ:=(∫ x in -1..1,‖f x‖^p)/2
def aNorm (p:ℝ)(f:ℝ→ℂ):ℝ:=(aMass p f)^(1/p)
def aChebMeasure:Measure ℝ:=ENNReal.ofReal (1/Real.pi) • Polynomial.Chebyshev.measureT
def aChebMass (p:ℝ)(f:ℝ→ℂ):ℝ:=∫ x,‖f x‖^p ∂aChebMeasure
def aChebNorm (p:ℝ)(f:ℝ→ℂ):ℝ:=(aChebMass p f)^(1/p)

theorem a_cheb_integral (g:ℝ→ℝ):
    ∫ x,g x ∂aChebMeasure=(∫ t in 0..Real.pi,g (Real.cos t))/Real.pi:=by
  unfold aChebMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  ring

theorem a_cheb_mass (p:ℝ)(f:ℝ→ℂ):aChebMass p f=(∫ t in 0..Real.pi,‖f (Real.cos t)‖^p)/Real.pi:=a_cheb_integral _

theorem a_mass_nonneg (p:ℝ)(f:ℝ→ℂ):0≤aMass p f:=by
  unfold aMass
  exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)) (by norm_num)

theorem a_norm_nonneg (p:ℝ)(f:ℝ→ℂ):0≤aNorm p f:=Real.rpow_nonneg (a_mass_nonneg _ _) _

theorem a_norm_power (p:ℝ)(hp:0<p)(f:ℝ→ℂ):(aNorm p f)^p=aMass p f:=by
  unfold aNorm
  rw [←Real.rpow_mul (a_mass_nonneg _ _),one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem a_mass_upper (p:ℝ)(hp:0<p)(f:ℝ→ℂ)(hf:Continuous f):
    aMass p f≤(aSup f hf)^p:=by
  have hc:Continuous (fun x=>‖f x‖^p):=(Real.continuous_rpow_const hp.le).comp hf.norm
  have h:=intervalIntegral.integral_mono_on (μ:=volume) (show (-1:ℝ)≤1 by norm_num)
    (hc.intervalIntegrable _ _) (intervalIntegrable_const (c:=(aSup f hf)^p))
    (fun x hx=>Real.rpow_le_rpow (norm_nonneg _) (a_pointwise f hf x hx) hp.le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  unfold aMass
  linarith

theorem a_norm_le_sup (p:ℝ)(hp:0<p)(f:ℝ→ℂ)(hf:Continuous f):aNorm p f≤aSup f hf:=by
  unfold aNorm
  have h:=Real.rpow_le_rpow (a_mass_nonneg p f) (a_mass_upper p hp f hf) (by positivity:0≤1/p)
  rw [←Real.rpow_mul (show 0≤aSup f hf from norm_nonneg (aCont f hf)),show p*(1/p)=1 by field_simp,Real.rpow_one] at h
  exact h

-- Actual cosine lift of a polynomial to the compact 2π-circle.
def aCos:HFun:=(1/2:ℂ) • (hFourier 1+hFourier (-1))
theorem a_cos_lift (t:ℝ):aCos (t:HCircle)=(Real.cos t:ℂ):=by
  rw [aCos,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,n_mode_lift,n_mode_lift]
  have h1:nMode 1 t=Complex.exp ((t:ℂ)*Complex.I):=by simp [nMode]
  have h2:nMode (-1) t=Complex.exp ((-t:ℝ)*Complex.I):=by simp [nMode]
  rw [h1,h2,MathLibrary.ApproximationTheory.vp_exp_pair]
  push_cast
  ring

theorem a_cos_trig:aCos∈hTrig 1:=(hTrig 1).smul_mem _
  ((hTrig 1).add_mem (h_fourier_mem 1 1 (by decide)) (h_fourier_mem 1 (-1) (by decide)))

def aLift (n:ℕ)(P:ℂ[X]):HFun:=∑ j∈Finset.range (n+1),P.coeff j • aCos^j
theorem a_lift_trig (n:ℕ)(P:ℂ[X]):aLift n P∈hTrig n:=by
  unfold aLift
  apply (hTrig n).sum_mem
  intro j hj
  apply (hTrig n).smul_mem
  exact h_trig_mono (show j*1≤n by have h:=Finset.mem_range.mp hj;omega) (h_trig_pow aCos a_cos_trig j)

theorem a_lift_poly (n:ℕ)(P:ℂ[X])(hn:P.natDegree≤n)(t:ℝ):
    aLift n P (t:HCircle)=aEval P (Real.cos t):=by
  unfold aLift aEval
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply,a_cos_lift]
  conv_rhs=>rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree<n+1 by omega)]
  simp [Polynomial.eval_finset_sum]

theorem a_lift_norm (n:ℕ)(P:ℂ[X])(hn:P.natDegree≤n):
    ‖aLift n P‖=aSup (aEval P) (a_eval_continuous P):=by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    obtain ⟨t⟩:=x
    change ‖aLift n P (t:HCircle)‖≤_
    rw [a_lift_poly n P hn]
    exact a_pointwise _ _ _ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  · apply a_sup_le _ _ _ (norm_nonneg _)
    intro x hx
    rw [←Real.cos_arccos hx.1 hx.2,←a_lift_poly n P hn]
    exact (aLift n P).norm_coe_le_norm _

theorem a_trig_repr (n:ℕ)(f:HFun)(hf:f∈hTrig n): f=nPoly n (fourierCoeff f):=by
  have hz:∀ k∉hFreqs n,fourierCoeff f k=0:=fun k hk=>h_trig_coeff_zero n f hf k (lt_of_not_ge (by rwa [h_freqs_mem] at hk))
  have hs:=hasSum_fourier_series_of_summable (summable_of_ne_finset_zero hz)
  have ht:HasSum (fun k=>fourierCoeff f k • hFourier k) (nPoly n (fourierCoeff f)):=by
    unfold nPoly
    exact hasSum_sum_of_ne_finset_zero (fun k hk=>by rw [hz k hk,zero_smul])
  exact hs.unique ht

theorem a_lift_bernstein (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n)(t:ℝ):
    ‖deriv (fun s:ℝ=>aEval P (Real.cos s)) t‖≤(n:ℝ)*aSup (aEval P) (a_eval_continuous P):=by
  have he:=a_trig_repr n (aLift n P) (a_lift_trig n P)
  have h:=n_bernstein n hn (fourierCoeff (aLift n P)) t
  rw [←he,a_lift_norm n P hd] at h
  simpa only [a_lift_poly n P hd] using h

theorem a_bernstein_polynomial (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n)(t:ℝ):
    ‖P.derivative.eval (Real.cos t:ℂ)‖*|Real.sin t|≤(n:ℝ)*aSup (aEval P) (a_eval_continuous P):=by
  have hP:HasDerivAt (aEval P) (P.derivative.eval ((Real.cos t:ℝ):ℂ)) (Real.cos t):=by
    exact (P.hasDerivAt (x:=(Real.cos t:ℂ))).comp_ofReal
  have hd' := hP.scomp t (Real.hasDerivAt_cos t)
  have h:=a_lift_bernstein n hn P hd t
  change HasDerivAt (fun s:ℝ=>aEval P (Real.cos s)) ((-Real.sin t) • P.derivative.eval (Real.cos t:ℂ)) t at hd'
  rw [hd'.deriv] at h
  change ‖(((-Real.sin t:ℝ):ℂ)*P.derivative.eval (Real.cos t:ℂ))‖≤_ at h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,mul_comm] at h
  exact h

-- The normalized interval integral under the substitution x = cos t.
theorem a_angle_mass (p:ℝ)(hp:0<p)(f:ℝ→ℂ)(hf:Continuous f):
    aMass p f=(∫ t in 0..Real.pi,‖f (Real.cos t)‖^p*Real.sin t)/2:=by
  let g:=fun x:ℝ=>‖f x‖^p
  have hg:Continuous g:=(Real.continuous_rpow_const hp.le).comp hf.norm
  have h:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi)
    (f:=Real.cos) (f':=fun t=>-Real.sin t) (g:=g) (fun x _=>Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn hg
  rw [Real.cos_zero,Real.cos_pi,intervalIntegral.integral_symm (a:=(-1:ℝ)) (b:=1)] at h
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,neg_inj] at h
  unfold aMass
  exact congrArg (fun z:ℝ=>z/2) h.symm

theorem a_cheb_circle (n:ℕ)(P:ℂ[X])(hd:P.natDegree≤n)(p:ℝ)(hp:0<p):
    aChebMass p (aEval P)=nMass p (aLift n P):=by
  rw [a_cheb_mass,n_circle_integral _ _ (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring]
  simp_rw [a_lift_poly n P hd]
  let F:=fun t:ℝ=>‖aEval P (Real.cos t)‖^p
  change (∫ t in 0..Real.pi,F t)/Real.pi=(∫ t in -Real.pi..Real.pi,F t)/(2*Real.pi)
  have hc:Continuous F:=(Real.continuous_rpow_const hp.le).comp ((a_eval_continuous P).comp Real.continuous_cos).norm
  have he:(∫ t in -Real.pi..0,F t)=∫ t in 0..Real.pi,F t:=by
    have h:=intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) F
    simpa only [neg_zero,F,Real.cos_neg] using h.symm
  have hsum: (∫ t in -Real.pi..Real.pi,F t)=2*(∫ t in 0..Real.pi,F t):=by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi),he]
    ring
  rw [hsum]
  ring

theorem a_cheb_norm (n:ℕ)(P:ℂ[X])(hd:P.natDegree≤n)(p:ℝ)(hp:0<p):
    aChebNorm p (aEval P)=nNorm p (aLift n P):=by
  unfold aChebNorm nNorm
  rw [a_cheb_circle n P hd p hp]

theorem a_cheb_between (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n)(p q:ℝ)(hp:0<p)(hpq:p≤q):
    aChebNorm q (aEval P)≤(2*(2*Real.pi)^(1/p))^(1-p/q)*(n:ℝ)^(1/p-1/q)*aChebNorm p (aEval P):=by
  rw [a_cheb_norm n P hd q (hp.trans_le hpq),a_cheb_norm n P hd p hp]
  rw [a_trig_repr n _ (a_lift_trig n P)]
  exact n_nikolskii_between n hn _ p q hp hpq

theorem a_cheb_sup (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n)(p:ℝ)(hp:0<p):
    aSup (aEval P) (a_eval_continuous P)≤2*(2*Real.pi*(n:ℝ))^(1/p)*aChebNorm p (aEval P):=by
  rw [←a_lift_norm n P hd,a_cheb_norm n P hd p hp,a_trig_repr n _ (a_lift_trig n P)]
  exact n_nikolskii_sup n hn _ p hp

theorem a_cheb_l2_sup (n:ℕ)(P:ℂ[X])(hd:P.natDegree≤n):
    aSup (aEval P) (a_eval_continuous P)≤Real.sqrt (2*(n:ℝ)+1)*aChebNorm 2 (aEval P):=by
  rw [←a_lift_norm n P hd,a_cheb_norm n P hd 2 (by norm_num),a_trig_repr n _ (a_lift_trig n P)]
  exact n_l2_sup n _

-- Actual real Fejér cosine polynomial, promoted to a complex polynomial only for the common norm.
def aWeight (m j:ℕ):ℝ:=((m:ℝ)-j)/(m:ℝ)^2
def aRealFejer (m:ℕ):ℝ[X]:=MathLibrary.ApproximationTheory.vpKernelPolynomial (m-1) (aWeight m)
def aP (m:ℕ):ℂ[X]:=(aRealFejer m).map Complex.ofRealHom
def aQ (m:ℕ):ℂ[X]:=aP m ^2

theorem a_realFejer_degree (m:ℕ):(aRealFejer m).natDegree≤m-1:=by
  unfold aRealFejer MathLibrary.ApproximationTheory.vpKernelPolynomial
  apply (natDegree_add_le_of_le (m:=m-1) (n:=m-1) ?_ ?_).trans (max_self _).le
  · exact (natDegree_C _).le.trans (Nat.zero_le _)
  · have he : (2:ℕ) • (∑ j∈Finset.range (m-1),C (aWeight m (j+1))*Polynomial.Chebyshev.T ℝ (j+1:ℤ))=
        C (2:ℝ)*(∑ j∈Finset.range (m-1),C (aWeight m (j+1))*Polynomial.Chebyshev.T ℝ (j+1:ℤ)):=by
      rw [nsmul_eq_mul,Polynomial.C_ofNat]
      rfl
    rw [he]
    refine (natDegree_C_mul_le _ _).trans ?_
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    rw [Polynomial.Chebyshev.natDegree_T,show ((j:ℤ)+1).natAbs=j+1 by omega]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)

theorem a_p_degree (m:ℕ):(aP m).natDegree≤m-1:=
  natDegree_map_le.trans (a_realFejer_degree m)
theorem a_q_degree (m:ℕ):(aQ m).natDegree≤2*(m-1):=by
  unfold aQ
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (a_p_degree m))

theorem a_p_angle (m:ℕ)(hm:0<m)(t:ℝ):aEval (aP m) (Real.cos t)=nFejer m (t:HCircle):=by
  unfold aEval aP
  have he:((aRealFejer m).map Complex.ofRealHom).eval (Real.cos t:ℂ) = (((aRealFejer m).eval (Real.cos t):ℝ):ℂ):=by
    exact eval_map_apply (f:=Complex.ofRealHom) (p:=aRealFejer m) (Real.cos t)
  rw [he]
  rw [aRealFejer,MathLibrary.ApproximationTheory.vp_kernel_polynomial_eval,nFejer,n_poly_lift]
  have hsum:(∑ k∈hFreqs (m-1),nFejerCoeff m k*nMode k t)=
     ∑ k∈hFreqs (m-1),(aWeight m k.natAbs:ℂ)*nMode k t:=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [nFejerCoeff,if_pos (by have h:=(h_freqs_mem _ _).mp hk;omega)]
    rfl
  rw [hsum,n_symmetric_sum]
  rfl

theorem a_q_angle (m:ℕ)(hm:0<m)(t:ℝ):
    aEval (aQ m) (Real.cos t)=(nFejer m (t:HCircle))^2:=by
  rw [aQ,aEval,eval_pow,←aEval,a_p_angle m hm]

theorem a_p_lift (m:ℕ)(hm:0<m)(n:ℕ)(hd:m-1≤n):aLift n (aP m)=nFejer m:=by
  ext x
  obtain ⟨t⟩:=x
  change aLift n (aP m) (t:HCircle)=_
  change aLift n (aP m) (t:HCircle)=nFejer m (t:HCircle)
  rw [a_lift_poly n _ ((a_p_degree m).trans hd),a_p_angle m hm]

theorem a_p_nonneg (m:ℕ)(hm:0<m)(x:ℝ)(hx:x∈AInterval):
    0≤(aEval (aP m) x).re:=by
  rw [←Real.cos_arccos hx.1 hx.2,a_p_angle m hm]
  exact n_fejer_nonneg m hm _

theorem a_p_real (m:ℕ)(hm:0<m)(x:ℝ)(hx:x∈AInterval):
    aEval (aP m) x=((aEval (aP m) x).re:ℂ):=by
  rw [←Real.cos_arccos hx.1 hx.2,a_p_angle m hm]
  exact n_fejer_real m hm _

theorem a_q_sup (m:ℕ)(hm:0<m):aSup (aEval (aQ m)) (a_eval_continuous _) = 1:=by
  apply le_antisymm
  · apply a_sup_le _ _ _ (by norm_num)
    intro x hx
    rw [←Real.cos_arccos hx.1 hx.2,a_q_angle m hm,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (n_fejer_upper_one m hm _)
  · have h:=a_pointwise (aEval (aQ m)) (a_eval_continuous _) 1 (by constructor <;> norm_num)
    rw [←Real.cos_zero,a_q_angle m hm,show ((0:ℝ):HCircle)=0 by rfl,n_fejer_zero m hm,one_pow,norm_one] at h
    exact h

theorem a_q_nonneg (m:ℕ)(hm:0<m)(x:ℝ)(hx:x∈AInterval):
    0≤(aEval (aQ m) x).re:=by
  rw [←Real.cos_arccos hx.1 hx.2,a_q_angle m hm,n_fejer_real m hm,←Complex.ofReal_pow,Complex.ofReal_re]
  positivity

theorem a_q_value_one (m:ℕ)(hm:0<m):aEval (aQ m) 1=1:=by
  rw [←Real.cos_zero,a_q_angle m hm,show ((0:ℝ):HCircle)=0 by rfl,n_fejer_zero m hm,one_pow]

theorem a_q_mass_angle (m:ℕ)(hm:0<m)(p:ℝ)(hp:0<p):
    aMass p (aEval (aQ m))=(∫ t in 0..Real.pi,‖nFejer m (t:HCircle)‖^(2*p)*Real.sin t)/2:=by
  rw [a_angle_mass p hp _ (a_eval_continuous _)]
  simp_rw [a_q_angle m hm,norm_pow,←Real.rpow_two,←Real.rpow_mul (norm_nonneg _)]

theorem a_q_mass_lower (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    (2/Real.pi)^(4*p)/(2*Real.pi*(m:ℝ)^2)≤aMass p (aEval (aQ m)):=by
  let τ:ℝ:=1/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  have hτ:0<τ:=by unfold τ;positivity
  have hτπ:τ≤Real.pi/2:=by
    unfold τ
    linarith [div_le_self (show 0≤(1:ℝ) by norm_num) hm1,Real.pi_gt_three]
  let F:=fun t:ℝ=>‖nFejer m (t:HCircle)‖^(2*p)*Real.sin t
  have hc:Continuous F:=((Real.continuous_rpow_const (by linarith:0≤2*p)).comp ((nFejer m).continuous.comp continuous_quotient_mk').norm).mul Real.continuous_sin
  let A:ℝ:=(2/Real.pi)^(4*p)
  have hA:0≤A:=by unfold A;positivity
  let G:=fun t:ℝ=> A*(2*t/Real.pi)
  have hcG:Continuous G:=by unfold G;fun_prop
  have hsmall:(∫ t in 0..τ,G t)≤∫ t in 0..τ,F t:=by
    apply intervalIntegral.integral_mono_on hτ.le (hcG.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro t ht
    have hlo:=n_fejer_lower m hm t (by rw [abs_of_nonneg ht.1];exact ht.2)
    have hpow:=Real.rpow_le_rpow (sq_nonneg _) hlo (show 0≤2*p by linarith)
    rw [←Real.rpow_two,←Real.rpow_mul (by positivity:0≤2/Real.pi),show 2*(2*p)=4*p by ring] at hpow
    have hs:=Real.mul_le_sin (show 0≤t from ht.1) (ht.2.trans hτπ)
    unfold F G
    exact mul_le_mul (show A≤_ from hpow) (by convert hs using 1;ring) (by have ht0:=ht.1;positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsub:(∫ t in 0..τ,F t)≤∫ t in 0..Real.pi,F t:=
    intervalIntegral.integral_mono_interval le_rfl hτ.le (by linarith [Real.pi_pos])
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht=>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)))) (hc.intervalIntegrable _ _)
  -- The integrand is nonnegative only on [0,π]; use that exact interval in the comparison.
  rw [a_q_mass_angle m hm p (by linarith)]
  change _≤(∫ t in 0..Real.pi,F t)/2
  have hG:(∫ t in 0..τ,G t)=A*τ^2/Real.pi:=by
    unfold G
    simp_rw [show ∀ t:ℝ,A*(2*t/Real.pi)=(2*A/Real.pi)*t from fun t=>by ring]
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [hG] at hsmall
  have h:=hsmall.trans hsub
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right h (by norm_num))
  unfold τ A
  field_simp [hmR.ne',Real.pi_ne_zero]

-- Exact improper power tail from the textbook and its unsquared logarithmic boundary.
/-- Math Workspace anchor: h-1bc2a5cebae7534b
真实平方核幂尾绝对积分及未平方 p=1 真实对数积分。 -/
theorem a_tail_integral (a p:ℝ)(ha:0<a)(hp:1≤p):
    (∫ t in Ioi a,(a/t)^(4*p)*t/2)=a^2/(4*(2*p-1)):=by
  have he : ∀ t∈Ioi a,(a/t)^(4*p)*t/2=(a^(4*p)/2)*t^(1-4*p):=by
    intro t ht
    have ht0:0<t:=ha.trans ht
    rw [Real.div_rpow ha.le ht0.le]
    rw [show a^(4*p)/t^(4*p)=(a^(4*p))*((t^(4*p))⁻¹) by ring,←Real.rpow_neg ht0.le]
    calc _=(a^(4*p)/2)*(t^(-(4*p))*t^((1:ℝ))) :=by rw [Real.rpow_one];ring
         _=_:=by rw [←Real.rpow_add ht0,show -(4*p)+1=1-4*p by ring]
  rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ he)),integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith:1-4*p < -1) ha]
  have hpow:a^(4*p)*a^(1-4*p+1)=a^2:=by rw [←Real.rpow_add ha,show 4*p+(1-4*p+1)=2 by ring,Real.rpow_two]
  have hden:2*p-1≠0:=by linarith
  have hden2:1-4*p+1≠0:=by linarith
  have heq:a^(4*p)/2*(-a^(1-4*p+1)/(1-4*p+1))= -(a^(4*p)*a^(1-4*p+1))/(2*(1-4*p+1)):=by
    field_simp [hden2]
  rw [heq,hpow]
  field_simp [hden,hden2]
  ring

theorem a_unsquared_tail (a b:ℝ)(ha:0<a)(hb:0<b):
    (∫ t in a..b,(a/t)^2*t/2)=a^2/2*Real.log (b/a):=by
  have he : ∀ t∈uIcc a b,(a/t)^2*t/2=(a^2/2)*(1/t):=by
    intro t ht
    have ht0:0<t:= (lt_min ha hb).trans_le ht.1
    field_simp [ht0.ne']
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,integral_one_div_of_pos ha hb]

theorem a_tail_calc (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    (∫ t in Ioi (Real.pi/(m:ℝ)),(Real.pi/((m:ℝ)*t))^(4*p)*t/2)=
      Real.pi^2/(4*(m:ℝ)^2*(2*p-1)):=by
  have hR:0<(m:ℝ):=by exact_mod_cast hm
  simp_rw [show ∀ t:ℝ,Real.pi/((m:ℝ)*t)=(Real.pi/(m:ℝ))/t from fun t=>by ring]
  rw [a_tail_integral _ _ (by positivity) hp]
  field_simp [hR.ne',show 2*p-1≠0 by linarith]

theorem a_q_mass_upper (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    aMass p (aEval (aQ m))≤Real.pi^2/(4*(m:ℝ)^2)*(1+1/(2*p-1)):=by
  let τ:ℝ:=Real.pi/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  have hτ:0<τ:=by unfold τ;positivity
  have hτπ:τ≤Real.pi:=div_le_self Real.pi_pos.le hm1
  have hden:0<2*p-1:=by linarith
  let F:=fun t:ℝ=>‖nFejer m (t:HCircle)‖^(2*p)*Real.sin t/2
  have hc:Continuous F:=(((Real.continuous_rpow_const (by linarith:0≤2*p)).comp ((nFejer m).continuous.comp continuous_quotient_mk').norm).mul Real.continuous_sin).div_const 2
  have hsm:(∫ t in 0..τ,F t)≤τ^2/4:=by
    have hh:=intervalIntegral.integral_mono_on (μ:=volume) hτ.le (hc.intervalIntegrable _ _) (continuous_id.div_const 2 |>.intervalIntegrable _ _) (fun t ht=>by
      have h:=Real.rpow_le_one (norm_nonneg _) (n_fejer_upper_one m hm (t:HCircle)) (by linarith:0≤2*p)
      have hs:0≤Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hτπ)
      unfold F
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (mul_le_mul_of_nonneg_right h hs).trans (by simpa using Real.sin_le ht.1))
    change (∫ t in 0..τ,F t)≤∫ t in 0..τ,t/2 at hh
    have hcalc:(∫ t in 0..τ,t/2)=τ^2/4:=by rw [intervalIntegral.integral_div,integral_id];ring
    exact hh.trans_eq hcalc
  let G:=fun t:ℝ=>τ^(4*p)/2*t^(1-4*p)
  have hcG:ContinuousOn G [[τ,Real.pi]]:=by
    apply continuousOn_const.mul
    apply continuousOn_id.rpow_const
    intro t ht
    rw [uIcc_of_le hτπ] at ht
    exact Or.inl (hτ.trans_le ht.1).ne'
  have hlg:(∫ t in τ..Real.pi,F t)≤∫ t in τ..Real.pi,G t:=by
    apply intervalIntegral.integral_mono_on hτπ (hc.intervalIntegrable _ _) hcG.intervalIntegrable
    intro t ht
    have ht0:0<t:=hτ.trans_le ht.1
    have hb:=n_fejer_upper_tail m hm t (abs_pos.mpr ht0.ne') (by rw [abs_of_pos ht0];exact ht.2)
    rw [abs_of_pos ht0,show Real.pi/((m:ℝ)*t)=τ/t by unfold τ;ring] at hb
    have hh:=Real.rpow_le_rpow (norm_nonneg _) hb (show 0≤2*p by linarith)
    rw [←Real.rpow_two,←Real.rpow_mul (div_nonneg hτ.le ht0.le),show 2*(2*p)=4*p by ring] at hh
    have hs:0≤Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi ht0.le ht.2
    have hpw:0≤(τ/t)^(4*p):=Real.rpow_nonneg (div_nonneg hτ.le ht0.le) _
    have he:F t≤(τ/t)^(4*p)*t/2:=div_le_div_of_nonneg_right (mul_le_mul hh (Real.sin_le ht0.le) hs hpw) (by norm_num)
    refine he.trans_eq ?_
    unfold G
    rw [Real.div_rpow hτ.le ht0.le]
    rw [show τ^(4*p)/t^(4*p)=τ^(4*p)*(t^(4*p))⁻¹ by ring,←Real.rpow_neg ht0.le]
    calc _=(τ^(4*p)/2)*(t^(-(4*p))*t^((1:ℝ))) :=by rw [Real.rpow_one];ring
         _=_:=by rw [←Real.rpow_add ht0,show -(4*p)+1=1-4*p by ring]
  have hG:(∫ t in τ..Real.pi,G t)≤τ^2/(4*(2*p-1)):=by
    unfold G
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hτπ];exact fun h=>not_le_of_gt hτ h.1⟩)]
    have he:1-4*p+1= -(2*(2*p-1)):=by ring
    rw [he]
    have hE:τ^(4*p)/2*((Real.pi^(-(2*(2*p-1)))-τ^(-(2*(2*p-1))))/(-(2*(2*p-1))))=
       (τ^(4*p)*τ^(-(2*(2*p-1)))-τ^(4*p)*Real.pi^(-(2*(2*p-1))))/(4*(2*p-1)):=by field_simp [hden.ne'];ring
    rw [hE,←Real.rpow_add hτ,show 4*p + -(2*(2*p-1))=2 by ring,Real.rpow_two]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have htot:(∫ t in 0..Real.pi,F t)≤τ^2/4+τ^2/(4*(2*p-1)):=by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 τ) (hc.intervalIntegrable τ Real.pi)]
    exact add_le_add hsm (hlg.trans hG)
  rw [a_q_mass_angle m hm p (by linarith),←intervalIntegral.integral_div]
  change (∫ t in 0..Real.pi,F t)≤_
  refine htot.trans_eq ?_
  unfold τ
  field_simp [hmR.ne',hden.ne']

def aQLow (p:ℝ):ℝ:=(2/Real.pi)^4*(1/(2*Real.pi))^(1/p)
def aQHigh (p:ℝ):ℝ:=(Real.pi^2/4*(1+1/(2*p-1)))^(1/p)

theorem a_q_low_pos (p:ℝ):0<aQLow p:=by unfold aQLow;positivity
theorem a_q_high_pos (p:ℝ)(hp:1≤p):0<aQHigh p:=by
  unfold aQHigh
  have h:0<2*p-1:=by linarith
  positivity

theorem a_q_norm_bounds (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    aQLow p*(m:ℝ)^(-(2/p))≤aNorm p (aEval (aQ m)) ∧
    aNorm p (aEval (aQ m))≤aQHigh p*(m:ℝ)^(-(2/p)):=by
  have hp0:0<p:=by linarith
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hDen:0<2*p-1:=by linarith
  constructor
  · have h:=Real.rpow_le_rpow (by positivity:0≤(2/Real.pi)^(4*p)/(2*Real.pi*(m:ℝ)^2)) (a_q_mass_lower m hm p hp) (by positivity:0≤1/p)
    refine (le_of_eq ?_).trans h
    unfold aQLow
    rw [Real.div_rpow (by positivity:0≤(2/Real.pi)^(4*p)) (by positivity:0≤2*Real.pi*(m:ℝ)^2),←Real.rpow_mul (by positivity:0≤2/Real.pi),show 4*p*(1/p)=4 by field_simp,
      Real.mul_rpow (by positivity:0≤2*Real.pi) (sq_nonneg _),Real.div_rpow (by norm_num) (by positivity:0≤2*Real.pi),
      Real.one_rpow,←Real.rpow_natCast_mul hmR.le,show ((2:ℕ):ℝ)*(1/p)=2/p by ring,Real.rpow_neg hmR.le]
    rw [show ((2/Real.pi):ℝ)^((4:ℝ))=(2/Real.pi)^((4:ℕ)) by norm_num]
    ring
  · have h:=Real.rpow_le_rpow (a_mass_nonneg p _) (a_q_mass_upper m hm p hp) (by positivity:0≤1/p)
    refine h.trans_eq ?_
    unfold aQHigh
    rw [show Real.pi^2/(4*(m:ℝ)^2)*(1+1/(2*p-1))=(Real.pi^2/4*(1+1/(2*p-1)))/((m:ℝ)^2) by ring,
      Real.div_rpow (by positivity) (sq_nonneg _),←Real.rpow_natCast_mul hmR.le,show ((2:ℕ):ℝ)*(1/p)=2/p by ring,Real.rpow_neg hmR.le,div_eq_mul_inv]

theorem a_q_norm_pos (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):0<aNorm p (aEval (aQ m)):=
  (mul_pos (a_q_low_pos _) (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)).trans_le (a_q_norm_bounds m hm p hp).1

theorem a_q_ratio (m:ℕ)(hm:0<m)(p q:ℝ)(hp:1≤p)(hpq:p≤q):
    aQLow q/aQHigh p*(m:ℝ)^(2/p-2/q)≤aNorm q (aEval (aQ m))/aNorm p (aEval (aQ m)):=by
  have hq:1≤q:=hp.trans hpq
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hL:=a_q_norm_bounds m hm q hq
  have hU:=a_q_norm_bounds m hm p hp
  have hden:=a_q_norm_pos m hm p hp
  have hH:=a_q_high_pos p hp
  have he:(aQLow q/aQHigh p*(m:ℝ)^(2/p-2/q))*(aQHigh p*(m:ℝ)^(-(2/p)))=
      aQLow q*(m:ℝ)^(-(2/q)):=by
    rw [show aQLow q/aQHigh p*(m:ℝ)^(2/p-2/q)*(aQHigh p*(m:ℝ)^(-(2/p)))=
         (aQLow q/aQHigh p*aQHigh p)*((m:ℝ)^(2/p-2/q)*(m:ℝ)^(-(2/p))) by ring,
      div_mul_cancel₀ _ hH.ne',←Real.rpow_add hmR,show 2/p-2/q+ -(2/p)= -(2/q) by ring]
  apply (le_div_iff₀ hden).mpr
  refine (mul_le_mul_of_nonneg_left hU.2 (by have h:=a_q_low_pos q;positivity)).trans ?_
  rw [he]
  exact hL.1

theorem a_q_ratio_sup (m:ℕ)(hm:0<m)(p:ℝ)(hp:1≤p):
    1/aQHigh p*(m:ℝ)^(2/p)≤aSup (aEval (aQ m)) (a_eval_continuous _)/aNorm p (aEval (aQ m)):=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hH:=a_q_high_pos p hp
  rw [a_q_sup m hm]
  apply (le_div_iff₀ (a_q_norm_pos m hm p hp)).mpr
  refine (mul_le_mul_of_nonneg_left (a_q_norm_bounds m hm p hp).2 (by positivity)).trans_eq ?_
  rw [show 1/aQHigh p*(m:ℝ)^(2/p)*(aQHigh p*(m:ℝ)^(-(2/p)))=
      (1/aQHigh p*aQHigh p)*((m:ℝ)^(2/p)*(m:ℝ)^(-(2/p))) by ring,
      div_mul_cancel₀ _ hH.ne',←Real.rpow_add hmR,add_neg_cancel,Real.rpow_zero,one_mul]

-- Abstract rate obstruction, used only with the explicit endpoint polynomial constructed above.
theorem a_power_obstruction (A C d β:ℝ)(hA:0<A)(hβ:β<d)
    (h:∀ n:ℕ,0<n→A*(n:ℝ)^d≤C*(n:ℝ)^β):False:=by
  have hlim:Tendsto (fun n:ℕ=>(n:ℝ)^(d-β)) atTop atTop:=(tendsto_rpow_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩:=tendsto_atTop_atTop.mp hlim (C/A+1)
  let n:=max N 1
  have hn:0<n:=by unfold n;omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have he:A*(n:ℝ)^(d-β)≤C:=by
    rw [Real.rpow_sub hnR,←mul_div_assoc]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hnR _)).mpr
    simpa only [mul_div_assoc] using h n hn
  have hh:=hN n (le_max_left _ _)
  have hlarge:C<A*(n:ℝ)^(d-β):=by
    exact ((div_lt_iff₀ hA).mp (show C/A<(n:ℝ)^(d-β) by linarith)).trans_eq (mul_comm _ _)
  exact (not_lt_of_ge he) hlarge

/-- Math Workspace anchor: h-35bcb04894e6077d
实际平方 Fejér 端点多项式、次数及值域，真实普通区间积分及显式上下界，完整有限与无穷 q 的次数指数不可降低。 -/
theorem a_q_optimal_exponent (p q β:ℝ)(hp:1≤p)(hpq:p<q)(hβ:β<2*(1/p-1/q)):
    ¬∃ C:ℝ,∀ n:ℕ,0<n→∀ P:ℂ[X],P.natDegree≤n→aNorm q (aEval P)≤C*(n:ℝ)^β*aNorm p (aEval P):=by
  rintro ⟨C,hC⟩
  let d:=2*(1/p-1/q)
  let A:=aQLow q/aQHigh p
  have hA:0<A:=div_pos (a_q_low_pos _) (a_q_high_pos _ hp)
  have hd:0<d:=by
    unfold d
    have h:=one_div_lt_one_div_of_lt (show 0<p by linarith) hpq
    linarith
  have hb:β<d:=by unfold d;linarith
  apply a_power_obstruction (A/2^β) C d β (by positivity) hb
  intro n hn
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hL:=a_q_ratio (n+1) (by omega) p q hp hpq.le
  change A*((n+1:ℕ):ℝ)^(2/p-2/q)≤_ at hL
  rw [show 2/p-2/q=d by unfold d;ring] at hL
  have hD:(aQ (n+1)).natDegree≤2*n:=(a_q_degree _).trans (by omega)
  have hU:=hC (2*n) (by omega) (aQ (n+1)) hD
  have h: aNorm q (aEval (aQ (n+1)))/aNorm p (aEval (aQ (n+1)))≤C*((2*n:ℕ):ℝ)^β:=
    (div_le_iff₀ (a_q_norm_pos _ (by omega) p hp)).mpr hU
  have hh:A*(n:ℝ)^d≤C*((2*n:ℕ):ℝ)^β:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnR.le (by exact_mod_cast Nat.le_succ n) hd.le) hA.le).trans (hL.trans h)
  push_cast at hh
  rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) hnR.le] at hh
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) β)).mpr
  convert hh using 1;ring

theorem a_q_optimal_sup (p β:ℝ)(hp:1≤p)(hβ:β<2/p):
    ¬∃ C:ℝ,∀ n:ℕ,0<n→∀ P:ℂ[X],P.natDegree≤n→aSup (aEval P) (a_eval_continuous P)≤C*(n:ℝ)^β*aNorm p (aEval P):=by
  rintro ⟨C,hC⟩
  let d:=2/p
  let A:=1/aQHigh p
  have hA:0<A:=div_pos (by norm_num) (a_q_high_pos _ hp)
  have hd:0<d:=by unfold d;positivity
  apply a_power_obstruction (A/2^β) C d β (by positivity) hβ
  intro n hn
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hL:=a_q_ratio_sup (n+1) (by omega) p hp
  change A*((n+1:ℕ):ℝ)^d≤_ at hL
  have hD:(aQ (n+1)).natDegree≤2*n:=(a_q_degree _).trans (by omega)
  have hU:=hC (2*n) (by omega) (aQ (n+1)) hD
  have h: aSup (aEval (aQ (n+1))) (a_eval_continuous _)/aNorm p (aEval (aQ (n+1)))≤C*((2*n:ℕ):ℝ)^β:=
    (div_le_iff₀ (a_q_norm_pos _ (by omega) p hp)).mpr hU
  have hh:A*(n:ℝ)^d≤C*((2*n:ℕ):ℝ)^β:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnR.le (by exact_mod_cast Nat.le_succ n) hd.le) hA.le).trans (hL.trans h)
  push_cast at hh
  rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) hnR.le] at hh
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) β)).mpr
  convert hh using 1;ring

theorem a_cheb_fejer_ratio (m:ℕ)(hm:0<m)(p:ℝ)(hp:0<p):
    aChebNorm p (aEval (aP m))=nNorm p (nFejer m):=by
  rw [a_cheb_norm _ _ (a_p_degree m) p hp,a_p_lift m hm _ le_rfl]

theorem a_cheb_fejer_sup (m:ℕ)(hm:0<m):
    aSup (aEval (aP m)) (a_eval_continuous _)=1:=by
  rw [←a_lift_norm _ _ (a_p_degree m),a_p_lift m hm _ le_rfl,n_fejer_sup m hm]

/-- Math Workspace anchor: h-6db9d737caa187ff
真实归一 Chebyshev 密度、复多项式余弦搬移与有限频率、真实范数等距、有限/无穷范数逆向界及次数指数锐性。 -/
theorem a_cheb_optimal (p q β:ℝ)(hp:1≤p)(hpq:p<q)(hβ:β<1/p-1/q):
    ¬∃ C:ℝ,∀ n:ℕ,0<n→∀ P:ℂ[X],P.natDegree≤n→aChebNorm q (aEval P)≤C*(n:ℝ)^β*aChebNorm p (aEval P):=by
  rintro ⟨C,hC⟩
  apply n_optimal_exponent p q β hp hpq hβ
  refine ⟨C,fun n hn=>?_⟩
  have h:=hC n hn (aP (n+1)) ((a_p_degree _).trans (by omega))
  rw [a_cheb_fejer_ratio _ (by omega) q (by linarith),a_cheb_fejer_ratio _ (by omega) p (by linarith)] at h
  exact (div_le_iff₀ (n_fejer_norm_pos _ (by omega) p hp)).mpr h

theorem a_cheb_optimal_sup (p β:ℝ)(hp:1≤p)(hβ:β<1/p):
    ¬∃ C:ℝ,∀ n:ℕ,0<n→∀ P:ℂ[X],P.natDegree≤n→aSup (aEval P) (a_eval_continuous P)≤C*(n:ℝ)^β*aChebNorm p (aEval P):=by
  rintro ⟨C,hC⟩
  apply n_optimal_sup_exponent p β hp hβ
  refine ⟨C,fun n hn=>?_⟩
  have h:=hC n hn (aP (n+1)) ((a_p_degree _).trans (by omega))
  rw [a_cheb_fejer_ratio _ (by omega) p (by linarith),a_cheb_fejer_sup _ (by omega),←n_fejer_sup (n+1) (by omega)] at h
  exact (div_le_iff₀ (n_fejer_norm_pos _ (by omega) p hp)).mpr h

theorem a_p_two:aP 2=C (1/2:ℂ)*(X+1):=by
  unfold aP aRealFejer MathLibrary.ApproximationTheory.vpKernelPolynomial aWeight
  norm_num [Finset.sum_range_succ,Polynomial.Chebyshev.T_one]
  have hc:C (1/4:ℂ)*(2:ℂ[X])=C (1/2:ℂ):=by
    rw [←Polynomial.C_ofNat (R:=ℂ) 2,←C_mul]
    norm_num
  linear_combination X*hc

theorem a_q_two:aQ 2=C (1/4:ℂ)*(X+1)^2:=by
  rw [aQ,a_p_two,mul_pow,←C_pow]
  norm_num

theorem a_fejer_two (t:ℝ):nFejer 2 (t:HCircle)=((1+Real.cos t)/2:ℝ):=by
  rw [←a_p_angle 2 (by decide),a_p_two,aEval,eval_mul,eval_C,eval_add,eval_X,eval_one]
  push_cast
  ring

theorem a_q_two_eval (x:ℝ):aEval (aQ 2) x=(((1+x)/2)^2:ℝ):=by
  rw [a_q_two,aEval,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
  push_cast
  ring

theorem a_q_two_moment (k:ℕ)(hk:0<k): aMass (k:ℝ) (aEval (aQ 2))=1/(2*(k:ℝ)+1):=by
  unfold aMass
  have h:∀ x∈uIcc (-1:ℝ) 1, ‖aEval (aQ 2) x‖^(k:ℝ)=((1+x)/2)^(2*k):=by
    intro x hx
    rw [a_q_two_eval,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.rpow_natCast,←pow_mul]
  rw [intervalIntegral.integral_congr h]
  simp_rw [show ∀ x:ℝ,(1+x)/2=1/2+(1/2:ℝ)*x from fun x=>by ring]
  rw [intervalIntegral.integral_comp_add_mul (f:=fun x:ℝ=>x^(2*k)) (by norm_num : (1/2:ℝ)≠0),
    smul_eq_mul,show (1/2:ℝ)+1/2*(-1)=0 by norm_num,show (1/2:ℝ)+1/2*1=1 by norm_num,integral_pow]
  push_cast
  simp [zero_pow (show 2*k+1≠0 by omega)]

/-- Math Workspace anchor: h-936f711d723448d4
真实 m=2 的 F₂、P₂、Q₂ 具体多项式，普通测度 Q₂ 的 L¹=1/3 与 L²=1/√5。 -/
theorem a_q_two_norms:aNorm 1 (aEval (aQ 2))=1/3∧aNorm 2 (aEval (aQ 2))=1/Real.sqrt 5:=by
  constructor
  · unfold aNorm
    rw [show (1:ℝ)/1=1 by norm_num,Real.rpow_one]
    have h:=a_q_two_moment 1 (by decide)
    norm_num at h
    exact h
  · unfold aNorm
    rw [←Real.sqrt_eq_rpow]
    have h:=a_q_two_moment 2 (by decide)
    norm_num at h
    rw [h,Real.sqrt_div (by norm_num),Real.sqrt_one]

theorem a_unsquared_log (m:ℕ)(hm:0<m):
    (∫ t in Real.pi/(m:ℝ)..Real.pi,(Real.pi/((m:ℝ)*t))^2*t/2)=
      Real.pi^2/(2*(m:ℝ)^2)*Real.log m:=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  simp_rw [show ∀ t:ℝ,Real.pi/((m:ℝ)*t)=(Real.pi/(m:ℝ))/t from fun t=>by ring]
  rw [a_unsquared_tail _ _ (by positivity) Real.pi_pos]
  congr 1
  · ring
  · congr 1
    field_simp [hmR.ne',Real.pi_ne_zero]

-- Both masses are actual measures of the identical endpoint set.
def aLengthMeasure:Measure ℝ:=ENNReal.ofReal (1/2:ℝ) • (volume:Measure ℝ).restrict (Icc (-1:ℝ) 1)

theorem a_length_integral (g:ℝ→ℝ):
    ∫ x,g x ∂aLengthMeasure=(∫ x in -1..1,g x)/2:=by
  unfold aLengthMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,intervalIntegral.integral_of_le (by norm_num),integral_Icc_eq_integral_Ioc]
  ring

theorem a_length_endpoint (v:ℝ)(hv:0≤v)(hv2:v≤2):
    aLengthMeasure.real (Icc (1-v) 1)=v/2:=by
  unfold aLengthMeasure
  rw [Measure.real,Measure.smul_apply,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (show Icc (1-v) 1 ⊆ Icc (-1:ℝ) 1 from Icc_subset_Icc (by linarith) le_rfl),
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

theorem a_cheb_endpoint (v:ℝ)(hv:0≤v)(hv2:v≤2):
    aChebMeasure.real (Icc (1-v) 1)=Real.arccos (1-v)/Real.pi:=by
  rw [←integral_indicator_one (μ:=aChebMeasure) measurableSet_Icc,a_cheb_integral]
  let θ:=Real.arccos (1-v)
  have hθ:0≤θ:=Real.arccos_nonneg _
  have hθπ:θ≤Real.pi:=Real.arccos_le_pi _
  have hcos:Real.cos θ=1-v:=Real.cos_arccos (by linarith) (by linarith)
  have he:∀ t∈uIcc 0 Real.pi,(Icc (1-v) 1).indicator (fun _=> (1:ℝ)) (Real.cos t)=
      (Icc 0 θ).indicator (fun _=> (1:ℝ)) t:=by
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    have hiff:Real.cos t∈Icc (1-v) 1↔t∈Icc 0 θ:=by
      constructor
      · intro h
        refine ⟨ht.1,?_⟩
        by_contra! hh
        have hlt:=Real.cos_lt_cos_of_nonneg_of_le_pi hθ ht.2 hh
        rw [hcos] at hlt
        exact not_lt_of_ge h.1 hlt
      · intro h
        refine ⟨?_,Real.cos_le_one _⟩
        rw [←hcos]
        exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1 hθπ h.2
    by_cases ht':t∈Icc 0 θ
    · rw [indicator_of_mem (hiff.mpr ht'),indicator_of_mem ht']
    · rw [indicator_of_notMem (fun h=>ht' (hiff.mp h)),indicator_of_notMem ht']
  change (∫ t in 0..Real.pi,(Icc (1-v) 1).indicator (fun _=> (1:ℝ)) (Real.cos t))/Real.pi=_
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_of_le Real.pi_pos.le,integral_indicator_const (1:ℝ) measurableSet_Icc,measureReal_restrict_apply measurableSet_Icc]
  have hset:Icc 0 θ∩Ioc 0 Real.pi=Ioc 0 θ:=by
    ext x
    simp only [mem_inter_iff,mem_Ioc,mem_Icc]
    constructor <;> intro h
    · exact ⟨h.2.1,h.1.2⟩
    · exact ⟨⟨h.1.le,h.2⟩,⟨h.1,h.2.trans hθπ⟩⟩
  rw [hset,Real.volume_real_Ioc_of_le hθ]
  simp [θ]

theorem a_endpoint_exact (u:ℝ)(hu:0<u)(n:ℕ)(hn:0<n)(h:u/(n:ℝ)^2≤2):
    aLengthMeasure.real (Icc (1-u/(n:ℝ)^2) 1)=u/(2*(n:ℝ)^2) ∧
    aChebMeasure.real (Icc (1-u/(n:ℝ)^2) 1)=Real.arccos (1-u/(n:ℝ)^2)/Real.pi:=by
  constructor
  · rw [a_length_endpoint _ (by positivity) h]
    ring
  · exact a_cheb_endpoint _ (by positivity) h

theorem a_arccos_scaling (u:ℝ)(hu:0<u):
    Tendsto (fun n:ℕ=>(n:ℝ)*Real.arccos (1-u/(n:ℝ)^2)) atTop (𝓝 (Real.sqrt (2*u))):=by
  let c:=Real.sqrt (u/2)
  have hc:0<c:=by unfold c;positivity
  have hcs:c^2=u/2:=Real.sq_sqrt (by positivity)
  have hlarge:∀ᶠ n:ℕ in atTop, (0:ℝ)<n ∧ c≤n:=by
    have h:=tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [h.eventually_ge_atTop (max 1 c)] with n hn
    exact ⟨by linarith [le_max_left (1:ℝ) c],(le_max_right (1:ℝ) c).trans hn⟩
  have ht:Tendsto (fun n:ℕ=>c/(n:ℝ)) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    · filter_upwards [hlarge] with n hn
      exact div_pos hc hn.1
  have hder:HasDerivAt Real.arcsin 1 0:=by
    simpa using Real.hasDerivAt_arcsin (x:=0) (by norm_num) (by norm_num)
  have hs:=hder.tendsto_slope_zero_right.comp ht
  simp only [Function.comp_def,zero_add,Real.arcsin_zero,sub_zero,smul_eq_mul] at hs
  have hlim:=hs.const_mul (2*c)
  have hc2:2*c*1=Real.sqrt (2*u):=by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_one,mul_pow,hcs,Real.sq_sqrt (by positivity)]
    ring
  rw [←hc2]
  apply hlim.congr'
  filter_upwards [hlarge] with n hn
  have hcdiv:0≤c/(n:ℝ):=by positivity
  have hc1:c/(n:ℝ)≤1:=(div_le_one hn.1).mpr hn.2
  have hA:Real.arccos (1-u/(n:ℝ)^2)=2*Real.arcsin (c/(n:ℝ)):=by
    rw [←Real.arccos_cos (x:=2*Real.arcsin (c/(n:ℝ))) (by have h:=Real.arcsin_nonneg.mpr hcdiv;positivity) (by linarith [Real.arcsin_le_pi_div_two (c/(n:ℝ))]),Real.cos_two_mul_eq_one_sub,Real.sin_arcsin (by linarith) hc1]
    congr 1
    rw [div_pow,hcs]
    ring
  rw [hA]
  field_simp [hc.ne',hn.1.ne']

/-- Math Workspace anchor: h-9825f74c6ffa1187
相同端点区域真实普通概率测度与 Chebyshev 概率测度精确值和 n²/n 缩放极限。 -/
theorem a_cheb_endpoint_asymptotic (u:ℝ)(hu:0<u):
    Tendsto (fun n:ℕ=>(n:ℝ)*aChebMeasure.real (Icc (1-u/(n:ℝ)^2) 1)) atTop (𝓝 (Real.sqrt (2*u)/Real.pi)):=by
  have h:= (a_arccos_scaling u hu).div_const Real.pi
  apply h.congr'
  have hsmall:Tendsto (fun n:ℕ=>u/(n:ℝ)^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n:=2) (by decide)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hsmall.eventually (Iio_mem_nhds (show (0:ℝ)<2 by norm_num))] with n hn
  rw [a_cheb_endpoint _ (by positivity) hn.le]
  ring

theorem a_length_endpoint_asymptotic (u:ℝ)(hu:0<u):
    Tendsto (fun n:ℕ=>(n:ℝ)^2*aLengthMeasure.real (Icc (1-u/(n:ℝ)^2) 1)) atTop (𝓝 (u/2)):=by
  refine tendsto_const_nhds.congr' ?_
  have hsmall:Tendsto (fun n:ℕ=>u/(n:ℝ)^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n:=2) (by decide)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hsmall.eventually (Iio_mem_nhds (show (0:ℝ)<2 by norm_num)),eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [a_length_endpoint _ (by positivity) hn.le]
  have hnR:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  field_simp [hnR]

-- Markov's classical derivative bound appears explicitly as a chapter-7 prerequisite.
-- These lemmas isolate its precise use without claiming that the prerequisite is already verified.
def aMarkovBound (n:ℕ)(P:ℂ[X]):Prop :=
  ∀ x∈AInterval, ‖P.derivative.eval (x:ℂ)‖≤(n:ℝ)^2*aSup (aEval P) (a_eval_continuous P)

-- Schur's sharp conversion from the weighted derivative bound to Markov.
-- At the zeros of T_n, U_{n-1} has alternating signs and exactly the reciprocal sine magnitude.
def aSchurTheta (n i:ℕ):ℝ:=(2*(i:ℝ)+1)*Real.pi/(2*(n:ℝ))
def aSchurNode (n i:ℕ):ℝ:=Real.cos (aSchurTheta n i)
def aSchurDen (n i:ℕ):ℝ:=∏ j∈(Finset.range n).erase i,(aSchurNode n i-aSchurNode n j)
def aSchurNum (n i:ℕ)(x:ℝ):ℝ:=∏ j∈(Finset.range n).erase i,(x-aSchurNode n j)
def aSchurW (n i:ℕ)(x:ℝ):ℝ:=aSchurNum n i x/aSchurDen n i
def aSchurU (n:ℕ):ℝ[X]:=Polynomial.Chebyshev.U ℝ ((n:ℤ)-1)

theorem a_schur_theta_mem (n:ℕ)(hn:0<n)(i:ℕ)(hi:i<n):
    aSchurTheta n i∈Ioo 0 Real.pi:=by
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hiR:(i:ℝ)+1≤n:=by exact_mod_cast (show i+1≤n by omega)
  unfold aSchurTheta
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]

theorem a_schur_theta_mono (n:ℕ)(hn:0<n):StrictMono (aSchurTheta n):=by
  intro i j hij
  unfold aSchurTheta
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hijR:(i:ℝ)<j:=by exact_mod_cast hij
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos

theorem a_schur_node_anti (n:ℕ)(hn:0<n):StrictAntiOn (aSchurNode n) (↑(Finset.range n):Set ℕ):=by
  intro i hi j hj hij
  unfold aSchurNode
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (a_schur_theta_mem n hn i (Finset.mem_range.mp hi)).1.le
    (a_schur_theta_mem n hn j (Finset.mem_range.mp hj)).2.le (a_schur_theta_mono n hn hij)

theorem a_schur_den_ne (n:ℕ)(hn:0<n)(i:ℕ)(hi:i<n):aSchurDen n i≠0:=by
  unfold aSchurDen
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hj' := Finset.mem_erase.mp hj
  exact sub_ne_zero.mpr (fun h=>(hj'.1) ((a_schur_node_anti n hn).injOn (Finset.mem_range.mpr hi) hj'.2 h).symm)

theorem a_schur_den_sign (n:ℕ)(hn:0<n)(i:ℕ)(hi:i<n):
    aSchurDen n i=(-1:ℝ)^i*|aSchurDen n i|:=by
  unfold aSchurDen
  rw [Finset.abs_prod]
  have hs:(∏ j∈(Finset.range n).erase i,(if j < i then (-1:ℝ) else 1))=(-1:ℝ)^i:=by
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
    have hfilter:((Finset.range n).erase i).filter (fun j=>j < i)=Finset.range i:=by
      ext j;simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_range];omega
    rw [hfilter,Finset.prod_const,Finset.card_range]
  rw [←hs,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' :=Finset.mem_erase.mp hj
  by_cases h:j < i
  · have ht:aSchurNode n i<aSchurNode n j:=(a_schur_node_anti n hn) hj'.2 (Finset.mem_range.mpr hi) h
    rw [if_pos h,abs_of_neg (sub_neg.mpr ht)]
    ring
  · have h':i<j:=by omega
    have ht:aSchurNode n j<aSchurNode n i:=(a_schur_node_anti n hn) (Finset.mem_range.mpr hi) hj'.2 h'
    rw [if_neg h,abs_of_pos (sub_pos.mpr ht),one_mul]

theorem a_schur_weight_sign (n:ℕ)(hn:0<n)(i:ℕ)(hi:i<n)(x:ℝ)(hx:aSchurNode n 0≤x):
    (-1:ℝ)^i*aSchurW n i x=|aSchurW n i x|:=by
  have hnum:0≤aSchurNum n i x:=by
    unfold aSchurNum
    apply Finset.prod_nonneg
    intro j hj
    have hj':j<n:=Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    have ht:aSchurNode n j≤aSchurNode n 0:=by
      by_cases h:j=0
      · rw [h]
      · exact ((a_schur_node_anti n hn) (Finset.mem_range.mpr hn) (Finset.mem_range.mpr hj') (by omega)).le
    exact sub_nonneg.mpr (ht.trans hx)
  have hd:=a_schur_den_ne n hn i hi
  have hdabs:0 < |aSchurDen n i|:=abs_pos.mpr hd
  have hs:(-1:ℝ)^i*(-1:ℝ)^i=1:=by rw [←mul_pow];norm_num
  unfold aSchurW
  rw [abs_div,abs_of_nonneg hnum]
  apply (eq_div_iff hdabs.ne').mpr
  nth_rw 1 [a_schur_den_sign n hn i hi]
  have hsign:(-1:ℝ)^i≠0:=by positivity
  field_simp [hsign,hdabs.ne']

theorem a_schur_interp_real (n:ℕ)(hn:0<n)(P:ℝ[X])(hd:P.natDegree<n)(x:ℝ):
    P.eval x=∑ i∈Finset.range n,P.eval (aSchurNode n i)*aSchurW n i x:=by
  have hdeg:P.degree<(Finset.range n).card:=by
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  have he:=Lagrange.eq_interpolate (a_schur_node_anti n hn).injOn hdeg
  conv_lhs=>rw [he,Lagrange.interpolate_eq_sum,eval_finset_sum]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X,aSchurW,aSchurNum,aSchurDen]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem a_schur_interp_complex (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree<n)(x:ℝ):
    P.eval (x:ℂ)=∑ i∈Finset.range n,P.eval (aSchurNode n i:ℂ)*(aSchurW n i x:ℂ):=by
  let v:=fun i:ℕ=>(aSchurNode n i:ℂ)
  have hinj:Set.InjOn v (↑(Finset.range n):Set ℕ):=by
    intro i hi j hj he
    exact (a_schur_node_anti n hn).injOn hi hj (Complex.ofReal_injective he)
  have hdeg:P.degree<(Finset.range n).card:=by
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  have he:=Lagrange.eq_interpolate hinj hdeg
  conv_lhs=>rw [he,Lagrange.interpolate_eq_sum,eval_finset_sum]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X,aSchurW,aSchurNum,aSchurDen]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  unfold v
  ring

theorem a_schur_U_degree (n:ℕ)(hn:0<n):(aSchurU n).natDegree<n:=by
  unfold aSchurU
  rw [show (n:ℤ)-1=((n-1:ℕ):ℤ) by omega,Polynomial.Chebyshev.natDegree_U_natCast]
  omega

theorem a_schur_U_node (n:ℕ)(hn:0<n)(i:ℕ)(hi:i<n):
    (aSchurU n).eval (aSchurNode n i)=(-1:ℝ)^i/Real.sin (aSchurTheta n i):=by
  have hθ:=a_schur_theta_mem n hn i hi
  have hpos:=Real.sin_pos_of_mem_Ioo hθ
  apply (eq_div_iff hpos.ne').mpr
  unfold aSchurU aSchurNode
  rw [Polynomial.Chebyshev.U_real_cos]
  have hnR:(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  have he:((n:ℝ)-1+1)*aSchurTheta n i=(i:ℝ)*Real.pi+Real.pi/2:=by
    unfold aSchurTheta
    field_simp [hnR]
    ring
  push_cast
  rw [he,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]

theorem a_schur_U_bound (n:ℕ)(hn:0<n)(x:ℝ)(hx:x∈AInterval):
    |(aSchurU n).eval x|≤(n:ℝ):=by
  have h:=Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (n:ℤ) 1 (abs_le.mpr hx)
  rw [Function.iterate_one,Polynomial.Chebyshev.derivative_T_eval_one,Polynomial.Chebyshev.T_derivative_eq_U,Int.cast_natCast,eval_mul,eval_natCast,abs_mul] at h
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  rw [abs_of_pos hnR] at h
  unfold aSchurU
  push_cast at h
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) hnR

theorem a_schur_right (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree<n)(B:ℝ)(hB:0≤B)
    (h:∀ t∈Icc 0 Real.pi, ‖P.eval (Real.cos t:ℂ)‖*Real.sin t≤B)
    (x:ℝ)(hx:x∈AInterval)(hxr:aSchurNode n 0≤x):
    ‖P.eval (x:ℂ)‖≤(n:ℝ)*B:=by
  rw [a_schur_interp_complex n hn P hd x]
  refine (norm_sum_le _ _).trans ?_
  calc _≤∑ i∈Finset.range n,B*((aSchurU n).eval (aSchurNode n i)*aSchurW n i x):=by
          apply Finset.sum_le_sum
          intro i hi
          have hi':i<n:=Finset.mem_range.mp hi
          have hθ:=a_schur_theta_mem n hn i hi'
          have hsin:0<Real.sin (aSchurTheta n i):=Real.sin_pos_of_mem_Ioo hθ
          have hle:(‖P.eval (aSchurNode n i:ℂ)‖)≤B/Real.sin (aSchurTheta n i):=
            (le_div_iff₀ hsin).mpr (h _ ⟨hθ.1.le,hθ.2.le⟩)
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,a_schur_U_node n hn i hi']
          refine (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_eq ?_
          rw [←a_schur_weight_sign n hn i hi' x hxr]
          ring
       _=B*(aSchurU n).eval x:=by rw [←Finset.mul_sum,←a_schur_interp_real n hn _ (a_schur_U_degree n hn) x]
       _≤_:=by
         rw [mul_comm B]
         exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (a_schur_U_bound n hn x hx)) hB

theorem a_schur (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree<n)(B:ℝ)(hB:0≤B)
    (h:∀ t∈Icc 0 Real.pi, ‖P.eval (Real.cos t:ℂ)‖*Real.sin t≤B)
    (x:ℝ)(hx:x∈AInterval):
    ‖P.eval (x:ℂ)‖≤(n:ℝ)*B:=by
  let t:=Real.arccos x
  let τ:=aSchurTheta n 0
  have hθ:0≤t:=Real.arccos_nonneg _
  have hθπ:t≤Real.pi:=Real.arccos_le_pi _
  have hcos:Real.cos t=x:=Real.cos_arccos hx.1 hx.2
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hτ:0<τ:=(a_schur_theta_mem n hn 0 hn).1
  have hτ2:τ≤Real.pi/2:=by
    unfold τ aSchurTheta
    norm_num
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]
  by_cases hright:t≤τ
  · apply a_schur_right n hn P hd B hB h x hx
    change Real.cos τ≤x
    rw [←hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos]) hright
  by_cases hleft:Real.pi-τ≤t
  · let Q:=P.comp (-X)
    have hQd:Q.natDegree<n:=by
      refine lt_of_le_of_lt natDegree_comp_le ?_
      simpa using hd
    have hQ:∀ s∈Icc 0 Real.pi, ‖Q.eval (Real.cos s:ℂ)‖*Real.sin s≤B:=by
      intro s hs
      have he:=h (Real.pi-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
      simpa [Q,eval_comp,Real.cos_pi_sub,Real.sin_pi_sub] using he
    have hx':-x∈AInterval:=⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hr:aSchurNode n 0≤-x:=by
      change Real.cos τ≤-x
      rw [←hcos,←Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    have H:=a_schur_right n hn Q hQd B hB hQ (-x) hx' hr
    simpa [Q,eval_comp] using H
  · have hsinτ:1/(n:ℝ)≤Real.sin τ:=by
      have hsin:=Real.mul_le_sin hτ.le hτ2
      refine (le_of_eq ?_).trans hsin
      unfold τ aSchurTheta
      push_cast
      field_simp [hnR.ne',Real.pi_ne_zero]
      norm_num
    have hsin:Real.sin τ≤Real.sin t:=by
      by_cases ht:t≤Real.pi/2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht (le_of_not_ge hright)
      · rw [←Real.sin_pi_sub t]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    have h1:‖P.eval (x:ℂ)‖*(1/(n:ℝ))≤B:=by
      refine (mul_le_mul_of_nonneg_left (hsinτ.trans hsin) (norm_nonneg _)).trans ?_
      rw [←hcos]
      exact h t ⟨hθ,hθπ⟩
    rw [mul_one_div] at h1
    exact ((div_le_iff₀ hnR).mp h1).trans_eq (mul_comm _ _)

theorem a_markov_general (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n):aMarkovBound n P:=by
  let M:=aSup (aEval P) (a_eval_continuous P)
  have hdd:P.derivative.natDegree<n:=(natDegree_derivative_le P).trans_lt (by omega)
  intro x hx
  have h:=a_schur n hn P.derivative hdd ((n:ℝ)*M) (by unfold M aSup;positivity)
    (fun t ht=>by
      have hb:=a_bernstein_polynomial n hn P hd t
      rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)] at hb) x hx
  change _≤(n:ℝ)^2*M
  simpa only [pow_two,mul_assoc] using h

theorem a_eval_deriv (P:ℂ[X])(t:ℝ):HasDerivAt (aEval P) (P.derivative.eval (t:ℂ)) t:=
  (P.hasDerivAt (x:=(t:ℂ))).comp_ofReal

theorem a_markov_increment (n:ℕ)(P:ℂ[X])(hm:aMarkovBound n P)(x y:ℝ)(hx:x∈AInterval)(hy:y∈AInterval):
    ‖aEval P x-aEval P y‖≤(n:ℝ)^2*aSup (aEval P) (a_eval_continuous P)*|x-y|:=by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=AInterval) (fun t _=>(a_eval_deriv P t).differentiableAt)
    (fun t ht=>by rw [(a_eval_deriv P t).deriv];exact hm t ht) (convex_Icc _ _) hy hx

theorem a_interval_peak (n:ℕ)(hn:0<n)(P:ℂ[X])(hm:aMarkovBound n P)(x₀:ℝ)(hx₀:x₀∈AInterval)
    (hM:‖aEval P x₀‖=aSup (aEval P) (a_eval_continuous P)) (x:ℝ)
    (hx:x∈AInterval)(hd:|x-x₀|≤1/(2*(n:ℝ)^2)):
    aSup (aEval P) (a_eval_continuous P)/2≤‖aEval P x‖:=by
  let M:=aSup (aEval P) (a_eval_continuous P)
  have hnR:(n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  have hInc:=a_markov_increment n P hm x x₀ hx hx₀
  change _≤(n:ℝ)^2*M*|x-x₀| at hInc
  have hI:‖aEval P x-aEval P x₀‖≤M/2:=by
    refine hInc.trans ((mul_le_mul_of_nonneg_left hd (by unfold M aSup;positivity)).trans_eq ?_)
    field_simp [hnR]
  have ht:‖aEval P x₀‖≤‖aEval P x-aEval P x₀‖+‖aEval P x‖:=by
    rw [norm_sub_rev]
    simpa only [sub_add_cancel] using norm_add_le (aEval P x₀-aEval P x) (aEval P x)
  change M/2≤_
  change ‖aEval P x₀‖=M at hM
  linarith

theorem a_interval_width (x d:ℝ)(hx:x∈AInterval)(hd:0≤d)(hd2:d≤2):
    d≤min 1 (x+d)-max (-1) (x-d):=by
  rcases le_total 1 (x+d) with h|h <;> rcases le_total (-1:ℝ) (x-d) with h'|h'
  · rw [min_eq_left h,max_eq_right h'];linarith [hx.2]
  · rw [min_eq_left h,max_eq_left h'];linarith
  · rw [min_eq_right h,max_eq_right h'];linarith
  · rw [min_eq_right h,max_eq_left h'];linarith [hx.1]

theorem a_interval_mass_lower (n:ℕ)(hn:0<n)(P:ℂ[X])(hm:aMarkovBound n P)(p:ℝ)(hp:0<p):
    (aSup (aEval P) (a_eval_continuous P)/2)^p/(4*(n:ℝ)^2)≤aMass p (aEval P):=by
  obtain ⟨x₀,hx,hM⟩:=a_sup_exists (aEval P) (a_eval_continuous P)
  let d:ℝ:=1/(2*(n:ℝ)^2)
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hd:0<d:=by unfold d;positivity
  have hd2:d≤2:=by
    unfold d
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  let a:=max (-1:ℝ) (x₀-d)
  let b:=min 1 (x₀+d)
  have hw:d≤b-a:=a_interval_width x₀ d hx hd.le hd2
  have hab:a≤b:=by linarith
  let M:=aSup (aEval P) (a_eval_continuous P)
  let F:=fun x:ℝ=>‖aEval P x‖^p
  have hF:Continuous F:=(Real.continuous_rpow_const hp.le).comp (a_eval_continuous P).norm
  have he:(∫ x in a..b,(M/2)^p)≤∫ x in a..b,F x:=by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hF.intervalIntegrable _ _)
    intro x hx'
    have ha:x₀-d≤x:=(le_max_right _ _).trans hx'.1
    have hb:x≤x₀+d:=hx'.2.trans (min_le_right _ _)
    have hxi:x∈AInterval:=⟨(le_max_left _ _).trans hx'.1,hx'.2.trans (min_le_left _ _)⟩
    have h:=a_interval_peak n hn P hm x₀ hx hM x hxi (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact Real.rpow_le_rpow (by unfold M aSup;positivity) h hp.le
  have hsub:(∫ x in a..b,F x)≤∫ x in -1..1,F x:=
    intervalIntegral.integral_mono_interval (le_max_left _ _) hab (min_le_left _ _)
      (ae_restrict_of_ae (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _)) (hF.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  have hh:=((mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (by unfold M aSup;positivity) p)).trans he).trans hsub
  unfold aMass
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hh (by norm_num))
  unfold d M
  ring

theorem a_interval_sup (n:ℕ)(hn:0<n)(P:ℂ[X])(hm:aMarkovBound n P)(p:ℝ)(hp:0<p):
    aSup (aEval P) (a_eval_continuous P)≤2*(4*(n:ℝ)^2)^(1/p)*aNorm p (aEval P):=by
  let A:=4*(n:ℝ)^2
  have hA:0<A:=by unfold A;positivity
  let M:=aSup (aEval P) (a_eval_continuous P)
  have hh:=Real.rpow_le_rpow (by unfold M aSup;positivity:0≤(M/2)^p)
     ((div_le_iff₀ hA).mp (a_interval_mass_lower n hn P hm p hp)) (by positivity:0≤1/p)
  rw [←Real.rpow_mul (by unfold M aSup;positivity:0≤M/2),show p*(1/p)=1 by field_simp,Real.rpow_one,
    Real.mul_rpow (a_mass_nonneg p _) hA.le] at hh
  change M/2≤aNorm p (aEval P)*A^(1/p) at hh
  change M≤2*A^(1/p)*aNorm p (aEval P)
  linarith

theorem a_interval_between (n:ℕ)(hn:0<n)(P:ℂ[X])(hm:aMarkovBound n P)(p q:ℝ)(hp:0<p)(hpq:p≤q):
    aNorm q (aEval P)≤(2*4^(1/p))^(1-p/q)*(n:ℝ)^(2*(1/p-1/q))*aNorm p (aEval P):=by
  let f:=aEval P
  let M:=aSup f (a_eval_continuous P)
  let A:=2*(4*(n:ℝ)^2)^(1/p)
  have hq:0<q:=hp.trans_le hpq
  have hA:0<A:=by unfold A;positivity
  have hA':M≤A*aNorm p f:=a_interval_sup n hn P hm p hp
  have hm':aMass q f≤M^(q-p)*aMass p f:=by
    have hpc:Continuous (fun t=>‖f t‖^p):=(Real.continuous_rpow_const hp.le).comp (a_eval_continuous P).norm
    have hqc:Continuous (fun t=>‖f t‖^q):=(Real.continuous_rpow_const hq.le).comp (a_eval_continuous P).norm
    have h:=intervalIntegral.integral_mono_on (μ:=volume) (show (-1:ℝ)≤1 by norm_num)
      (hqc.intervalIntegrable _ _) ((hpc.const_mul (M^(q-p))).intervalIntegrable _ _) (fun t ht=>by
        have he:‖f t‖^q=‖f t‖^(q-p)*‖f t‖^p:=by
          rw [←Real.rpow_add' (norm_nonneg _) (by linarith: q-p+p≠0),sub_add_cancel]
        rw [he]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (a_pointwise f _ t ht) (sub_nonneg.mpr hpq)) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [intervalIntegral.integral_const_mul] at h
    unfold aMass
    linarith
  have he:=Real.rpow_le_rpow (a_mass_nonneg q f) hm' (by positivity:0≤1/q)
  rw [Real.mul_rpow (Real.rpow_nonneg (by unfold M aSup;positivity) _) (a_mass_nonneg p f),←Real.rpow_mul (by unfold M aSup;positivity)] at he
  have hα:0≤1-p/q:=sub_nonneg.mpr ((div_le_one hq).mpr hpq)
  have hPow:(q-p)*(1/q)=1-p/q:=by field_simp [hq.ne']
  rw [hPow] at he
  have hnP: (aMass p f)^(1/q)=(aNorm p f)^(p/q):=by
    unfold aNorm
    rw [←Real.rpow_mul (a_mass_nonneg _ _),(show (1/p)*(p/q)=1/q by field_simp [hp.ne',hq.ne'])]
  rw [hnP] at he
  have hh:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by unfold M aSup;positivity) hA' hα)
    (Real.rpow_nonneg (a_norm_nonneg p f) (p/q))
  rw [Real.mul_rpow hA.le (a_norm_nonneg p f),mul_assoc,
    ←Real.rpow_add' (a_norm_nonneg p f) (by rw [sub_add_cancel];norm_num:(1-p/q)+p/q≠0),sub_add_cancel,Real.rpow_one] at hh
  have hAc:A^(1-p/q)=(2*4^(1/p))^(1-p/q)*(n:ℝ)^(2*(1/p-1/q)):=by
    unfold A
    rw [Real.mul_rpow (by norm_num:0≤(4:ℝ)) (sq_nonneg (n:ℝ)),←mul_assoc,
      Real.mul_rpow (by positivity:0≤(2:ℝ)*4^(1/p)) (Real.rpow_nonneg (sq_nonneg (n:ℝ)) _),
      ←Real.rpow_mul (sq_nonneg (n:ℝ)),←Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    congr 2
    field_simp [hp.ne',hq.ne']
    ring
  exact (he.trans hh).trans_eq (by rw [hAc])

theorem a_interval_l2_sup (n:ℕ)(hn:0<n)(P:ℂ[X])(hm:aMarkovBound n P):
    aSup (aEval P) (a_eval_continuous P)≤4*(n:ℝ)*aNorm 2 (aEval P):=by
  have h:=a_interval_sup n hn P hm 2 (by norm_num)
  rw [←Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num),Real.sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at h
  norm_num at h
  linarith

instance : IsFiniteMeasure aLengthMeasure := by
  refine ⟨?_⟩
  unfold aLengthMeasure
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem a_length_ae_mem:∀ᵐ x ∂aLengthMeasure,x∈AInterval:=by
  unfold aLengthMeasure
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem a_memLp (f:ℝ→ℂ)(hf:Continuous f):MemLp f 2 aLengthMeasure:=
  MemLp.of_bound hf.aestronglyMeasurable (aSup f hf)
    (a_length_ae_mem.mono fun x hx=>a_pointwise f hf x hx)

theorem a_L2_actual (f:ℝ→ℂ)(hf:Continuous f):aNorm 2 f=lpNorm f 2 aLengthMeasure:=by
  unfold aNorm aMass
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,a_length_integral]
  norm_num [one_div]

theorem a_l2_triangle (f g:ℝ→ℂ)(hf:Continuous f)(hg:Continuous g):
    aNorm 2 (f+g)≤aNorm 2 f+aNorm 2 g:=by
  rw [a_L2_actual _ (hf.add hg),a_L2_actual _ hf,a_L2_actual _ hg]
  exact lpNorm_add_le (a_memLp f hf) (by norm_num)

theorem a_l2_sub_comm (f g:ℝ→ℂ)(_hf:Continuous f)(_hg:Continuous g):
    aNorm 2 (f-g)=aNorm 2 (g-f):=by
  unfold aNorm aMass
  have h(x:ℝ):‖(f-g) x‖^(2:ℝ)=‖(g-f) x‖^(2:ℝ):=by rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
  simp_rw [h]

theorem a_eval_sub (P R:ℂ[X]):aEval (P-R)=aEval P-aEval R:=by funext x; simp [aEval]

theorem a_sup_triangle (f g:ℝ→ℂ)(hf:Continuous f)(hg:Continuous g):
    aSup (f+g) (hf.add hg)≤aSup f hf+aSup g hg:=
  a_sup_le _ _ _ (by unfold aSup;positivity)
    (fun x hx=>(norm_add_le _ _).trans (add_le_add (a_pointwise _ hf _ hx) (a_pointwise _ hg _ hx)))

theorem a_two_curve_error (n:ℕ)(hn:0<n)(P R:ℂ[X])(_hp:P.natDegree≤n)(_hr:R.natDegree≤n)
    (hm:aMarkovBound n (P-R))(ε:ℝ)(h:aNorm 2 (aEval (P-R))≤ε):
    aSup (aEval (P-R)) (a_eval_continuous _)≤4*(n:ℝ)*ε:=by
  exact (a_interval_l2_sup n hn _ hm).trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- Math Workspace anchor: h-a37f2d749a77952f
两条真实同次数多项式差的 Chebyshev 精确 L²比较及普通区间 4n 比较，真实连续尖峰反例。 -/
theorem a_two_curve_cheb_error (n:ℕ)(P R:ℂ[X])(hp:P.natDegree≤n)(hr:R.natDegree≤n)
    (ε:ℝ)(h:aChebNorm 2 (aEval (P-R))≤ε):
    aSup (aEval (P-R)) (a_eval_continuous _)≤Real.sqrt (2*(n:ℝ)+1)*ε:=by
  have hd:(P-R).natDegree≤n:=(natDegree_sub_le P R).trans (max_le hp hr)
  exact (a_cheb_l2_sup n _ hd).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

theorem a_residual_error (n:ℕ)(hn:0<n)(P R:ℂ[X])(hp:P.natDegree≤n)(hr:R.natDegree≤n)
    (hm:aMarkovBound n (P-R))(f:ℝ→ℂ)(hf:Continuous f)(ε δ:ℝ)
    (hε:aNorm 2 (aEval P-f)≤ε)(hδ:aSup (aEval R-f) ((a_eval_continuous R).sub hf)≤δ):
    aSup (aEval P-f) ((a_eval_continuous P).sub hf)≤4*(n:ℝ)*(ε+δ)+δ:=by
  have hR:aNorm 2 (aEval R-f)≤δ:=(a_norm_le_sup 2 (by norm_num) _ ((a_eval_continuous R).sub hf)).trans hδ
  have hPR:aNorm 2 (aEval (P-R))≤ε+δ:=by
    have he:aEval (P-R)=(aEval P-f)+(f-aEval R):=by rw [a_eval_sub];abel
    rw [he]
    have h:=a_l2_triangle (aEval P-f) (f-aEval R) ((a_eval_continuous P).sub hf) (hf.sub (a_eval_continuous R))
    rw [a_l2_sub_comm f (aEval R) hf (a_eval_continuous R)] at h
    exact h.trans (add_le_add hε hR)
  have hD:=a_two_curve_error n hn P R hp hr hm (ε+δ) hPR
  have he:aEval P-f=aEval (P-R)+(aEval R-f):=by rw [a_eval_sub];abel
  have hh:=a_sup_triangle (aEval (P-R)) (aEval R-f) (a_eval_continuous _) ((a_eval_continuous R).sub hf)
  have heSup:aSup (aEval P-f) ((a_eval_continuous P).sub hf)=aSup (aEval (P-R)+(aEval R-f)) ((a_eval_continuous (P-R)).add ((a_eval_continuous R).sub hf)):=by
    unfold aSup
    congr 1
    ext x
    exact congrFun he x
  rw [heSup]
  exact hh.trans (add_le_add hD hδ)

def aPeak (H w:ℝ)(x:ℝ):ℂ:=(H*max 0 (1-|x|/w):ℝ)
theorem a_peak_cont (H w:ℝ):Continuous (aPeak H w):=by unfold aPeak;fun_prop
theorem a_peak_bound (H w:ℝ)(hH:0<H)(hw:0<w)(x:ℝ):‖aPeak H w x‖≤H:=by
  unfold aPeak
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hH.le (max_le (by norm_num) (sub_le_self _ (by positivity)))
theorem a_peak_zero_outside (H w:ℝ)(hw:0<w)(x:ℝ)(hx:x∉Icc (-w) w):aPeak H w x=0:=by
  have h:1≤|x|/w:=(le_div_iff₀ hw).mpr (by
    have h':¬ |x|≤w:=fun h=>hx (abs_le.mp h)
    linarith)
  unfold aPeak
  rw [max_eq_left (sub_nonpos.mpr h),mul_zero,Complex.ofReal_zero]
theorem a_peak_sup (H w:ℝ)(hH:0<H)(hw:0<w):aSup (aPeak H w) (a_peak_cont H w)=H:=by
  apply le_antisymm (a_sup_le _ _ _ hH.le (fun x _=>a_peak_bound H w hH hw x))
  have h:=a_pointwise (aPeak H w) (a_peak_cont H w) 0 (by constructor <;> norm_num)
  simpa [aPeak,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH] using h

theorem a_peak_mass (H w:ℝ)(hH:0<H)(hw:0<w)(hw1:w≤1):
    aMass 2 (aPeak H w)≤H^2*w:=by
  have hA:aLengthMeasure.real (Icc (-w) w)=w:=by
    unfold aLengthMeasure Measure.real
    rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc (by linarith) hw1),smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [aMass,←a_length_integral]
  have hF:Integrable (fun x=>‖aPeak H w x‖^(2:ℝ)) aLengthMeasure:=
    (a_memLp _ (a_peak_cont H w)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hG:Integrable ((Icc (-w) w).indicator (fun _=>(H^2:ℝ))) aLengthMeasure:=
    (integrable_const _).indicator measurableSet_Icc
  have h:=integral_mono hF hG (fun x=>by
    by_cases hx:x∈Icc (-w) w
    · rw [indicator_of_mem hx,Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) (a_peak_bound H w hH hw x) _
    · rw [indicator_of_notMem hx,a_peak_zero_outside H w hw x hx,norm_zero,Real.zero_rpow (by norm_num)])
  rw [integral_indicator_const _ measurableSet_Icc,hA,smul_eq_mul] at h
  linarith

theorem a_peak_no_L2_control (ε H:ℝ)(hε:0<ε)(hH:0<H):
    ∃ f:ℝ→ℂ,∃ hf:Continuous f, aNorm 2 f≤ε∧aSup f hf=H:=by
  let w:=min 1 ((ε/H)^2)
  have hw:0<w:=lt_min (by norm_num) (by positivity)
  have hw1:w≤1:=min_le_left _ _
  refine ⟨aPeak H w,a_peak_cont H w,?_,a_peak_sup H w hH hw⟩
  have hM:=a_peak_mass H w hH hw hw1
  have hW:w≤(ε/H)^2:=min_le_right _ _
  have hh:aMass 2 (aPeak H w)≤ε^2:=hM.trans ((mul_le_mul_of_nonneg_left hW (sq_nonneg H)).trans_eq (by field_simp [hH.ne']))
  have hSq:(aNorm 2 (aPeak H w))^2=aMass 2 (aPeak H w):=by rw [←Real.rpow_two,a_norm_power 2 (by norm_num)]
  rw [←hSq] at hh
  exact le_of_sq_le_sq hh hε.le

theorem a_interval_sup_general (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n)(p:ℝ)(hp:0<p):
    aSup (aEval P) (a_eval_continuous P)≤2*(4*(n:ℝ)^2)^(1/p)*aNorm p (aEval P):=
  a_interval_sup n hn P (a_markov_general n hn P hd) p hp

/-- Math Workspace anchor: h-9b728e89b08c8f8f
实际复多项式的精确 Markov 导数界 n²、真实普通区间积分及范数、峰宽与质量下界、一般 Nikol’skii 逆向比较。 -/
theorem a_interval_between_general (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n)(p q:ℝ)(hp:0<p)(hpq:p≤q):
    aNorm q (aEval P)≤(2*4^(1/p))^(1-p/q)*(n:ℝ)^(2*(1/p-1/q))*aNorm p (aEval P):=
  a_interval_between n hn P (a_markov_general n hn P hd) p q hp hpq

theorem a_interval_l2_general (n:ℕ)(hn:0<n)(P:ℂ[X])(hd:P.natDegree≤n):
    aSup (aEval P) (a_eval_continuous P)≤4*(n:ℝ)*aNorm 2 (aEval P):=
  a_interval_l2_sup n hn P (a_markov_general n hn P hd)

/-- Math Workspace anchor: h-1133151d6dd363e0
通过真实 Markov 导数界推出 4n 的 L² 最大误差常数。 -/
theorem a_two_curve_general (n:ℕ)(hn:0<n)(P R:ℂ[X])(hp:P.natDegree≤n)(hr:R.natDegree≤n)
    (ε:ℝ)(h:aNorm 2 (aEval (P-R))≤ε):
    aSup (aEval (P-R)) (a_eval_continuous _)≤4*(n:ℝ)*ε:=
  a_two_curve_error n hn P R hp hr (a_markov_general n hn (P-R) ((natDegree_sub_le P R).trans (max_le hp hr))) ε h

theorem a_residual_general (n:ℕ)(hn:0<n)(P R:ℂ[X])(hp:P.natDegree≤n)(hr:R.natDegree≤n)
    (f:ℝ→ℂ)(hf:Continuous f)(ε δ:ℝ)
    (hε:aNorm 2 (aEval P-f)≤ε)(hδ:aSup (aEval R-f) ((a_eval_continuous R).sub hf)≤δ):
    aSup (aEval P-f) ((a_eval_continuous P).sub hf)≤4*(n:ℝ)*(ε+δ)+δ:=
  a_residual_error n hn P R hp hr (a_markov_general n hn (P-R) ((natDegree_sub_le P R).trans (max_le hp hr))) f hf ε δ hε hδ

theorem a_q_for_degree (n:ℕ)(hn:2≤n):
    (aQ (n/2+1)).natDegree≤n ∧ n/2+1≤n ∧ n≤2*(n/2+1):=by
  exact ⟨(a_q_degree _).trans (by omega),by omega,by omega⟩

theorem a_q_real (m:ℕ)(hm:0<m)(x:ℝ)(hx:x∈AInterval):
    aEval (aQ m) x=((aEval (aQ m) x).re:ℂ):=by
  rw [←Real.cos_arccos hx.1 hx.2,a_q_angle m hm,n_fejer_real m hm,←Complex.ofReal_pow,Complex.ofReal_re]

theorem a_length_total:aLengthMeasure.real univ=1:=by
  have h:(∫ x:ℝ,(1:ℝ) ∂aLengthMeasure)=1:=by
    rw [a_length_integral,intervalIntegral.integral_const]
    norm_num
  simpa using h

theorem a_L2_measurable (f:ℝ→ℂ)(hf:AEStronglyMeasurable f aLengthMeasure):aNorm 2 f=lpNorm f 2 aLengthMeasure:=by
  unfold aNorm aMass
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,a_length_integral]
  norm_num [one_div]

-- No artificial continuity hypothesis on the residual: measurability and a pointwise uniform bound suffice.
/-- Math Workspace anchor: h-8944aa9b68de71c9
从实际普通 L² 及一致残余误差推出 4n(ε+δ)+δ，另有任意高度连续尖峰严格反例。 -/
theorem a_residual_measurable (n:ℕ)(hn:0<n)(P R:ℂ[X])(hp:P.natDegree≤n)(hr:R.natDegree≤n)
    (f:ℝ→ℂ)(hf:AEStronglyMeasurable f aLengthMeasure)(ε δ:ℝ)
    (hε:aNorm 2 (aEval P-f)≤ε)(hδ:∀ x∈AInterval,‖aEval R x-f x‖≤δ):
    ∀ x∈AInterval,‖aEval P x-f x‖≤4*(n:ℝ)*(ε+δ)+δ:=by
  have hδ0:0≤δ:=(norm_nonneg (aEval R 0-f 0)).trans (hδ 0 (by constructor <;> norm_num))
  have hRae:∀ᵐ x ∂aLengthMeasure,‖(aEval R-f) x‖≤δ:=a_length_ae_mem.mono (fun x hx=>hδ x hx)
  have hRa:AEStronglyMeasurable (aEval R-f) aLengthMeasure:=(a_eval_continuous R).aestronglyMeasurable.sub hf
  have hPa:AEStronglyMeasurable (aEval P-f) aLengthMeasure:=(a_eval_continuous P).aestronglyMeasurable.sub hf
  have hRm:MemLp (aEval R-f) 2 aLengthMeasure:=MemLp.of_bound hRa δ hRae
  have hF:Integrable (fun x=>‖(aEval R-f) x‖^(2:ℝ)) aLengthMeasure:=hRm.integrable_norm_rpow (by norm_num) (by norm_num)
  have hRmass:aMass 2 (aEval R-f)≤δ^2:=by
    rw [aMass,←a_length_integral]
    have h:=integral_mono_ae hF (integrable_const (δ^2:ℝ)) (hRae.mono fun x hx=>by
      change ‖(aEval R-f) x‖^(2:ℝ)≤δ^2
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _)
    rw [integral_const,a_length_total,one_smul] at h
    exact h
  have hR:aNorm 2 (aEval R-f)≤δ:=by
    have he:(aNorm 2 (aEval R-f))^2=aMass 2 (aEval R-f):=by rw [←Real.rpow_two,a_norm_power 2 (by norm_num)]
    exact le_of_sq_le_sq (he ▸ hRmass) hδ0
  have he:aEval (P-R)=(aEval P-f)-(aEval R-f):=by rw [a_eval_sub];abel
  have hPR:aNorm 2 (aEval (P-R))≤ε+δ:=by
    rw [he,a_L2_measurable _ (hPa.sub hRa)]
    have hPm:MemLp (aEval P-f) 2 aLengthMeasure:=by
      rw [show aEval P-f=aEval (P-R)+(aEval R-f) by rw [a_eval_sub];abel]
      exact (a_memLp _ (a_eval_continuous (P-R))).add hRm
    have hL:=lpNorm_sub_le (p:=2) hPm (by norm_num) (g:=aEval R-f)
    rw [←a_L2_measurable _ hPa,←a_L2_measurable _ hRa] at hL
    exact hL.trans (add_le_add hε hR)
  have hS:=a_two_curve_general n hn P R hp hr (ε+δ) hPR
  intro x hx
  calc ‖aEval P x-f x‖=‖aEval (P-R) x+(aEval R x-f x)‖:=by unfold aEval;rw [eval_sub];congr 1;ring
       _≤‖aEval (P-R) x‖+‖aEval R x-f x‖:=norm_add_le _ _
       _≤4*(n:ℝ)*(ε+δ)+δ:=add_le_add ((a_pointwise _ _ _ hx).trans hS) (hδ x hx)

end
end MathLibrary.ApproximationTheory.NikolskiiAlgebraic
