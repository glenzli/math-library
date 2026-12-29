import MathLibrary.ApproximationTheory.HermiteFejerInterpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.ApproximationTheory.HermiteFejerBias
open HermiteFejerInterpolation Polynomial Polynomial.Chebyshev Set Filter MeasureTheory Metric
open scoped BigOperators Topology Interval Polynomial
noncomputable section

def bPrev (n:ℕ):ℝ[X]:=T ℝ n

theorem b_prev_cos (n:ℕ) (θ:ℝ):(bPrev n).eval (Real.cos θ)=Real.cos ((n:ℝ)*θ):=by
  unfold bPrev
  rw [T_real_cos]
  push_cast
  rfl

theorem b_prev_node (n:ℕ) (j:Fin (n+1)):
    (bPrev n).eval (hNode n j)=(-1:ℝ)^j.val*Real.sin (hAngle n j):=by
  rw [h_node_cos,b_prev_cos,show (n:ℝ)*hAngle n j=hN n*hAngle n j-hAngle n j by unfold hN;ring,
    Real.cos_sub,h_cos_zero,h_sin_phase,zero_mul,zero_add]

theorem b_derivative_product (n:ℕ) (j:Fin (n+1)):
    (hT n).derivative.eval (hNode n j)*(bPrev n).eval (hNode n j)=hN n:=by
  rw [b_prev_node,mul_comm ((-1:ℝ)^j.val),←mul_assoc,h_T_derivative_phase,mul_assoc,←pow_add,
    show j.val+j.val=2*j.val by omega,pow_mul]
  norm_num

theorem b_T_degree (n:ℕ):(hT n).natDegree=n+1:=by
  unfold hT
  rw [natDegree_T]
  exact Int.natAbs_natCast (n+1)

theorem b_prev_degree (n:ℕ):(bPrev n).natDegree=n:=by
  unfold bPrev
  rw [natDegree_T]
  simp

def bLinear (n:ℕ):ℝ[X]:=X-Polynomial.C ((hN n)⁻¹)*(hT n*bPrev n)

theorem b_linear_degree (n:ℕ):(bLinear n).natDegree≤2*n+1:=by
  unfold bLinear
  have h: (Polynomial.C ((hN n)⁻¹)*(hT n*bPrev n)).natDegree≤2*n+1:=by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [b_T_degree,b_prev_degree]
    omega
  simpa using natDegree_sub_le_of_le (show (X:ℝ[X]).natDegree≤2*n+1 by rw [natDegree_X];omega) h

theorem b_linear_conditions (n:ℕ) (j:Fin (n+1)):
    (bLinear n).eval (hNode n j)=hNode n j∧(bLinear n).derivative.eval (hNode n j)=0:=by
  constructor
  · simp [bLinear,h_T_zero]
  · unfold bLinear
    simp [derivative_mul,derivative_sub,eval_mul,eval_add,eval_sub,h_T_zero]
    rw [b_derivative_product]
    simp [(h_N_pos n).ne']

theorem b_linear_exact (n:ℕ):hInterp n (hNode n)=bLinear n:=by
  apply h_unique n _ _ (h_interp_degree n _) (b_linear_degree n)
  intro j
  exact ⟨(h_interp_conditions n _ j).1.trans (b_linear_conditions n j).1.symm,
    (h_interp_conditions n _ j).2.trans (b_linear_conditions n j).2.symm⟩

/-- Math Workspace anchor: h-fae02b74fadd323b
真实 N=n+1 Chebyshev 节点 Hermite–Fejér 算子的一次数据精确误差 −T_N T_{N−1}/N，以及实际一次加权距离矩。 -/
theorem b_linear_eval (n:ℕ) (x:ℝ):
    (hInterp n (hNode n)).eval x-x=-(hT n).eval x*(bPrev n).eval x/hN n:=by
  rw [b_linear_exact]
  simp [bLinear,eval_sub,eval_mul,div_eq_mul_inv]
  ring

theorem b_first_moment (n:ℕ) (x:ℝ):
    hN n*(∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x))=
      -(hT n).eval x*(bPrev n).eval x:=by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,h_weight_sum,one_mul]
  have he:(∑ j:Fin (n+1),(hWeight n j).eval x*hNode n j)=(hInterp n (hNode n)).eval x:=by
    simp [hInterp,eval_finset_sum,eval_mul,mul_comm]
  rw [he,b_linear_eval]
  field_simp [(h_N_pos n).ne']

def bEval (n:ℕ) (f:ℝ→ℝ) (x:ℝ):ℝ:=(hInterp n (f ∘ hNode n)).eval x

theorem b_eval_sum (n:ℕ) (f:ℝ→ℝ) (x:ℝ):
    bEval n f x=∑ j:Fin (n+1),(hWeight n j).eval x*f (hNode n j):=by
  simp [bEval,hInterp,eval_finset_sum,eval_mul,mul_comm]

def bAvg (n:ℕ) (R:ℝ→ℝ→ℝ) (x:ℝ):ℝ:=
  (∑ j:Fin (n+1),(1-x*hNode n j)*R x (hNode n j))/hN n

def bA (R:ℝ→ℝ→ℝ) (x:ℝ):ℝ:=
  (∫ θ in 0..Real.pi,(1-x*Real.cos θ)*R x (Real.cos θ))/Real.pi

theorem b_scaled_error_of_taylor (n:ℕ) (f f₁:ℝ→ℝ) (R:ℝ→ℝ→ℝ) (x:ℝ)
    (h:∀ t:ℝ,t∈HInterval→f t=f x+f₁ x*(t-x)+(t-x)^2*R x t):
    hN n*(bEval n f x-f x)=
      -f₁ x*(hT n).eval x*(bPrev n).eval x+((hT n).eval x)^2*bAvg n R x:=by
  rw [b_eval_sum]
  have he:∀ j:Fin (n+1),f (hNode n j)=f x+f₁ x*(hNode n j-x)+(hNode n j-x)^2*R x (hNode n j):=
    fun j=>h _ ⟨(h_node_inner n j).1.le,(h_node_inner n j).2.le⟩
  simp_rw [he,mul_add,Finset.sum_add_distrib,←mul_assoc]
  rw [←Finset.sum_mul,h_weight_sum,one_mul]
  have hlin:(∑ j:Fin (n+1),(hWeight n j).eval x*f₁ x*(hNode n j-x))=
      f₁ x*∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  have hquad:(∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x)^2*R x (hNode n j))=
      ((hT n).eval x)^2/(hN n)^2*∑ j:Fin (n+1),(1-x*hNode n j)*R x (hNode n j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    rw [h_weight_times_sq];ring
  rw [hlin,hquad]
  rw [show f x+f₁ x*(∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x))+((hT n).eval x)^2/(hN n)^2*(∑ j:Fin (n+1),(1-x*hNode n j)*R x (hNode n j))-f x=f₁ x*(∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x))+((hT n).eval x)^2/(hN n)^2*(∑ j:Fin (n+1),(1-x*hNode n j)*R x (hNode n j)) by ring,mul_add]
  have hm:=b_first_moment n x
  rw [mul_left_comm (hN n) (f₁ x),hm]
  unfold bAvg
  field_simp [(h_N_pos n).ne']

theorem b_average_one (n:ℕ) (x:ℝ):bAvg n (fun _ _=>1) x=1:=by
  unfold bAvg
  simp only [mul_one,Finset.sum_sub_distrib,Finset.sum_const,←Finset.mul_sum,h_nodes_sum,mul_zero,sub_zero,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  unfold hN;push_cast
  exact div_self (by positivity)

/-- Math Workspace anchor: h-0b8543f0040caf5d
真实二次数据精确插值 x²−(2x/N)T_N T_{N−1}+T_N²/N；x=0 时偶数 N 为1/N、奇数为零。 -/
theorem b_quadratic_exact (n:ℕ) (x:ℝ):
    bEval n (fun t=>t^2) x=x^2-2*x/hN n*(hT n).eval x*(bPrev n).eval x+
      ((hT n).eval x)^2/hN n:=by
  have h:=b_scaled_error_of_taylor n (fun t=>t^2) (fun t=>2*t) (fun _ _=>1) x (by intro t _;ring)
  rw [b_average_one,mul_one] at h
  apply (mul_left_cancel₀ (h_N_pos n).ne')
  field_simp [(h_N_pos n).ne']
  nlinarith

theorem b_quadratic_zero_even (m:ℕ): bEval (2*m+1) (fun t=>t^2) 0=1/hN (2*m+1):=by
  rw [b_quadratic_exact,h_even_T_zero_square]
  ring

theorem b_odd_T_zero (m:ℕ):(hT (2*m)).eval 0=0:=by
  let j:Fin (2*m+1):=⟨m,by omega⟩
  have hangle:hAngle (2*m) j=Real.pi/2:=by
    unfold hAngle chebRootAngle j;push_cast;field_simp
  have he:hNode (2*m) j=0:=by rw [h_node_cos,hangle,Real.cos_pi_div_two]
  simpa only [he] using h_T_zero (2*m) j

theorem b_quadratic_zero_odd (m:ℕ): bEval (2*m) (fun t=>t^2) 0=0:=by
  rw [b_quadratic_exact,b_odd_T_zero];ring

theorem b_cubic_remainder (x t:ℝ):
    t^3=x^3+3*x^2*(t-x)+(t-x)^2*(t+2*x):=by ring

theorem b_cubic_A (x:ℝ):bA (fun x t=>t+2*x) x=3*x/2:=by
  unfold bA
  have he (θ:ℝ):(1-x*Real.cos θ)*(Real.cos θ+2*x)=
     (1-2*x^2)*Real.cos θ+2*x-x*Real.cos θ^2:=by ring
  simp_rw [he]
  have hc:IntervalIntegrable Real.cos volume 0 Real.pi:=Real.continuous_cos.intervalIntegrable _ _
  have hc2:IntervalIntegrable (fun θ:ℝ=>Real.cos θ^2) volume 0 Real.pi:=(Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hc.const_mul _).add intervalIntegrable_const) (hc2.const_mul _),
    intervalIntegral.integral_add (hc.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    integral_cos,integral_cos_sq]
  simp [Real.sin_pi,Real.sin_zero,Real.cos_pi,Real.cos_zero]
  field_simp [Real.pi_ne_zero];ring

-- The exact second moment of the Chebyshev grid from a complex geometric series, N≥2.
theorem b_nodes_square_sum (n:ℕ) (hn:0<n):
    ∑ j:Fin (n+1),(hNode n j)^2=hN n/2:=by
  let d:=Real.pi/hN n
  have hd:0<d:=div_pos Real.pi_pos (h_N_pos n)
  have hdl:d<Real.pi:=by
    apply (div_lt_iff₀ (h_N_pos n)).mpr
    have hh:1<hN n:=by
      unfold hN
      have hh:(0:ℝ)<n:=by exact_mod_cast hn
      linarith
    nlinarith [Real.pi_pos]
  have hsin:=Real.sin_pos_of_pos_of_lt_pi hd hdl
  have hterm (j:Fin (n+1)):
      2*Real.sin d*Real.cos (2*hAngle n j)=Real.sin (2*((j.val:ℝ)+1)*d)-Real.sin (2*(j.val:ℝ)*d):=by
    have ha: hAngle n j=((j.val:ℝ)+1/2)*d:=by unfold hAngle chebRootAngle d hN;ring
    rw [ha,show 2*((j.val:ℝ)+1)*d=2*(((j.val:ℝ)+1/2)*d)+d by ring,
      show 2*(j.val:ℝ)*d=2*(((j.val:ℝ)+1/2)*d)-d by ring,Real.sin_add,Real.sin_sub]
    ring
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>hterm j)
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j:ℕ=>Real.sin (2*((j:ℝ)+1)*d)-Real.sin (2*(j:ℝ)*d)) (n+1)] at hs
  have ht:∑ j∈Finset.range (n+1),(Real.sin (2*((j:ℝ)+1)*d)-Real.sin (2*(j:ℝ)*d))=
      Real.sin (2*((n+1:ℕ):ℝ)*d)-Real.sin (2*(0:ℝ)*d):=by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] using (Finset.sum_range_sub (fun j:ℕ=>Real.sin (2*(j:ℝ)*d)) (n+1))
  rw [ht] at hs
  have he:2*((n+1:ℕ):ℝ)*d=2*Real.pi:=by unfold d hN;push_cast;field_simp
  rw [he,Real.sin_two_pi,mul_zero,zero_mul,Real.sin_zero,sub_zero] at hs
  have hc:∑ j:Fin (n+1),Real.cos (2*hAngle n j)=0:=
    (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) hsin.ne')
  have h2 (j:Fin (n+1)):2*(hNode n j)^2=1+Real.cos (2*hAngle n j):=by rw [h_node_cos,Real.cos_two_mul];ring
  have hsum:= Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>h2 j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,hc,add_zero,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  unfold hN
  push_cast at hsum
  linarith

theorem b_cubic_avg (n:ℕ) (hn:0<n) (x:ℝ):bAvg n (fun x t=>t+2*x) x=3*x/2:=by
  unfold bAvg
  have he (j:Fin (n+1)):(1-x*hNode n j)*(hNode n j+2*x)=
      (1-2*x^2)*hNode n j+2*x-x*(hNode n j)^2:=by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,h_nodes_sum,
    mul_zero,zero_add,b_nodes_square_sum _ hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold hN
  push_cast
  field_simp
  ring

theorem b_endpoint_T (n:ℕ) (x:ℝ) (hx:x=1∨x= -1):
    ((hT n).eval x)^2=1 ∧ (hT n).eval x*(bPrev n).eval x=x:=by
  rcases hx with rfl|rfl
  · simp [hT,bPrev,T_eval_one]
  · rw [←Real.cos_pi,h_T_cos,b_prev_cos]
    have hn:hN n*Real.pi=((n+1:ℕ):ℝ)*Real.pi:=by unfold hN;push_cast;rfl
    rw [hn,Real.cos_nat_mul_pi,Real.cos_nat_mul_pi,←pow_mul,show (n+1)*2=2*(n+1) by omega,pow_mul]
    norm_num
    rw [pow_succ,show (-1:ℝ)^n*(-1)*(-1)^n= -(((-1:ℝ)^n)^2) by ring,←pow_mul,show n*2=2*n by omega,pow_mul]
    norm_num

/-- Math Workspace anchor: h-260e4846c324b38e
真实三次数据 Taylor 余项 t+2x，A_f=3x/2，N≥2 时角度中点平均已等于积分；端点缩放误差 −3x/2。 -/
theorem b_cubic_endpoint (n:ℕ) (hn:0<n) (x:ℝ) (hx:x=1∨x= -1):
    hN n*(bEval n (fun t=>t^3) x-x^3)= -3*x/2:=by
  have h:=b_scaled_error_of_taylor n (fun t=>t^3) (fun t=>3*t^2) (fun x t=>t+2*x) x
    (fun t _=>b_cubic_remainder x t)
  obtain ⟨h1,h2⟩:=b_endpoint_T n x hx
  rw [b_cubic_avg n hn,h1,one_mul,show -(3*x^2)*(hT n).eval x*(bPrev n).eval x=-(3*x^2)*((hT n).eval x*(bPrev n).eval x) by ring,h2] at h
  rcases hx with rfl|rfl <;> norm_num at h ⊢ <;> exact h

section Smooth

/-- C² data on the closed interval: actual one-sided derivatives at endpoints. -/
structure bSmooth where
  f : ℝ → ℝ
  f₁ : ℝ → ℝ
  f₂ : ℝ → ℝ
  h0 : ContinuousOn f HInterval
  h1 : ContinuousOn f₁ HInterval
  h2 : ContinuousOn f₂ HInterval
  d0 : ∀ x∈HInterval, HasDerivWithinAt f (f₁ x) HInterval x
  d1 : ∀ x∈HInterval, HasDerivWithinAt f₁ (f₂ x) HInterval x

def bSeg (x t s:ℝ):ℝ:=x+s*(t-x)

theorem b_seg_mem {x t s:ℝ} (hx:x∈HInterval) (ht:t∈HInterval) (hs:s∈Icc 0 1):
    bSeg x t s∈HInterval:=by
  unfold bSeg
  have h0:0≤s:=hs.1
  have h1:0≤1-s:=sub_nonneg.mpr hs.2
  constructor
  · nlinarith [mul_nonneg h0 (show 0≤t+1 by linarith [ht.1]),mul_nonneg h1 (show 0≤x+1 by linarith [hx.1])]
  · nlinarith [mul_nonneg h0 (show 0≤1-t by linarith [ht.2]),mul_nonneg h1 (show 0≤1-x by linarith [hx.2])]

theorem b_seg_deriv (x t s:ℝ):HasDerivAt (bSeg x t) (t-x) s:=by
  unfold bSeg
  convert ((hasDerivAt_id s).mul_const (t-x)).const_add x using 1
  ring

theorem b_seg_comp_deriv {f g:ℝ→ℝ} (hd:∀ y∈HInterval,HasDerivWithinAt f (g y) HInterval y)
    {x t s:ℝ}(hx:x∈HInterval)(ht:t∈HInterval)(hs:s∈Icc 0 1):
    HasDerivWithinAt (fun r=>f (bSeg x t r)) (g (bSeg x t s)*(t-x)) (Icc 0 1) s:=
  (hd _ (b_seg_mem hx ht hs)).comp s (b_seg_deriv x t s).hasDerivWithinAt (fun _ hi=>b_seg_mem hx ht hi)

theorem b_seg_cont {f:ℝ→ℝ} (hf:ContinuousOn f HInterval) {x t:ℝ}(hx:x∈HInterval)(ht:t∈HInterval):
    ContinuousOn (fun s=>f (bSeg x t s)) (Icc 0 1):=
  hf.comp (by unfold bSeg;fun_prop) (fun _ hs=>b_seg_mem hx ht hs)

theorem b_path_ftc {f g:ℝ→ℝ} (hf:ContinuousOn f HInterval) (hg:ContinuousOn g HInterval)
    (hd:∀ y∈HInterval,HasDerivWithinAt f (g y) HInterval y) {x t:ℝ}(hx:x∈HInterval)(ht:t∈HInterval):
    (t-x)*(∫ s in (0:ℝ)..1,g (bSeg x t s))=f t-f x:=by
  have hc:=b_seg_cont hf hx ht
  have hi:=b_seg_cont hg hx ht
  have hd':∀ s∈Ioo (0:ℝ) 1,HasDerivAt (fun r=>f (bSeg x t r)) (g (bSeg x t s)*(t-x)) s:=
    fun s hs=>(b_seg_comp_deriv hd hx ht ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num: (0:ℝ)≤1) hc hd'
    ((hi.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
  rw [intervalIntegral.integral_mul_const] at he
  simpa [bSeg,sub_eq_add_neg,mul_comm] using he

def bR (F:bSmooth) (x t:ℝ):ℝ:=∫ s in (0:ℝ)..1,(1-s)*F.f₂ (bSeg x t s)

theorem b_R_taylor (F:bSmooth) {x t:ℝ} (hx:x∈HInterval)(ht:t∈HInterval):
    F.f t=F.f x+F.f₁ x*(t-x)+(t-x)^2*bR F x t:=by
  have hc:=b_seg_cont F.h1 hx ht
  have hd:=b_seg_cont F.h2 hx ht
  have hh:=b_path_ftc F.h0 F.h1 F.d0 hx ht
  have hder (s:ℝ)(hs:s∈uIcc (0:ℝ) 1):
      HasDerivWithinAt (fun r=>F.f₁ (bSeg x t r)) (F.f₂ (bSeg x t s)*(t-x)) (uIcc 0 1) s:=by
    rw [uIcc_of_le (by norm_num: (0:ℝ)≤1)] at hs ⊢
    exact b_seg_comp_deriv F.d1 hx ht hs
  have hu (s:ℝ)(_:s∈uIcc (0:ℝ) 1):
      HasDerivWithinAt (fun r:ℝ=>1-r) (-1) (uIcc 0 1) s:=by
    exact ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
  have he:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hder
    (intervalIntegrable_const) ((hd.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
  have ha: (∫ s in (0:ℝ)..1,(1-s)*(F.f₂ (bSeg x t s)*(t-x)))=(t-x)*bR F x t:=by
    unfold bR
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [ha] at he
  simp only [sub_self,zero_mul,sub_zero,sub_neg_eq_add,sub_zero,one_mul,bSeg,zero_mul,add_zero,
    neg_one_mul,intervalIntegral.integral_neg] at he
  change (t-x)*bR F x t=0-F.f₁ x+(∫ s in (0:ℝ)..1,F.f₁ (bSeg x t s)) at he
  nlinarith [congrArg (fun r:ℝ=>(t-x)*r) he]

theorem b_R_diagonal (F:bSmooth) (x:ℝ):bR F x x=F.f₂ x/2:=by
  unfold bR bSeg
  simp only [sub_self,mul_zero,add_zero]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun _=>1) (g:=fun t:ℝ=>t) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  norm_num
  ring

theorem b_R_quotient (F:bSmooth) {x t:ℝ} (hx:x∈HInterval)(ht:t∈HInterval)(hne:t≠x):
    bR F x t=(F.f t-F.f x-F.f₁ x*(t-x))/(t-x)^2:=by
  apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hne))).mpr
  linarith [b_R_taylor F hx ht]

theorem b_scaled_error (F:bSmooth) (n:ℕ) (x:ℝ) (hx:x∈HInterval):
    hN n*(bEval n F.f x-F.f x)= -F.f₁ x*(hT n).eval x*(bPrev n).eval x+
      ((hT n).eval x)^2*bAvg n (bR F) x:=
  b_scaled_error_of_taylor n F.f F.f₁ (bR F) x (fun _ ht=>b_R_taylor F hx ht)

def bSecondMap (F:bSmooth):HFun:=
  ⟨fun x=>F.f₂ x, F.h2.restrict⟩

theorem b_R_integrable (F:bSmooth) (x t:HInterval):
    IntervalIntegrable (fun s:ℝ=>(1-s)*F.f₂ (bSeg x t s)) volume 0 1:=
  (continuousOn_const.sub continuous_id.continuousOn |>.mul (b_seg_cont F.h2 x.property t.property)).intervalIntegrable_of_Icc (by norm_num)

theorem b_R_continuous (F:bSmooth):Continuous (fun p:HInterval×HInterval=>bR F p.1 p.2):=by
  apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>‖bSecondMap F‖)
  · intro p
    exact (b_R_integrable F p.1 p.2).aestronglyMeasurable_restrict_uIoc
  · intro p
    filter_upwards [] with s hs
    have hs':s∈Icc (0:ℝ) 1:=by rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at hs; exact ⟨hs.1.le,hs.2⟩
    have hS:=b_seg_mem p.1.property p.2.property hs'
    have hnorm:=ContinuousMap.norm_coe_le_norm (bSecondMap F) ⟨bSeg p.1 p.2 s,hS⟩
    change ‖F.f₂ (bSeg p.1 p.2 s)‖≤_ at hnorm
    rw [norm_mul,Real.norm_eq_abs (1-s),abs_of_nonneg (sub_nonneg.mpr hs'.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs'.1])).trans hnorm
  · exact intervalIntegrable_const
  · filter_upwards [] with s hs
    have hs':s∈Icc (0:ℝ) 1:=by rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at hs; exact ⟨hs.1.le,hs.2⟩
    let g:HInterval×HInterval→HInterval:=fun p=>⟨bSeg p.1 p.2 s,b_seg_mem p.1.property p.2.property hs'⟩
    have hg:Continuous g:=by
      apply Continuous.subtype_mk
      unfold bSeg
      fun_prop
    exact continuous_const.mul ((bSecondMap F).continuous.comp hg)

end Smooth

section Grid

abbrev BAngleI := Set.Icc (0:ℝ) Real.pi

def bGrid (n k:ℕ):ℝ:=(k:ℝ)*Real.pi/hN n

theorem b_grid_width (n k:ℕ):bGrid n (k+1)-bGrid n k=Real.pi/hN n:=by
  unfold bGrid
  push_cast
  ring

theorem b_grid_order (n k:ℕ):bGrid n k≤bGrid n (k+1):=by
  linarith [b_grid_width n k,div_pos Real.pi_pos (h_N_pos n)]

theorem b_grid_bounds (n:ℕ) (j:Fin (n+1)):
    Icc (bGrid n j.val) (bGrid n (j.val+1))⊆BAngleI:=by
  intro θ hθ
  have h0:0≤bGrid n j.val:=by unfold bGrid; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (h_N_pos n).le
  have hpi:bGrid n (j.val+1)≤Real.pi:=by
    unfold bGrid
    apply (div_le_iff₀ (h_N_pos n)).mpr
    have hj:((j.val+1:ℕ):ℝ)≤hN n:=by unfold hN;push_cast;exact_mod_cast (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt))
    nlinarith [mul_le_mul_of_nonneg_right hj Real.pi_pos.le]
  exact ⟨h0.trans hθ.1,hθ.2.trans hpi⟩

theorem b_grid_mid (n:ℕ) (j:Fin (n+1)):
    hAngle n j=(bGrid n j.val+bGrid n (j.val+1))/2:=by
  unfold hAngle chebRootAngle bGrid hN
  push_cast
  ring

theorem b_grid_distance (n:ℕ) (j:Fin (n+1)) (θ:ℝ)
    (h:θ∈Icc (bGrid n j.val) (bGrid n (j.val+1))):
    |θ-hAngle n j|≤Real.pi/(2*hN n):=by
  rw [b_grid_mid]
  apply abs_le.mpr
  have he:Real.pi/(2*hN n)=(bGrid n (j.val+1)-bGrid n j.val)/2:=by rw [b_grid_width];ring
  rw [he]
  constructor <;> linarith [h.1,h.2]

theorem b_midpoint_bound (n:ℕ) (g:ℝ→ℝ) (hg:ContinuousOn g BAngleI) (ε:ℝ) (_hε:0≤ε)
    (hclose:∀ j:Fin (n+1),∀ θ∈Icc (bGrid n j.val) (bGrid n (j.val+1)), |g θ-g (hAngle n j)|≤ε):
    |(∑ j:Fin (n+1),g (hAngle n j))/hN n-(∫ θ in 0..Real.pi,g θ)/Real.pi|≤ε:=by
  let d:=Real.pi/hN n
  have hd:0<d:=div_pos Real.pi_pos (h_N_pos n)
  let J(j:Fin (n+1)):ℝ:=∫ θ in bGrid n j.val..bGrid n (j.val+1),g θ
  have hInt(j:Fin (n+1)):IntervalIntegrable g volume (bGrid n j.val) (bGrid n (j.val+1)):=
    (hg.mono (b_grid_bounds n j)).intervalIntegrable_of_Icc (b_grid_order n j.val)
  have hcell(j:Fin (n+1)):|d*g (hAngle n j)-J j|≤ε*d:=by
    have ha:d*g (hAngle n j)=∫ θ in bGrid n j.val..bGrid n (j.val+1),g (hAngle n j):=by
      rw [intervalIntegral.integral_const,smul_eq_mul,b_grid_width]
    rw [ha];dsimp [J];rw [←intervalIntegral.integral_sub intervalIntegrable_const (hInt j),←Real.norm_eq_abs]
    have hN:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun θ=>g (hAngle n j)-g θ)
      (a:=bGrid n j.val) (b:=bGrid n (j.val+1)) (C:=ε) (fun θ hθ=>by
        rw [Real.norm_eq_abs,abs_sub_comm]
        apply hclose j θ
        have hu:=uIoc_subset_uIcc hθ
        rwa [uIcc_of_le (b_grid_order n j.val)] at hu)
    rw [b_grid_width,abs_of_pos hd] at hN
    simpa only [mul_comm] using hN
  have hsumJ:(∑ j:Fin (n+1),J j)=∫ θ in 0..Real.pi,g θ:=by
    unfold J
    rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>∫ θ in bGrid n k..bGrid n (k+1),g θ) (n+1)]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk=>hInt ⟨k,hk⟩)]
    have h0:bGrid n 0=0:=by simp [bGrid]
    have hn:bGrid n (n+1)=Real.pi:=by unfold bGrid hN;push_cast;field_simp
    rw [h0,hn]
  have he:Real.pi*((∑ j:Fin (n+1), g (hAngle n j))/hN n-(∫ θ in 0..Real.pi,g θ)/Real.pi)=
      ∑ j:Fin (n+1),(d*g (hAngle n j)-J j):=by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hsumJ]
    unfold d
    field_simp [Real.pi_ne_zero,(h_N_pos n).ne']
  have hsum:|∑ j:Fin (n+1),(d*g (hAngle n j)-J j)|≤∑ j:Fin (n+1), ε*d:=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>hcell j))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←he,abs_mul,abs_of_pos Real.pi_pos] at hsum
  apply (mul_le_mul_iff_of_pos_left Real.pi_pos).mp
  convert hsum using 1
  unfold d hN
  push_cast
  field_simp

def bCosI (θ:BAngleI):HInterval:=⟨Real.cos θ,Real.neg_one_le_cos _,Real.cos_le_one _⟩

def bG (F:bSmooth) (x θ:ℝ):ℝ:=(1-x*Real.cos θ)*bR F x (Real.cos θ)

theorem b_G_continuous (F:bSmooth):Continuous (fun p:HInterval×BAngleI=>bG F p.1 p.2):=by
  have hcos:Continuous bCosI:=by
    unfold bCosI
    exact (Real.continuous_cos.comp continuous_subtype_val).subtype_mk _
  have hR:= (b_R_continuous F).comp (continuous_fst.prodMk (hcos.comp continuous_snd))
  exact (by fun_prop : Continuous (fun p:HInterval×BAngleI=>1-(p.1:ℝ)*Real.cos p.2)).mul hR

theorem b_G_cont_on (F:bSmooth) (x:HInterval):ContinuousOn (bG F x) BAngleI:=by
  rw [continuousOn_iff_continuous_restrict]
  exact (b_G_continuous F).comp (continuous_const.prodMk continuous_id)

theorem b_avg_G (F:bSmooth) (n:ℕ) (x:ℝ):
    bAvg n (bR F) x=(∑ j:Fin (n+1),bG F x (hAngle n j))/hN n:=by
  unfold bAvg bG
  simp_rw [h_node_cos]

theorem b_avg_uniform (F:bSmooth):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x∈HInterval, |bAvg n (bR F) x-bA (bR F) x|<ε:=by
  intro ε hε
  have hu:=CompactSpace.uniformContinuous_of_continuous (b_G_continuous F)
  obtain ⟨δ,hδ,h⟩:=Metric.uniformContinuous_iff.mp hu (ε/2) (by positivity)
  obtain ⟨N,hbig⟩:=exists_nat_gt (Real.pi/(2*δ))
  refine ⟨N,fun n hn x hx=>?_⟩
  let xI:HInterval:=⟨x,hx⟩
  have hlt:Real.pi/(2*hN n)<δ:=by
    apply (div_lt_iff₀ (mul_pos (by norm_num) (h_N_pos n))).mpr
    have hN':Real.pi/(2*δ)<hN n:=by
      apply hbig.trans_le
      unfold hN
      have hh:(N:ℝ)≤n:=by exact_mod_cast hn
      linarith
    have hh:Real.pi<hN n*(2*δ):=(div_lt_iff₀ (by positivity)).mp hN'
    nlinarith
  rw [b_avg_G,bA]
  apply lt_of_le_of_lt (b_midpoint_bound n (bG F x) (b_G_cont_on F xI) (ε/2) (by positivity) ?_) (by linarith)
  intro j θ hθ
  let a:BAngleI:=⟨θ,b_grid_bounds n j hθ⟩
  let b:BAngleI:=⟨hAngle n j,(h_angle_bounds n j).1.le,(h_angle_bounds n j).2.le⟩
  have he:dist (xI,a) (xI,b)<δ:=by
    rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)]
    exact (b_grid_distance n j θ hθ).trans_lt hlt
  exact (h he).le

/-- Math Workspace anchor: h-b41c2228615b612e
真正闭区间 C² 函数的一阶、二阶单侧导数及连续 Taylor 积分余项，非对角差商与对角值，精确缩放误差=−f′T_N T_{N−1}+T_N² 真实角度中点平均；实际积分 A_f 且余项一致趋零。 -/
theorem b_uniform_asymptotic (F:bSmooth):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x∈HInterval,
      |hN n*(bEval n F.f x-F.f x)-(-F.f₁ x*(hT n).eval x*(bPrev n).eval x+
         bA (bR F) x*((hT n).eval x)^2)|<ε:=by
  intro ε hε
  obtain ⟨N,h⟩:=b_avg_uniform F ε hε
  refine ⟨N,fun n hn x hx=>?_⟩
  rw [b_scaled_error F n x hx]
  have he:(-F.f₁ x*(hT n).eval x*(bPrev n).eval x+((hT n).eval x)^2*bAvg n (bR F) x)-
      (-F.f₁ x*(hT n).eval x*(bPrev n).eval x+bA (bR F) x*((hT n).eval x)^2)=
      ((hT n).eval x)^2*(bAvg n (bR F) x-bA (bR F) x):=by ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hT2:((hT n).eval x)^2≤1:=by nlinarith [h_T_bound n x hx,sq_abs ((hT n).eval x),abs_nonneg ((hT n).eval x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hT2).trans_lt (h n hn x hx)

end Grid

section Phase

def bPhase (n:ℕ):ℝ:= -Real.cos (hN n*(Real.pi/3))*Real.cos ((n:ℝ)*(Real.pi/3))

theorem b_phase_at_half (n:ℕ):hN n*(bEval n id (1/2)-1/2)=bPhase n:=by
  unfold bEval bPhase
  change hN n*((hInterp n (hNode n)).eval (1/2)-1/2)=_
  rw [b_linear_eval,←Real.cos_pi_div_three,h_T_cos,b_prev_cos]
  field_simp [(h_N_pos n).ne']

theorem b_phase_period (n:ℕ):bPhase (n+3)=bPhase n:=by
  unfold bPhase hN
  push_cast
  rw [show ((n:ℝ)+3+1)*(Real.pi/3)=((n:ℝ)+1)*(Real.pi/3)+Real.pi by ring,
    show ((n:ℝ)+3)*(Real.pi/3)=(n:ℝ)*(Real.pi/3)+Real.pi by ring,
    Real.cos_add_pi,Real.cos_add_pi]
  ring

/-- Math Workspace anchor: h-a5dfbbe42bdc77f1
x=1/2 时一次数据缩放误差随 N 模3 为 −1/2、−1/2、1/4（N≡0,1,2），存在两种不同子序列极限且无单一极限。 -/
theorem b_phase_values (n:ℕ):bPhase n=if n%3=1 then 1/4 else -1/2:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 3 with h|h
    · have hn:n=0∨n=1∨n=2:=by omega
      rcases hn with rfl|rfl|rfl
      · norm_num [bPhase,hN,Real.cos_pi_div_three,Real.cos_zero]
      · norm_num [bPhase,hN,show (2:ℝ)*(Real.pi/3)=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
      · norm_num [bPhase,hN,show (3:ℝ)*(Real.pi/3)=Real.pi by ring,
          show (2:ℝ)*(Real.pi/3)=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi]
    · have hlt:n-3<n:=by omega
      rw [show n=n-3+3 by omega,b_phase_period,ih (n-3) hlt]
      have he:(n-3+3)%3=(n-3)%3:=by omega
      rw [he]

theorem b_phase_subsequences (k:ℕ):
    bPhase (3*k)= -1/2 ∧ bPhase (3*k+1)=1/4∧bPhase (3*k+2)= -1/2:=by
  simp [b_phase_values,Nat.add_mod]

theorem b_phase_no_limit:¬∃ a:ℝ,Tendsto bPhase atTop (𝓝 a):=by
  rintro ⟨a,h⟩
  have h0:Tendsto (fun k:ℕ=>3*k) atTop atTop:=tendsto_atTop_atTop.mpr (fun b=>⟨b,fun k hk=>by omega⟩)
  have h1:Tendsto (fun k:ℕ=>3*k+1) atTop atTop:=tendsto_atTop_atTop.mpr (fun b=>⟨b,fun k hk=>by omega⟩)
  have hc0:Tendsto (fun _ :ℕ=>(-1/2:ℝ)) atTop (𝓝 a):=by simpa only [Function.comp_def,(b_phase_subsequences _).1] using h.comp h0
  have hc1:Tendsto (fun _ :ℕ=>(1/4:ℝ)) atTop (𝓝 a):=by simpa only [Function.comp_def,(b_phase_subsequences _).2.1] using h.comp h1
  have ha0:=tendsto_nhds_unique hc0 tendsto_const_nhds
  have ha1:=tendsto_nhds_unique hc1 tendsto_const_nhds
  linarith

end Phase

section Oscillatory

def bFirstMap (F:bSmooth):HFun:=⟨fun x=>F.f₁ x,F.h1.restrict⟩

def bGMap (F:bSmooth):C(HInterval×BAngleI,ℝ):=
  ⟨fun p=>bG F p.1 p.2,b_G_continuous F⟩

set_option maxHeartbeats 600000 in
theorem b_A_continuous (F:bSmooth):Continuous (fun x:HInterval=>bA (bR F) x):=by
  have hi:Continuous (fun x:HInterval=>∫ θ in 0..Real.pi,bG F x θ):=by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>‖bGMap F‖)
    · intro x
      exact ((b_G_cont_on F x).intervalIntegrable_of_Icc Real.pi_pos.le).aestronglyMeasurable_restrict_uIoc
    · intro x
      filter_upwards [] with θ hθ
      have hm:θ∈BAngleI:=by
        have h:=uIoc_subset_uIcc hθ
        rwa [uIcc_of_le Real.pi_pos.le] at h
      exact ContinuousMap.norm_coe_le_norm (bGMap F) (x,⟨θ,hm⟩)
    · exact intervalIntegrable_const
    · filter_upwards [] with θ hθ
      have hm:θ∈BAngleI:=by
        have h:=uIoc_subset_uIcc hθ
        rwa [uIcc_of_le Real.pi_pos.le] at h
      let k:HInterval→HInterval×BAngleI:=fun x=>(x,⟨θ,hm⟩)
      have hk:Continuous k:=continuous_id.prodMk continuous_const
      have hc:Continuous (fun x:HInterval=>bG F x θ):=(b_G_continuous F).comp hk
      exact hc
  exact hi.div_const _

theorem b_A_cont_on (F:bSmooth):ContinuousOn (bA (bR F)) HInterval:=
  continuousOn_iff_continuous_restrict.mpr (b_A_continuous F)

def bMain (F:bSmooth) (n:ℕ) (x:ℝ):ℝ:=
  -F.f₁ x*(hT n).eval x*(bPrev n).eval x+bA (bR F) x*((hT n).eval x)^2

theorem b_main_cont (F:bSmooth) (n:ℕ):ContinuousOn (bMain F n) HInterval:=by
  unfold bMain
  exact ((F.h1.neg.mul (hT n).continuous.continuousOn).mul (bPrev n).continuous.continuousOn).add
    ((b_A_cont_on F).mul ((hT n).continuous.pow 2).continuousOn)

theorem b_main_angle (F:bSmooth) (n:ℕ) (θ:ℝ):
    bMain F n (Real.cos θ)=
     (bA (bR F) (Real.cos θ)-Real.cos θ*F.f₁ (Real.cos θ))*Real.cos (hN n*θ)^2-
        F.f₁ (Real.cos θ)*Real.sin θ*Real.cos (hN n*θ)*Real.sin (hN n*θ):=by
  unfold bMain
  rw [h_T_cos,b_prev_cos,show (n:ℝ)*θ=hN n*θ-θ by unfold hN;ring,Real.cos_sub]
  ring

theorem b_cos_subst (g:ℝ→ℝ) (hg:ContinuousOn g HInterval):
    (∫ x in (-1:ℝ)..1,g x)=∫ θ in 0..Real.pi,g (Real.cos θ)*Real.sin θ:=by
  have he:=intervalIntegral.integral_comp_mul_deriv'
    (a:=0) (b:=Real.pi) (g:=g) (f:=Real.cos) (f':=fun θ=>-Real.sin θ)
    (fun x _=>Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn
    (hg.mono (fun x hx=>by obtain ⟨θ,_,rfl⟩:=hx;exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩))
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,Real.cos_zero,Real.cos_pi] at he
  rw [intervalIntegral.integral_symm (-1) 1] at he
  exact (neg_injective he).symm

open scoped FourierTransform

def bFour (g:ℝ→ℝ) (n:ℕ):ℂ:=
  ∫ θ in 0..Real.pi, Complex.exp ((↑(-(2*hN n*θ)):ℂ)*Complex.I)*(g θ:ℂ)

theorem b_Four_tendsto (g:ℝ→ℝ):Tendsto (bFour g) atTop (𝓝 0):=by
  let G:ℝ→ℂ:=(Ioc 0 Real.pi).indicator (fun θ=>(g θ:ℂ))
  have hscale:Tendsto (fun n:ℕ=>hN n/Real.pi) atTop atTop:=
    Tendsto.atTop_div_const Real.pi_pos (by unfold hN;exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h:=((Real.zero_at_infty_fourier G).mono_left atTop_le_cocompact).comp hscale
  apply h.congr
  intro n
  change 𝓕 G (hN n/Real.pi)=bFour g n
  rw [Real.fourier_real_eq_integral_exp_smul,bFour,intervalIntegral.integral_of_le Real.pi_pos.le]
  have he:(fun θ:ℝ=>Complex.exp ((↑(-2*Real.pi*θ*(hN n/Real.pi)):ℂ)*Complex.I) • G θ)=
      (Ioc 0 Real.pi).indicator (fun θ=>Complex.exp ((↑(-(2*hN n*θ)):ℂ)*Complex.I)*(g θ:ℂ)):=by
    ext θ
    by_cases ht:θ∈Ioc (0:ℝ) Real.pi
    · simp only [G,Set.indicator_of_mem ht,smul_eq_mul]
      congr 2
      field_simp [Real.pi_ne_zero]
    · simp [G,ht]
  rw [he,MeasureTheory.integral_indicator measurableSet_Ioc]

theorem b_Four_integrable (g:ℝ→ℝ) (hg:ContinuousOn g BAngleI) (n:ℕ):
    IntervalIntegrable (fun θ=>Complex.exp ((↑(-(2*hN n*θ)):ℂ)*Complex.I)*(g θ:ℂ)) volume 0 Real.pi:=by
  apply ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le
  exact (by fun_prop : ContinuousOn (fun θ:ℝ=>Complex.exp ((↑(-(2*hN n*θ)):ℂ)*Complex.I)) BAngleI).mul
    (Complex.continuous_ofReal.comp_continuousOn hg)

theorem b_cos_average (g:ℝ→ℝ) (hg:ContinuousOn g BAngleI):
    Tendsto (fun n:ℕ=>∫ θ in 0..Real.pi, g θ*Real.cos (2*hN n*θ)) atTop (𝓝 0):=by
  have h:= (Complex.continuous_re.tendsto 0).comp (b_Four_tendsto g)
  simp only [Complex.zero_re] at h
  apply h.congr
  intro n
  change (bFour g n).re=_
  change Complex.reCLM (bFour g n)=_
  unfold bFour
  rw [←Complex.reCLM.intervalIntegral_comp_comm (b_Four_integrable g hg n)]
  apply intervalIntegral.integral_congr
  intro θ _
  simp [Complex.mul_re,Complex.exp_re,Complex.mul_im,Real.cos_neg,mul_comm]

theorem b_sin_average (g:ℝ→ℝ) (hg:ContinuousOn g BAngleI):
    Tendsto (fun n:ℕ=>∫ θ in 0..Real.pi, g θ*Real.sin (2*hN n*θ)) atTop (𝓝 0):=by
  have h:= ((Complex.continuous_im.tendsto 0).comp (b_Four_tendsto g)).neg
  simp only [Complex.zero_im,neg_zero] at h
  apply h.congr
  intro n
  change -(bFour g n).im=_
  change -(Complex.imCLM (bFour g n))=_
  unfold bFour
  rw [←Complex.imCLM.intervalIntegral_comp_comm (b_Four_integrable g hg n),←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ _
  simp [Complex.mul_im,Complex.exp_im,Complex.mul_re,Real.sin_neg,mul_comm]

def bCoeff (F:bSmooth) (w:ℝ→ℝ) (x:ℝ):ℝ:=w x*(bA (bR F) x-x*F.f₁ x)

theorem b_coeff_cont (F:bSmooth) (w:ℝ→ℝ) (hw:ContinuousOn w HInterval):
    ContinuousOn (bCoeff F w) HInterval:=
  hw.mul ((b_A_cont_on F).sub (continuous_id.continuousOn.mul F.h1))

theorem b_main_average (F:bSmooth) (w:ℝ→ℝ) (hw:ContinuousOn w HInterval):
    Tendsto (fun n:ℕ=>∫ x in (-1:ℝ)..1,w x*bMain F n x) atTop
      (𝓝 ((1/2:ℝ)*∫ x in (-1:ℝ)..1,bCoeff F w x)):=by
  let g₁:ℝ→ℝ:=fun θ=>bCoeff F w (Real.cos θ)*Real.sin θ
  let g₂:ℝ→ℝ:=fun θ=>w (Real.cos θ)*F.f₁ (Real.cos θ)*Real.sin θ^2
  have hm:MapsTo Real.cos BAngleI HInterval:=fun θ _=>⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hg₁:ContinuousOn g₁ BAngleI:=((b_coeff_cont F w hw).comp Real.continuous_cos.continuousOn hm).mul Real.continuous_sin.continuousOn
  have hg₂:ContinuousOn g₂ BAngleI:=
    (((hw.mul F.h1).comp Real.continuous_cos.continuousOn hm).mul (Real.continuous_sin.pow 2).continuousOn)
  have hc:=b_cos_average g₁ hg₁
  have hs:=b_sin_average g₂ hg₂
  have h0:Tendsto (fun n:ℕ=>(1/2:ℝ)*(∫ θ in 0..Real.pi,g₁ θ)+
          (1/2:ℝ)*(∫ θ in 0..Real.pi,g₁ θ*Real.cos (2*hN n*θ))-
          (1/2:ℝ)*(∫ θ in 0..Real.pi,g₂ θ*Real.sin (2*hN n*θ))) atTop
          (𝓝 ((1/2:ℝ)*(∫ θ in 0..Real.pi,g₁ θ))):=by
    simpa using (tendsto_const_nhds.add (hc.const_mul (1/2:ℝ))).sub (hs.const_mul (1/2:ℝ))
  rw [←b_cos_subst (bCoeff F w) (b_coeff_cont F w hw)] at h0
  apply h0.congr
  intro n
  rw [b_cos_subst (fun x=>w x*bMain F n x) (hw.mul (b_main_cont F n)),b_cos_subst (bCoeff F w) (b_coeff_cont F w hw)]
  change (1/2:ℝ)*(∫ θ in 0..Real.pi,g₁ θ)+(1/2:ℝ)*(∫ θ in 0..Real.pi,g₁ θ*Real.cos (2*hN n*θ))-(1/2:ℝ)*(∫ θ in 0..Real.pi,g₂ θ*Real.sin (2*hN n*θ))=_
  have hI₁:IntervalIntegrable g₁ volume 0 Real.pi:=hg₁.intervalIntegrable_of_Icc Real.pi_pos.le
  have hIc:IntervalIntegrable (fun θ=>g₁ θ*Real.cos (2*hN n*θ)) volume 0 Real.pi:=
    (hg₁.mul (by fun_prop)).intervalIntegrable_of_Icc Real.pi_pos.le
  have hIs:IntervalIntegrable (fun θ=>g₂ θ*Real.sin (2*hN n*θ)) volume 0 Real.pi:=
    (hg₂.mul (by fun_prop)).intervalIntegrable_of_Icc Real.pi_pos.le
  simp_rw [←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_add (hI₁.const_mul _) (hIc.const_mul _),
    ←intervalIntegral.integral_sub ((hI₁.const_mul _).add (hIc.const_mul _)) (hIs.const_mul _)]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [b_main_angle]
  unfold g₁ g₂ bCoeff
  rw [show 2*hN n*θ=2*(hN n*θ) by ring,Real.cos_two_mul,Real.sin_two_mul]
  ring

theorem b_eval_cont (n:ℕ) (f:ℝ→ℝ):Continuous (bEval n f):=
  (hInterp n (f ∘ hNode n)).continuous

/-- Math Workspace anchor: h-2e0b8a3a2e9c2512
任意连续测试函数 w 的真实有符号误差积分乘 N，趋于 1/2∫w(A_f−xf′)。 -/
theorem b_weak_average (F:bSmooth) (w:ℝ→ℝ) (hw:ContinuousOn w HInterval):
    Tendsto (fun n:ℕ=>∫ x in (-1:ℝ)..1,w x*(hN n*(bEval n F.f x-F.f x))) atTop
      (𝓝 ((1/2:ℝ)*∫ x in (-1:ℝ)..1,bCoeff F w x)):=by
  let W:HFun:=⟨fun x=>w x,hw.restrict⟩
  have hdiff:Tendsto (fun n:ℕ=>∫ x in (-1:ℝ)..1,w x*(hN n*(bEval n F.f x-F.f x)-bMain F n x)) atTop (𝓝 0):=by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,h⟩:=b_uniform_asymptotic F (ε/(2*(‖W‖+1))) (by positivity)
    refine ⟨N,fun n hn=>?_⟩
    rw [dist_zero_right]
    have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x=>w x*(hN n*(bEval n F.f x-F.f x)-bMain F n x))
      (a:=(-1:ℝ)) (b:=1) (C:=‖W‖*(ε/(2*(‖W‖+1)))) (fun x hx=>by
        have hxx:x∈HInterval:=by have h' :=uIoc_subset_uIcc hx;simpa [uIcc_of_le (by norm_num:(-1:ℝ)≤1)] using h'
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm W ⟨x,hxx⟩)
          (by simpa only [Real.norm_eq_abs,bMain] using (h n hn x hxx).le) (norm_nonneg _) (norm_nonneg _))
    refine hb.trans_lt ?_
    norm_num
    have he:‖W‖*(ε/(2*(‖W‖+1)))*2=ε*‖W‖/(‖W‖+1):=by field_simp
    rw [he]
    apply (div_lt_iff₀ (by positivity : 0<‖W‖+1)).mpr
    nlinarith
  have hh:=(b_main_average F w hw).add hdiff
  simp only [add_zero] at hh
  apply hh.congr
  intro n
  have hi₁:IntervalIntegrable (fun x=>w x*bMain F n x) volume (-1) 1:=
    (hw.mul (b_main_cont F n)).intervalIntegrable_of_Icc (by norm_num)
  have hE:ContinuousOn (fun x=>hN n*(bEval n F.f x-F.f x)) HInterval:=
    continuousOn_const.mul ((b_eval_cont n F.f).continuousOn.sub F.h0)
  have hi₂:IntervalIntegrable (fun x=>w x*(hN n*(bEval n F.f x-F.f x)-bMain F n x)) volume (-1) 1:=
    (hw.mul (hE.sub (b_main_cont F n))).intervalIntegrable_of_Icc (by norm_num)
  rw [←intervalIntegral.integral_add hi₁ hi₂]
  apply intervalIntegral.integral_congr
  intro x _
  ring

end Oscillatory

section Saturation

theorem b_N_tendsto:Tendsto hN atTop atTop:=by
  unfold hN
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem b_mesh_tendsto:Tendsto (fun n:ℕ=>Real.pi/hN n) atTop (𝓝 0):=by
  have h:=tendsto_inv_atTop_zero.comp b_N_tendsto
  simpa only [div_eq_mul_inv,mul_zero] using h.const_mul Real.pi

theorem b_phase_approx (n:ℕ) (θ a:ℝ) (hθ:θ∈BAngleI) (ha:0<a∧a<1):
    ∃ j:Fin (n+1),∃ u∈BAngleI, |u-θ|≤Real.pi/hN n ∧ hN n*u=(j.val:ℝ)*Real.pi+a*Real.pi:=by
  have hN0:=h_N_pos n
  obtain ⟨j,hj⟩:=h_nearest_grid n (θ*hN n/Real.pi) (div_nonneg (mul_nonneg hθ.1 hN0.le) Real.pi_pos.le)
    ((div_le_iff₀ Real.pi_pos).mpr (by nlinarith [mul_le_mul_of_nonneg_right hθ.2 hN0.le]))
  let u:ℝ:=((j.val:ℝ)+a)*Real.pi/hN n
  have hval:hN n*u=(j.val:ℝ)*Real.pi+a*Real.pi:=by unfold u;field_simp [hN0.ne']
  have hu:u∈BAngleI:=by
    constructor
    · unfold u;exact div_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) ha.1.le) Real.pi_pos.le) hN0.le
    · apply (div_le_iff₀ hN0).mpr
      have hj' :(j.val:ℝ)≤n:=by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      unfold hN
      nlinarith [Real.pi_pos]
  have hd: |θ-hAngle n j|≤Real.pi/(2*hN n):=by
    have he:=h_scaled_distance n θ j
    apply (le_div_iff₀ (mul_pos (by norm_num) hN0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hj Real.pi_pos.le]
  have hU:|u-hAngle n j|≤Real.pi/(2*hN n):=by
    have he:u-hAngle n j=(a-1/2)*Real.pi/hN n:=by unfold u hAngle chebRootAngle hN;ring
    rw [he,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hN0]
    have hh:|a-1/2|≤1/2:=abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh Real.pi_pos.le) hN0.le).trans_eq (by ring)
  refine ⟨j,u,hu,?_,hval⟩
  have hh:=abs_sub_le u (hAngle n j) θ
  rw [abs_sub_comm (hAngle n j) θ] at hh
  calc _≤_:=hh
       _≤Real.pi/(2*hN n)+Real.pi/(2*hN n):=add_le_add hU hd
       _=_:=by ring

theorem b_phase_cossin (n:ℕ) (u a:ℝ) (j:Fin (n+1)) (h:hN n*u=(j.val:ℝ)*Real.pi+a*Real.pi):
    Real.cos (hN n*u)^2=Real.cos (a*Real.pi)^2 ∧
      Real.cos (hN n*u)*Real.sin (hN n*u)=Real.cos (a*Real.pi)*Real.sin (a*Real.pi):=by
  rw [h,add_comm,Real.cos_add_nat_mul_pi,Real.sin_add_nat_mul_pi]
  have hp:((-1:ℝ)^j.val)^2=1:=by rw [←pow_mul,show j.val*2=2*j.val by omega,pow_mul];norm_num
  constructor
  · rw [mul_pow,hp,one_mul]
  · calc _= ((-1:ℝ)^j.val)^2*(Real.cos (a*Real.pi)*Real.sin (a*Real.pi)):=by ring
         _=_:=by rw [hp,one_mul]

theorem b_main_phase_limit (F:bSmooth) (θ a:ℝ)(hθ:θ∈BAngleI)(ha:0<a∧a<1)
    (hunif:∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x∈HInterval, |bMain F n x|<ε):
    (bA (bR F) (Real.cos θ)-Real.cos θ*F.f₁ (Real.cos θ))*Real.cos (a*Real.pi)^2-
        F.f₁ (Real.cos θ)*Real.sin θ*Real.cos (a*Real.pi)*Real.sin (a*Real.pi)=0:=by
  choose j u hu hd hp using fun n=>b_phase_approx n θ a hθ ha
  let U:ℕ→BAngleI:=fun n=>⟨u n,hu n⟩
  let θI:BAngleI:=⟨θ,hθ⟩
  have hU:Tendsto U atTop (𝓝 θI):=by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp b_mesh_tendsto ε hε
    refine ⟨N,fun n hn=>?_⟩
    change |u n-θ|<ε
    exact (hd n).trans_lt (by simpa [Real.dist_eq,abs_div,abs_of_pos Real.pi_pos,abs_of_pos (h_N_pos n)] using hN n hn)
  let G:BAngleI→ℝ:=fun p=>
    (bA (bR F) (Real.cos p)-Real.cos p*F.f₁ (Real.cos p))*Real.cos (a*Real.pi)^2-
        F.f₁ (Real.cos p)*Real.sin p*Real.cos (a*Real.pi)*Real.sin (a*Real.pi)
  have hcos:Continuous bCosI:=by unfold bCosI;exact (Real.continuous_cos.comp continuous_subtype_val).subtype_mk _
  have hA:Continuous (fun p:BAngleI=>bA (bR F) (Real.cos p)):=(b_A_continuous F).comp hcos
  have h1:Continuous (fun p:BAngleI=>F.f₁ (Real.cos p)):=(bFirstMap F).continuous.comp hcos
  have hc:Continuous G:=by
    unfold G
    fun_prop
  have hL:Tendsto (fun n=>G (U n)) atTop (𝓝 (G θI)):=(hc.tendsto θI).comp hU
  have h0:Tendsto (fun n=>G (U n)) atTop (𝓝 0):=by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hBound⟩:=hunif ε hε
    refine ⟨N,fun n hn=>?_⟩
    have he:bMain F n (Real.cos (u n))=G (U n):=by
      rw [b_main_angle]
      have ⟨hC,hS⟩:=b_phase_cossin n (u n) a (j n) (hp n)
      rw [hC,show F.f₁ (Real.cos (u n))*Real.sin (u n)*Real.cos (hN n*u n)*Real.sin (hN n*u n)=
        F.f₁ (Real.cos (u n))*Real.sin (u n)*(Real.cos (hN n*u n)*Real.sin (hN n*u n)) by ring,hS]
      unfold G U
      ring
    rw [dist_zero_right,Real.norm_eq_abs,←he]
    exact hBound n hn _ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  exact tendsto_nhds_unique hL h0

/-- Math Workspace anchor: h-d02fc1152bbc7c8e
C² 数据整体误差 O(1/N)；若真缩放误差在整个区间一致趋零，则函数在闭区间恒定，常函数精确再现。 -/
theorem b_saturation (F:bSmooth)
    (hsmall:∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x∈HInterval, |hN n*(bEval n F.f x-F.f x)|<ε):
    ∀ x∈HInterval,F.f x=F.f (-1):=by
  have hunif:∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x∈HInterval, |bMain F n x|<ε:=by
    intro ε hε
    obtain ⟨N,hsmallN⟩:=hsmall (ε/2) (by positivity)
    obtain ⟨M,hM⟩:=b_uniform_asymptotic F (ε/2) (by positivity)
    refine ⟨max N M,fun n hn x hx=>?_⟩
    have h1:=hsmallN n ((le_max_left _ _).trans hn) x hx
    have h2:=hM n ((le_max_right _ _).trans hn) x hx
    have he:=abs_sub_le (bMain F n x) (hN n*(bEval n F.f x-F.f x)) 0
    simp only [sub_zero,abs_sub_comm (bMain F n x)] at he
    exact he.trans_lt (by unfold bMain;linarith)
  have hz:∀ x∈Ioo (-1:ℝ) 1,F.f₁ x=0:=by
    intro x hx
    let θ:=Real.arccos x
    have hθ:θ∈Ioo 0 Real.pi:=⟨Real.arccos_pos.mpr hx.2,Real.arccos_lt_pi.mpr hx.1⟩
    have hc:Real.cos θ=x:=Real.cos_arccos hx.1.le hx.2.le
    have hs:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hp:=b_main_phase_limit F θ (1/4) ⟨hθ.1.le,hθ.2.le⟩ (by norm_num) hunif
    have hm:=b_main_phase_limit F θ (3/4) ⟨hθ.1.le,hθ.2.le⟩ (by norm_num) hunif
    rw [show (1/4:ℝ)*Real.pi=Real.pi/4 by ring,Real.cos_pi_div_four,Real.sin_pi_div_four,hc] at hp
    rw [show (3/4:ℝ)*Real.pi=Real.pi-Real.pi/4 by ring,Real.cos_pi_sub,Real.sin_pi_sub,
      Real.cos_pi_div_four,Real.sin_pi_div_four,hc] at hm
    have hsq:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
    have hm':F.f₁ x*Real.sin θ=0:=by nlinarith [congrArg (fun r:ℝ=>F.f₁ x*Real.sin θ*r) hsq]
    exact (mul_eq_zero.mp hm').resolve_right hs.ne'
  intro x hx
  have hc:=F.h0.mono (show Icc (-1:ℝ) x⊆HInterval from fun t ht=>⟨ht.1,ht.2.trans hx.2⟩)
  have hd:∀ t∈Ioo (-1:ℝ) x,HasDerivAt F.f 0 t:=by
    intro t ht
    have hi:t∈Ioo (-1:ℝ) 1:=⟨ht.1,ht.2.trans_le hx.2⟩
    have hd:=(F.d0 t ⟨hi.1.le,hi.2.le⟩).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
    rwa [hz t hi] at hd
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc hd
    (intervalIntegrable_const (c:=(0:ℝ)))
  exact sub_eq_zero.mp (by simpa using hh.symm)

theorem b_constant_exact (n:ℕ) (c x:ℝ):bEval n (fun _=>c) x=c:=by
  rw [b_eval_sum,←Finset.sum_mul,h_weight_sum,one_mul]

theorem b_O_rate (F:bSmooth):
    ∃ C≥0,∃ N:ℕ,∀ n≥N,∀ x∈HInterval, |bEval n F.f x-F.f x|≤C/hN n:=by
  let A:HFun:=⟨fun x=>bA (bR F) x,b_A_continuous F⟩
  obtain ⟨N,h⟩:=b_uniform_asymptotic F 1 (by norm_num)
  refine ⟨‖bFirstMap F‖+‖A‖+1,by positivity,N,fun n hn x hx=>?_⟩
  have hT1:=h_T_bound n x hx
  have hp:|(bPrev n).eval x|≤1:=abs_eval_T_real_le_one _ (abs_le.mpr hx)
  have hsq:((hT n).eval x)^2≤1:=by nlinarith [sq_abs ((hT n).eval x),abs_nonneg ((hT n).eval x)]
  have hmain:|bMain F n x|≤‖bFirstMap F‖+‖A‖:=by
    unfold bMain
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_neg]
      have hh:|F.f₁ x|≤‖bFirstMap F‖:=by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (bFirstMap F) ⟨x,hx⟩
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hp).trans
        ((mul_le_of_le_one_right (abs_nonneg _) hT1).trans hh)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg ((hT n).eval x))]
      have hh:|bA (bR F) x|≤‖A‖:=by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm A ⟨x,hx⟩
      exact (mul_le_of_le_one_right (abs_nonneg _) hsq).trans hh
  have he:=h n hn x hx
  have hh:=abs_sub_le (hN n*(bEval n F.f x-F.f x)) (bMain F n x) 0
  simp only [sub_zero] at hh
  have hb:|hN n*(bEval n F.f x-F.f x)|≤‖bFirstMap F‖+‖A‖+1:=by unfold bMain at hh hmain;linarith
  rw [abs_mul,abs_of_pos (h_N_pos n)] at hb
  apply (le_div_iff₀ (h_N_pos n)).mpr
  simpa [mul_comm] using hb

end Saturation

section ThirdDerivative

structure bSmooth3 extends bSmooth where
  f₃:ℝ→ℝ
  h3:ContinuousOn f₃ HInterval
  d2:∀ x∈HInterval, HasDerivWithinAt f₂ (f₃ x) HInterval x

def bThirdMap (F:bSmooth3):HFun:=⟨fun x=>F.f₃ x,F.h3.restrict⟩

theorem b_R_bound (F:bSmooth) (x t:HInterval):
    |bR F x t|≤‖bSecondMap F‖/2:=by
  unfold bR
  let M:=‖bSecondMap F‖
  have hI:=b_R_integrable F x t
  have hb:Continuous (fun s:ℝ=>(1-s)*M):=by fun_prop
  have hI':IntervalIntegrable (fun s:ℝ=>(1-s)*M) volume 0 1:=hb.intervalIntegrable _ _
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have he:=intervalIntegral.integral_mono_on (by norm_num) hI.abs hI' (fun s hs=>by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hnorm:‖F.f₂ (bSeg x t s)‖≤M:=
      ContinuousMap.norm_coe_le_norm (bSecondMap F) ⟨bSeg x t s,b_seg_mem x.property t.property hs⟩
    rw [Real.norm_eq_abs] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hs.2))

  refine he.trans_eq ?_
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun _=>1) (g:=fun t:ℝ=>t) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  norm_num
  ring

theorem b_second_lipschitz (F:bSmooth3) (x t:HInterval):
    |F.f₂ t-F.f₂ x|≤‖bThirdMap F‖*|(t:ℝ)-x|:=by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le F.d2
    (fun y hy=>ContinuousMap.norm_coe_le_norm (bThirdMap F) ⟨y,hy⟩) (convex_Icc _ _) x.property t.property

theorem b_R_difference (F:bSmooth3) (x t u:HInterval):
    |bR F.tobSmooth x t-bR F.tobSmooth x u|≤‖bThirdMap F‖*|(t:ℝ)-u|/6:=by
  unfold bR
  rw [←intervalIntegral.integral_sub (b_R_integrable F.tobSmooth x t) (b_R_integrable F.tobSmooth x u)]
  let M:=‖bThirdMap F‖*|(t:ℝ)-u|
  have hI:= (b_R_integrable F.tobSmooth x t).sub (b_R_integrable F.tobSmooth x u)
  have hI':IntervalIntegrable (fun s:ℝ=>M*s*(1-s)) volume 0 1:=(by fun_prop : Continuous (fun s:ℝ=>M*s*(1-s))).intervalIntegrable _ _
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have he:=intervalIntegral.integral_mono_on (by norm_num) hI.abs hI' (fun s hs=>by
    have ht:=b_seg_mem x.property t.property hs
    have hu:=b_seg_mem x.property u.property hs
    have hLip:=b_second_lipschitz F ⟨bSeg x u s,hu⟩ ⟨bSeg x t s,ht⟩
    have he:bSeg x t s-bSeg x u s=s*((t:ℝ)-u):=by unfold bSeg;ring
    change |F.f₂ (bSeg x t s)-F.f₂ (bSeg x u s)|≤‖bThirdMap F‖*|bSeg x t s-bSeg x u s| at hLip
    rw [he,abs_mul,abs_of_nonneg hs.1] at hLip
    rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    apply (mul_le_mul_of_nonneg_left hLip (sub_nonneg.mpr hs.2)).trans_eq
    unfold M
    ring)
  refine he.trans_eq ?_
  have heq (s:ℝ):M*s*(1-s)=M*(s-s^2):=by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f:=fun t:ℝ=>t) (g:=fun t:ℝ=>t^2)
    (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),integral_id,integral_pow]
  norm_num
  unfold M
  ring

theorem b_G_lipschitz (F:bSmooth3) (x:HInterval) (θ φ:BAngleI):
    |bG F.tobSmooth x θ-bG F.tobSmooth x φ|≤
      (‖bSecondMap F.tobSmooth‖/2+‖bThirdMap F‖/3)*|(θ:ℝ)-φ|:=by
  let u:=bCosI θ
  let v:=bCosI φ
  let R:=bR F.tobSmooth
  have hx:|(x:ℝ)|≤1:=abs_le.mpr x.property
  have hD:|(u:ℝ)-v|≤|(θ:ℝ)-φ|:=Real.abs_cos_sub_cos_le _ _
  have hR:=b_R_difference F x u v
  have hRu:=b_R_bound F.tobSmooth x u
  have hRv:=b_R_bound F.tobSmooth x v
  have he:bG F.tobSmooth x θ-bG F.tobSmooth x φ=
      (1-(x:ℝ)*u)*(R x u-R x v)+(x:ℝ)*((v:ℝ)-u)*R x v:=by unfold bG R u v bCosI;ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hu:|1-(x:ℝ)*u|≤2:=by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_mul]
    linarith [mul_le_one₀ hx (abs_nonneg (u:ℝ)) (abs_le.mpr u.property)]
  have h1:|(1-(x:ℝ)*u)*(R x u-R x v)|≤2*(‖bThirdMap F‖*|(u:ℝ)-v|/6):=by
    rw [abs_mul]
    exact mul_le_mul hu hR (abs_nonneg _) (by norm_num)
  have h2:|(x:ℝ)*((v:ℝ)-u)*R x v|≤|(u:ℝ)-v| *(‖bSecondMap F.tobSmooth‖/2):=by
    rw [abs_mul,abs_mul,abs_sub_comm (v:ℝ) u]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hx)) hRv (abs_nonneg _) (abs_nonneg _)
  have h3:=add_le_add h1 h2
  refine h3.trans ?_
  have hL:0≤‖bSecondMap F.tobSmooth‖/2+‖bThirdMap F‖/3:=by positivity
  convert mul_le_mul_of_nonneg_left hD hL using 1
  ring

theorem b_abs_mid_integral (a b:ℝ) (hab:a≤b):
    (∫ t in a..b, |t-(a+b)/2|)=(b-a)^2/4:=by
  let c:ℝ:=(a+b)/2
  have hac:a≤c:=by dsimp [c];linarith
  have hcb:c≤b:=by dsimp [c];linarith
  have hcont:Continuous (fun t:ℝ=>|t-c|):=by fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b)]
  have hleft:(∫ t in a..c,|t-c|)=∫ t in a..c,c-t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hac] at ht
    change |t-c|=c-t
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
  have hright:(∫ t in c..b,|t-c|)=∫ t in c..b,t-c:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcb] at ht
    change |t-c|=t-c
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  rw [hleft,hright,intervalIntegral.integral_sub (f:=fun _=>c) (g:=fun x:ℝ=>x) intervalIntegrable_const (show IntervalIntegrable (fun t:ℝ=>t) volume _ _ from continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f:=fun x:ℝ=>x) (g:=fun _=>c) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id,integral_id]
  simp only [smul_eq_mul]
  unfold c
  ring

theorem b_midpoint_lipschitz (n:ℕ) (g:ℝ→ℝ) (hg:ContinuousOn g BAngleI) (L:ℝ) (_hL:0≤L)
    (hlip:∀ u∈BAngleI,∀ v∈BAngleI,|g u-g v|≤L*|u-v|):
    |(∑ j:Fin (n+1),g (hAngle n j))/hN n-(∫ θ in 0..Real.pi,g θ)/Real.pi|≤L*Real.pi/(4*hN n):=by
  let d:=Real.pi/hN n
  have hd:0<d:=div_pos Real.pi_pos (h_N_pos n)
  let J(j:Fin (n+1)):ℝ:=∫ θ in bGrid n j.val..bGrid n (j.val+1),g θ
  have hInt(j:Fin (n+1)):IntervalIntegrable g volume (bGrid n j.val) (bGrid n (j.val+1)):=
    (hg.mono (b_grid_bounds n j)).intervalIntegrable_of_Icc (b_grid_order n j.val)
  have hcell(j:Fin (n+1)):|d*g (hAngle n j)-J j|≤L*d^2/4:=by
    let a:=bGrid n j.val
    let b:=bGrid n (j.val+1)
    let c:=hAngle n j
    have hac:a≤c:=by unfold c;rw [b_grid_mid];change a≤(a+b)/2;linarith [b_grid_order n j.val]
    have hcb:c≤b:=by unfold c;rw [b_grid_mid];change (a+b)/2≤b;linarith [b_grid_order n j.val]
    have hci:c∈BAngleI:=⟨(h_angle_bounds n j).1.le,(h_angle_bounds n j).2.le⟩
    have ha:d*g c=∫ θ in a..b,g c:=by rw [intervalIntegral.integral_const,smul_eq_mul];change d*g c=(bGrid n (j.val+1)-bGrid n j.val)*g c;rw [b_grid_width]
    change |d*g c-J j|≤_
    rw [ha];dsimp [J];rw [←intervalIntegral.integral_sub intervalIntegrable_const (hInt j)]
    refine (intervalIntegral.abs_integral_le_integral_abs (hac.trans hcb)).trans ?_
    have hi:IntervalIntegrable (fun θ:ℝ=>|g c-g θ|) volume a b:=((intervalIntegrable_const (c:=g c)).sub (hInt j)).abs
    have hI':IntervalIntegrable (fun θ=>L*|θ-c|) volume a b:=(by fun_prop : Continuous (fun θ:ℝ=>L*|θ-c|)).intervalIntegrable _ _
    have hh:=intervalIntegral.integral_mono_on (hac.trans hcb) hi hI' (fun θ hθ=>by
      rw [abs_sub_comm θ c]
      exact hlip c hci θ (b_grid_bounds n j hθ))
    refine hh.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,show c=(a+b)/2 from b_grid_mid n j,b_abs_mid_integral a b (hac.trans hcb)]
    change L*((bGrid n (j.val+1)-bGrid n j.val)^2/4)=_
    rw [b_grid_width]
    ring
  have hsumJ:(∑ j:Fin (n+1),J j)=∫ θ in 0..Real.pi,g θ:=by
    unfold J
    rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>∫ θ in bGrid n k..bGrid n (k+1),g θ) (n+1),
      intervalIntegral.sum_integral_adjacent_intervals (fun k hk=>hInt ⟨k,hk⟩)]
    have h0:bGrid n 0=0:=by simp [bGrid]
    have hn:bGrid n (n+1)=Real.pi:=by unfold bGrid hN;push_cast;field_simp
    rw [h0,hn]
  have he:Real.pi*((∑ j:Fin (n+1),g (hAngle n j))/hN n-(∫ θ in 0..Real.pi,g θ)/Real.pi)=
      ∑ j:Fin (n+1),(d*g (hAngle n j)-J j):=by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hsumJ]
    unfold d
    field_simp [Real.pi_ne_zero,(h_N_pos n).ne']
  have hh:|∑ j:Fin (n+1),(d*g (hAngle n j)-J j)|≤∑ j:Fin (n+1),L*d^2/4:=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>hcell j))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←he,abs_mul,abs_of_pos Real.pi_pos] at hh
  apply (mul_le_mul_iff_of_pos_left Real.pi_pos).mp
  convert hh using 1
  unfold d hN
  push_cast
  field_simp

/-- Math Workspace anchor: h-91dd552dd02a9caf
C³ 数据的真实二、三阶导数范数 M₂,M₃ 给余项界 M₂/2、差分 M₃|t−u|/6，角度被积函数一致 Lipschitz 常数 M₂/2+M₃/3，缩放渐近余项绝对值≤该常数乘 π/(4N)。 -/
theorem b_C3_rate (F:bSmooth3) (n:ℕ) (x:HInterval):
    |hN n*(bEval n F.f x-F.f x)-bMain F.tobSmooth n x|≤
      (‖bSecondMap F.tobSmooth‖/2+‖bThirdMap F‖/3)*Real.pi/(4*hN n):=by
  let L:=‖bSecondMap F.tobSmooth‖/2+‖bThirdMap F‖/3
  have h:=b_midpoint_lipschitz n (bG F.tobSmooth x) (b_G_cont_on F.tobSmooth x) L (by positivity)
    (fun θ hθ φ hφ=>b_G_lipschitz F x ⟨θ,hθ⟩ ⟨φ,hφ⟩)
  rw [b_scaled_error F.tobSmooth n x x.property,bMain]
  have he: (-F.f₁ x*(hT n).eval (x:ℝ)*(bPrev n).eval (x:ℝ)+((hT n).eval (x:ℝ))^2*bAvg n (bR F.tobSmooth) x)-
      (-F.f₁ x*(hT n).eval (x:ℝ)*(bPrev n).eval (x:ℝ)+bA (bR F.tobSmooth) x*((hT n).eval (x:ℝ))^2)=
      ((hT n).eval (x:ℝ))^2*(bAvg n (bR F.tobSmooth) x-bA (bR F.tobSmooth) x):=by ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hT2:((hT n).eval (x:ℝ))^2≤1:=by nlinarith [h_T_bound n x x.property,sq_abs ((hT n).eval (x:ℝ)),abs_nonneg ((hT n).eval (x:ℝ))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hT2).trans (by simpa [b_avg_G,bA,bG] using h)

end ThirdDerivative

section IntegralExamples

def bLinearSmooth:bSmooth where
  f:=id
  f₁:=fun _=>1
  f₂:=fun _=>0
  h0:=continuous_id.continuousOn
  h1:=continuousOn_const
  h2:=continuousOn_const
  d0:=fun x _=>(hasDerivAt_id x).hasDerivWithinAt
  d1:=fun x _=>(hasDerivAt_const x (1:ℝ)).hasDerivWithinAt

def bQuadraticSmooth:bSmooth where
  f:=fun x=>x^2
  f₁:=fun x=>2*x
  f₂:=fun _=>2
  h0:=(continuous_id.pow 2).continuousOn
  h1:=continuousOn_const.mul continuous_id.continuousOn
  h2:=continuousOn_const
  d0:=fun x _=>by
    convert ((hasDerivAt_id x).pow 2).hasDerivWithinAt using 1
    norm_num
  d1:=fun x _=>by
    simpa using ((hasDerivAt_id x).const_mul 2).hasDerivWithinAt

theorem b_linear_R_A (x t:ℝ):
    bR bLinearSmooth x t=0 ∧ bA (bR bLinearSmooth) x=0:=by
  have h (u v:ℝ):bR bLinearSmooth u v=0:=by simp [bR,bLinearSmooth]
  simp [h,bA]

theorem b_quadratic_R_A (x t:ℝ):
    bR bQuadraticSmooth x t=1 ∧ bA (bR bQuadraticSmooth) x=1:=by
  have h (u v:ℝ):bR bQuadraticSmooth u v=1:=by
    unfold bR
    change (∫ s in (0:ℝ)..1,(1-s)*2)=1
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun _=>1) (g:=fun t:ℝ=>t) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    norm_num
  refine ⟨h x t,?_⟩
  unfold bA
  simp_rw [h,mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((Real.continuous_cos.const_mul x).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos]
  simp [Real.sin_pi,Real.sin_zero,Real.pi_ne_zero]

theorem b_linear_weak_limit:
    Tendsto (fun n:ℕ=>∫ x in (-1:ℝ)..1,hN n*(bEval n id x-x)) atTop (𝓝 0):=by
  have h:=b_weak_average bLinearSmooth (fun _=>1) continuousOn_const
  have he:(1/2:ℝ)*(∫ x in (-1:ℝ)..1,bCoeff bLinearSmooth (fun _=>1) x)=0:=by
    unfold bCoeff
    have hA (x:ℝ): bA (bR bLinearSmooth) x=0:=(b_linear_R_A x x).2
    simp_rw [hA]
    simp only [bLinearSmooth,mul_one,zero_sub,one_mul]
    change (1/2:ℝ)*(∫ x in (-1:ℝ)..1,-x)=0
    rw [intervalIntegral.integral_neg,integral_id]
    norm_num
  rw [he] at h
  simpa only [bLinearSmooth,one_mul,id_eq] using h

/-- Math Workspace anchor: h-75acf695b98c9e49
真实一次与二次数据缩放有符号误差积分的极限分别为0、1/3；一次误差为奇函数，每个 N 积分恰零。 -/
theorem b_quadratic_weak_limit:
    Tendsto (fun n:ℕ=>∫ x in (-1:ℝ)..1,hN n*(bEval n (fun t=>t^2) x-x^2)) atTop (𝓝 (1/3:ℝ)):=by
  have h:=b_weak_average bQuadraticSmooth (fun _=>1) continuousOn_const
  have he:(1/2:ℝ)*(∫ x in (-1:ℝ)..1,bCoeff bQuadraticSmooth (fun _=>1) x)=1/3:=by
    unfold bCoeff
    have hA (x:ℝ): bA (bR bQuadraticSmooth) x=1:=(b_quadratic_R_A x x).2
    simp_rw [hA]
    simp only [bQuadraticSmooth,one_mul]
    change (1/2:ℝ)*(∫ x in (-1:ℝ)..1,1-x*(2*x))=1/3
    have hh (x:ℝ):1-x*(2*x)=1-2*x^2:=by ring
    simp_rw [hh]
    rw [intervalIntegral.integral_sub (f:=fun _=>1) (g:=fun t:ℝ=>2*t^2) intervalIntegrable_const (((continuous_id.pow 2).const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  rw [he] at h
  simpa only [bQuadraticSmooth,one_mul] using h

theorem b_linear_error_odd (n:ℕ):Function.Odd (fun x=>bEval n id x-x):=by
  intro x
  change (hInterp n (hNode n)).eval (-x)-(-x)=-((hInterp n (hNode n)).eval x-x)
  rw [b_linear_eval,b_linear_eval]
  unfold hT bPrev
  rw [T_eval_neg,T_eval_neg,Int.cast_negOnePow_natCast ℝ (n+1),Int.cast_negOnePow_natCast ℝ n]
  have hp:((-1:ℝ)^n)^2=1:=by rw [←pow_mul,show n*2=2*n by omega,pow_mul];norm_num
  rw [pow_succ]
  have he: -((-1:ℝ)^n*(-1)*(T ℝ (n+1:ℕ)).eval x)*(((-1:ℝ)^n)*(T ℝ n).eval x)=
      ((-1:ℝ)^n)^2*((T ℝ (n+1:ℕ)).eval x*(T ℝ n).eval x):=by ring
  rw [he,hp,one_mul]
  ring

theorem b_linear_integral_zero (n:ℕ):
    (∫ x in (-1:ℝ)..1,hN n*(bEval n id x-x))=0:=by
  let f:ℝ→ℝ:=fun x=>hN n*(bEval n id x-x)
  have ho (x:ℝ):f (-x)= -f x:=by
    have hh:=b_linear_error_odd n x
    change bEval n id (-x)-(-x)= -(bEval n id x-x) at hh
    unfold f
    rw [hh,mul_neg]
  have he:=intervalIntegral.integral_comp_neg (f:=f) (a:=(-1:ℝ)) (b:=1)
  simp_rw [ho] at he
  rw [intervalIntegral.integral_neg,neg_neg] at he
  change (∫ x in (-1:ℝ)..1,f x)=0
  linarith

end IntegralExamples

end
end MathLibrary.ApproximationTheory.HermiteFejerBias
