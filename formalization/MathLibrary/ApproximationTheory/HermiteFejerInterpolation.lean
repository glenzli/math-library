import MathLibrary.ApproximationTheory.InterpolationNodes
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.ApproximationTheory.HermiteFejerInterpolation
open Polynomial Polynomial.Chebyshev Set Filter Metric ContinuousMap
open scoped BigOperators Topology Polynomial
noncomputable section

abbrev HInterval := Set.Icc (-1:ℝ) 1
abbrev HFun := C(HInterval,ℝ)

def hN (n:ℕ):ℝ:=(n:ℝ)+1

def hT (n:ℕ):ℝ[X]:=T ℝ (n+1:ℕ)

def hAngle (n:ℕ) (j:Fin (n+1)):ℝ:=chebRootAngle n j

def hNode (n:ℕ) (j:Fin (n+1)):ℝ:=chebRootNodes n j

theorem h_N_pos (n:ℕ):0<hN n:=by unfold hN;positivity

theorem h_angle_bounds (n:ℕ) (j:Fin (n+1)):0<hAngle n j ∧ hAngle n j<Real.pi:=by
  unfold hAngle chebRootAngle
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    have hj:(j.val:ℝ)≤n:=by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    nlinarith [Real.pi_pos]

theorem h_node_cos (n:ℕ) (j:Fin (n+1)):hNode n j=Real.cos (hAngle n j):=rfl

theorem h_node_inner (n:ℕ) (j:Fin (n+1)) : hNode n j∈Ioo (-1:ℝ) 1:=by
  have h:=h_angle_bounds n j
  rw [h_node_cos]
  exact ⟨by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi h.1.le le_rfl h.2,
    by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2.le h.1⟩

theorem h_node_inj (n:ℕ):Function.Injective (hNode n):=by
  intro i j h
  have hi:=h_angle_bounds n i
  have hj:=h_angle_bounds n j
  have he:=Real.strictAntiOn_cos.injOn ⟨hi.1.le,hi.2.le⟩ ⟨hj.1.le,hj.2.le⟩ h
  unfold hAngle chebRootAngle at he
  field_simp at he
  have hh:(i.val:ℝ)=(j.val:ℝ):=by linarith
  exact Fin.ext (by exact_mod_cast hh)

theorem h_phase (n:ℕ) (j:Fin (n+1)):hN n*hAngle n j=(j.val:ℝ)*Real.pi+Real.pi/2:=by
  unfold hN hAngle chebRootAngle
  field_simp

theorem h_cos_zero (n:ℕ) (j:Fin (n+1)):Real.cos (hN n*hAngle n j)=0:=by
  rw [h_phase,Real.cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]

theorem h_sin_phase (n:ℕ) (j:Fin (n+1)):Real.sin (hN n*hAngle n j)=(-1:ℝ)^j.val:=by
  rw [h_phase,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]

theorem h_T_cos (n:ℕ) (θ:ℝ):(hT n).eval (Real.cos θ)=Real.cos (hN n*θ):=by
  unfold hT hN
  rw [T_real_cos]
  push_cast
  rfl

theorem h_T_zero (n:ℕ) (j:Fin (n+1)):(hT n).eval (hNode n j)=0:=by
  rw [h_node_cos,h_T_cos,h_cos_zero]

theorem h_T_bound (n:ℕ) (x:ℝ) (hx:x∈HInterval):|(hT n).eval x|≤1:=
  abs_eval_T_real_le_one _ (abs_le.mpr hx)

theorem h_T_derivative_phase (n:ℕ) (j:Fin (n+1)):
    (hT n).derivative.eval (hNode n j)*Real.sin (hAngle n j)=hN n*(-1:ℝ)^j.val:=by
  unfold hNode chebRootNodes hT hN hAngle
  rw [T_derivative_eq_U,eval_mul]
  simp only [eval_intCast]
  rw [mul_assoc,U_real_cos]
  push_cast
  rw [show (n:ℝ)+1-1+1=(n:ℝ)+1 by ring]
  exact congrArg (fun a:ℝ=>((n:ℝ)+1)*a) (h_sin_phase n j)

theorem h_T_derivative_ne (n:ℕ) (j:Fin (n+1)):(hT n).derivative.eval (hNode n j)≠0:=by
  intro h
  have he:=h_T_derivative_phase n j
  rw [h,zero_mul] at he
  exact (mul_ne_zero (h_N_pos n).ne' (pow_ne_zero _ (by norm_num))) he.symm

theorem h_T_derivative_square (n:ℕ) (j:Fin (n+1)):
    ((hT n).derivative.eval (hNode n j))^2=hN n^2/(1-(hNode n j)^2):=by
  have h:=congrArg (fun x:ℝ=>x^2) (h_T_derivative_phase n j)
  change ((hT n).derivative.eval (hNode n j)*Real.sin (hAngle n j))^2=(hN n*(-1:ℝ)^j.val)^2 at h
  rw [mul_pow,mul_pow,←pow_mul,show j.val*2=2*j.val by omega,pow_mul] at h
  norm_num at h
  have hsin:Real.sin (hAngle n j)^2=1-(hNode n j)^2:=by rw [h_node_cos];nlinarith [Real.sin_sq_add_cos_sq (hAngle n j)]
  rw [hsin] at h
  have hx:=h_node_inner n j
  exact (eq_div_iff (show 1-(hNode n j)^2≠0 by nlinarith [hx.1,hx.2,mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0<1+hNode n j)])).mpr h

theorem h_T_ode (n:ℕ) (x:ℝ):
    (1-x^2)*(hT n).derivative.derivative.eval x-x*(hT n).derivative.eval x+hN n^2*(hT n).eval x=0:=by
  have h:=one_sub_X_sq_mul_iterate_derivative_T_eval (R:=ℝ) ((n+1:ℕ):ℤ) 0 x
  simp [Function.iterate_succ_apply',Function.iterate_zero] at h
  unfold hT hN
  push_cast at h ⊢
  linarith

def hQuot (n:ℕ) (j:Fin (n+1)):ℝ[X]:=
  Polynomial.C ((2:ℝ)^n)*Lagrange.nodal (Finset.univ.erase j) (hNode n)

theorem h_T_factor (n:ℕ) (j:Fin (n+1)):
    hT n=(X-Polynomial.C (hNode n j))*hQuot n j:=by
  unfold hT hQuot hNode
  rw [chebRoot_T_eq_nodal,Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j)]
  ring

theorem h_quot_degree (n:ℕ) (j:Fin (n+1)):(hQuot n j).natDegree=n:=by
  unfold hQuot
  rw [natDegree_C_mul (by positivity),Lagrange.natDegree_nodal,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
  omega

theorem h_quot_eval_node (n:ℕ) (j:Fin (n+1)):
    (hQuot n j).eval (hNode n j)=(hT n).derivative.eval (hNode n j):=by
  have h:=congrArg (fun p:ℝ[X]=>p.derivative.eval (hNode n j)) (h_T_factor n j)
  simpa [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_mul,eval_sub,eval_X,eval_C] using h.symm

theorem h_quot_second (n:ℕ) (j:Fin (n+1)):
    2*(hQuot n j).derivative.eval (hNode n j)=(hT n).derivative.derivative.eval (hNode n j):=by
  have h:=congrArg (fun p:ℝ[X]=>p.derivative.derivative.eval (hNode n j)) (h_T_factor n j)
  simp [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_mul,eval_sub,eval_X,eval_C] at h
  linarith

def hEll (n:ℕ) (j:Fin (n+1)):ℝ[X]:=Polynomial.C (((hT n).derivative.eval (hNode n j))⁻¹)*hQuot n j

theorem h_ell_degree (n:ℕ) (j:Fin (n+1)):(hEll n j).natDegree=n:=by
  unfold hEll
  rw [natDegree_C_mul (inv_ne_zero (h_T_derivative_ne n j)),h_quot_degree]

theorem h_ell_at (n:ℕ) (j i:Fin (n+1)):
    (hEll n j).eval (hNode n i)=if i=j then 1 else 0:=by
  by_cases hi:i=j
  · subst i
    rw [if_pos rfl,hEll,eval_mul,eval_C,h_quot_eval_node,inv_mul_cancel₀ (h_T_derivative_ne n j)]
  · rw [if_neg hi,hEll,eval_mul,eval_C]
    have h:=congrArg (fun p:ℝ[X]=>p.eval (hNode n i)) (h_T_factor n j)
    simp only [h_T_zero,eval_mul,eval_sub,eval_X,eval_C] at h
    have hz:(hQuot n j).eval (hNode n i)=0:= (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (fun h=>hi (h_node_inj n h)))
    rw [hz,mul_zero]

theorem h_ell_formula (n:ℕ) (j:Fin (n+1)) (x:ℝ) (hx:x≠hNode n j):
    (hEll n j).eval x=(hT n).eval x/((hT n).derivative.eval (hNode n j)*(x-hNode n j)):=by
  have h:=congrArg (fun p:ℝ[X]=>p.eval x) (h_T_factor n j)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at h
  rw [h,hEll,eval_mul,eval_C]
  field_simp [h_T_derivative_ne n j,sub_ne_zero.mpr hx]

theorem h_ell_derivative (n:ℕ) (j:Fin (n+1)):
    2*(hEll n j).derivative.eval (hNode n j)=hNode n j/(1-(hNode n j)^2):=by
  have hD:=h_T_derivative_ne n j
  have hODE:=h_T_ode n (hNode n j)
  rw [h_T_zero,mul_zero,add_zero] at hODE
  have hS:=h_quot_second n j
  unfold hEll
  rw [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
  have hI:=h_node_inner n j
  have hpos:0<1-(hNode n j)^2:=by nlinarith [mul_pos (sub_pos.mpr hI.2) (by linarith [hI.1] : 0<1+hNode n j)]
  apply (eq_div_iff hpos.ne').mpr
  field_simp [hD]
  nlinarith [congrArg (fun t:ℝ=>t*(1-(hNode n j)^2)) hS]

def hWeight (n:ℕ) (j:Fin (n+1)):ℝ[X]:=
  ((1:ℝ[X])-Polynomial.C (2*(hEll n j).derivative.eval (hNode n j))*(X-Polynomial.C (hNode n j)))*(hEll n j)^2

theorem h_weight_degree (n:ℕ) (j:Fin (n+1)):(hWeight n j).natDegree≤2*n+1:=by
  unfold hWeight
  apply natDegree_mul_le.trans
  have hL:((1:ℝ[X])-Polynomial.C (2*(hEll n j).derivative.eval (hNode n j))*(X-Polynomial.C (hNode n j))).natDegree≤1:=by
    have h : (Polynomial.C (2*(hEll n j).derivative.eval (hNode n j))*(X-Polynomial.C (hNode n j))).natDegree≤1 := (natDegree_C_mul_le _ _).trans (by simp)
    simpa using natDegree_sub_le_of_le (show (1:ℝ[X]).natDegree≤1 by simp) h
  rw [natDegree_pow,h_ell_degree]
  omega

theorem h_weight_at (n:ℕ) (j i:Fin (n+1)):
    (hWeight n j).eval (hNode n i)=if i=j then 1 else 0:=by
  by_cases hi:i=j
  · subst i
    simp [hWeight,h_ell_at]
  · simp [hWeight,h_ell_at,hi]

theorem h_weight_derivative_zero (n:ℕ) (j i:Fin (n+1)):
    (hWeight n j).derivative.eval (hNode n i)=0:=by
  unfold hWeight
  rw [derivative_mul,derivative_sub,derivative_one,zero_sub,derivative_mul,derivative_C,zero_mul,zero_add,derivative_sub,derivative_X,derivative_C,sub_zero, mul_one,derivative_pow]
  simp only [eval_add,eval_mul,eval_neg,eval_sub,eval_C,eval_X,eval_one,eval_pow,h_ell_at]
  by_cases hi:i=j
  · subst i
    simp
  · simp [hi]

theorem h_weight_explicit (n:ℕ) (j:Fin (n+1)) (x:ℝ):
    (hWeight n j).eval x=(1-x*hNode n j)/(hN n)^2*((hQuot n j).eval x)^2:=by
  have hD:=h_T_derivative_ne n j
  have hDs:=h_T_derivative_square n j
  have hx:=h_node_inner n j
  have hpos:0<1-(hNode n j)^2:=by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0<1+hNode n j)]
  unfold hWeight
  simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X,eval_pow]
  rw [h_ell_derivative,hEll,eval_mul,eval_C,mul_pow,inv_pow,hDs,inv_div]
  field_simp [(h_N_pos n).ne',hpos.ne']
  ring

theorem h_weight_quotient (n:ℕ) (j:Fin (n+1)) (x:ℝ) (hx:x≠hNode n j):
    (hWeight n j).eval x=(1-x*hNode n j)/(hN n)^2*((hT n).eval x/(x-hNode n j))^2:=by
  have h:=congrArg (fun p:ℝ[X]=>p.eval x) (h_T_factor n j)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at h
  rw [h_weight_explicit,h]
  field_simp [sub_ne_zero.mpr hx]

theorem h_weight_nonneg (n:ℕ) (j:Fin (n+1)) (x:ℝ) (hx:x∈HInterval):
    0≤(hWeight n j).eval x:=by
  rw [h_weight_explicit]
  have hv:=h_node_inner n j
  have hxx:|x*hNode n j|≤1:=by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.mpr hx) (abs_nonneg (hNode n j)) (abs_le.mpr ⟨hv.1.le,hv.2.le⟩)
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans hxx)) (sq_nonneg _)) (sq_nonneg _)

set_option maxHeartbeats 500000 in
theorem h_unique (n:ℕ) (p q:ℝ[X]) (hp:p.natDegree≤2*n+1) (hq:q.natDegree≤2*n+1)
    (he:∀ j:Fin (n+1),p.eval (hNode n j)=q.eval (hNode n j) ∧
      p.derivative.eval (hNode n j)=q.derivative.eval (hNode n j)):p=q:=by
  classical
  by_contra hne
  let r:=p-q
  have hr:r≠0:=sub_ne_zero.mpr hne
  have hrd:r.natDegree≤2*n+1:=by
    simpa [r] using natDegree_sub_le_of_le hp hq
  have hd(j:Fin (n+1)):(X-Polynomial.C (hNode n j))^2∣r:=by
    have hm:1<r.rootMultiplicity (hNode n j):=by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hr
      intro k hk
      have hh:k=0∨k=1:=by omega
      rcases hh with rfl|rfl
      · simp only [Function.iterate_zero,Function.id_def,IsRoot,r,eval_sub,(he j).1,sub_self]
      · simp only [Function.iterate_one,IsRoot,r,derivative_sub,eval_sub,(he j).2,sub_self]
    have hpow : (X-Polynomial.C (hNode n j))^2 ∣ (X-Polynomial.C (hNode n j))^(r.rootMultiplicity (hNode n j)):=pow_dvd_pow _ (by omega)
    exact hpow.trans (pow_rootMultiplicity_dvd _ _)
  have hcop:Pairwise (fun i j:Fin (n+1)=>IsCoprime ((X-Polynomial.C (hNode n i))^2) ((X-Polynomial.C (hNode n j))^2)):=by
    intro i j hij
    have hc:IsCoprime (X-Polynomial.C (hNode n i)) (X-Polynomial.C (hNode n j)):=
      isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr (fun h=>hij (h_node_inj n h))).isUnit)
    exact hc.pow_left.pow_right
  have hdvd:(∏ j:Fin (n+1),(X-Polynomial.C (hNode n j))^2)∣r:=Fintype.prod_dvd_of_coprime hcop hd
  have hprod:(∏ j:Fin (n+1),(X-Polynomial.C (hNode n j))^2)=(Lagrange.nodal Finset.univ (hNode n))^2:=by
    rw [Lagrange.nodal,Finset.prod_pow]
  rw [hprod] at hdvd
  have hdegree:=natDegree_le_of_dvd hdvd hr
  rw [natDegree_pow,Lagrange.natDegree_nodal,Finset.card_univ,Fintype.card_fin] at hdegree
  omega

def hInterp (n:ℕ) (y:Fin (n+1)→ℝ):ℝ[X]:=∑ j,Polynomial.C (y j)*hWeight n j

theorem h_interp_degree (n:ℕ) (y:Fin (n+1)→ℝ):(hInterp n y).natDegree≤2*n+1:=by
  unfold hInterp
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j _
  exact (natDegree_C_mul_le _ _).trans (h_weight_degree n j)

theorem h_interp_conditions (n:ℕ) (y:Fin (n+1)→ℝ) (j:Fin (n+1)):
    (hInterp n y).eval (hNode n j)=y j ∧ (hInterp n y).derivative.eval (hNode n j)=0:=by
  classical
  constructor
  · unfold hInterp
    simp only [eval_finset_sum,eval_mul,eval_C,h_weight_at]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [Ne.symm hi]
    · simp
  · simp only [hInterp,derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,eval_finset_sum,eval_mul,eval_C,h_weight_derivative_zero,mul_zero,Finset.sum_const_zero]

theorem h_weight_partition (n:ℕ):∑ j:Fin (n+1),hWeight n j=1:=by
  have h:hInterp n (fun _=>1)=1:=h_unique n _ _ (h_interp_degree n _) (by simp)
    (fun j=>by simpa using h_interp_conditions n (fun _=>1) j)
  simpa [hInterp] using h

theorem h_weight_sum (n:ℕ) (x:ℝ):∑ j:Fin (n+1),(hWeight n j).eval x=1:=by
  have h:=congrArg (fun p:ℝ[X]=>p.eval x) (h_weight_partition n)
  simpa only [eval_finset_sum,eval_one] using h


def hNodeI (n:ℕ) (j:Fin (n+1)):HInterval:=⟨hNode n j,(h_node_inner n j).1.le,(h_node_inner n j).2.le⟩

def hContinuous (n:ℕ) (f:HFun):HFun:=
  ⟨fun x=>(hInterp n (fun j=>f (hNodeI n j))).eval x.val,
    (hInterp n (fun j=>f (hNodeI n j))).continuous.comp continuous_subtype_val⟩

theorem h_continuous_eval (n:ℕ) (f:HFun) (x:HInterval):
    hContinuous n f x=∑ j:Fin (n+1),(hWeight n j).eval x.val*f (hNodeI n j):=by
  simp only [hContinuous,coe_mk,hInterp,eval_finset_sum,eval_mul,eval_C,mul_comm]

theorem h_convex_hull (n:ℕ) (f:HFun) (x:HInterval) (lo hi:ℝ)
    (h:∀ j:Fin (n+1),lo≤f (hNodeI n j)∧f (hNodeI n j)≤hi):
    lo≤hContinuous n f x ∧ hContinuous n f x≤hi:=by
  rw [h_continuous_eval]
  have hW:=h_weight_sum n x.val
  constructor
  · calc
      lo=∑ j:Fin (n+1),(hWeight n j).eval x.val*lo:=by rw [←Finset.sum_mul,hW,one_mul]
      _≤_:=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (h j).1 (h_weight_nonneg n j x.val x.property))
  · calc
      _≤∑ j:Fin (n+1),(hWeight n j).eval x.val*hi:=
        Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (h j).2 (h_weight_nonneg n j x.val x.property))
      _=hi:=by rw [←Finset.sum_mul,hW,one_mul]

theorem h_continuous_norm (n:ℕ) (f:HFun):‖hContinuous n f‖≤‖f‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have h:=h_convex_hull n f x (-‖f‖) ‖f‖ (fun j=>abs_le.mp (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (hNodeI n j)))
  simpa only [Real.norm_eq_abs] using abs_le.mpr h

def hOperator (n:ℕ):HFun→L[ℝ] HFun:=
  LinearMap.mkContinuous
    { toFun:=hContinuous n
      map_add':=by
        intro f g;ext x
        change hContinuous n (f+g) x=hContinuous n f x+hContinuous n g x
        rw [h_continuous_eval,h_continuous_eval,h_continuous_eval,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro j _;simp [mul_add]
      map_smul':=by
        intro c f;ext x
        change hContinuous n (c • f) x=c*hContinuous n f x
        rw [h_continuous_eval,h_continuous_eval]
        simp only [ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl;intro j _;ring }
      1 (fun f=>by simpa using h_continuous_norm n f)

/-- Math Workspace anchor: h-2d9c4882bc83aeaf
对任意正整数 N（代码 n+1）和真实 Chebyshev 根，存在唯一次数≤2N−1多项式满足输入值与节点导数为零。实际 Lagrange/Hermite–Fejér 多项式及权重公式、正性、和为1、凸包稳定性及真实连续线性算子范数=1。 -/
theorem h_operator_norm (n:ℕ):‖hOperator n‖=1:=by
  letI : Nonempty HInterval := ⟨⟨0, by norm_num⟩⟩
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simpa [hOperator] using h_continuous_norm n f
  · have h1:hOperator n (1:HFun)=1:=by
      ext x
      change hContinuous n (1:HFun) x=1
      rw [h_continuous_eval]
      simpa using h_weight_sum n x.val
    have h:=ContinuousLinearMap.le_opNorm (hOperator n) (1:HFun)
    simpa [h1] using h

theorem h_node_reflection (n:ℕ) (j:Fin (n+1)):
    hNode n j.rev= -hNode n j:=by
  rw [h_node_cos,h_node_cos]
  have he:hAngle n j.rev=Real.pi-hAngle n j:=by
    unfold hAngle chebRootAngle
    have hrev:(j.rev.val:ℝ)=(n:ℝ)-j.val:=by
      rw [Fin.val_rev,show n+1-(j.val+1)=n-j.val by omega,Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)]
    rw [hrev]
    field_simp
    ring
  rw [he,Real.cos_pi_sub]

theorem h_nodes_sum (n:ℕ):∑ j:Fin (n+1),hNode n j=0:=by
  have he:(∑ j:Fin (n+1),hNode n j.rev)=∑ j,hNode n j:=
    Equiv.sum_comp Fin.revPerm (hNode n)
  simp_rw [h_node_reflection,Finset.sum_neg_distrib] at he
  linarith

theorem h_weight_times_sq (n:ℕ) (j:Fin (n+1)) (x:ℝ):
    (hWeight n j).eval x*(hNode n j-x)^2=(1-x*hNode n j)/(hN n)^2*((hT n).eval x)^2:=by
  have h:=congrArg (fun p:ℝ[X]=>p.eval x) (h_T_factor n j)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at h
  rw [h_weight_explicit,h]
  ring

theorem h_second_moment (n:ℕ) (x:ℝ):
    ∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x)^2=((hT n).eval x)^2/hN n:=by
  simp_rw [h_weight_times_sq]
  rw [←Finset.sum_mul,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,←Finset.mul_sum,
    h_nodes_sum,mul_zero,sub_zero,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  unfold hN
  push_cast
  field_simp

theorem h_far_mass (n:ℕ) (x:ℝ) (hx:x∈HInterval) (d:ℝ) (hd:0<d):
    ∑ j∈Finset.univ.filter (fun j:Fin (n+1)=>d≤ |hNode n j-x|),(hWeight n j).eval x≤
      1/(hN n*d^2):=by
  have hN0:=h_N_pos n
  have he:∑ j∈Finset.univ.filter (fun j:Fin (n+1)=>d≤ |hNode n j-x|),(hWeight n j).eval x*d^2
      ≤∑ j:Fin (n+1),(hWeight n j).eval x*(hNode n j-x)^2:=by
    calc
      _≤∑ j∈Finset.univ.filter (fun j:Fin (n+1)=>d≤ |hNode n j-x|),(hWeight n j).eval x*(hNode n j-x)^2:=by
        apply Finset.sum_le_sum
        intro j hj
        have h:= (Finset.mem_filter.mp hj).2
        exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (hNode n j-x),sq_abs (hNode n j-x)]) (h_weight_nonneg n j x hx)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>mul_nonneg (h_weight_nonneg n j x hx) (sq_nonneg _))
  rw [←Finset.sum_mul,h_second_moment] at he
  apply (le_div_iff₀ (mul_pos hN0 (sq_pos_of_pos hd))).mpr
  have h1:= (le_div_iff₀ hN0).mp he
  have hTb:=h_T_bound n x hx
  have hs:((hT n).eval x)^2≤1:=by nlinarith [sq_abs ((hT n).eval x),abs_nonneg ((hT n).eval x)]
  convert h1.trans hs using 1;ring

def hMod (f:HFun) (d:ℝ):ℝ:=sSup {v:ℝ|∃ x y:HInterval,dist x y≤d ∧ v=‖f x-f y‖}

theorem h_mod_bdd (f:HFun) (d:ℝ):BddAbove {v:ℝ|∃ x y:HInterval,dist x y≤d ∧ v=‖f x-f y‖}:=by
  refine ⟨2*‖f‖,?_⟩
  rintro v ⟨x,y,_,rfl⟩
  exact (norm_sub_le _ _).trans (by linarith [ContinuousMap.norm_coe_le_norm f x,ContinuousMap.norm_coe_le_norm f y])

theorem h_mod_bound (f:HFun) (d:ℝ) (x y:HInterval) (h:dist x y≤d):‖f x-f y‖≤hMod f d:=
  le_csSup (h_mod_bdd f d) ⟨x,y,h,rfl⟩

theorem h_mod_small (f:HFun) (ε:ℝ) (hε:0<ε):
    ∃ d>0,hMod f d≤ε:=by
  have hu:UniformContinuous f:=CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,h⟩:=Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ/2,by positivity,?_⟩
  apply csSup_le
  · let x:HInterval:=⟨0,by norm_num⟩
    exact ⟨‖f x-f x‖,x,x,by simpa using (half_pos hδ).le,rfl⟩
  · rintro _ ⟨x,y,hxy,rfl⟩
    rw [←dist_eq_norm]
    exact (h (hxy.trans_lt (by linarith))).le

theorem h_error_pointwise (n:ℕ) (f:HFun) (x:HInterval):
    ‖hContinuous n f x-f x‖≤∑ j:Fin (n+1),(hWeight n j).eval x.val*‖f (hNodeI n j)-f x‖:=by
  rw [h_continuous_eval]
  have he:(∑ j:Fin (n+1),(hWeight n j).eval x.val*f x)=f x:=by rw [←Finset.sum_mul,h_weight_sum,one_mul]
  conv_lhs => rw [←he,←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  exact (norm_sum_le _ _).trans (by
    apply Finset.sum_le_sum;intro j _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h_weight_nonneg n j x.val x.property)])

theorem h_mod_error (n:ℕ) (f:HFun) (d:ℝ) (hd:0<d):
    ‖hContinuous n f-f‖≤hMod f d+2*‖f‖/(hN n*d^2):=by
  have hmod0:0≤hMod f d:=by
    let y:HInterval:=⟨0,by norm_num⟩
    have h:=h_mod_bound f d y y (by simp [hd.le])
    simpa using h
  apply (ContinuousMap.norm_le _ (add_nonneg hmod0 (div_nonneg (by positivity) (mul_nonneg (h_N_pos n).le (sq_nonneg _))))).mpr
  intro x
  change ‖hContinuous n f x-f x‖≤_
  apply (h_error_pointwise n f x).trans
  let w(j:Fin (n+1)):= (hWeight n j).eval x.val
  let A:=Finset.univ.filter (fun j:Fin (n+1)=>d≤ |hNode n j-x.val|)
  have hW (j:Fin (n+1)):0≤w j:=h_weight_nonneg n j x.val x.property
  have hnear:∑ j∈Finset.univ\A,w j*‖f (hNodeI n j)-f x‖≤hMod f d:=by
    calc
      _≤∑ j∈Finset.univ\A,w j*hMod f d:=by
        apply Finset.sum_le_sum
        intro j hj
        have hh:|hNode n j-x.val|<d:=by
          apply lt_of_not_ge
          intro hc
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
        exact mul_le_mul_of_nonneg_left (h_mod_bound f d _ _ hh.le) (hW j)
      _≤∑ j:Fin (n+1),w j*hMod f d:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun j _ _=>mul_nonneg (hW j) hmod0)
      _=_:=by rw [←Finset.sum_mul,show (∑ j:Fin (n+1),w j)=1 from h_weight_sum n x.val,one_mul]
  have hfar:∑ j∈A,w j*‖f (hNodeI n j)-f x‖≤2*‖f‖/(hN n*d^2):=by
    calc
      _≤∑ j∈A,w j*(2*‖f‖):=by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [ContinuousMap.norm_coe_le_norm f (hNodeI n j),ContinuousMap.norm_coe_le_norm f x])) (hW j)
      _≤_:=by
        rw [←Finset.sum_mul,div_eq_mul_inv,mul_comm (2*‖f‖)]
        exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using h_far_mass n x.val x.property d hd) (by positivity)
  rw [←Finset.sum_sdiff (Finset.subset_univ A)]
  exact add_le_add hnear hfar

/-- Math Workspace anchor: h-948e10d702f3f50b
真实权重二次距离和=T_N(x)^2/N，远距离权重质量≤1/(Nd²)；真实连续性模误差界及 H_Nf 在 C[-1,1] 中一致趋 f。 -/
theorem h_uniform_convergence (f:HFun):Tendsto (fun n:ℕ=>hContinuous n f) atTop (𝓝 f):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨d,hd,hmod⟩:=h_mod_small f (ε/2) (by positivity)
  have hNtend:Tendsto hN atTop atTop:=by
    unfold hN
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hh:Tendsto (fun n=>2*‖f‖/(hN n*d^2)) atTop (𝓝 0):=by
    have he: Tendsto (fun n=> (hN n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hNtend
    convert he.const_mul (2*‖f‖/d^2) using 1 <;> simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  obtain ⟨N,hB⟩:=eventually_atTop.mp ((tendsto_order.1 hh).2 (ε/2) (by positivity))
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_eq_norm]
  have hb:=h_mod_error n f d hd
  linarith [hB n hn]

section Angular

theorem h_angular_ratio (θ φ:ℝ) (hθ:θ∈Icc 0 Real.pi) (hφ:φ∈Ioo 0 Real.pi)
    (hne:θ≠φ):
    (1-Real.cos θ*Real.cos φ)/|Real.cos θ-Real.cos φ|≤Real.pi/|θ-φ|:=by
  let A:=Real.sin ((θ+φ)/2)
  let B:=|Real.sin ((θ-φ)/2)|
  have hA:0<A:=Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1,hφ.1]) (by linarith [hθ.2,hφ.2])
  have hd:0< |θ-φ|:=abs_pos.mpr (sub_ne_zero.mpr hne)
  have hδ:|(θ-φ)/2|≤Real.pi/2:=by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
    exact abs_le.mpr ⟨by linarith [hθ.1,hφ.2],by linarith [hθ.2,hφ.1]⟩
  have hsin:=Real.mul_abs_le_abs_sin hδ
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsin
  have hLB:|θ-φ|/Real.pi≤B:=by unfold B;convert hsin using 1;ring
  have hB:0<B:=(div_pos hd Real.pi_pos).trans_le hLB
  have hA2:A^2=(1-Real.cos (θ+φ))/2:=by
    unfold A
    have h:=Real.cos_two_mul_eq_one_sub (x:=(θ+φ)/2)
    rw [show 2*((θ+φ)/2)=θ+φ by ring] at h
    linarith
  have hB2:B^2=(1-Real.cos (θ-φ))/2:=by
    unfold B
    rw [sq_abs]
    have h:=Real.cos_two_mul_eq_one_sub (x:=(θ-φ)/2)
    rw [show 2*((θ-φ)/2)=θ-φ by ring] at h
    linarith
  have hsum:A^2+B^2=1-Real.cos θ*Real.cos φ:=by rw [hA2,hB2,Real.cos_add,Real.cos_sub];ring
  have hdiff:A^2-B^2=Real.sin θ*Real.sin φ:=by rw [hA2,hB2,Real.cos_add,Real.cos_sub];ring
  have hAB:B≤A:=by
    have hf:=mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le
    apply (sq_le_sq₀ hB.le hA.le).mp
    linarith
  have he:|Real.cos θ-Real.cos φ|=2*A*B:=by
    rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hA]
  rw [←hsum,he]
  calc
    _≤1/B:=by
      apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hA) hB) hB).mpr
      have h₁:B^2≤A^2:=(sq_le_sq₀ hB.le hA.le).mpr hAB
      have hA1:A≤1:=Real.sin_le_one _
      have h₂:A^2≤A:=by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hA1)]
      nlinarith [mul_le_mul_of_nonneg_right (show A^2+B^2≤2*A by linarith) hB.le]
    _≤_:=by
      apply (div_le_div_iff₀ hB hd).mpr
      have hh:|θ-φ|≤Real.pi*B:=by simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp hLB
      simpa [mul_comm] using hh

theorem h_abs_term_angle (n:ℕ) (θ:ℝ) (hθ:θ∈Icc 0 Real.pi) (j:Fin (n+1))
    (hne:Real.cos θ≠hNode n j):
    (hWeight n j).eval (Real.cos θ)*|hNode n j-Real.cos θ|≤
      Real.pi*Real.cos (hN n*θ)^2/((hN n)^2*|θ-hAngle n j|):=by
  have hδ:θ≠hAngle n j:=fun h=>hne (by rw [h,h_node_cos])
  have hD:0< |Real.cos θ-hNode n j|:=abs_pos.mpr (sub_ne_zero.mpr hne)
  have h:=h_angular_ratio θ (hAngle n j) hθ (h_angle_bounds n j) hδ
  rw [←h_node_cos] at h
  rw [h_weight_quotient n j _ hne,h_T_cos,abs_sub_comm]
  have hEq:(1-Real.cos θ*hNode n j)/(hN n)^2*(Real.cos (hN n*θ)/(Real.cos θ-hNode n j))^2*|Real.cos θ-hNode n j|=
      Real.cos (hN n*θ)^2/(hN n)^2*((1-Real.cos θ*hNode n j)/|Real.cos θ-hNode n j|):=by
    rw [div_pow,←sq_abs (Real.cos θ-hNode n j)]
    field_simp [hD.ne',(h_N_pos n).ne']
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left h (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

theorem h_nearest_grid (n:ℕ) (x:ℝ) (hx:0≤x) (hxN:x≤hN n):
    ∃ m:Fin (n+1),|x-((m.val:ℝ)+1/2)|≤1/2:=by
  let m:=min ⌊x⌋₊ n
  have hm:m≤n:=min_le_right _ _
  refine ⟨⟨m,by omega⟩,?_⟩
  change |x-((m:ℝ)+1/2)|≤1/2
  apply abs_le.mpr
  have hfloor:=Nat.floor_le hx
  have hfloor2:=Nat.lt_floor_add_one x
  unfold hN at hxN
  rcases le_total ⌊x⌋₊ n with h|h
  · dsimp [m];rw [min_eq_left h]
    constructor <;> linarith
  · dsimp [m];rw [min_eq_right h]
    have h':(n:ℝ)≤(⌊x⌋₊:ℝ):=by exact_mod_cast h
    constructor <;> linarith

theorem h_scaled_distance (n:ℕ) (θ:ℝ) (j:Fin (n+1)):
    hN n*|θ-hAngle n j|=Real.pi*|θ*hN n/Real.pi-((j.val:ℝ)+1/2)|:=by
  calc
    _=|hN n*(θ-hAngle n j)|:=by rw [abs_mul,abs_of_pos (h_N_pos n)]
    _=|Real.pi*(θ*hN n/Real.pi-((j.val:ℝ)+1/2))|:=by
      congr 1
      unfold hN hAngle chebRootAngle
      field_simp [Real.pi_ne_zero]
    _=_:=by rw [abs_mul,abs_of_pos Real.pi_pos]

def hHalfH (m:ℕ):ℝ:=∑ k∈Finset.range m,((k:ℝ)+1/2)⁻¹

def hOff (m j:ℕ):ℝ:=if j=m then 0 else (|(j:ℝ)-(m:ℝ)|-1/2)⁻¹

theorem h_halfH_nonneg (m:ℕ):0≤hHalfH m:=Finset.sum_nonneg (fun _ _=>by positivity)

theorem h_halfH_mono {m n:ℕ} (h:m≤n):hHalfH m≤hHalfH n:=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _=>by positivity)

theorem h_off_sum (m n:ℕ) (hm:m≤n):
    ∑ j∈Finset.range (n+1),hOff m j=hHalfH m+hHalfH (n-m):=by
  rw [show n+1=m+(n-m+1) by omega,Finset.sum_range_add]
  have h₁:∑ j∈Finset.range m,hOff m j=hHalfH m:=by
    rw [hHalfH,←Finset.sum_range_reflect (fun k:ℕ=>((k:ℝ)+1/2)⁻¹) m]
    apply Finset.sum_congr rfl
    intro j hj
    have hh:=Finset.mem_range.mp hj
    unfold hOff
    rw [if_neg (ne_of_lt hh),abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hh.le)),Nat.cast_sub (by omega : j≤m-1),Nat.cast_sub (by omega : 1≤m)]
    push_cast
    ring
  have h₂:∑ j∈Finset.range (n-m+1),hOff m (m+j)=hHalfH (n-m):=by
    rw [Finset.sum_range_succ']
    change (∑ j∈Finset.range (n-m),hOff m (m+(j+1)))+hOff m m=_
    rw [show hOff m m=0 by simp [hOff],add_zero]
    apply Finset.sum_congr rfl
    intro j _
    unfold hOff
    rw [if_neg (by omega),abs_of_nonneg (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])]
    push_cast;ring
  rw [h₁,h₂]

theorem h_first_moment_bound (n:ℕ) (x:ℝ) (hx:x∈HInterval):
    ∑ j:Fin (n+1),(hWeight n j).eval x*|hNode n j-x|≤
      Real.pi^2/(2*hN n)+2/hN n*hHalfH n:=by
  by_cases hnode:∃ j:Fin (n+1),x=hNode n j
  · obtain ⟨i,rfl⟩:=hnode
    have he:∑ j:Fin (n+1),(hWeight n j).eval (hNode n i)*|hNode n j-hNode n i|=0:=by
      apply Finset.sum_eq_zero
      intro j _
      rw [h_weight_at]
      by_cases h:i=j
      · subst j; simp
      · simp [h]
    rw [he]
    exact add_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (h_N_pos n).le)) (mul_nonneg (div_nonneg (by norm_num) (h_N_pos n).le) (h_halfH_nonneg n))
  let θ:=Real.arccos x
  have hθ:θ∈Icc 0 Real.pi:=⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hcos:Real.cos θ=x:=Real.cos_arccos hx.1 hx.2
  obtain ⟨m,hm⟩:=h_nearest_grid n (θ*hN n/Real.pi) (div_nonneg (mul_nonneg hθ.1 (h_N_pos n).le) Real.pi_pos.le) (by apply (div_le_iff₀ Real.pi_pos).mpr; nlinarith [mul_le_mul_of_nonneg_right hθ.2 (h_N_pos n).le])
  let D(j:Fin (n+1)):=|θ-hAngle n j|
  have hD(j:Fin (n+1)):0<D j:=by
    apply abs_pos.mpr
    intro h
    have hh:=sub_eq_zero.mp h
    exact hnode ⟨j,hcos.symm.trans (by rw [hh,h_node_cos])⟩
  have hmD:D m≤Real.pi/(2*hN n):=by
    have he:=h_scaled_distance n θ m
    apply (le_div_iff₀ (mul_pos (by norm_num) (h_N_pos n))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]
  have hNear:(hWeight n m).eval x*|hNode n m-x|≤Real.pi^2/(2*hN n):=by
    have hh:=h_abs_term_angle n θ hθ m (fun h=>hnode ⟨m,hcos.symm.trans h⟩)
    rw [hcos] at hh
    have hL:=Real.abs_cos_sub_cos_le (hN n*θ) (hN n*hAngle n m)
    rw [h_cos_zero,sub_zero,←mul_sub,abs_mul,abs_of_pos (h_N_pos n)] at hL
    have hSq:Real.cos (hN n*θ)^2≤(hN n*D m)^2:=by
      nlinarith [sq_abs (Real.cos (hN n*θ)),abs_nonneg (Real.cos (hN n*θ))]
    refine hh.trans ?_
    calc
      _≤Real.pi*(hN n*D m)^2/((hN n)^2*D m):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq Real.pi_pos.le) (by positivity)
      _=Real.pi*D m:=by field_simp [(h_N_pos n).ne',(hD m).ne']
      _≤_:=by convert mul_le_mul_of_nonneg_left hmD Real.pi_pos.le using 1;ring
  have hFar(j:Fin (n+1))(hj:j≠m):
      (hWeight n j).eval x*|hNode n j-x|≤(hN n)⁻¹*hOff m.val j.val:=by
    have hdist:1≤ |(j.val:ℝ)-(m.val:ℝ)|:=by
      rcases lt_or_gt_of_ne (show j.val≠m.val from fun h=>hj (Fin.ext h)) with hl|hr
      · have hR:(j.val:ℝ)+1≤m.val:=by exact_mod_cast (Nat.succ_le_of_lt hl)
        rw [abs_of_nonpos (by linarith)];linarith
      · have hR:(m.val:ℝ)+1≤j.val:=by exact_mod_cast (Nat.succ_le_of_lt hr)
        rw [abs_of_nonneg (by linarith)];linarith
    have htriangle:=abs_sub_le ((j.val:ℝ)+1/2) (θ*hN n/Real.pi) ((m.val:ℝ)+1/2)
    rw [show (j.val:ℝ)+1/2-((m.val:ℝ)+1/2)=(j.val:ℝ)-(m.val:ℝ) by ring,
      abs_sub_comm ((j.val:ℝ)+1/2)] at htriangle
    have hl:|(j.val:ℝ)-(m.val:ℝ)|-1/2≤ |θ*hN n/Real.pi-((j.val:ℝ)+1/2)|:=by linarith
    have hf:=h_abs_term_angle n θ hθ j (fun h=>hnode ⟨j,hcos.symm.trans h⟩)
    rw [hcos] at hf
    have hp:0< |(j.val:ℝ)-(m.val:ℝ)|-1/2:=by linarith
    have he:hN n*D j=Real.pi*|θ*hN n/Real.pi-((j.val:ℝ)+1/2)|:=h_scaled_distance n θ j
    have hden:hN n*D j≥Real.pi*(|(j.val:ℝ)-(m.val:ℝ)|-1/2):=by
      rw [he];exact mul_le_mul_of_nonneg_left hl Real.pi_pos.le
    have hSq:Real.cos (hN n*θ)^2≤1:=by nlinarith [Real.cos_le_one (hN n*θ),Real.neg_one_le_cos (hN n*θ)]
    unfold hOff
    rw [if_neg (fun h=>hj (Fin.ext h))]
    refine hf.trans ?_
    calc
      _≤Real.pi/((hN n)^2*D j):=div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hSq Real.pi_pos.le) (by positivity)
      _≤Real.pi/(hN n*(Real.pi*(|(j.val:ℝ)-(m.val:ℝ)|-1/2))):=
        div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos (h_N_pos n) (mul_pos Real.pi_pos hp)) (by nlinarith [mul_le_mul_of_nonneg_left hden (h_N_pos n).le])
      _=_:=by field_simp [(h_N_pos n).ne',Real.pi_ne_zero,hp.ne']
  rw [←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  have hRest:∑ j∈Finset.univ.erase m,(hWeight n j).eval x*|hNode n j-x|≤2/hN n*hHalfH n:=by
    calc
      _≤∑ j∈Finset.univ.erase m,(hN n)⁻¹*hOff m.val j.val:=Finset.sum_le_sum (fun j hj=>hFar j (Finset.mem_erase.mp hj).1)
      _=∑ j:Fin (n+1),(hN n)⁻¹*hOff m.val j.val:=by
        rw [←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        simp [hOff]
      _=(hN n)⁻¹*(hHalfH m.val+hHalfH (n-m.val)):=by
        rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range,h_off_sum m.val n (Nat.lt_succ_iff.mp m.isLt)]
      _≤_:=by
        have hh:hHalfH m.val+hHalfH (n-m.val)≤2*hHalfH n:=by
          linarith [h_halfH_mono (Nat.lt_succ_iff.mp m.isLt),h_halfH_mono (Nat.sub_le n m.val)]
        simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (h_N_pos n).le)
  exact add_le_add hNear hRest

theorem h_halfH_harmonic (m:ℕ): (harmonic m:ℝ)≤hHalfH m ∧ hHalfH m≤2*(harmonic m:ℝ):=by
  have hH:(harmonic m:ℝ)=∑ j∈Finset.range m,((j:ℝ)+1)⁻¹:=by
    unfold harmonic
    push_cast
    rfl
  rw [hH,hHalfH,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    exact inv_anti₀ (by positivity) (by linarith)
  · apply Finset.sum_le_sum
    intro j _
    have h:((j:ℝ)+1/2)⁻¹≤((j:ℝ)+1)⁻¹*2:=by
      rw [←div_eq_inv_mul,←one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    simpa only [mul_comm] using h

theorem h_halfH_log_upper (n:ℕ):hHalfH n≤2*(1+Real.log (hN n)):=by
  obtain ⟨_,h⟩:=h_halfH_harmonic n
  by_cases hn:n=0
  · subst n;simp [hHalfH,hN]
  · have hnR:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have hh:=harmonic_le_one_add_log n
    have hL:=Real.log_le_log hnR (by unfold hN;linarith : (n:ℝ)≤hN n)
    linarith

theorem h_lipschitz_bound (n:ℕ) (f:HFun) (L:ℝ) (hL:0≤L)
    (h:∀ x y:HInterval,‖f x-f y‖≤L*|x.val-y.val|):
    ‖hContinuous n f-f‖≤L*(Real.pi^2/(2*hN n)+2/hN n*hHalfH n):=by
  apply (ContinuousMap.norm_le _ (mul_nonneg hL (add_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (h_N_pos n).le)) (mul_nonneg (div_nonneg (by norm_num) (h_N_pos n).le) (h_halfH_nonneg n))))).mpr
  intro x
  change ‖hContinuous n f x-f x‖≤_
  apply (h_error_pointwise n f x).trans
  calc
    _≤∑ j:Fin (n+1),(hWeight n j).eval x.val*(L*|hNode n j-x.val|):=
      Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (h (hNodeI n j) x) (h_weight_nonneg n j x.val x.property))
    _≤_:=by
      simp_rw [mul_left_comm ((hWeight n _).eval x.val) L]
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h_first_moment_bound n x.val x.property) hL

/-- Math Workspace anchor: h-4a7832c79b69cbce
真实角度 A,B 比值恒等与正弦下界，最近节点与远角度网格计数，给出一次绝对矩≤π²/(2N)+(2/N) Σ_{k=0}^{N−2}(k+1/2)⁻¹ 以及 Lipschitz 一致误差的 (1+log N)/N 精确常数界。 -/
theorem h_lipschitz_log (n:ℕ) (f:HFun) (L:ℝ) (hL:0≤L)
    (h:∀ x y:HInterval,‖f x-f y‖≤L*|x.val-y.val|):
    ‖hContinuous n f-f‖≤L*(Real.pi^2/2+4)*(1+Real.log (hN n))/hN n:=by
  refine (h_lipschitz_bound n f L hL h).trans ?_
  have hN1:1≤hN n:=by unfold hN;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hln:=Real.log_nonneg hN1
  have hh:=mul_le_mul_of_nonneg_left (h_halfH_log_upper n) (by positivity : 0≤2/hN n)
  have hp:Real.pi^2/(2*hN n)≤Real.pi^2/(2*hN n)*(1+Real.log (hN n)):=by nlinarith [mul_nonneg (by positivity : 0≤Real.pi^2/(2*hN n)) hln]
  have he:=mul_le_mul_of_nonneg_left (add_le_add hp hh) hL
  convert he using 1
  ring

end Angular

section Holder
theorem h_holder_moment (n:ℕ) (x:ℝ) (hx:x∈HInterval) (β:ℝ) (hβ:0<β) (hβ':β≤2):
    ∑ j:Fin (n+1),(hWeight n j).eval x*|hNode n j-x|^β≤(((hT n).eval x)^2/hN n)^(β/2):=by
  have h:= (Real.concaveOn_rpow (by positivity : 0≤β/2) (by linarith : β/2≤1)).le_map_sum
    (t:=Finset.univ) (w:=fun j:Fin (n+1)=>(hWeight n j).eval x)
    (p:=fun j:Fin (n+1)=>|hNode n j-x|^2)
    (fun j _=>h_weight_nonneg n j x hx) (h_weight_sum n x) (fun j _=>show 0≤|hNode n j-x|^2 from sq_nonneg _)
  simp only [smul_eq_mul] at h
  simp_rw [←Real.rpow_natCast_mul (abs_nonneg _),show ((2:ℕ):ℝ)*(β/2)=β by ring,sq_abs] at h
  rw [h_second_moment] at h
  exact h

/-- Math Workspace anchor: h-11f3e1429a29c7cd
任意0<β≤2，真实权重 β 次绝对距离和≤(T_N(x)²/N)^{β/2}；0<β≤1 Hölder 数据一致误差≤L N^{-β/2}。 -/
theorem h_holder_error (n:ℕ) (f:HFun) (L β:ℝ) (hL:0≤L) (hβ:0<β) (hβ':β≤1)
    (h:∀ x y:HInterval,‖f x-f y‖≤L*|x.val-y.val|^β):
    ‖hContinuous n f-f‖≤L*(hN n)^(-β/2):=by
  apply (ContinuousMap.norm_le _ (mul_nonneg hL (Real.rpow_nonneg (h_N_pos n).le _))).mpr
  intro x
  change ‖hContinuous n f x-f x‖≤_
  apply (h_error_pointwise n f x).trans
  calc
    _≤∑ j:Fin (n+1),(hWeight n j).eval x.val*(L*|hNode n j-x.val|^β):=
      Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (h (hNodeI n j) x) (h_weight_nonneg n j x.val x.property))
    _≤L*(((hT n).eval x.val)^2/hN n)^(β/2):=by
      simp_rw [mul_left_comm ((hWeight n _).eval x.val) L]
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h_holder_moment n x.val x.property β hβ (by linarith)) hL
    _≤_:=by
      have hTb:=h_T_bound n x.val x.property
      have hT2:((hT n).eval x.val)^2≤1:=by nlinarith [sq_abs ((hT n).eval x.val),abs_nonneg ((hT n).eval x.val)]
      apply mul_le_mul_of_nonneg_left _ hL
      have he:=Real.rpow_le_rpow (div_nonneg (sq_nonneg _) (h_N_pos n).le) (div_le_div_of_nonneg_right hT2 (h_N_pos n).le) (by positivity : 0≤β/2)
      rwa [one_div,Real.inv_rpow (h_N_pos n).le,←Real.rpow_neg (h_N_pos n).le,show -(β/2)= -β/2 by ring] at he
end Holder

section Cusp

def hAbsData (n:ℕ):Fin (n+1)→ℝ:=fun j=>|hNode n j|

def hCusp (n:ℕ):ℝ := (hInterp n (hAbsData n)).eval 0

def hGamma (m k:ℕ):ℝ:=((k:ℝ)+1/2)*Real.pi/hN (2*m+1)

theorem h_gamma_range (m k:ℕ) (hk:k<m+1):0<hGamma m k ∧ hGamma m k<Real.pi/2:=by
  unfold hGamma hN
  constructor
  · positivity
  · have hk':(k:ℝ)≤m:=by exact_mod_cast Nat.lt_succ_iff.mp hk
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [Real.pi_pos]

theorem h_even_T_zero_square (m:ℕ):((hT (2*m+1)).eval 0)^2=1:=by
  rw [←Real.cos_pi_div_two,h_T_cos]
  have he:hN (2*m+1)*(Real.pi/2)=((m+1:ℕ):ℝ)*Real.pi:=by unfold hN;push_cast;ring
  rw [he,Real.cos_nat_mul_pi,←pow_mul,show (m+1)*2=2*(m+1) by omega,pow_mul]
  norm_num

theorem h_even_nodes_pair (m:ℕ) (j:Fin (2*m+2)):
    |hNode (2*m+1) j| =
      if j.val<m+1 then Real.sin (hGamma m (m-j.val)) else Real.sin (hGamma m (j.val-(m+1))):=by
  rw [h_node_cos]
  by_cases hj:j.val<m+1
  · rw [if_pos hj]
    have he:Real.pi/2-hAngle (2*m+1) j=hGamma m (m-j.val):=by
      unfold hAngle chebRootAngle hGamma hN
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp hj)]
      push_cast
      field_simp;ring
    rw [←Real.sin_pi_div_two_sub,he,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (h_gamma_range m _ (by omega)).1 (by linarith [(h_gamma_range m (m-j.val) (by omega)).2,Real.pi_pos]))]
  · rw [if_neg hj]
    have hj':m+1≤j.val:=le_of_not_gt hj
    have he:hAngle (2*m+1) j-Real.pi/2=hGamma m (j.val-(m+1)):=by
      unfold hAngle chebRootAngle hGamma hN
      rw [Nat.cast_sub hj']
      push_cast
      field_simp;ring
    rw [←abs_neg (Real.cos _),←Real.sin_sub_pi_div_two,he,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (h_gamma_range m _ (by omega)).1 (by linarith [(h_gamma_range m (j.val-(m+1)) (by omega)).2,Real.pi_pos]))]

theorem h_even_node_ne (m:ℕ) (j:Fin (2*m+2)):hNode (2*m+1) j≠0:=by
  apply abs_pos.mp
  rw [h_even_nodes_pair]
  split
  · have hγ:=h_gamma_range m (m-j.val) (by omega)
    exact Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2,Real.pi_pos])
  · have hγ:=h_gamma_range m (j.val-(m+1)) (by omega)
    exact Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2,Real.pi_pos])

theorem h_even_cusp_sum (m:ℕ):
    hCusp (2*m+1)=1/(hN (2*m+1))^2*∑ j:Fin (2*m+2),(|hNode (2*m+1) j|)⁻¹:=by
  unfold hCusp hInterp hAbsData
  simp only [eval_finset_sum,eval_mul,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn:=h_even_node_ne m j
  rw [h_weight_quotient _ _ _ (Ne.symm hn),zero_mul,sub_zero,zero_sub,div_pow,h_even_T_zero_square,
    neg_sq,←sq_abs (hNode (2*m+1) j)]
  field_simp [abs_ne_zero.mpr hn,(h_N_pos _).ne']

def hSineSum (m:ℕ):ℝ:=∑ k∈Finset.range (m+1),(Real.sin (hGamma m k))⁻¹

/-- Math Workspace anchor: h-c8fd30235d130fc7
偶数 N=2m 的绝对值插值在0真实等于 (2/N²)Σ_{k=0}^{m−1}1/sin((k+1/2)π/N)，以两条正弦界、半整数调和和及对数尺度双侧估计。 -/
theorem h_even_cusp_exact (m:ℕ):
    hCusp (2*m+1)=2/(hN (2*m+1))^2*hSineSum m:=by
  rw [h_even_cusp_sum]
  simp_rw [h_even_nodes_pair]
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>(if k<m+1 then Real.sin (hGamma m (m-k)) else Real.sin (hGamma m (k-(m+1))))⁻¹) (2*m+2)]
  rw [show 2*m+2=(m+1)+(m+1) by omega,Finset.sum_range_add]
  have hfirst:∑ k∈Finset.range (m+1),(if k<m+1 then Real.sin (hGamma m (m-k)) else Real.sin (hGamma m (k-(m+1))))⁻¹=hSineSum m:=by
    unfold hSineSum
    rw [←Finset.sum_range_reflect (fun k=> (Real.sin (hGamma m k))⁻¹) (m+1)]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  have hsecond:∑ k∈Finset.range (m+1),(if m+1+k<m+1 then Real.sin (hGamma m (m-(m+1+k))) else Real.sin (hGamma m (m+1+k-(m+1))))⁻¹=hSineSum m:=by
    apply Finset.sum_congr rfl
    intro k _
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  rw [hfirst,hsecond]
  ring

theorem h_cusp_harmonic_bound (m:ℕ):
    2/(Real.pi*hN (2*m+1))*hHalfH (m+1)≤hCusp (2*m+1) ∧
    hCusp (2*m+1)≤hHalfH (m+1)/hN (2*m+1):=by
  let N:=hN (2*m+1)
  have hN0:0<N:=h_N_pos _
  have hL (k:ℕ)(hk:k<m+1):N/Real.pi*((k:ℝ)+1/2)⁻¹≤(Real.sin (hGamma m k))⁻¹:=by
    have hγ:=h_gamma_range m k hk
    have hS:Real.sin (hGamma m k)≤hGamma m k:=(le_abs_self _).trans ((Real.abs_sin_le_abs).trans_eq (abs_of_pos hγ.1))
    have hSpos:0<Real.sin (hGamma m k):=Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2,Real.pi_pos])
    have h:=inv_anti₀ hSpos hS
    have he:(hGamma m k)⁻¹=N/Real.pi*((k:ℝ)+1/2)⁻¹:=by unfold hGamma N;field_simp [Real.pi_ne_zero]
    rwa [he] at h
  have hU (k:ℕ)(hk:k<m+1):(Real.sin (hGamma m k))⁻¹≤N/2*((k:ℝ)+1/2)⁻¹:=by
    have hγ:=h_gamma_range m k hk
    have hS:=Real.mul_le_sin hγ.1.le hγ.2.le
    have hh:2*((k:ℝ)+1/2)/N≤Real.sin (hGamma m k):=by
      convert hS using 1
      unfold N hGamma
      field_simp [Real.pi_ne_zero]
    have h:=inv_anti₀ (show 0<2*((k:ℝ)+1/2)/N by positivity) hh
    simpa only [inv_div,mul_inv,inv_inv,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  have hl:N/Real.pi*hHalfH (m+1)≤hSineSum m:=by
    unfold hHalfH hSineSum;rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk=>hL k (Finset.mem_range.mp hk))
  have hu:hSineSum m≤N/2*hHalfH (m+1):=by
    unfold hHalfH hSineSum;rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk=>hU k (Finset.mem_range.mp hk))
  rw [h_even_cusp_exact]
  change _≤2/N^2*hSineSum m ∧ 2/N^2*hSineSum m≤_
  constructor
  · convert mul_le_mul_of_nonneg_left hl (by positivity : 0≤2/N^2) using 1
    unfold N;field_simp [Real.pi_ne_zero]
  · convert mul_le_mul_of_nonneg_left hu (by positivity : 0≤2/N^2) using 1
    unfold N;field_simp

/-- Math Workspace anchor: h-93b159a2288d1a41
真实偶数节点数 N 时，在0评价输入绝对值的插值等于 N⁻²Σ|x_j|⁻¹，且具 (1+log N)/N 正下界；奇数节点数时零本身为插值节点，误差=0。 -/
theorem h_cusp_log (m:ℕ):
    (2/(3*Real.pi))*(1+Real.log (hN (2*m+1)))/hN (2*m+1)≤hCusp (2*m+1) ∧
    hCusp (2*m+1)≤2*(1+Real.log (hN (2*m+1)))/hN (2*m+1):=by
  have hN0:=h_N_pos (2*m+1)
  have hlog:Real.log ((m+2:ℕ):ℝ)≤hHalfH (m+1):=
    (log_add_one_le_harmonic (m+1)).trans (h_halfH_harmonic (m+1)).1
  have hLog2:Real.log (hN (2*m+1))≤2*Real.log ((m+2:ℕ):ℝ):=by
    have he:hN (2*m+1)≤((m+2:ℕ):ℝ)^2:=by unfold hN;push_cast;nlinarith
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hN0 he
  have hH2:2≤hHalfH (m+1):=by
    have h:=Finset.single_le_sum (f:=fun k:ℕ=>((k:ℝ)+1/2)⁻¹) (fun k _=>by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    norm_num at h
    exact h
  have hLower:(1+Real.log (hN (2*m+1)))/3≤hHalfH (m+1):=by linarith
  have hUpper:hHalfH (m+1)≤2*(1+Real.log (hN (2*m+1))):=by
    have hh:=(h_halfH_harmonic (m+1)).2
    have hL:=Real.log_le_log (show 0<((m+1:ℕ):ℝ) by positivity) (by unfold hN;push_cast;linarith : ((m+1:ℕ):ℝ)≤hN (2*m+1))
    linarith [harmonic_le_one_add_log (m+1)]
  obtain ⟨hl,hu⟩:=h_cusp_harmonic_bound m
  constructor
  · refine le_trans ?_ hl
    convert mul_le_mul_of_nonneg_left hLower (by positivity : 0≤2/(Real.pi*hN (2*m+1))) using 1
    ring
  · exact hu.trans (div_le_div_of_nonneg_right hUpper hN0.le)

theorem h_odd_cusp_zero (m:ℕ):hCusp (2*m)=0:=by
  let j:Fin (2*m+1):=⟨m,by omega⟩
  have hangle:hAngle (2*m) j=Real.pi/2:=by
    unfold hAngle chebRootAngle j
    push_cast;field_simp
  have hnode:hNode (2*m) j=0:=by rw [h_node_cos,hangle,Real.cos_pi_div_two]
  have he:=(h_interp_conditions (2*m) (hAbsData (2*m)) j).1
  rw [hnode] at he
  unfold hCusp hAbsData at *
  rw [he,hnode,abs_zero]

end Cusp

section Exercises
def hTwoLinear : ℝ[X]:=Polynomial.C (3/2)*X-X^3

theorem h_two_node_sq (i:Fin 2):(hNode 1 i)^2=1/2:=by
  fin_cases i
  · change (hNode 1 (0:Fin 2))^2=1/2
    have ha:hAngle 1 (0:Fin 2)=Real.pi/4:=by unfold hAngle chebRootAngle;norm_num;ring
    rw [h_node_cos,ha,Real.cos_pi_div_four,div_pow,Real.sq_sqrt (by norm_num)];norm_num
  · change (hNode 1 (1:Fin 2))^2=1/2
    have h:hNode 1 (1:Fin 2)= -hNode 1 (0:Fin 2):=h_node_reflection 1 (0:Fin 2)
    rw [h,neg_sq]
    have ha:hAngle 1 (0:Fin 2)=Real.pi/4:=by unfold hAngle chebRootAngle;norm_num;ring
    rw [h_node_cos,ha,Real.cos_pi_div_four,div_pow,Real.sq_sqrt (by norm_num)];norm_num

/-- Math Workspace anchor: h-e26bc800807e71f9
实际两个 Chebyshev 根 ±1/√2、平方=1/2，输入 t 的插值为 (3/2)X−X³；输入 t² 的插值为常数1/2。 -/
theorem h_two_linear : hInterp 1 (hNode 1)=hTwoLinear:=by
  apply h_unique 1 _ _ (h_interp_degree 1 _) (by unfold hTwoLinear;compute_degree!)
  intro j
  have h:=h_two_node_sq j
  rw [(h_interp_conditions 1 (hNode 1) j).1,(h_interp_conditions 1 (hNode 1) j).2]
  unfold hTwoLinear
  simp [derivative_mul,derivative_sub,eval_sub,eval_mul,eval_C,eval_X,eval_pow,derivative_pow]
  constructor <;> nlinarith [congrArg (fun x:ℝ=>x*hNode 1 j) h]

theorem h_two_quadratic : hInterp 1 (fun j=>(hNode 1 j)^2)=Polynomial.C (1/2):=by
  apply h_unique 1 _ _ (h_interp_degree 1 _) (by simp)
  intro j
  rw [(h_interp_conditions 1 (fun j=>(hNode 1 j)^2) j).1,(h_interp_conditions 1 (fun j=>(hNode 1 j)^2) j).2,eval_C,derivative_C,eval_zero,h_two_node_sq]
  exact ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-4fe611338eb4cc8e
真实两端 x=±1 的绝对距离加权和精确=1/N。 -/
theorem h_endpoint_distance (n:ℕ) (x:ℝ) (hx:x=1∨x= -1):
    ∑ j:Fin (n+1),(hWeight n j).eval x*|hNode n j-x|=(hN n)⁻¹:=by
  have he(j:Fin (n+1)):(hWeight n j).eval x*|hNode n j-x|=((hN n)^2)⁻¹:=by
    have hnode:=h_node_inner n j
    have hs:((hT n).eval x)^2=1:=by
      rcases hx with rfl|rfl
      · simp [hT,T_eval_one]
      · rw [←Real.cos_pi,h_T_cos]
        have hh:hN n*Real.pi=((n+1:ℕ):ℝ)*Real.pi:=by unfold hN;push_cast;rfl
        rw [hh,Real.cos_nat_mul_pi,←pow_mul,show (n+1)*2=2*(n+1) by omega,pow_mul]
        norm_num
    rcases hx with rfl|rfl
    · have hne:(1:ℝ)≠hNode n j:=ne_of_gt hnode.2
      rw [h_weight_quotient _ _ _ hne,one_mul,div_pow,hs,abs_of_neg (sub_neg.mpr hnode.2),neg_sub]
      field_simp [(h_N_pos n).ne',sub_ne_zero.mpr hne]
    · have hne:(-1:ℝ)≠hNode n j:=ne_of_lt hnode.1
      rw [h_weight_quotient _ _ _ hne,div_pow,hs,abs_of_pos (sub_pos.mpr hnode.1)]
      field_simp [(h_N_pos n).ne',sub_ne_zero.mpr hne];ring
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold hN
  push_cast
  field_simp

theorem h_negative_outside (n:ℕ) (j:Fin (n+1)) (hj:0<hNode n j) (x:ℝ) (hx:1/hNode n j<x):
    (hWeight n j).eval x<0:=by
  have hnode:=h_node_inner n j
  have hx1:1<x:=(one_lt_div hj |>.mpr hnode.2).trans hx
  have hne:x≠hNode n j:=ne_of_gt (hnode.2.trans hx1)
  have hTne:(hT n).eval x≠0:=by
    have hh:=one_lt_abs_eval_T_real (show ((n+1:ℕ):ℤ)≠0 by exact_mod_cast Nat.succ_ne_zero n) (by rwa [abs_of_pos (zero_lt_one.trans hx1)])
    exact abs_pos.mp (zero_lt_one.trans hh)
  rw [h_weight_quotient _ _ _ hne]
  have hneg:1-x*hNode n j<0:=sub_neg.mpr ((div_lt_iff₀ hj).mp hx)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg (sq_pos_of_pos (h_N_pos n))) (sq_pos_of_ne_zero (div_ne_zero hTne (sub_ne_zero.mpr hne)))

/-- Math Workspace anchor: h-58e642279e582d2f
任意正 Chebyshev 节点，x>1/x_j 时其真实权重严格负；真实处处非负多项式输入存在，使其插值在此点取负。 -/
theorem h_nonnegative_input_outside (n:ℕ) (j:Fin (n+1)) (hj:0<hNode n j) (x:ℝ) (hx:1/hNode n j<x):
    ∃ p:ℝ[X],(∀ t:ℝ,0≤p.eval t)∧(hInterp n (fun i=>p.eval (hNode n i))).eval x<0:=by
  let p:ℝ[X]:=(hEll n j)^2
  refine ⟨p,fun t=>by dsimp [p];rw [eval_pow];exact sq_nonneg _,?_⟩
  have he:hInterp n (fun i=>p.eval (hNode n i))=hWeight n j:=by
    apply h_unique n _ _ (h_interp_degree n _) (h_weight_degree n j)
    intro i
    obtain ⟨h₁,h₂⟩:=h_interp_conditions n (fun i=>p.eval (hNode n i)) i
    rw [h₁,h₂,h_weight_derivative_zero,h_weight_at]
    constructor
    · unfold p;rw [eval_pow,h_ell_at];split <;> norm_num
    · rfl
  rw [he]
  exact h_negative_outside n j hj x hx

end Exercises
end
end MathLibrary.ApproximationTheory.HermiteFejerInterpolation
