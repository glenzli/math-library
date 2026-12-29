import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter MeasureTheory
open scoped Polynomial BigOperators Topology
noncomputable section

def legBase (n : ℕ) : ℝ[X] := (X^2-1)^n

def legScale (n : ℕ) : ℝ := (2^n*(n.factorial:ℝ))⁻¹

def legP (n : ℕ) : ℝ[X] := C (legScale n)*(derivative^[n]) (legBase n)

def legL (n : ℕ) : ℝ := ((2*n).factorial:ℝ)/(2^n*(n.factorial:ℝ)^2)

theorem leg_scale_pos (n : ℕ) : 0<legScale n := by unfold legScale; positivity

theorem leg_L_pos (n : ℕ) : 0<legL n := by unfold legL; positivity

theorem leg_base_fact (n : ℕ) : legBase n=(X-1)^n*(X+1)^n := by
  unfold legBase
  rw [← mul_pow]
  congr 1
  ring

theorem leg_base_monic (n : ℕ) : (legBase n).Monic := by
  unfold legBase
  exact (monic_X_pow_sub_C (1:ℝ) (n:=2) (by decide)).pow n

theorem leg_base_degree (n : ℕ) : (legBase n).natDegree=2*n := by
  unfold legBase
  rw [natDegree_pow,show (X^2-(1:ℝ[X]))=(X:ℝ[X])^2-C 1 by simp,
    natDegree_X_pow_sub_C]
  ring

theorem leg_P_coeff_top (n : ℕ) : (legP n).coeff n=legL n := by
  rw [legP,coeff_C_mul,coeff_iterate_derivative,show n+n=2*n by omega,← leg_base_degree n,coeff_natDegree,(leg_base_monic n).leadingCoeff]
  rw [leg_base_degree,nsmul_eq_mul,mul_one]
  have h0 := Nat.factorial_mul_descFactorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at h0
  have h : (n.factorial:ℝ)*((2*n).descFactorial n:ℝ)=((2*n).factorial:ℝ) := by exact_mod_cast h0
  unfold legScale legL
  field_simp
  linear_combination h

theorem leg_P_degree (n : ℕ) : (legP n).natDegree=n := by
  apply le_antisymm
  · unfold legP
    refine (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans ?_)
    rw [leg_base_degree]
    omega
  · exact le_natDegree_of_ne_zero (by rw [leg_P_coeff_top]; exact (leg_L_pos n).ne')

theorem leg_P_ne (n : ℕ) : legP n≠0 := by
  intro h
  have := leg_P_coeff_top n
  rw [h,coeff_zero] at this
  exact (leg_L_pos n).ne' this.symm

theorem leg_P_leading (n : ℕ) : (legP n).leadingCoeff=legL n := by
  rw [← coeff_natDegree,leg_P_degree,leg_P_coeff_top]

theorem leg_P0 : legP 0=1 := by simp [legP,legScale,legBase]

theorem leg_P1 : legP 1=X := by
  apply Polynomial.funext
  intro x
  simp [legP,legScale,legBase,derivative_pow]

theorem leg_base_deriv_endpoint (n r : ℕ) (hr : r<n) :
    (derivative^[r] (legBase n)).eval 1=0 ∧ (derivative^[r] (legBase n)).eval (-1)=0 := by
  rw [leg_base_fact]
  have h1 : (X-1:ℝ[X])^(n-r)∣derivative^[r] ((X-1)^n*(X+1)^n) :=
    pow_sub_dvd_iterate_derivative_of_pow_dvd _ (dvd_mul_right _ _)
  have h2 : (X+1:ℝ[X])^(n-r)∣derivative^[r] ((X-1)^n*(X+1)^n) :=
    pow_sub_dvd_iterate_derivative_of_pow_dvd _ (dvd_mul_left _ _)
  rcases h1 with ⟨q,hq⟩
  rcases h2 with ⟨t,ht⟩
  constructor
  · rw [hq,eval_mul,eval_pow]
    simp [zero_pow (show n-r≠0 by omega)]
  · rw [ht,eval_mul,eval_pow]
    simp [zero_pow (show n-r≠0 by omega)]

theorem leg_iterate_C_mul (r : ℕ) (c : ℝ) (p : ℝ[X]) :
    derivative^[r] (C c*p)=C c*(derivative^[r] p) := by
  exact iterate_derivative_C_mul c p r

def legQ (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

def legT : ℝ[X] := C (1/2)-C (1/2)*X

theorem leg_comp_affine_iter (r : ℕ) (p : ℝ[X]) :
    derivative^[r] (p.comp legT)=C ((-1/2:ℝ)^r)*((derivative^[r] p).comp legT) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,derivative_C_mul,derivative_comp]
    have hd : legT.derivative=C (-1/2) := by apply Polynomial.funext; intro x; norm_num [legT]
    rw [hd,Function.iterate_succ_apply',pow_succ,C_mul]
    ring

theorem leg_shifted_rodrigues (n : ℕ) :
    C (n.factorial:ℝ)*legQ n=derivative^[n] (X^n*(1-X)^n : ℝ[X]) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul,← iterate_derivative_map,Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_natCast] at h
  simpa [legQ,C_eq_natCast] using h

theorem leg_shifted_base (n : ℕ) :
    (X^n*(1-X)^n : ℝ[X]).comp legT=C ((-1/4:ℝ)^n)*legBase n := by
  rw [mul_comp,pow_comp,pow_comp,sub_comp,one_comp,X_comp]
  have h : legT*(1-legT)=C (-1/4:ℝ)*(X^2-1) := by
    apply Polynomial.funext
    intro x
    simp [legT]
    ring
  rw [← mul_pow,h,mul_pow,← C_pow,legBase]

theorem leg_shifted_equivalence (n : ℕ) : legP n=(legQ n).comp legT := by
  have h := leg_shifted_rodrigues n
  have hcomp := congrArg (fun p:ℝ[X]=>p.comp legT) h
  simp only [mul_comp,C_comp] at hcomp
  have hd := leg_comp_affine_iter n (X^n*(1-X)^n)
  rw [leg_shifted_base,leg_iterate_C_mul,← hcomp] at hd
  have hn : (n.factorial:ℝ)≠0 := by positivity
  have htwo : (2:ℝ)^n≠0 := by positivity
  have hh : legScale n*(-1/2:ℝ)^n*(n.factorial:ℝ)=(-1/4:ℝ)^n := by
    calc
      _ = (-1/2:ℝ)^n/(2:ℝ)^n := by unfold legScale; field_simp
      _ = _ := by rw [← div_pow]; norm_num
  have hC : C ((-1/4:ℝ)^n)≠0 := C_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hC
  calc
    _ = C (legScale n)*(C ((-1/4:ℝ)^n)*(derivative^[n] (legBase n))) := by unfold legP; ring
    _ = C (legScale n)*(C ((-1/2:ℝ)^n)*(C (n.factorial:ℝ)*((legQ n).comp legT))) := by rw [hd]
    _ = C (legScale n*(-1/2:ℝ)^n*(n.factorial:ℝ))*(legQ n).comp legT := by rw [C_mul,C_mul]; ring
    _ = _ := by rw [hh]

theorem leg_P_at_one (n : ℕ) : (legP n).eval 1=1 := by
  rw [leg_shifted_equivalence,eval_comp]
  have ht : legT.eval 1=0 := by simp [legT]
  rw [ht,legQ,← coeff_zero_eq_eval_zero,coeff_map,coeff_shiftedLegendre]
  simp

theorem leg_P_parity (n : ℕ) (x : ℝ) : (legP n).eval (-x)=(-1)^n*(legP n).eval x := by
  rw [leg_shifted_equivalence,eval_comp,eval_comp]
  have ht : legT.eval (-x)=1-legT.eval x := by simp [legT]; ring
  rw [ht]
  simpa [legQ,eval_map,Polynomial.aeval_def] using shiftedLegendre_eval_symm n (1-legT.eval x)

def legInner (p q : ℝ[X]) : ℝ := ∫ x : ℝ in (-1)..1,p.eval x*q.eval x

def legEnergy (p : ℝ[X]) : ℝ := legInner p p

theorem leg_int_cont (p q : ℝ[X]) : Continuous (fun x:ℝ=>p.eval x*q.eval x) :=
  p.continuous.mul q.continuous

theorem leg_inner_comm (p q : ℝ[X]) : legInner p q=legInner q p := by
  unfold legInner
  congr 1
  funext x
  ring

theorem leg_inner_add (p q r : ℝ[X]) : legInner (p+q) r=legInner p r+legInner q r := by
  unfold legInner
  simp_rw [eval_add,add_mul]
  exact intervalIntegral.integral_add ((leg_int_cont p r).intervalIntegrable (-1) 1) ((leg_int_cont q r).intervalIntegrable (-1) 1)

theorem leg_inner_C (c : ℝ) (p q : ℝ[X]) : legInner (C c*p) q=c*legInner p q := by
  unfold legInner
  simp_rw [eval_mul,eval_C,mul_assoc]
  exact intervalIntegral.integral_const_mul c _

theorem leg_inner_zero (q : ℝ[X]) : legInner 0 q=0 := by simp [legInner]

theorem leg_inner_sub (p q r : ℝ[X]) : legInner (p-q) r=legInner p r-legInner q r := by
  unfold legInner
  simp_rw [eval_sub,sub_mul]
  exact intervalIntegral.integral_sub ((leg_int_cont p r).intervalIntegrable (-1) 1) ((leg_int_cont q r).intervalIntegrable (-1) 1)

theorem leg_inner_sum {ι : Type*} (S : Finset ι) (p : ι→ℝ[X]) (q : ℝ[X]) :
    legInner (∑ j∈S,p j) q=∑ j∈S,legInner (p j) q := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [leg_inner_zero]
  | insert j S hj ih=>rw [Finset.sum_insert hj,Finset.sum_insert hj,leg_inner_add,ih]

theorem leg_inner_multiply (p q r : ℝ[X]) : legInner (p*q) r=legInner q (p*r) := by
  unfold legInner
  congr 1
  funext x
  simp
  ring

theorem leg_integral_parts (p q : ℝ[X]) :
    legInner p.derivative q=p.eval 1*q.eval 1-p.eval (-1)*q.eval (-1)-legInner p q.derivative := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) q.continuous.continuousOn p.continuous.continuousOn
    (fun x _=>q.hasDerivAt x) (fun x _=>p.hasDerivAt x)
    (q.derivative.continuous.intervalIntegrable (-1) 1) (p.derivative.continuous.intervalIntegrable (-1) 1)
  simp only [legInner]
  calc
    _ = ∫ x in (-1:ℝ)..1, q.eval x*p.derivative.eval x := by congr 1; funext x; ring
    _ = _ := by
      rw [h]
      congr 1
      · ring
      · congr 1; funext x; ring

theorem leg_parts_iter (n r : ℕ) (hr : r≤n) (q : ℝ[X]) :
    legInner (derivative^[r] (legBase n)) q=(-1)^r*legInner (legBase n) (derivative^[r] q) := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',leg_integral_parts]
    have he:=leg_base_deriv_endpoint n r (by omega)
    rw [he.1,he.2,zero_mul,zero_mul,sub_self,zero_sub,ih (by omega),Function.iterate_succ_apply,pow_succ]
    ring

theorem leg_orthogonal_low (n : ℕ) (q : ℝ[X]) (hq : q.natDegree<n) : legInner (legP n) q=0 := by
  rw [legP,leg_inner_C,leg_parts_iter n n le_rfl,iterate_derivative_eq_zero hq]
  rw [leg_inner_comm,leg_inner_zero,mul_zero,mul_zero]

theorem leg_orthogonal (n m : ℕ) (h : n≠m) : legInner (legP n) (legP m)=0 := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [leg_inner_comm]; exact leg_orthogonal_low m _ (by rwa [leg_P_degree])
  · exact leg_orthogonal_low n _ (by rwa [leg_P_degree])

theorem leg_eval_exists_nonzero (p : ℝ[X]) (hp : p≠0) :
    ∃ x∈Ioo (-1:ℝ) 1, p.eval x≠0 := by
  by_contra! h
  apply hp
  apply eq_zero_of_infinite_isRoot
  exact (Set.Ioo_infinite (show (-1:ℝ)<1 by norm_num)).mono fun x hx=>h x hx

theorem leg_energy_pos (p : ℝ[X]) (hp : p≠0) : 0<legEnergy p := by
  obtain ⟨x,hx,hne⟩:=leg_eval_exists_nonzero p hp
  unfold legEnergy legInner
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a:=(-1:ℝ)) (b:=1) (f:=fun _=>0) (g:=fun t=>p.eval t*p.eval t) (by norm_num)
    continuousOn_const (leg_int_cont p p).continuousOn (fun t _=>mul_self_nonneg _) ⟨x,Ioo_subset_Icc_self hx, mul_self_pos.mpr hne⟩
  simpa using h

theorem leg_energy_nonneg (p : ℝ[X]) : 0≤legEnergy p := by
  by_cases h : p=0
  · simp [h,legEnergy,leg_inner_zero]
  · exact (leg_energy_pos p h).le

theorem leg_energy_zero_iff (p : ℝ[X]) : legEnergy p=0 ↔ p=0 := by
  constructor
  · intro h
    by_contra H
    linarith [leg_energy_pos p H]
  · intro h; simp [h,legEnergy,leg_inner_zero]

def legI (n : ℕ) : ℝ := ∫ x:ℝ in (-1)..1,(1-x^2)^n

theorem leg_I0 : legI 0=2 := by norm_num [legI]

theorem leg_I_rec (n : ℕ) : (2*(n:ℝ)+3)*legI (n+1)=2*((n:ℝ)+1)*legI n := by
  let F : ℝ→ℝ := fun x=>x*(1-x^2)^(n+1)
  let G : ℝ→ℝ := fun x=>(1-x^2)^(n+1)-2*((n:ℝ)+1)*x^2*(1-x^2)^n
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    convert (hasDerivAt_id x).mul (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).pow (n+1)) using 1
    simp [G]
    ring
  have hG : Continuous G := by dsimp [G]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) (fun x _=>hd x) (hG.intervalIntegrable (-1) 1)
  have hEnd : F 1-F (-1)=0 := by simp [F]
  rw [hEnd] at h
  have he (x : ℝ) : G x=(2*(n:ℝ)+3)*(1-x^2)^(n+1)-2*((n:ℝ)+1)*(1-x^2)^n := by
    unfold G
    rw [pow_succ (1-x^2)]
    ring
  simp_rw [he] at h
  have hF1 : Continuous (fun x:ℝ=>(2*(n:ℝ)+3)*(1-x^2)^(n+1)) := by fun_prop
  have hF2 : Continuous (fun x:ℝ=>2*((n:ℝ)+1)*(1-x^2)^n) := by fun_prop
  rw [intervalIntegral.integral_sub (hF1.intervalIntegrable _ _) (hF2.intervalIntegrable _ _)] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  unfold legI
  linarith

theorem leg_I_exact (n : ℕ) : legI n=2^(2*n+1)*(n.factorial:ℝ)^2/((2*n+1).factorial:ℝ) := by
  induction n with
  | zero=>norm_num [leg_I0]
  | succ n ih=>
    have h := leg_I_rec n
    rw [ih] at h
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,Nat.factorial_succ (2*n+1+1),Nat.factorial_succ (2*n+1),Nat.factorial_succ n,pow_add]
    push_cast
    have hf : (0:ℝ)<((2*n+1).factorial:ℝ) := by positivity
    have h2 : (0:ℝ)<(2*(n:ℝ)+3) := by positivity
    apply (mul_left_cancel₀ h2.ne')
    calc
      _ = 2*((n:ℝ)+1)*(2^(2*n+1)*(n.factorial:ℝ)^2/((2*n+1).factorial:ℝ)) := h
      _ = _ := by field_simp; ring

theorem leg_inner_xn (n : ℕ) : legInner (legP n) (X^n)=legI n/2^n := by
  rw [legP,leg_inner_C,leg_parts_iter n n le_rfl,iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one,leg_inner_comm,show C (n.factorial:ℝ)=C (n.factorial:ℝ)*1 by simp,leg_inner_C]
  have h : legInner (1:ℝ[X]) (legBase n)=(-1)^n*legI n := by
    unfold legInner legBase legI
    simp only [eval_one,one_mul,eval_pow,eval_sub,eval_X]
    have he (x:ℝ) : (x^2-1)^n=(-1:ℝ)^n*(1-x^2)^n := by rw [← mul_pow]; congr 1; ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
  rw [h]
  have hpow : (-1:ℝ)^n*(-1)^n=1 := by rw [← mul_pow]; norm_num
  calc
    _ = legScale n*(n.factorial:ℝ)*((-1)^n*(-1)^n)*legI n := by ring
    _ = _ := by rw [hpow]; unfold legScale; field_simp

theorem leg_cancel_top_degree (n : ℕ) (hn : 0<n) (p : ℝ[X]) (hp : p.natDegree≤n) :
    (p-C (p.coeff n/legL n)*legP n).natDegree<n := by
  have hL : legL n≠0 := (leg_L_pos n).ne'
  have hs : (p-C (p.coeff n/legL n)*legP n).natDegree≤n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_sub,coeff_C_mul]
    rcases eq_or_lt_of_le (show n≤k by omega) with rfl|hlt
    · rw [leg_P_coeff_top,div_mul_cancel₀ _ hL,sub_self]
    · have h0 : p.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt)
      have h1 : (legP n).coeff k=0 := coeff_eq_zero_of_natDegree_lt (by rwa [leg_P_degree])
      rw [h0,h1,mul_zero,sub_zero]
  omega

theorem leg_norm (n : ℕ) : legEnergy (legP n)=2/(2*(n:ℝ)+1) := by
  by_cases hn : n=0
  · subst n
    norm_num [leg_P0,legEnergy,legInner]
  have hn' : 0<n := Nat.pos_of_ne_zero hn
  have hdeg := leg_cancel_top_degree n hn' (X^n:ℝ[X]) (by simp)
  have hq := leg_orthogonal_low n (X^n-C ((X^n:ℝ[X]).coeff n/legL n)*legP n) hdeg
  rw [leg_inner_comm,leg_inner_sub,leg_inner_C,coeff_X_pow,if_pos rfl,leg_inner_comm (X^n),leg_inner_xn] at hq
  have h : legEnergy (legP n)=legL n*legI n/2^n := by
    unfold legEnergy
    have hL : legL n≠0 := (leg_L_pos n).ne'
    field_simp [hL] at hq
    field_simp
    linear_combination -hq
  rw [h,leg_I_exact]
  unfold legL
  have hF : ((2*n+1).factorial:ℝ)= (2*(n:ℝ)+1)*((2*n).factorial:ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  rw [hF,pow_add,pow_mul]
  field_simp
  ring_nf
  rw [Nat.mul_comm n 2,pow_mul]
  norm_num

theorem leg_L_ratio (n : ℕ) : (2*(n:ℝ)+1)*legL n=((n:ℝ)+1)*legL (n+1) := by
  unfold legL
  rw [show 2*(n+1)=2*n+2 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ n,pow_succ]
  push_cast
  field_simp
  ring

theorem leg_inner_top (n : ℕ) (hn : 0<n) (p : ℝ[X]) (hp : p.natDegree≤n) :
    legInner p (legP n)=(p.coeff n/legL n)*legEnergy (legP n) := by
  have h:=leg_orthogonal_low n (p-C (p.coeff n/legL n)*legP n) (leg_cancel_top_degree n hn p hp)
  rw [leg_inner_comm,leg_inner_sub,leg_inner_C] at h
  unfold legEnergy
  linarith

theorem leg_span (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    ∃ a : ℕ→ℝ, p=∑ j∈Finset.range (n+1),C (a j)*legP j := by
  induction n generalizing p with
  | zero =>
    exact ⟨fun _=>p.coeff 0,by simpa [leg_P0] using eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)⟩
  | succ n ih=>
    let c := p.coeff (n+1)/legL (n+1)
    let r := p-C c*legP (n+1)
    have hr : r.natDegree≤n := by
      exact Nat.le_of_lt_succ (leg_cancel_top_degree (n+1) (by omega) p hp)
    obtain ⟨a,ha⟩ := ih r hr
    refine ⟨fun j=>if j=n+1 then c else a j,?_⟩
    rw [Finset.sum_range_succ]
    have hS : (∑ j∈Finset.range (n+1),C (if j=n+1 then c else a j)*legP j)=∑ j∈Finset.range (n+1),C (a j)*legP j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (by have h:=Finset.mem_range.mp hj; omega)]
    rw [hS,← ha]
    simp [r]

theorem leg_basis_zero (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) (h : ∀ j≤n, legInner p (legP j)=0) : p=0 := by
  obtain ⟨a,ha⟩:=leg_span n p hp
  apply (leg_energy_zero_iff p).mp
  unfold legEnergy
  conv_lhs => rw [ha,leg_inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [leg_inner_C,leg_inner_comm,←ha, h j (by have h:=Finset.mem_range.mp hj; omega),mul_zero]

theorem leg_x_odd_inner (n : ℕ) : legInner (X*legP n) (legP n)=0 := by
  unfold legInner
  simp only [eval_mul,eval_X]
  have h := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) (f:=fun x:ℝ=>x*(legP n).eval x*(legP n).eval x)
  simp only [neg_neg] at h
  have h1 (x:ℝ) : -x*(legP n).eval (-x)*(legP n).eval (-x)= -(x*(legP n).eval x*(legP n).eval x) := by
    rw [leg_P_parity]
    have hs : (-1:ℝ)^n*(-1)^n=1 := by rw [← mul_pow]; norm_num
    calc
      _ = -(x*(legP n).eval x*(legP n).eval x*((-1)^n*(-1)^n)) := by ring
      _ = _ := by rw [hs,mul_one]
  simp_rw [h1,intervalIntegral.integral_neg] at h
  linarith

theorem leg_x_inner_top (n : ℕ) :
    legInner (X*legP n) (legP (n+1))=legL n/legL (n+1)*legEnergy (legP (n+1)) := by
  rw [leg_inner_top (n+1) (by omega) (X*legP n) (by rw [natDegree_X_mul (leg_P_ne n),leg_P_degree]),coeff_X_mul,leg_P_coeff_top]

theorem leg_recurrence_succ (n : ℕ) :
    C (2*(n:ℝ)+3)*X*legP (n+1)=C ((n:ℝ)+2)*legP (n+2)+C ((n:ℝ)+1)*legP n := by
  let p : ℝ[X] := C (2*(n:ℝ)+3)*(X*legP (n+1))-C ((n:ℝ)+2)*legP (n+2)
  have hpd : p.natDegree≤n+1 := by
    have h1 : (X*legP (n+1)).natDegree≤n+2 := by rw [natDegree_X_mul (leg_P_ne _),leg_P_degree]
    have htop : (X*legP (n+1)).coeff (n+2)/legL (n+2) = ((n:ℝ)+2)/(2*(n:ℝ)+3) := by
      rw [coeff_X_mul,leg_P_coeff_top]
      have h := leg_L_ratio (n+1)
      push_cast at h
      apply (div_eq_div_iff (leg_L_pos (n+2)).ne' (show 2*(n:ℝ)+3≠0 by positivity)).mpr
      linarith
    have h := leg_cancel_top_degree (n+2) (by omega) (X*legP (n+1)) h1
    rw [htop] at h
    have he : p=C (2*(n:ℝ)+3)*(X*legP (n+1)-C (((n:ℝ)+2)/(2*(n:ℝ)+3))*legP (n+2)) := by
      dsimp [p]
      rw [mul_sub]
      have hc : C (2*(n:ℝ)+3)*(C (((n:ℝ)+2)/(2*(n:ℝ)+3))*legP (n+2))=C ((n:ℝ)+2)*legP (n+2) := by
        rw [← mul_assoc,← C_mul]
        congr 2
        field_simp
      rw [hc]
    rw [he]
    exact (natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ h)
  let r := p-C ((n:ℝ)+1)*legP n
  have hrd : r.natDegree≤n+1 := by
    refine (natDegree_sub_le _ _).trans (max_le hpd ((natDegree_C_mul_le _ _).trans ?_))
    rw [leg_P_degree]
    omega
  have hr0 : r=0 := by
    apply leg_basis_zero (n+1) r hrd
    intro j hj
    dsimp [r,p]
    rw [leg_inner_sub,leg_inner_sub,leg_inner_C,leg_inner_C,leg_inner_C,
      leg_orthogonal (n+2) j (by omega),mul_zero,sub_zero]
    rcases lt_trichotomy j n with hlt|he|hgt
    · rw [leg_orthogonal n j (by omega),mul_zero,sub_zero, leg_inner_multiply]
      have hd : (X*legP j).natDegree<n+1 := by rw [natDegree_X_mul (leg_P_ne _),leg_P_degree]; omega
      rw [leg_orthogonal_low (n+1) _ hd,mul_zero]
    · subst j
      rw [leg_inner_multiply,leg_inner_comm (legP (n+1)),leg_x_inner_top,leg_norm]
      change (2*(n:ℝ)+3)*(legL n/legL (n+1)*(2/(2*((n+1:ℕ):ℝ)+1)))-((n:ℝ)+1)*legEnergy (legP n)=0
      rw [leg_norm]
      push_cast
      have hr := leg_L_ratio n
      have hL : legL (n+1)≠0 := (leg_L_pos _).ne'
      field_simp [hL]
      linear_combination (4*(n:ℝ)+6)*hr
    · have he : j=n+1 := by omega
      subst j
      rw [leg_x_odd_inner,leg_orthogonal n (n+1) (by omega),mul_zero,mul_zero,sub_zero]
  dsimp [r,p] at hr0
  linear_combination hr0

def legW : ℝ[X] := 1-X^2

def legODE (p : ℝ[X]) : ℝ[X] := -(legW*p.derivative).derivative

theorem leg_w_endpoints : legW.eval 1=0 ∧ legW.eval (-1)=0 := by norm_num [legW]

theorem leg_w_derivative : legW.derivative= -C 2*X := by
  apply Polynomial.funext
  intro x
  simp [legW,derivative_pow]

theorem leg_ODE_expand (p : ℝ[X]) :
    legODE p= -legW*p.derivative.derivative+C 2*X*p.derivative := by
  unfold legODE
  rw [derivative_mul,leg_w_derivative]
  ring

theorem leg_ODE_coeff (p : ℝ[X]) (k : ℕ) :
    (legODE p).coeff k=(k:ℝ)*((k:ℝ)+1)*p.coeff k-((k:ℝ)+1)*((k:ℝ)+2)*p.coeff (k+2) := by
  unfold legODE legW
  rw [coeff_neg,coeff_derivative,sub_mul,one_mul,coeff_sub,coeff_derivative]
  by_cases h : k=0
  · subst k
    simp [coeff_X_pow_mul']
    ring
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [show j.succ+1=j+2 by omega,coeff_X_pow_mul,coeff_derivative]
    push_cast
    ring

theorem leg_ODE_degree (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n) : (legODE p).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h0 : p.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk)
  have h1 : p.coeff (k+2)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [leg_ODE_coeff,h0,h1,mul_zero,mul_zero,sub_zero]

theorem leg_ODE_inner (p q : ℝ[X]) : legInner (legODE p) q=legInner (legW*p.derivative) q.derivative := by
  have he := leg_w_endpoints
  have h := leg_integral_parts (legW*p.derivative) q
  rw [eval_mul,eval_mul,he.1,he.2,zero_mul,zero_mul,zero_mul,zero_mul,sub_self,zero_sub] at h
  unfold legODE
  have heq : -((legW*p.derivative).derivative)=C (-1)*((legW*p.derivative).derivative) := by simp
  rw [heq,leg_inner_C,h]
  ring

theorem leg_ODE_selfadjoint (p q : ℝ[X]) : legInner (legODE p) q=legInner p (legODE q) := by
  rw [leg_inner_comm p,leg_ODE_inner,leg_ODE_inner,leg_inner_multiply,leg_inner_comm]

theorem leg_differential_equation (n : ℕ) :
    legODE (legP n)=C ((n:ℝ)*((n:ℝ)+1))*legP n := by
  by_cases hn : n=0
  · subst n; simp [leg_P0,legODE,legW]
  let r := legODE (legP n)-C ((n:ℝ)*((n:ℝ)+1))*legP n
  have hrd : r.natDegree<n := by
    have hdeg : (legODE (legP n)).natDegree≤n := leg_ODE_degree _ _ (by rw [leg_P_degree])
    have hc : (legODE (legP n)).coeff n/legL n=(n:ℝ)*((n:ℝ)+1) := by
      have hz : (legP n).coeff (n+2)=0 := coeff_eq_zero_of_natDegree_lt (by rw [leg_P_degree]; omega)
      rw [leg_ODE_coeff,leg_P_coeff_top,hz,mul_zero,sub_zero,mul_div_cancel_right₀ _ (leg_L_pos n).ne']
    have h := leg_cancel_top_degree n (Nat.pos_of_ne_zero hn) _ hdeg
    rw [hc] at h
    exact h
  have hzero : legEnergy r=0 := by
    unfold legEnergy
    conv_lhs => rw [show r=legODE (legP n)-C ((n:ℝ)*((n:ℝ)+1))*legP n by rfl]
    rw [leg_inner_sub,leg_inner_C,leg_ODE_selfadjoint,
      leg_orthogonal_low n r hrd,leg_orthogonal_low n (legODE r) ((leg_ODE_degree r r.natDegree le_rfl).trans_lt hrd),mul_zero,sub_zero]
  exact sub_eq_zero.mp ((leg_energy_zero_iff r).mp hzero)

theorem leg_differential_eval (n : ℕ) (x : ℝ) :
    -((legW*(legP n).derivative).derivative.eval x)=(n:ℝ)*((n:ℝ)+1)*(legP n).eval x := by
  have h := congrArg (Polynomial.eval x) (leg_differential_equation n)
  simpa [legODE] using h

theorem leg_deriv_formula (n : ℕ) :
    legW*(legP n).derivative=C (n:ℝ)*(legP (n-1)-X*legP n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [leg_P0]
    rcases n with _|n
    · simp [leg_P0,leg_P1,legW]
      ring
    apply Polynomial.funext
    intro x
    have hrec := congrArg (Polynomial.eval x) (leg_recurrence_succ n)
    have hder := congrArg (Polynomial.eval x ∘ derivative) (leg_recurrence_succ n)
    have hi1 := congrArg (Polynomial.eval x) (ih (n+1) (by omega))
    have hi0 := congrArg (Polynomial.eval x) (ih n (by omega))
    simp only [Function.comp_apply,derivative_add,derivative_mul,derivative_C,derivative_X,zero_mul,
      zero_add,mul_one,eval_mul,eval_add,eval_C,eval_X] at hder
    simp only [eval_mul,eval_C,eval_X,eval_add] at hrec
    simp only [legW,eval_mul,eval_C,eval_X,eval_sub,eval_one,eval_pow,Nat.add_sub_cancel] at hi1 hi0 ⊢
    push_cast at hi1 hi0 ⊢
    have hv :
        ((n:ℝ)+2)*(1-x^2)*(legP (n+2)).derivative.eval x =
          (2*(n:ℝ)+3)*(1-x^2)*(legP (n+1)).eval x+
            (2*(n:ℝ)+3)*x*((n:ℝ)+1)*((legP n).eval x-x*(legP (n+1)).eval x)-
            ((n:ℝ)+1)*(n:ℝ)*((legP (n-1)).eval x-x*(legP n).eval x) := by
      linear_combination -(1-x^2)*hder+(2*(n:ℝ)+3)*x*hi1-((n:ℝ)+1)*hi0
    have hN : (n:ℝ)+2≠0 := by positivity
    apply mul_left_cancel₀ hN
    rcases n with _|n
    · norm_num [leg_P0,leg_P1] at hrec hv ⊢
      linear_combination hv/2-x*hrec
    · have hprev := congrArg (Polynomial.eval x) (leg_recurrence_succ n)
      simp only [eval_mul,eval_C,eval_X,eval_add] at hprev
      simp only [Nat.add_sub_cancel] at hv ⊢
      push_cast at hv hrec ⊢
      linear_combination hv-((n:ℝ)+3)*x*hrec+((n:ℝ)+2)*hprev

theorem leg_ODE_iterated (n k : ℕ) :
    legW*(derivative^[k+2] (legP n))-C (2*((k:ℝ)+1))*X*(derivative^[k+1] (legP n))+
      C ((n:ℝ)*((n:ℝ)+1)-(k:ℝ)*((k:ℝ)+1))*(derivative^[k] (legP n))=0 := by
  induction k with
  | zero =>
    have h := leg_differential_equation n
    rw [leg_ODE_expand] at h
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.cast_zero,zero_add,sub_zero,mul_one] at *
    linear_combination -h
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_X,
      derivative_zero,zero_mul,zero_add,mul_one,leg_w_derivative,← Function.iterate_succ_apply'] at hd
    apply Polynomial.funext
    intro x
    have he := congrArg (Polynomial.eval x) hd
    simp only [eval_add,eval_sub,eval_mul,eval_neg,eval_C,eval_X,eval_zero] at he
    simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_zero]
    push_cast at *
    linear_combination he

theorem leg_top_deriv_eval (n : ℕ) (x : ℝ) :
    (derivative^[n] (legP n)).eval x=(n.factorial:ℝ)*legL n := by
  have hd : (derivative^[n] (legP n)).natDegree=0 := by
    have h := natDegree_iterate_derivative (legP n) n
    rw [leg_P_degree,Nat.sub_self] at h
    exact Nat.le_zero.mp h
  rw [eq_C_of_natDegree_eq_zero hd,eval_C,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,leg_P_coeff_top,nsmul_eq_mul]

theorem leg_simple_internal_root (n : ℕ) (x : ℝ) (hx : x∈Ioo (-1) 1) (hr : (legP n).eval x=0) :
    (legP n).derivative.eval x≠0 := by
  intro h1
  have hw : 1-x^2≠0 := by nlinarith [hx.1,hx.2,mul_pos (show 0<1+x by linarith [hx.1]) (show 0<1-x by linarith [hx.2])]
  have hz : ∀ k : ℕ, (derivative^[k] (legP n)).eval x=0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _|k
      · exact hr
      rcases k with _|k
      · exact h1
      have h := congrArg (Polynomial.eval x) (leg_ODE_iterated n k)
      simp only [legW,eval_sub,eval_one,eval_pow,eval_X,eval_mul,eval_C,eval_add,eval_zero] at h
      rw [ih k (by omega),ih (k+1) (by omega),mul_zero,mul_zero,sub_zero,add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hw
  have h := hz n
  rw [leg_top_deriv_eval] at h
  exact (mul_ne_zero (by positivity) (leg_L_pos n).ne') h

def legInteriorRoots (n : ℕ) : Finset ℝ :=
  ((legP n).roots.toFinset).filter (fun x=>x∈Ioo (-1) 1)

theorem leg_roots_mem (n : ℕ) (x : ℝ) :
    x∈legInteriorRoots n ↔ x∈Ioo (-1:ℝ) 1 ∧ (legP n).eval x=0 := by
  classical
  simp only [legInteriorRoots,Finset.mem_filter,Multiset.mem_toFinset,mem_roots (leg_P_ne n),IsRoot.def,and_comm]

def legRootProduct (n : ℕ) : ℝ[X] :=
  ∏ x∈legInteriorRoots n, (X-C x)

theorem leg_root_product_degree (n : ℕ) : (legRootProduct n).natDegree=(legInteriorRoots n).card := by
  unfold legRootProduct
  exact natDegree_finset_prod_X_sub_C_eq_card _ id

theorem leg_root_product_ne (n : ℕ) : legRootProduct n≠0 := by
  unfold legRootProduct
  exact Finset.prod_ne_zero_iff.mpr fun x _=>X_sub_C_ne_zero x

theorem leg_root_product_dvd (n : ℕ) : legRootProduct n∣legP n := by
  classical
  have h : (legInteriorRoots n).val≤(legP n).roots := by
    exact Multiset.le_iff_count.mpr fun x=>by
      by_cases hx : x∈legInteriorRoots n
      · have hh : x∈(legP n).roots := (mem_roots (leg_P_ne n)).mpr (leg_roots_mem n x |>.mp hx).2
        rw [Multiset.count_eq_one_of_mem (legInteriorRoots n).nodup (show x∈(legInteriorRoots n).val from hx)]
        exact Multiset.count_pos.mpr hh
      · rw [Multiset.count_eq_zero_of_notMem (show x∉(legInteriorRoots n).val from hx)]
        exact Nat.zero_le _
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots (leg_P_ne n) (legInteriorRoots n).val).mpr h
  exact hd

theorem leg_root_product_eval_zero (n : ℕ) (x : ℝ) (hx : x∈legInteriorRoots n) :
    (legRootProduct n).eval x=0 := by
  unfold legRootProduct
  rw [eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

theorem leg_root_quotient_nonzero (n : ℕ) (r : ℝ[X]) (hr : legP n=legRootProduct n*r) :
    ∀ x∈Ioo (-1:ℝ) 1, r.eval x≠0 := by
  intro x hx he
  have hP : (legP n).eval x=0 := by rw [hr,eval_mul,he,mul_zero]
  have hq : (legRootProduct n).eval x=0 := leg_root_product_eval_zero n x ((leg_roots_mem n x).mpr ⟨hx,hP⟩)
  have hd := leg_simple_internal_root n x hx hP
  rw [hr,derivative_mul,eval_add,eval_mul,eval_mul,he,hq,mul_zero,zero_mul,add_zero] at hd
  exact hd rfl

theorem leg_sign_no_roots (r : ℝ[X]) (h : ∀ x∈Ioo (-1:ℝ) 1, r.eval x≠0) :
    (∀ x∈Ioo (-1:ℝ) 1,0<r.eval x) ∨ (∀ x∈Ioo (-1:ℝ) 1,r.eval x<0) := by
  have h0 := h 0 (by norm_num)
  have hs : ∀ x y : ℝ, x∈Ioo (-1:ℝ) 1 → y∈Ioo (-1:ℝ) 1 →
      r.eval x<0 → 0<r.eval y → False := by
    intro x y hx hy hneg hpos
    rcases le_total x y with hxy|hyx
    · have H := intermediate_value_Icc hxy r.continuous.continuousOn
      obtain ⟨z,hz,hz0⟩ := H (show (0:ℝ)∈Icc (r.eval x) (r.eval y) by exact ⟨hneg.le,hpos.le⟩)
      exact h z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩ hz0
    · have H := intermediate_value_Icc' hyx r.continuous.continuousOn
      obtain ⟨z,hz,hz0⟩ := H (show (0:ℝ)∈Icc (r.eval x) (r.eval y) by exact ⟨hneg.le,hpos.le⟩)
      exact h z ⟨hy.1.trans_le hz.1,hz.2.trans_lt hx.2⟩ hz0
  rcases lt_or_gt_of_ne h0 with hneg|hpos
  · right; intro x hx
    rcases lt_or_gt_of_ne (h x hx) with hn|hp
    · exact hn
    · exact (hs 0 x (by norm_num) hx hneg hp).elim
  · left; intro x hx
    rcases lt_or_gt_of_ne (h x hx) with hn|hp
    · exact (hs x 0 hx (by norm_num) hn hpos).elim
    · exact hp

theorem leg_root_inner_nonzero (n : ℕ) : legInner (legP n) (legRootProduct n)≠0 := by
  obtain ⟨r,hr⟩:=leg_root_product_dvd n
  have hR := leg_root_quotient_nonzero n r hr
  have hs := leg_sign_no_roots r hR
  obtain ⟨x,hx,hxne⟩:=leg_eval_exists_nonzero (legRootProduct n) (leg_root_product_ne n)
  have he (t:ℝ) : (legP n).eval t*(legRootProduct n).eval t=(legRootProduct n).eval t^2*r.eval t := by rw [hr,eval_mul]; ring
  have hc : Continuous (fun t:ℝ=>(legRootProduct n).eval t^2*r.eval t) := by fun_prop
  unfold legInner
  simp_rw [he]
  rcases hs with hpos|hneg
  · have hn : ∀ t∈Ioc (-1:ℝ) 1, 0≤(legRootProduct n).eval t^2*r.eval t := by
      intro t ht
      have hnn : ∀ t∈Icc (-1:ℝ) 1, 0≤r.eval t := by
        have hclosed : IsClosed (r.eval ⁻¹' Ici 0) := isClosed_Ici.preimage r.continuous
        have hsub : Ioo (-1:ℝ) 1 ⊆ r.eval ⁻¹' Ici 0 := fun y hy=>(hpos y hy).le
        have hh := closure_minimal hsub hclosed
        rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at hh
        exact fun y hy=>hh hy
      exact mul_nonneg (sq_nonneg _) (hnn t (Ioc_subset_Icc_self ht))
    have hp : 0<(legRootProduct n).eval x^2*r.eval x := mul_pos (sq_pos_of_ne_zero hxne) (hpos x hx)
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a:=(-1:ℝ)) (b:=1) (f:=fun _=>0) (by norm_num) continuousOn_const hc.continuousOn hn ⟨x,Ioo_subset_Icc_self hx,hp⟩
    exact ne_of_gt (by simpa using h)
  · have hn : ∀ t∈Ioc (-1:ℝ) 1,(legRootProduct n).eval t^2*r.eval t≤0 := by
      intro t ht
      have hnn : ∀ t∈Icc (-1:ℝ) 1, r.eval t≤0 := by
        have hclosed : IsClosed (r.eval ⁻¹' Iic 0) := isClosed_Iic.preimage r.continuous
        have hsub : Ioo (-1:ℝ) 1 ⊆ r.eval ⁻¹' Iic 0 := fun y hy=>(hneg y hy).le
        have hh := closure_minimal hsub hclosed
        rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at hh
        exact fun y hy=>hh hy
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hnn t (Ioc_subset_Icc_self ht))
    have hp : (legRootProduct n).eval x^2*r.eval x<0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxne) (hneg x hx)
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a:=(-1:ℝ)) (b:=1) (g:=fun _=>0) (by norm_num) hc.continuousOn continuousOn_const hn ⟨x,Ioo_subset_Icc_self hx,hp⟩
    exact ne_of_lt (by simpa using h)

/-- Math Workspace anchor: h-8d47ea7940bc1c20
真实 Legendre 多项式满足两个(25.3)微分等式；n≥1 时全部 n 根互异且在(−1,1)，其导数全部 n−1 根互异且在(−1,1)。 -/
theorem leg_roots_card (n : ℕ) : (legInteriorRoots n).card=n := by
  classical
  apply le_antisymm
  · calc
      _≤(legP n).roots.toFinset.card := Finset.card_filter_le _ _
      _≤(legP n).roots.card := Multiset.toFinset_card_le _
      _≤(legP n).natDegree := card_roots' _
      _=n := leg_P_degree n
  · by_contra! h
    exact leg_root_inner_nonzero n (leg_orthogonal_low n _ (by rwa [leg_root_product_degree]))

theorem leg_roots_exact (n : ℕ) : (legP n).roots=(legInteriorRoots n).val := by
  exact roots_eq_of_natDegree_le_card_of_ne_zero
    (fun x hx=>(leg_roots_mem n x |>.mp hx).2)
    (by rw [leg_P_degree,leg_roots_card]) (leg_P_ne n)

def legDerivativeRoots (n : ℕ) : Finset ℝ :=
  (legP n).derivative.roots.toFinset.filter (fun x=>x∈Ioo (-1) 1)

theorem leg_derivative_ne (n : ℕ) (hn : 0<n) : (legP n).derivative≠0 := by
  intro h
  have hd := natDegree_eq_zero_of_derivative_eq_zero h
  rw [leg_P_degree] at hd
  omega

theorem leg_derivative_roots_card (n : ℕ) (hn : 0<n) : (legDerivativeRoots n).card=n-1 := by
  classical
  have hp := leg_derivative_ne n hn
  apply le_antisymm
  · calc
      _≤(legP n).derivative.roots.toFinset.card := Finset.card_filter_le _ _
      _≤(legP n).derivative.roots.card := Multiset.toFinset_card_le _
      _≤(legP n).derivative.natDegree := card_roots' _
      _≤n-1 := by simpa [leg_P_degree] using natDegree_derivative_le (legP n)
  · have hcard : (legInteriorRoots n).card≤((legDerivativeRoots n)\(legInteriorRoots n)).card+1 := by
      apply Finset.card_le_diff_of_interleaved
      intro x hx y hy hxy _
      have hx' := (leg_roots_mem n x).mp hx
      have hy' := (leg_roots_mem n y).mp hy
      obtain ⟨z,hz,hz0⟩:=exists_deriv_eq_zero hxy (legP n).continuous.continuousOn (hx'.2.trans hy'.2.symm)
      refine ⟨z,?_,hz⟩
      have hzI : z∈Ioo (-1:ℝ) 1 := ⟨hx'.1.1.trans hz.1,hz.2.trans hy'.1.2⟩
      simp only [legDerivativeRoots,Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp,IsRoot.def,← (legP n).deriv]
      exact ⟨hz0,hzI⟩
    rw [leg_roots_card] at hcard
    have hh := Finset.card_le_card (Finset.sdiff_subset : legDerivativeRoots n\legInteriorRoots n⊆legDerivativeRoots n)
    omega

theorem leg_derivative_roots_exact (n : ℕ) (hn : 0<n) :
    (legP n).derivative.roots=(legDerivativeRoots n).val := by
  apply roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    classical
    exact (mem_roots (leg_derivative_ne n hn)).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  · rw [leg_derivative_roots_card n hn]
    simpa [leg_P_degree] using natDegree_derivative_le (legP n)
  · exact leg_derivative_ne n hn

theorem leg_derivative_degree (n : ℕ) (hn : 0<n) : (legP n).derivative.natDegree=n-1 := by
  apply le_antisymm
  · simpa [leg_P_degree] using natDegree_derivative_le (legP n)
  · have h := card_roots' ((legP n).derivative)
    rw [leg_derivative_roots_exact n hn] at h
    change (legDerivativeRoots n).card≤_ at h
    rw [leg_derivative_roots_card n hn] at h
    exact h

theorem leg_weighted_derivative_orthog (n m : ℕ) :
    legInner (legW*(legP n).derivative) (legP m).derivative =
      if n=m then 2*(n:ℝ)*((n:ℝ)+1)/(2*(n:ℝ)+1) else 0 := by
  rw [←leg_ODE_inner,leg_differential_equation,leg_inner_C]
  by_cases h : n=m
  · subst m
    rw [if_pos rfl]
    change _*legEnergy (legP n)=_
    rw [leg_norm]
    ring
  · rw [if_neg h,leg_orthogonal n m h,mul_zero]

theorem leg_derivative_first : (legP 1).derivative=1 ∧
    legInner (legW*(legP 1).derivative) (legP 1).derivative=4/3 := by
  refine ⟨by rw [leg_P1,derivative_X],?_⟩
  norm_num [leg_weighted_derivative_orthog]

def legL2 (f : ℝ→ℝ) : Prop := MemLp f 2 (volume.restrict (Icc (-1:ℝ) 1))

def legFInner (f g : ℝ→ℝ) : ℝ := ∫ x:ℝ in (-1)..1,f x*g x

def legFEnergy (f : ℝ→ℝ) : ℝ := legFInner f f

theorem leg_poly_L2 (p : ℝ[X]) : legL2 p.eval := by
  unfold legL2
  apply (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mpr
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ)≤1)).mp
    ((p.continuous.pow 2).intervalIntegrable (-1) 1)

theorem leg_L2_sub (f g : ℝ→ℝ) (hf : legL2 f) (hg : legL2 g) : legL2 (fun x=>f x-g x) := hf.sub hg

theorem leg_L2_mul_integrable (f g : ℝ→ℝ) (hf : legL2 f) (hg : legL2 g) :
    IntervalIntegrable (fun x=>f x*g x) volume (-1) 1 := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ)≤1)).mpr
  exact hf.integrable_mul hg

theorem leg_Finner_comm (f g : ℝ→ℝ) : legFInner f g=legFInner g f := by unfold legFInner; congr 1; funext x; ring

theorem leg_Finner_sub (f g h : ℝ→ℝ) (hf : legL2 f) (hg : legL2 g) (hh : legL2 h) :
    legFInner (fun x=>f x-g x) h=legFInner f h-legFInner g h := by
  unfold legFInner
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub (leg_L2_mul_integrable _ _ hf hh) (leg_L2_mul_integrable _ _ hg hh)

theorem leg_Finner_poly_add (f : ℝ→ℝ) (hf : legL2 f) (p q : ℝ[X]) :
    legFInner f (p+q).eval=legFInner f p.eval+legFInner f q.eval := by
  unfold legFInner
  simp_rw [eval_add,mul_add]
  exact intervalIntegral.integral_add (leg_L2_mul_integrable _ _ hf (leg_poly_L2 p)) (leg_L2_mul_integrable _ _ hf (leg_poly_L2 q))

theorem leg_Finner_poly_C (f : ℝ→ℝ) (c : ℝ) (p : ℝ[X]) :
    legFInner f (C c*p).eval=c*legFInner f p.eval := by
  unfold legFInner
  simp_rw [eval_mul,eval_C,mul_left_comm]
  exact intervalIntegral.integral_const_mul _ _

theorem leg_Finner_poly_sum {ι : Type*} (S : Finset ι) (f : ℝ→ℝ) (hf : legL2 f) (p : ι→ℝ[X]) :
    legFInner f (∑ j∈S,p j).eval=∑ j∈S,legFInner f (p j).eval := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [legFInner]
  | insert j S hj ih=>rw [Finset.sum_insert hj,Finset.sum_insert hj,leg_Finner_poly_add _ hf,ih]

def legK (n : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j∈Finset.range (n+1), C ((2*(j:ℝ)+1)/2*(legP j).eval y)*legP j

def legProject (n : ℕ) (f : ℝ→ℝ) : ℝ[X] :=
  ∑ j∈Finset.range (n+1), C ((2*(j:ℝ)+1)/2*legFInner f (legP j).eval)*legP j

theorem leg_basis_sum_degree (n : ℕ) (a : ℕ→ℝ) :
    (∑ j∈Finset.range (n+1), C (a j)*legP j).natDegree≤n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by rw [leg_P_degree]; have h:=Finset.mem_range.mp hj; omega)

theorem leg_K_degree (n : ℕ) (y : ℝ) : (legK n y).natDegree≤n := leg_basis_sum_degree _ _

theorem leg_project_degree (n : ℕ) (f : ℝ→ℝ) : (legProject n f).natDegree≤n := leg_basis_sum_degree _ _

theorem leg_K_eval (n : ℕ) (x y : ℝ) :
    (legK n y).eval x=∑ j∈Finset.range (n+1),(2*(j:ℝ)+1)/2*(legP j).eval x*(legP j).eval y := by
  simp only [legK,eval_finset_sum,eval_mul,eval_C]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem leg_K_diag_pos (n : ℕ) (y : ℝ) : 0<(legK n y).eval y := by
  rw [leg_K_eval,Finset.sum_range_succ']
  have hb : 0≤∑ j∈Finset.range n,(2*((j+1:ℕ):ℝ)+1)/2*(legP (j+1)).eval y*(legP (j+1)).eval y := by
    apply Finset.sum_nonneg
    intro j _
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  rw [leg_P0]
  norm_num at *
  linarith

theorem leg_basis_sum_inner (n j : ℕ) (hj : j≤n) (a : ℕ→ℝ) :
    legInner (∑ k∈Finset.range (n+1), C (a k)*legP k) (legP j) = a j*legEnergy (legP j) := by
  rw [leg_inner_sum]
  classical
  rw [Finset.sum_eq_single j]
  · rw [leg_inner_C,legEnergy]
  · intro k _ hkj
    rw [leg_inner_C,leg_orthogonal k j hkj,mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem leg_project_inner_basis (n j : ℕ) (hj : j≤n) (f : ℝ→ℝ) :
    legInner (legProject n f) (legP j)=legFInner f (legP j).eval := by
  rw [legProject,leg_basis_sum_inner n j hj,leg_norm]
  have h : 2*(j:ℝ)+1≠0 := by positivity
  field_simp

theorem leg_K_inner_basis (n j : ℕ) (hj : j≤n) (y : ℝ) :
    legInner (legK n y) (legP j)=(legP j).eval y := by
  rw [legK,leg_basis_sum_inner n j hj,leg_norm]
  have h : 2*(j:ℝ)+1≠0 := by positivity
  field_simp

theorem leg_K_reproduces (n : ℕ) (y : ℝ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    legInner p (legK n y)=p.eval y := by
  obtain ⟨a,ha⟩:=leg_span n p hp
  rw [ha,leg_inner_sum,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [leg_inner_C,leg_inner_comm,leg_K_inner_basis n j (by have h:=Finset.mem_range.mp hj; omega),eval_mul,eval_C]

theorem leg_project_kernel (n : ℕ) (f : ℝ→ℝ) (hf : legL2 f) (y : ℝ) :
    (legProject n f).eval y=∫ x:ℝ in (-1)..1,(legK n y).eval x*f x := by
  have h := leg_Finner_poly_sum (Finset.range (n+1)) f hf (fun j=>C ((2*(j:ℝ)+1)/2*(legP j).eval y)*legP j)
  have he : legFInner f (legK n y).eval=∑ j∈Finset.range (n+1), ((2*(j:ℝ)+1)/2*(legP j).eval y)*legFInner f (legP j).eval := by
    rw [legK,h]
    apply Finset.sum_congr rfl
    intro j _
    rw [leg_Finner_poly_C]
  change (legProject n f).eval y=legFInner (legK n y).eval f
  rw [leg_Finner_comm,he,legProject,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul,eval_C]
  ring

theorem leg_project_residual (n : ℕ) (f : ℝ→ℝ) (hf : legL2 f) (p : ℝ[X]) (hp : p.natDegree≤n) :
    legFInner (fun x=>f x-(legProject n f).eval x) p.eval=0 := by
  obtain ⟨a,ha⟩:=leg_span n p hp
  have hr : legL2 (fun x=>f x-(legProject n f).eval x) := leg_L2_sub _ _ hf (leg_poly_L2 _)
  rw [ha,leg_Finner_poly_sum _ _ hr]
  apply Finset.sum_eq_zero
  intro j hj
  rw [leg_Finner_poly_C,leg_Finner_sub _ _ _ hf (leg_poly_L2 _) (leg_poly_L2 _)]
  change a j*(legFInner f (legP j).eval-legInner (legProject n f) (legP j))=0
  rw [leg_project_inner_basis n j (by have h:=Finset.mem_range.mp hj; omega),sub_self,mul_zero]

theorem leg_project_pythagoras (n : ℕ) (f : ℝ→ℝ) (hf : legL2 f) (p : ℝ[X]) (hp : p.natDegree≤n) :
    legFEnergy (fun x=>f x-p.eval x)=legFEnergy (fun x=>f x-(legProject n f).eval x)+legEnergy (legProject n f-p) := by
  let r := fun x=>f x-(legProject n f).eval x
  let q := legProject n f-p
  have hr : legL2 r := leg_L2_sub _ _ hf (leg_poly_L2 _)
  have hq : q.natDegree≤n := (natDegree_sub_le _ _).trans (max_le (leg_project_degree n f) hp)
  have horth := leg_project_residual n f hf q hq
  have hrr := leg_L2_mul_integrable r r hr hr
  have hqq := leg_L2_mul_integrable q.eval q.eval (leg_poly_L2 q) (leg_poly_L2 q)
  have hrq := leg_L2_mul_integrable r q.eval hr (leg_poly_L2 q)
  have he (x:ℝ) : (f x-p.eval x)*(f x-p.eval x)=r x*r x+2*(r x*q.eval x)+q.eval x*q.eval x := by
    dsimp [r,q]; rw [eval_sub]; ring
  simp only [legFEnergy,legFInner,legEnergy,legInner]
  simp_rw [he]
  have hm : IntervalIntegrable (fun x=>2*(r x*q.eval x)) volume (-1) 1 := hrq.const_mul 2
  rw [intervalIntegral.integral_add (hrr.add hm) hqq,intervalIntegral.integral_add hrr hm,intervalIntegral.integral_const_mul]
  change legFEnergy r+2*legFInner r q.eval+legEnergy q=_
  rw [horth,mul_zero,add_zero]
  rfl

theorem leg_project_minimal (n : ℕ) (f : ℝ→ℝ) (hf : legL2 f) (p : ℝ[X]) (hp : p.natDegree≤n) :
    legFEnergy (fun x=>f x-(legProject n f).eval x)≤legFEnergy (fun x=>f x-p.eval x) ∧
      (legFEnergy (fun x=>f x-(legProject n f).eval x)=legFEnergy (fun x=>f x-p.eval x) ↔ p=legProject n f) := by
  rw [leg_project_pythagoras n f hf p hp]
  refine ⟨le_add_of_nonneg_right (leg_energy_nonneg _),?_⟩
  constructor
  · intro h
    have he : legEnergy (legProject n f-p)=0 := by linarith
    exact (sub_eq_zero.mp ((leg_energy_zero_iff _).mp he)).symm
  · intro h
    rw [h,sub_self,legEnergy,leg_inner_zero,add_zero]

theorem leg_CD_mul (n : ℕ) (x y : ℝ) :
    (x-y)*(legK n y).eval x=((n:ℝ)+1)/2*((legP (n+1)).eval x*(legP n).eval y-(legP n).eval x*(legP (n+1)).eval y) := by
  induction n with
  | zero => norm_num [leg_K_eval,Finset.sum_range_succ,leg_P0,leg_P1]; ring
  | succ n ih =>
    have hrecx := congrArg (Polynomial.eval x) (leg_recurrence_succ n)
    have hrecy := congrArg (Polynomial.eval y) (leg_recurrence_succ n)
    simp only [eval_mul,eval_C,eval_X,eval_add] at hrecx hrecy
    rw [leg_K_eval,Finset.sum_range_succ,← leg_K_eval n x y]
    push_cast
    linear_combination ih + (legP (n+1)).eval y/2*hrecx-(legP (n+1)).eval x/2*hrecy

theorem leg_CD (n : ℕ) (x y : ℝ) (h : x≠y) :
    (legK n y).eval x=((n:ℝ)+1)/2*((legP (n+1)).eval x*(legP n).eval y-(legP n).eval x*(legP (n+1)).eval y)/(x-y) := by
  have he := leg_CD_mul n x y
  apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
  linear_combination he

theorem leg_CD_diag_continuous (n : ℕ) (y : ℝ) :
    Tendsto (fun x : ℝ=>((n:ℝ)+1)/2*((legP (n+1)).eval x*(legP n).eval y-(legP n).eval x*(legP (n+1)).eval y)/(x-y))
      (𝓝[≠] y) (𝓝 ((legK n y).eval y)) := by
  have h : ContinuousWithinAt (legK n y).eval ({y}ᶜ) y := (legK n y).continuous.continuousAt.continuousWithinAt
  apply h.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact leg_CD n x y (by simpa using hx)

theorem leg_energy_add (p q : ℝ[X]) : legEnergy (p+q)=legEnergy p+2*legInner p q+legEnergy q := by
  unfold legEnergy
  rw [leg_inner_add,leg_inner_comm p (p+q),leg_inner_comm q (p+q),leg_inner_add,leg_inner_add,leg_inner_comm q p]
  ring

theorem leg_energy_C (c : ℝ) (p : ℝ[X]) : legEnergy (C c*p)=c^2*legEnergy p := by
  unfold legEnergy
  rw [leg_inner_C,leg_inner_comm p,leg_inner_C]
  ring

def legMinOne (n : ℕ) (y : ℝ) : ℝ[X] :=
  C (((legK n y).eval y)⁻¹)*legK n y

theorem leg_K_norm (n : ℕ) (y : ℝ) : legEnergy (legK n y)=(legK n y).eval y :=
  leg_K_reproduces n y (legK n y) (leg_K_degree n y)

theorem leg_min_one_properties (n : ℕ) (y : ℝ) :
    (legMinOne n y).natDegree≤n ∧ (legMinOne n y).eval y=1 ∧ legEnergy (legMinOne n y)=1/(legK n y).eval y := by
  have hk := (leg_K_diag_pos n y).ne'
  unfold legMinOne
  refine ⟨(natDegree_C_mul_le _ _).trans (leg_K_degree _ _),?_,?_⟩
  · rw [eval_mul,eval_C,inv_mul_cancel₀ hk]
  · rw [leg_energy_C,leg_K_norm]
    field_simp

/-- Math Workspace anchor: h-8707acd6322ddad3
对任意实际 L²[-1,1] 函数，Legendre 正交投影最佳且唯一，由真实 CD 核积分给出；核非对角闭式及对角真实连续延拓、再生、范数平方=对角值>0。任意 y 固定且 p(y)=1 的次数≤n 多项式，整体最小平方范数 1/K_n(y,y)，唯一最优是归一化核。 -/
theorem leg_min_one_optimal (n : ℕ) (y : ℝ) (p : ℝ[X]) (hp : p.natDegree≤n) (hy : p.eval y=1) :
    1/(legK n y).eval y≤legEnergy p ∧
      (legEnergy p=1/(legK n y).eval y ↔ p=legMinOne n y) := by
  let q := legMinOne n y
  let r := p-q
  have hq := leg_min_one_properties n y
  have hrd : r.natDegree≤n := (natDegree_sub_le _ _).trans (max_le hp hq.1)
  have horth : legInner r q=0 := by
    unfold q legMinOne
    rw [leg_inner_comm,leg_inner_C,leg_inner_comm,leg_K_reproduces n y r hrd]
    dsimp [r,q]
    rw [eval_sub,hy,hq.2.1,sub_self,mul_zero]
  have he : legEnergy p=legEnergy r+legEnergy q := by
    have h : p=r+q := by dsimp [r]; ring
    conv_lhs => rw [h,leg_energy_add,horth,mul_zero,add_zero]
  rw [show legEnergy q=1/(legK n y).eval y from hq.2.2] at he
  refine ⟨by linarith [leg_energy_nonneg r],?_⟩
  constructor
  · intro h
    have hh : legEnergy r=0 := by linarith
    exact sub_eq_zero.mp ((leg_energy_zero_iff _).mp hh)
  · intro h
    rw [h,hq.2.2]

theorem leg_K_endpoint (n : ℕ) : (legK n 1).eval 1=((n:ℝ)+1)^2/2 := by
  induction n with
  | zero=>norm_num [leg_K_eval,leg_P0,Finset.sum_range_succ]
  | succ n ih=>
    rw [leg_K_eval,Finset.sum_range_succ,←leg_K_eval n,ih,leg_P_at_one]
    push_cast
    ring

/-- Math Workspace anchor: h-3c19692b062abb35
K_n(1,1)=(n+1)²/2，端点取一的实际最小平方范数2/(n+1)²。 -/
theorem leg_endpoint_energy (n : ℕ) : legEnergy (legMinOne n 1)=2/((n:ℝ)+1)^2 := by
  rw [(leg_min_one_properties n 1).2.2,leg_K_endpoint]
  field_simp

theorem leg_P2_eval (x : ℝ) : (legP 2).eval x=(3*x^2-1)/2 := by
  have h := congrArg (Polynomial.eval x) (leg_recurrence_succ 0)
  norm_num [leg_P0,leg_P1] at h
  linarith [h]

theorem leg_P3_eval (x : ℝ) : (legP 3).eval x=(5*x^3-3*x)/2 := by
  have h := congrArg (Polynomial.eval x) (leg_recurrence_succ 1)
  norm_num [leg_P1,leg_P2_eval] at h
  nlinarith

theorem leg_P4_eval (x : ℝ) : (legP 4).eval x=(35*x^4-30*x^2+3)/8 := by
  have h := congrArg (Polynomial.eval x) (leg_recurrence_succ 2)
  norm_num [leg_P2_eval,leg_P3_eval] at h
  nlinarith

/-- Math Workspace anchor: h-2c7fbbde8f66c996
真实递推给 P₂=(3x²−1)/2、P₃=(5x³−3x)/2，并直接展开积分证明真实平方范数2/5、2/7和 P₃,P₁ 内积零。 -/
theorem leg_first_norms_direct :
    legEnergy (legP 2)=2/5 ∧ legEnergy (legP 3)=2/7 ∧ legInner (legP 3) (legP 1)=0 := by
  -- Evaluate the actual polynomial squares and products by their monomial integrals.
  have hI (k : ℕ) : (∫ x:ℝ in (-1)..1,x^k)=(1^ (k+1)-(-1:ℝ)^(k+1))/(k+1) := integral_pow k
  have h2 : ∀ x : ℝ, (legP 2).eval x*(legP 2).eval x=9/4*x^4-3/2*x^2+1/4 := by
    intro x; rw [leg_P2_eval]; ring
  have h3 : ∀ x : ℝ, (legP 3).eval x*(legP 3).eval x=25/4*x^6-15/2*x^4+9/4*x^2 := by
    intro x; rw [leg_P3_eval]; ring
  have h31 : ∀ x : ℝ, (legP 3).eval x*(legP 1).eval x=5/2*x^4-3/2*x^2 := by
    intro x; rw [leg_P3_eval,leg_P1,eval_X]; ring
  have hi (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x:ℝ in (-1)..1,f x-g x)=(∫ x:ℝ in (-1)..1,f x)-(∫ x:ℝ in (-1)..1,g x) :=
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have ha (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x:ℝ in (-1)..1,f x+g x)=(∫ x:ℝ in (-1)..1,f x)+(∫ x:ℝ in (-1)..1,g x) :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  unfold legEnergy legInner
  simp_rw [h2,h3,h31]
  rw [ha _ _ (by fun_prop) (by fun_prop),hi _ _ (by fun_prop) (by fun_prop),
    ha _ _ (by fun_prop) (by fun_prop),hi _ _ (by fun_prop) (by fun_prop),
    hi _ _ (by fun_prop) (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul,hI]
  norm_num

def legQuarticBest : ℝ[X] := C (6/7)*X^2-C (3/35)

theorem leg_quartic_best_degree : legQuarticBest.natDegree≤2 := by
  unfold legQuarticBest
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))

theorem leg_quartic_decomp :
    (X:ℝ[X])^4=legQuarticBest+C (8/35)*legP 4 ∧ legQuarticBest=C (4/7)*legP 2+C (1/5) := by
  constructor <;> apply Polynomial.funext <;> intro x <;> simp [legQuarticBest,leg_P4_eval,leg_P2_eval] <;> ring

theorem leg_quartic_projection : legProject 2 (fun x:ℝ=>x^4)=legQuarticBest := by
  let r := legProject 2 (fun x:ℝ=>x^4)-legQuarticBest
  have hrd : r.natDegree≤2 := (natDegree_sub_le _ _).trans (max_le (leg_project_degree _ _) leg_quartic_best_degree)
  have he : r=0 := by
    apply leg_basis_zero 2 r hrd
    intro j hj
    dsimp [r]
    rw [leg_inner_sub,leg_project_inner_basis 2 j hj]
    have h : legFInner (fun x:ℝ=>x^4) (legP j).eval=legInner ((X:ℝ[X])^4) (legP j) := by
      unfold legFInner legInner; simp
    rw [h,leg_quartic_decomp.1,leg_inner_add,leg_inner_C,leg_orthogonal 4 j (by omega),mul_zero,add_zero,sub_self]
  exact sub_eq_zero.mp he

theorem leg_quartic_error : legFEnergy (fun x:ℝ=>x^4-legQuarticBest.eval x)=128/11025 := by
  have h (x : ℝ) : x^4-legQuarticBest.eval x=(C (8/35)*legP 4).eval x := by
    have h := congrArg (Polynomial.eval x) leg_quartic_decomp.1
    simp only [eval_pow,eval_X,eval_add] at h
    linarith
  simp only [legFEnergy,legFInner]
  simp_rw [h]
  change legEnergy (C (8/35)*legP 4)=_
  rw [leg_energy_C,leg_norm]
  norm_num

/-- Math Workspace anchor: h-09d18bbb39a271b0
真实 x⁴ 的最佳二次 L² 逼近为 6x²/7−3/35，平方误差128/11025，唯一。 -/
theorem leg_quartic_best (p : ℝ[X]) (hp : p.natDegree≤2) :
    128/11025≤legFEnergy (fun x:ℝ=>x^4-p.eval x) ∧
      (legFEnergy (fun x:ℝ=>x^4-p.eval x)=128/11025 ↔ p=legQuarticBest) := by
  have hf : legL2 (fun x:ℝ=>x^4) := by
    convert leg_poly_L2 ((X:ℝ[X])^4) using 1
    funext x
    simp
  have h:=leg_project_minimal 2 (fun x:ℝ=>x^4) hf p hp
  rw [leg_quartic_projection,leg_quartic_error] at h
  exact ⟨h.1,eq_comm.trans h.2⟩

theorem leg_K_two_zero (x : ℝ) : (legK 2 0).eval x=9/8-15/8*x^2 := by
  norm_num [leg_K_eval,Finset.sum_range_succ,leg_P0,leg_P1,leg_P2_eval]
  ring

theorem leg_min_two_zero_eval (x : ℝ) : (legMinOne 2 0).eval x=1-5/3*x^2 := by
  simp only [legMinOne,eval_mul,eval_C,leg_K_two_zero]
  norm_num
  ring

/-- Math Workspace anchor: h-e62e63dfb35428a4
真实二次核 K₂(x,0)=9/8−15x²/8，0点取一唯一最小者1−5x²/3，积分平方范数8/9。 -/
theorem leg_min_two_zero (p : ℝ[X]) (hd : p.natDegree≤2) (hp : p.eval 0=1) :
    8/9≤legEnergy p ∧ (legEnergy p=8/9 ↔ ∀ x : ℝ,p.eval x=1-5/3*x^2) := by
  have h := leg_min_one_optimal 2 0 p hd hp
  norm_num [leg_K_two_zero] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  constructor
  · intro h x; rw [h,leg_min_two_zero_eval]
  · intro h; apply Polynomial.funext; intro x; rw [h,leg_min_two_zero_eval]

theorem leg_K_two_one (x : ℝ) : (legK 2 1).eval x=1/2+3/2*x+5/4*(3*x^2-1) := by
  norm_num [leg_K_eval,Finset.sum_range_succ,leg_P0,leg_P1,leg_P2_eval]
  ring

theorem leg_min_two_one_eval (x : ℝ) : (legMinOne 2 1).eval x=(5*x^2+2*x-1)/6 := by
  simp only [legMinOne,eval_mul,eval_C,leg_K_two_one]
  norm_num
  ring

def legCompareOne : ℝ[X] := C (1/4)*(1+X)^2

theorem leg_compare_one : legCompareOne.natDegree≤2 ∧ legCompareOne.eval 1=1 ∧ legEnergy legCompareOne=2/5 := by
  refine ⟨(natDegree_C_mul_le _ _).trans ?_,by norm_num [legCompareOne],?_⟩
  · rw [natDegree_pow]
    have hd : (1+X:ℝ[X]).natDegree≤1 := (natDegree_add_le _ _).trans (by simp)
    omega
  · unfold legEnergy legInner
    have he (x:ℝ) : legCompareOne.eval x*legCompareOne.eval x=1/16*(x+1)^4 := by simp [legCompareOne]; ring
    simp_rw [he,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_add_right (f:=fun x:ℝ=>x^4) 1,integral_pow]
    norm_num

/-- Math Workspace anchor: h-0fed226df04d4b46
真实二次端点核 K₂(x,1)，端点取一唯一最小者(5x²+2x−1)/6，平方范数2/9；比较者(1+x)²/4确实取一，平方范数2/5，更大。 -/
theorem leg_min_two_one (p : ℝ[X]) (hd : p.natDegree≤2) (hp : p.eval 1=1) :
    2/9≤legEnergy p ∧ (legEnergy p=2/9 ↔ ∀ x : ℝ,p.eval x=(5*x^2+2*x-1)/6) ∧
      legEnergy (legMinOne 2 1)<legEnergy legCompareOne := by
  have h := leg_min_one_optimal 2 1 p hd hp
  norm_num [leg_K_two_one] at h
  refine ⟨h.1,?_,?_⟩
  · rw [h.2]
    constructor
    · intro h x; rw [h,leg_min_two_one_eval]
    · intro h; apply Polynomial.funext; intro x; rw [h,leg_min_two_one_eval]
  · rw [leg_endpoint_energy,leg_compare_one.2.2]
    norm_num

/-- Math Workspace anchor: h-d4b6837b07889f1c
真实 Legendre 多项式 P_n 是 Rodrigues 的 n 阶实际解析导数除以2ⁿn!，次数恰 n、首项系数 L_n=(2n)!/(2ⁿ(n!)²)>0，且 P_n(1)=1、P_n(−x)=(−1)^nP_n(x)。 -/
theorem leg_analytic_rodrigues (n : ℕ) (x : ℝ) :
    (legP n).eval x=iteratedDeriv n (fun t:ℝ=>(t^2-1)^n) x/(2^n*(n.factorial:ℝ)) := by
  have hs : Function.Semiconj (fun p:ℝ[X]=>fun t:ℝ=>p.eval t) derivative deriv := by
    intro p; funext t; exact p.deriv.symm
  have h := congrFun (hs.iterate_right n (legBase n)) x
  have hbase : (fun t:ℝ=>(legBase n).eval t)=(fun t:ℝ=>(t^2-1)^n) := by funext t; simp [legBase]
  rw [hbase,←iteratedDeriv_eq_iterate] at h
  rw [legP,eval_mul,eval_C,h,legScale,div_eq_mul_inv,mul_comm]

/-- Math Workspace anchor: h-54461ff2fee707b4
任意 n 正交于真实低次数实多项式空间，真实无权[-1,1]积分范数平方=2/(2n+1)，三项递推精确成立并覆盖 n=0。 -/
theorem leg_recurrence (n : ℕ) :
    C (2*(n:ℝ)+1)*X*legP n=C ((n:ℝ)+1)*legP (n+1)+C (n:ℝ)*legP (n-1) := by
  cases n with
  | zero=>simp [leg_P0,leg_P1]
  | succ n=>
    push_cast
    change C (2*((n:ℝ)+1)+1)*X*legP (n+1)=C (((n:ℝ)+1)+1)*legP (n+2)+C ((n:ℝ)+1)*legP n
    rw [show 2*((n:ℝ)+1)+1=2*(n:ℝ)+3 by ring,show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    exact leg_recurrence_succ n

theorem leg_root_multiplicity_one (n : ℕ) (x : ℝ) (hx : (legP n).IsRoot x) :
    x∈Ioo (-1:ℝ) 1 ∧ (legP n).rootMultiplicity x=1 := by
  have hm := (mem_roots (leg_P_ne n)).mpr hx
  rw [leg_roots_exact n] at hm
  have hI := (leg_roots_mem n x).mp hm
  have h := Multiset.count_eq_one_of_mem (legInteriorRoots n).nodup hm
  rw [← leg_roots_exact n,count_roots] at h
  exact ⟨hI.1,h⟩

theorem leg_derivative_root_multiplicity_one (n : ℕ) (hn : 0<n) (x : ℝ) (hx : (legP n).derivative.IsRoot x) :
    x∈Ioo (-1:ℝ) 1 ∧ (legP n).derivative.rootMultiplicity x=1 := by
  have hm := (mem_roots (leg_derivative_ne n hn)).mpr hx
  rw [leg_derivative_roots_exact n hn] at hm
  have hI : x∈Ioo (-1:ℝ) 1 := (Finset.mem_filter.mp hm).2
  have h := Multiset.count_eq_one_of_mem (legDerivativeRoots n).nodup hm
  rw [← leg_derivative_roots_exact n hn,count_roots] at h
  exact ⟨hI,h⟩

/-- Math Workspace anchor: h-8553c7d5d5bf187f
真实导数多项式族P_n′（n≥1）在权1−x² 的内积下正交，范数平方2n(n+1)/(2n+1)；P₁′=1且范数4/3，次数恰n−1，所有次数从0开始且实际张成。 -/
theorem leg_weighted_derivative_integral (n m : ℕ) :
    (∫ x:ℝ in (-1)..1,(1-x^2)*(legP n).derivative.eval x*(legP m).derivative.eval x)=
      if n=m then 2*(n:ℝ)*((n:ℝ)+1)/(2*(n:ℝ)+1) else 0 := by
  simpa [legInner,legW] using leg_weighted_derivative_orthog n m

theorem leg_derivative_span (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    ∃ a : ℕ→ℝ, p=∑ j∈Finset.range (n+1),C (a j)*(legP (j+1)).derivative := by
  classical
  induction n generalizing p with
  | zero =>
    refine ⟨fun _=>p.coeff 0,?_⟩
    simpa [leg_P1] using eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
  | succ n ih=>
    let Q := (legP (n+2)).derivative
    have hdeg : Q.natDegree=n+1 := by rw [leg_derivative_degree (n+2) (by omega)]; omega
    have hQ : Q≠0 := leg_derivative_ne (n+2) (by omega)
    have hL : Q.leadingCoeff≠0 := mt leadingCoeff_eq_zero.mp hQ
    let c := p.coeff (n+1)/Q.leadingCoeff
    let r := p-C c*Q
    have hr : r.natDegree≤n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      unfold r
      rw [coeff_sub,coeff_C_mul]
      rcases eq_or_lt_of_le (show n+1≤k by omega) with rfl|hlt
      · have hq : Q.coeff (n+1)=Q.leadingCoeff := by rw [← hdeg,coeff_natDegree]
        rw [hq]; dsimp [c]; rw [div_mul_cancel₀ _ hL,sub_self]
      · have h0 : p.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt)
        have h1 : Q.coeff k=0 := coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hlt)
        rw [h0,h1,mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih r hr
    refine ⟨fun j=>if j=n+1 then c else a j,?_⟩
    rw [Finset.sum_range_succ]
    have hS : (∑ j∈Finset.range (n+1), C (if j=n+1 then c else a j)*(legP (j+1)).derivative)=
        ∑ j∈Finset.range (n+1),C (a j)*(legP (j+1)).derivative := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (by have hh:=Finset.mem_range.mp hj; omega)]
    rw [hS,← ha]
    simp [r,Q]
