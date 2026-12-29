import MathLibrary.ApproximationTheory.RationalBest
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.ApproximationTheory.NewmanRational
open Polynomial Set Filter
open scoped Polynomial BigOperators Topology
noncomputable section

def gAlpha (γ:ℝ):ℝ:=Real.exp (-γ)
def gNode (γ:ℝ)(j:ℕ):ℝ:=gAlpha γ ^ j
def gP (n:ℕ)(γ:ℝ):ℝ[X]:=∏ j∈Finset.range n,(X+C (gNode γ j))
def gReflect (P:ℝ[X]):ℝ[X]:=P.comp (-X)
def gDen (n:ℕ)(γ:ℝ):ℝ[X]:=gP n γ+gReflect (gP n γ)
def gNum (n:ℕ)(γ:ℝ):ℝ[X]:=X*(gP n γ-gReflect (gP n γ))
def gRat (n:ℕ)(γ x:ℝ):ℝ:=(gNum n γ).eval x/(gDen n γ).eval x
def gGamma (n:ℕ):ℝ:=1/Real.sqrt n
def gNewman (n:ℕ)(x:ℝ):ℝ:=gRat n (gGamma n) x

theorem g_alpha_pos (γ:ℝ):0<gAlpha γ:=Real.exp_pos _
theorem g_alpha_lt_one (γ:ℝ)(hγ:0<γ):gAlpha γ<1:=by
  unfold gAlpha;rw [Real.exp_lt_one_iff];linarith
theorem g_node_pos (γ:ℝ)(j:ℕ):0<gNode γ j:=pow_pos (g_alpha_pos _) _
theorem g_node_exp (γ:ℝ)(j:ℕ):gNode γ j=Real.exp (-(j:ℝ)*γ):=by
  unfold gNode gAlpha
  rw [←Real.exp_nat_mul]
  congr 1
  ring
theorem g_node_anti (γ:ℝ)(hγ:0<γ){i j:ℕ}(hij:i≤j):gNode γ j≤gNode γ i:=by
  rw [g_node_exp,g_node_exp,Real.exp_le_exp]
  have hij' : (i:ℝ)≤(j:ℝ):=by exact_mod_cast hij
  nlinarith [mul_le_mul_of_nonneg_right hij' hγ.le]

theorem g_P_eval (n:ℕ)(γ x:ℝ):(gP n γ).eval x=∏ j∈Finset.range n,(x+gNode γ j):=by
  simp [gP,eval_prod]
theorem g_reflect_eval (P:ℝ[X])(x:ℝ):(gReflect P).eval x=P.eval (-x):=by simp [gReflect,eval_comp]
theorem g_reflect_coeff (P:ℝ[X])(i:ℕ):(gReflect P).coeff i=P.coeff i*(-1:ℝ)^i:=by
  unfold gReflect
  rw [show (-X:ℝ[X])=C (-1:ℝ)*X by simp,comp_C_mul_X_coeff]
theorem g_P_monic (n:ℕ)(γ:ℝ):(gP n γ).Monic:=monic_prod_of_monic _ _ (fun _ _=>monic_X_add_C _)
theorem g_P_degree (n:ℕ)(γ:ℝ):(gP n γ).natDegree=n:=by
  unfold gP
  rw [natDegree_prod_of_monic _ _ (fun _ _=>monic_X_add_C _)]
  simp
theorem g_reflect_degree_le (P:ℝ[X]):(gReflect P).natDegree≤P.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [g_reflect_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
theorem g_P_top (n:ℕ)(γ:ℝ):(gP n γ).coeff n=1:=by
  conv_lhs=>rhs; rw [←g_P_degree n γ]
  rw [coeff_natDegree,(g_P_monic n γ).leadingCoeff]
theorem g_P_second (n:ℕ)(γ:ℝ)(hn:0<n):(gP n γ).coeff (n-1)=∑ j∈Finset.range n,gNode γ j:=by
  have he:(gP n γ).nextCoeff=(gP n γ).coeff (n-1):=by
    unfold nextCoeff
    rw [g_P_degree,if_neg hn.ne']
  rw [←he]
  unfold gP
  rw [Monic.nextCoeff_prod _ _ (fun j _=>monic_X_add_C _)]
  simp [nextCoeff_X_add_C]
theorem g_P_second_pos (n:ℕ)(γ:ℝ)(hn:0<n):0<(gP n γ).coeff (n-1):=by
  rw [g_P_second n γ hn]
  exact Finset.sum_pos (fun j _=>g_node_pos _ _) (Finset.nonempty_range_iff.mpr hn.ne')

theorem g_degrees (n:ℕ)(γ:ℝ):(gNum n γ).natDegree≤n+1∧(gDen n γ).natDegree≤n:=by
  have hr := (g_reflect_degree_le (gP n γ)).trans_eq (g_P_degree n γ)
  have hp := (g_P_degree n γ).le
  constructor
  · unfold gNum
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have h:= (natDegree_sub_le (gP n γ) (gReflect (gP n γ))).trans (max_le hp hr)
    omega
  · exact (natDegree_add_le _ _).trans (max_le hp hr)
theorem g_den_coeff (n:ℕ)(γ:ℝ)(i:ℕ):(gDen n γ).coeff i=(gP n γ).coeff i*(1+(-1:ℝ)^i):=by
  rw [gDen,coeff_add,g_reflect_coeff];ring
theorem g_diff_coeff (n:ℕ)(γ:ℝ)(i:ℕ):(gP n γ-gReflect (gP n γ)).coeff i=(gP n γ).coeff i*(1-(-1:ℝ)^i):=by
  rw [coeff_sub,g_reflect_coeff];ring

/-- Math Workspace anchor: h-1266da897b89b794
偶数 n：分子分母均 n 次；奇数 n：分子 n+1、分母 n−1，实际构造为偶有理且全实轴分母正。 -/
theorem g_degrees_even (n:ℕ)(γ:ℝ)(hn:0<n)(he:Even n):
    (gNum n γ).natDegree=n∧(gDen n γ).natDegree=n:=by
  have ho:Odd (n-1):=by obtain ⟨k,hk⟩:=he;refine ⟨k-1,?_⟩;omega
  have hdiff:(gP n γ-gReflect (gP n γ)).natDegree≤n-1:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [g_diff_coeff]
    by_cases h:i=n
    · subst i;rw [he.neg_one_pow,sub_self,mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [g_P_degree];omega),zero_mul]
  have hdn:(gP n γ-gReflect (gP n γ)).coeff (n-1)≠0:=by
    rw [g_diff_coeff,ho.neg_one_pow]
    intro hz
    have h:=g_P_second_pos n γ hn
    linarith
  have hdEq: (gP n γ-gReflect (gP n γ)).natDegree=n-1:=le_antisymm hdiff (le_natDegree_of_ne_zero hdn)
  have hdn0:gP n γ-gReflect (gP n γ)≠0:=by intro h;rw [h,coeff_zero] at hdn;exact hdn rfl
  constructor
  · rw [gNum,natDegree_mul X_ne_zero hdn0,natDegree_X,hdEq]
    omega
  · apply le_antisymm (g_degrees n γ).2
    apply le_natDegree_of_ne_zero
    rw [g_den_coeff,g_P_top,he.neg_one_pow]
    norm_num

theorem g_degrees_odd (n:ℕ)(γ:ℝ)(hn:0<n)(ho:Odd n):
    (gNum n γ).natDegree=n+1∧(gDen n γ).natDegree=n-1:=by
  have he:Even (n-1):=by obtain ⟨k,hk⟩:=ho;exact ⟨k,by omega⟩
  have hdc:(gP n γ-gReflect (gP n γ)).coeff n≠0:=by rw [g_diff_coeff,g_P_top,ho.neg_one_pow];norm_num
  have hdiff:(gP n γ-gReflect (gP n γ)).natDegree=n:=le_antisymm
    ((natDegree_sub_le _ _).trans (max_le (g_P_degree n γ).le ((g_reflect_degree_le _).trans_eq (g_P_degree n γ)))) (le_natDegree_of_ne_zero hdc)
  have hdn0:gP n γ-gReflect (gP n γ)≠0:=by intro h;rw [h,coeff_zero] at hdc;exact hdc rfl
  constructor
  · rw [gNum,natDegree_mul X_ne_zero hdn0,natDegree_X,hdiff];omega
  · apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [g_den_coeff]
      by_cases h:i=n
      · subst i;rw [ho.neg_one_pow,add_neg_cancel,mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [g_P_degree];omega),zero_mul]
    · apply le_natDegree_of_ne_zero
      rw [g_den_coeff,he.neg_one_pow]
      have h:=g_P_second_pos n γ hn
      linarith

theorem g_P_pos (n:ℕ)(γ x:ℝ)(hx:0≤x):0<(gP n γ).eval x:=by
  rw [g_P_eval]
  exact Finset.prod_pos (fun j _=>add_pos_of_nonneg_of_pos hx (g_node_pos _ _))

theorem g_P_reflect_abs_lt (n:ℕ)(hn:0<n)(γ x:ℝ)(hx:0<x):
    |(gP n γ).eval (-x)|<(gP n γ).eval x:=by
  rw [g_P_eval,g_P_eval,Finset.abs_prod]
  have hle(j:ℕ):|-x+gNode γ j|<x+gNode γ j:=by
    apply abs_lt.mpr
    constructor <;> linarith [g_node_pos γ j]
  by_cases h:∃ j∈Finset.range n,-x+gNode γ j=0
  · obtain ⟨j,hj,hj0⟩:=h
    rw [Finset.prod_eq_zero hj (by rw [hj0,abs_zero])]
    exact Finset.prod_pos (fun j _=>add_pos hx (g_node_pos _ _))
  · apply Finset.prod_lt_prod_of_nonempty (fun j hj=>abs_pos.mpr (fun hz=>h ⟨j,hj,hz⟩))
    · exact fun j _=>hle j
    · exact Finset.nonempty_range_iff.mpr hn.ne'

theorem g_den_eval (n:ℕ)(γ x:ℝ):(gDen n γ).eval x=(gP n γ).eval x+(gP n γ).eval (-x):=by
  simp [gDen,g_reflect_eval]
theorem g_num_eval (n:ℕ)(γ x:ℝ):(gNum n γ).eval x=x*((gP n γ).eval x-(gP n γ).eval (-x)):=by
  simp [gNum,g_reflect_eval]

theorem g_den_even (n:ℕ)(γ x:ℝ):(gDen n γ).eval (-x)=(gDen n γ).eval x:=by
  rw [g_den_eval,g_den_eval,neg_neg,add_comm]
theorem g_num_even (n:ℕ)(γ x:ℝ):(gNum n γ).eval (-x)=(gNum n γ).eval x:=by
  rw [g_num_eval,g_num_eval,neg_neg];ring
theorem g_rat_even (n:ℕ)(γ x:ℝ):gRat n γ (-x)=gRat n γ x:=by
  unfold gRat
  rw [g_num_even,g_den_even]

theorem g_den_pos (n:ℕ)(hn:0<n)(γ x:ℝ):0<(gDen n γ).eval x:=by
  by_cases h:0≤x
  · rw [g_den_eval]
    rcases lt_or_eq_of_le h with h'|h'
    · have hlt:=g_P_reflect_abs_lt n hn γ x h'
      have hneg:-(gP n γ).eval (-x)≤|(gP n γ).eval (-x)|:=neg_le_abs _
      linarith
    · subst x
      rw [neg_zero]
      exact add_pos (g_P_pos n γ 0 le_rfl) (g_P_pos n γ 0 le_rfl)
  · have hh:0< -x:=by linarith
    rw [←g_den_even n γ x,g_den_eval,neg_neg]
    have hlt:=g_P_reflect_abs_lt n hn γ (-x) hh
    rw [neg_neg] at hlt
    linarith [neg_le_abs ((gP n γ).eval x)]

theorem g_nonnegative_small (n:ℕ)(hn:0<n)(γ:ℝ)(hγ:0<γ)(x:ℝ)
    (hx:0≤x)(hsmall:x≤gNode γ (n-1)):
    0≤gRat n γ x ∧ gRat n γ x≤x:=by
  have hneg:0≤(gP n γ).eval (-x):=by
    rw [g_P_eval]
    apply Finset.prod_nonneg
    intro j hj
    have h:=g_node_anti γ hγ (show j≤n-1 by have hj':=Finset.mem_range.mp hj;omega)
    linarith
  have hcomp:(gP n γ).eval (-x)≤(gP n γ).eval x:=by
    rw [g_P_eval,g_P_eval]
    apply Finset.prod_le_prod
    · intro j hj
      have hj':=Finset.mem_range.mp hj
      have h:=g_node_anti γ hγ (show j≤n-1 by omega)
      linarith
    · intro j _
      linarith
  have hp:=g_den_pos n hn γ x
  rw [gRat,g_num_eval]
  constructor
  · exact div_nonneg (mul_nonneg hx (sub_nonneg.mpr hcomp)) hp.le
  · apply (div_le_iff₀ hp).mpr
    rw [g_den_eval]
    nlinarith [mul_nonneg hx hneg]

theorem g_small_error (n:ℕ)(hn:0<n)(γ:ℝ)(hγ:0<γ)(x:ℝ)
    (hx:0≤x)(hsmall:x≤gNode γ (n-1)):
    |gRat n γ x-x|≤Real.exp (-((n-1:ℕ):ℝ)*γ):=by
  have h:=g_nonnegative_small n hn γ hγ x hx hsmall
  rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
  have he:=g_node_exp γ (n-1)
  linarith

/-- Math Workspace anchor: h-3f71ffd62c315bbc
节点处真实 r_n(±α^j)=|±α^j| 与原点区间非负和上界。 -/
theorem g_at_node (n:ℕ)(_hn:0<n)(γ:ℝ)(j:ℕ)(hj:j<n):
    gRat n γ (gNode γ j)=gNode γ j:=by
  have hp:(gP n γ).eval (-gNode γ j)=0:=by
    rw [g_P_eval]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by ring)
  have hpos:=g_P_pos n γ (gNode γ j) (g_node_pos _ _).le
  rw [gRat,g_num_eval,g_den_eval,hp,add_zero,sub_zero]
  exact mul_div_cancel_right₀ _ hpos.ne'

theorem g_at_neg_node (n:ℕ)(hn:0<n)(γ:ℝ)(j:ℕ)(hj:j<n):
    gRat n γ (-gNode γ j)=|-gNode γ j|:=by
  rw [g_rat_even,g_at_node n hn γ j hj,abs_neg,abs_of_pos (g_node_pos _ _)]

-- Actual positive-rational class is equivalent to the textbook's nonvanishing-denominator representations.
theorem g_q_sign (q:ℝ[X])(hq:∀ x∈Icc (-1:ℝ) 1,q.eval x≠0):
    (∀ x∈Icc (-1:ℝ) 1, 0<q.eval x)∨(∀ x∈Icc (-1:ℝ) 1,q.eval x<0):=by
  have h0:q.eval (-1)≠0:=hq (-1) (left_mem_Icc.mpr (by norm_num))
  rcases lt_or_gt_of_ne h0 with hn|hp
  · right
    intro x hx
    by_contra! h
    have hsub:Icc (-1:ℝ) x⊆Icc (-1) 1:=Icc_subset_Icc_right hx.2
    obtain ⟨y,hy,he⟩:=intermediate_value_Icc hx.1 q.continuousOn (show (0:ℝ)∈Icc (q.eval (-1)) (q.eval x) from ⟨hn.le,h⟩)
    exact hq y (hsub hy) he
  · left
    intro x hx
    by_contra! h
    have hsub:Icc (-1:ℝ) x⊆Icc (-1) 1:=Icc_subset_Icc_right hx.2
    obtain ⟨y,hy,he⟩:=intermediate_value_Icc' hx.1 q.continuousOn (show (0:ℝ)∈Icc (q.eval x) (q.eval (-1)) from ⟨h,hp.le⟩)
    exact hq y (hsub hy) he

def gAbs:C(Icc (-1:ℝ) 1,ℝ):=⟨fun x=>|x|,continuous_subtype_val.abs⟩
def gE (N:ℕ):ℝ:=sInf (rationalError gAbs '' RationalClass (-1) 1 N N)
def gRatMap (n:ℕ)(hn:0<n)(γ:ℝ):C(Icc (-1:ℝ) 1,ℝ):=
  rationalMap (gNum n γ) (gDen n γ) (fun x _=>g_den_pos n hn γ x)

theorem g_rat_map_apply (n:ℕ)(hn:0<n)(γ:ℝ)(x:Icc (-1:ℝ) 1):
    gRatMap n hn γ x=gRat n γ x:=rfl

/-- Math Workspace anchor: h-86388981ca7fd13d
真实有理类及下确界、实际 Newman 分子分母、全实轴正分母、偶函数及次数预算。 -/
theorem g_rat_class (n:ℕ)(hn:0<n)(γ:ℝ):gRatMap n hn γ∈RationalClass (-1) 1 (n+1) (n+1):=by
  refine ⟨gNum n γ,gDen n γ,⟨(g_degrees n γ).1,(g_degrees n γ).2.trans (Nat.le_succ _),fun x _=>g_den_pos n hn γ x⟩,rfl⟩
theorem g_errors_bdd (N:ℕ):BddBelow (rationalError gAbs '' RationalClass (-1) 1 N N):=by
  refine ⟨0,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact norm_nonneg _
theorem g_errors_nonempty (N:ℕ):(rationalError gAbs '' RationalClass (-1) 1 N N).Nonempty:=by
  let r:=rationalMap (a:=(-1:ℝ)) (b:=1) 0 1 (fun _ _=>by simp)
  refine ⟨rationalError gAbs r,r,?_ ,rfl⟩
  exact ⟨0,1,⟨by simp,by simp,fun _ _=>by simp⟩,rfl⟩
theorem g_E_upper (N:ℕ)(r:C(Icc (-1:ℝ) 1,ℝ))(hr:r∈RationalClass (-1) 1 N N):
    gE N≤rationalError gAbs r:=csInf_le (g_errors_bdd N) ⟨r,hr,rfl⟩
theorem g_E_lower (N:ℕ)(B:ℝ)(h:∀ r∈RationalClass (-1) 1 N N,B≤rationalError gAbs r):B≤gE N:=by
  apply le_csInf (g_errors_nonempty N)
  rintro _ ⟨r,hr,rfl⟩
  exact h r hr

theorem g_class_no_zeros (N:ℕ)(r:C(Icc (-1:ℝ) 1,ℝ)):
    r∈RationalClass (-1) 1 N N↔∃ P Q:ℝ[X],P.natDegree≤N∧Q.natDegree≤N∧
       (∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)∧∀ x:Icc (-1:ℝ) 1,r x=P.eval (x:ℝ)/Q.eval (x:ℝ):=by
  constructor
  · rintro ⟨P,Q,h,rfl⟩
    exact ⟨P,Q,h.1,h.2.1,fun x hx=>(h.2.2 x hx).ne',fun x=>rfl⟩
  · rintro ⟨P,Q,hP,hQ,hne,he⟩
    rcases g_q_sign Q hne with hp|hn
    · refine ⟨P,Q,⟨hP,hQ,hp⟩,?_⟩
      ext x
      exact he x
    · refine ⟨-P,-Q,⟨by simpa,by simpa,fun x hx=>by rw [eval_neg];exact neg_pos.mpr (hn x hx)⟩,?_⟩
      ext x
      rw [he x,rationalMap_apply,eval_neg,eval_neg,neg_div_neg_eq]

-- The exact integer window is a finite subset of the actual n nodes.
def gWindow (n:ℕ)(t w:ℝ):Finset ℕ:=(Finset.range n).filter (fun j=>|(j:ℝ)-t|≤w)

theorem g_window_card (n:ℕ)(t w:ℝ)(hw:0≤w)(ht0:0≤t)(htn:t≤((n-1:ℕ):ℝ))(hwn:w≤((n-1:ℕ):ℝ))(hn:0<n):
    ⌊w⌋₊≤(gWindow n t w).card:=by
  let a:=max 0 (t-w)
  let b:=min ((n-1:ℕ):ℝ) (t+w)
  have ha:0≤a:=le_max_left _ _
  have hbw:w≤b-a:=by
    unfold a b
    rcases le_total 0 (t-w) with H|H <;> rcases le_total ((n-1:ℕ):ℝ) (t+w) with H'|H'
    · rw [max_eq_right H,min_eq_left H'];linarith
    · rw [max_eq_right H,min_eq_right H'];linarith
    · rw [max_eq_left H,min_eq_left H'];linarith
    · rw [max_eq_left H,min_eq_right H'];linarith
  let k:=⌈a⌉₊
  let S:=Finset.Ico k (k+⌊w⌋₊)
  have hS:S⊆gWindow n t w:=by
    intro j hj
    have hj': k≤j ∧ j<k+⌊w⌋₊:=Finset.mem_Ico.mp hj
    have hja:a≤(j:ℝ):=(Nat.le_ceil a).trans (by exact_mod_cast hj'.1)
    have hj1:(j:ℝ)+1≤(k:ℝ)+(⌊w⌋₊:ℝ):=by exact_mod_cast (show j+1≤k+⌊w⌋₊ by omega)
    have hk:(k:ℝ)<a+1:=Nat.ceil_lt_add_one ha
    have hf:(⌊w⌋₊:ℝ)≤w:=Nat.floor_le hw
    have hjb:(j:ℝ)≤b:=by linarith
    have hjn:(j:ℝ)≤((n-1:ℕ):ℝ):=hjb.trans (min_le_left _ _)
    have hjn':j≤n-1:=by exact_mod_cast hjn
    have hdist:|(j:ℝ)-t|≤w:=abs_le.mpr ⟨by linarith [le_max_right 0 (t-w)],by linarith [min_le_right ((n-1:ℕ):ℝ) (t+w)]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hdist⟩
  have hcard:S.card=⌊w⌋₊:=by unfold S;rw [Nat.card_Ico];omega
  rw [←hcard]
  exact Finset.card_le_card hS

def gBeta:ℝ:=(Real.exp 1-1)/(Real.exp 1+1)
theorem g_exp_one_gt:1<Real.exp 1:=Real.one_lt_exp_iff.mpr (by norm_num)
theorem g_beta_pos:0<gBeta:=by
  unfold gBeta
  exact div_pos (sub_pos.mpr g_exp_one_gt) (by positivity)
theorem g_beta_lt_one:gBeta<1:=by
  unfold gBeta
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem g_beta_contraction (y:ℝ)(hl:Real.exp (-1)≤y)(hu:y≤Real.exp 1):
    |1-y|/(1+y)≤gBeta:=by
  let e:=Real.exp 1
  have he:1<e:=g_exp_one_gt
  have hy:0<y:=(Real.exp_pos _).trans_le hl
  have hly:1≤e*y:=by
    rw [Real.exp_neg] at hl
    have h:=mul_le_mul_of_nonneg_left hl (by positivity:0≤e)
    rw [show Real.exp 1*(Real.exp 1)⁻¹=1 by exact mul_inv_cancel₀ (Real.exp_pos _).ne'] at h
    exact h
  unfold gBeta
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  change |1-y| * (e+1)≤(e-1)*(1+y)
  by_cases h:y≤1
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [hly]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    nlinarith only [hu]

def gFactor (γ x:ℝ)(j:ℕ):ℝ:=|x-gNode γ j|/(x+gNode γ j)
theorem g_factor_nonneg (γ x:ℝ)(hx:0<x)(j:ℕ):0≤gFactor γ x j:=div_nonneg (abs_nonneg _) (add_pos hx (g_node_pos _ _)).le
theorem g_factor_le_one (γ x:ℝ)(hx:0<x)(j:ℕ):gFactor γ x j≤1:=by
  unfold gFactor
  apply (div_le_one (add_pos hx (g_node_pos _ _))).mpr
  exact abs_le.mpr ⟨by linarith,by linarith [g_node_pos γ j]⟩

def gLogT (γ x:ℝ):ℝ:=-Real.log x/γ
theorem g_logT_mem (n:ℕ)(_hn:0<n)(γ:ℝ)(hγ:0<γ)(x:ℝ)
    (hl:gNode γ (n-1)≤x)(hu:x≤1):
    0≤gLogT γ x ∧ gLogT γ x≤((n-1:ℕ):ℝ):=by
  have hx:0<x:=(g_node_pos _ _).trans_le hl
  have hlog:Real.log x≤0:=Real.log_nonpos hx.le hu
  have hlo:=Real.log_le_log (g_node_pos _ _) hl
  rw [g_node_exp,Real.log_exp] at hlo
  unfold gLogT
  exact ⟨div_nonneg (neg_nonneg.mpr hlog) hγ.le,(div_le_iff₀ hγ).mpr (by linarith)⟩

theorem g_factor_ratio (γ x:ℝ)(hγ:0<γ)(hx:0<x)(j:ℕ):
    gNode γ j/x=Real.exp (γ*(gLogT γ x-(j:ℝ))):=by
  rw [g_node_exp]
  conv_lhs=>rhs;rw [←Real.exp_log hx]
  rw [←Real.exp_sub]
  congr 1
  unfold gLogT
  field_simp [hγ.ne']
  ring

theorem g_factor_window (γ x:ℝ)(hγ:0<γ)(hx:0<x)(j:ℕ)
    (hj:|(j:ℝ)-gLogT γ x|≤1/γ):
    gFactor γ x j≤gBeta:=by
  have ha:|gLogT γ x-(j:ℝ)|≤1/γ:=by rwa [abs_sub_comm]
  have hA:|γ*(gLogT γ x-(j:ℝ))|≤1:=by
    rw [abs_mul,abs_of_pos hγ]
    exact (mul_le_mul_of_nonneg_left ha hγ.le).trans_eq (by field_simp [hγ.ne'])
  have hB:=abs_le.mp hA
  have hl:Real.exp (-1)≤gNode γ j/x:=by rw [g_factor_ratio γ x hγ hx j,Real.exp_le_exp];exact hB.1
  have hu:gNode γ j/x≤Real.exp 1:=by rw [g_factor_ratio γ x hγ hx j,Real.exp_le_exp];exact hB.2
  have he:gFactor γ x j=|1-gNode γ j/x|/(1+gNode γ j/x):=by
    unfold gFactor
    rw [show (1:ℝ)-gNode γ j/x=(x-gNode γ j)/x by field_simp [hx.ne'],
      show (1:ℝ)+gNode γ j/x=(x+gNode γ j)/x by field_simp [hx.ne'],
      abs_div,abs_of_pos hx,div_div_div_cancel_right₀ hx.ne']
  rw [he]
  exact g_beta_contraction _ hl hu

def gQ (n:ℕ)(γ x:ℝ):ℝ:=(gP n γ).eval (-x)/(gP n γ).eval x

theorem g_Q_abs_prod (n:ℕ)(γ x:ℝ)(hx:0<x):
    |gQ n γ x|=∏ j∈Finset.range n,gFactor γ x j:=by
  unfold gQ gFactor
  rw [g_P_eval,g_P_eval,abs_div,Finset.abs_prod,Finset.abs_prod,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [abs_of_pos (add_pos hx (g_node_pos _ _))]
  congr 1
  rw [show -x+gNode γ j= -(x-gNode γ j) by ring,abs_neg]

theorem g_Q_abs_lt_one (n:ℕ)(hn:0<n)(γ x:ℝ)(hx:0<x):|gQ n γ x|<1:=by
  unfold gQ
  rw [abs_div,abs_of_pos (g_P_pos n γ x hx.le)]
  exact (div_lt_one (g_P_pos n γ x hx.le)).mpr (g_P_reflect_abs_lt n hn γ x hx)

theorem g_Q_window_bound (n:ℕ)(hn:0<n)(γ:ℝ)(hγ:0<γ)(hw:1/γ≤((n-1:ℕ):ℝ))(x:ℝ)
    (hl:gNode γ (n-1)≤x)(hu:x≤1):
    |gQ n γ x|≤gBeta^⌊1/γ⌋₊:=by
  let t:=gLogT γ x
  let S:=gWindow n t (1/γ)
  have hx:0<x:=(g_node_pos _ _).trans_le hl
  obtain ⟨ht0,htn⟩:=g_logT_mem n hn γ hγ x hl hu
  have hcard:=g_window_card n t (1/γ) (by positivity) ht0 htn hw hn
  have hS:S⊆Finset.range n:=Finset.filter_subset _ _
  have hprod:(∏ j∈Finset.range n,gFactor γ x j)≤∏ j∈S,gFactor γ x j:=
    Finset.prod_le_prod_of_subset_of_le_one hS (fun j _=>g_factor_nonneg γ x hx j) (fun j _ _=>g_factor_le_one γ x hx j)
  have hbet:(∏ j∈S,gFactor γ x j)≤gBeta^S.card:=by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod (fun j _=>g_factor_nonneg γ x hx j)
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact g_factor_window γ x hγ hx j hj'
  rw [g_Q_abs_prod n γ x hx]
  exact hprod.trans (hbet.trans (pow_le_pow_of_le_one g_beta_pos.le g_beta_lt_one.le hcard))

theorem g_error_formula (n:ℕ)(hn:0<n)(γ x:ℝ)(hx:0<x):
    gRat n γ x-x= -2*x*gQ n γ x/(1+gQ n γ x):=by
  have hP:=g_P_pos n γ x hx.le
  have hD:=g_den_pos n hn γ x
  rw [g_den_eval] at hD
  rw [gRat,g_num_eval,g_den_eval,gQ]
  field_simp [hP.ne',hD.ne']
  ring

theorem g_error_from_Q (n:ℕ)(hn:0<n)(γ x b:ℝ)(hx:0<x)(hx1:x≤1)
    (hb0:0≤b)(hb:b<1)(hQ:|gQ n γ x|≤b):
    |gRat n γ x-x|≤2*b/(1-b):=by
  have hpos:0<1+gQ n γ x:=by
    linarith [neg_le_abs (gQ n γ x)]
  rw [g_error_formula n hn γ x hx,abs_div,abs_mul,abs_mul,abs_of_pos hpos]
  norm_num
  rw [abs_of_pos hx]
  apply (div_le_div_iff₀ hpos (sub_pos.mpr hb)).mpr
  have hnum:2*x*|gQ n γ x|≤2*b:=by
    calc _≤2*1*|gQ n γ x|:=by gcongr
         _≤2*b:=by linarith
  have hden:1-b≤1+gQ n γ x:=by linarith [neg_le_abs (gQ n γ x)]
  exact (mul_le_mul_of_nonneg_right hnum (sub_nonneg.mpr hb.le)).trans (mul_le_mul_of_nonneg_left hden (by positivity))

theorem g_large_error (n:ℕ)(hn:0<n)(γ:ℝ)(hγ:0<γ)(hγ1:γ≤1)
    (hw:1/γ≤((n-1:ℕ):ℝ))(x:ℝ)(hl:gNode γ (n-1)≤x)(hu:x≤1):
    |gRat n γ x-x|≤2*gBeta^⌊1/γ⌋₊/(1-gBeta):=by
  let k:=⌊1/γ⌋₊
  have hx:0<x:=(g_node_pos _ _).trans_le hl
  have hk:1≤k:=Nat.le_floor ((le_div_iff₀ hγ).mpr (by simpa using hγ1))
  have hpow:gBeta^k≤gBeta:=by simpa using pow_le_pow_of_le_one g_beta_pos.le g_beta_lt_one.le hk
  have hQ:=g_Q_window_bound n hn γ hγ hw x hl hu
  refine (g_error_from_Q n hn γ x (gBeta^k) hx hu (pow_nonneg g_beta_pos.le _) (hpow.trans_lt g_beta_lt_one) hQ).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg g_beta_pos.le _)) (sub_pos.mpr g_beta_lt_one) (sub_le_sub_left hpow _)

theorem g_gamma_error (n:ℕ)(hn:0<n)(γ:ℝ)(hγ:0<γ)(hγ1:γ≤1)
    (hw:1/γ≤((n-1:ℕ):ℝ))(x:ℝ)(hx:|x|≤1):
    |gRat n γ x - abs x| ≤max (Real.exp (-((n-1:ℕ):ℝ)*γ)) (2*gBeta^⌊1/γ⌋₊/(1-gBeta)):=by
  have he:gRat n γ x=gRat n γ |x|:=by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,g_rat_even]
  rw [he]
  by_cases h:|x|≤gNode γ (n-1)
  · exact (g_small_error n hn γ hγ _ (abs_nonneg _) h).trans (le_max_left _ _)
  · exact (g_large_error n hn γ hγ hγ1 hw _ (le_of_not_ge h) hx).trans (le_max_right _ _)

-- Explicit constants and the root-exponential estimate.
def gC:ℝ:=2/(1-gBeta)
def gc:ℝ:=min 1 |Real.log gBeta|/2

theorem g_C_ge_one:1≤gC:=by
  unfold gC
  exact (le_div_iff₀ (sub_pos.mpr g_beta_lt_one)).mpr (by linarith [g_beta_pos])
theorem g_c_pos:0<gc:=by
  have h:=Real.log_neg g_beta_pos g_beta_lt_one
  unfold gc
  exact div_pos (lt_min (by norm_num) (abs_pos.mpr h.ne)) (by norm_num)

theorem g_sqrt_conditions (n:ℕ)(hn:4≤n):
    2≤Real.sqrt n ∧ Real.sqrt n≤((n-1:ℕ):ℝ) ∧ ((n-1:ℕ):ℝ)/Real.sqrt n≥Real.sqrt n/2:=by
  have hnR:4≤(n:ℝ):=by exact_mod_cast hn
  have hsq:=Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
  have hs:=Real.sqrt_nonneg (n:ℝ)
  have h₂:2≤Real.sqrt n:=by nlinarith
  have hN:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega:1≤n)];norm_num
  refine ⟨h₂,?_,?_⟩
  · rw [hN]
    nlinarith
  · rw [hN]
    apply (le_div_iff₀ (show 0<Real.sqrt n by linarith)).mpr
    nlinarith

theorem g_floor_half (w:ℝ)(hw:2≤w):(⌊w⌋₊:ℝ)≥w/2:=by
  have h:=Nat.lt_floor_add_one w
  linarith

theorem g_beta_root (w:ℝ)(hw:2≤w):
    gBeta^⌊w⌋₊≤Real.exp (-|Real.log gBeta|/2*w):=by
  conv_lhs=>rw [←Real.exp_log g_beta_pos,←Real.exp_nat_mul]
  rw [Real.exp_le_exp]
  have hlog:=Real.log_neg g_beta_pos g_beta_lt_one
  rw [abs_of_neg hlog]
  have h:=mul_le_mul_of_nonpos_right (g_floor_half w hw) hlog.le
  nlinarith only [h]

theorem g_root_error (n:ℕ)(hn:4≤n)(x:ℝ)(hx:|x|≤1):
    |gNewman n x - abs x| ≤gC*Real.exp (-gc*Real.sqrt n):=by
  let w:=Real.sqrt (n:ℝ)
  obtain ⟨hw2,hwn,hsmall⟩:=g_sqrt_conditions n hn
  have hw:0<w:=by unfold w;linarith
  have hγ:0<gGamma n:=by unfold gGamma;positivity
  have hγ1:gGamma n≤1:=by unfold gGamma;exact (div_le_one hw).mpr (by linarith)
  have hγw:1/gGamma n=w:=by unfold gGamma w;field_simp [hw.ne']
  have hW:1/gGamma n≤((n-1:ℕ):ℝ):=by rw [hγw];exact hwn
  have hb:=g_gamma_error n (by omega) (gGamma n) hγ hγ1 hW x hx
  change _≤gC*Real.exp (-gc*w)
  refine hb.trans ?_
  apply max_le
  · have he:Real.exp (-((n-1:ℕ):ℝ)*gGamma n)≤Real.exp (-gc*w):=by
      rw [Real.exp_le_exp,gGamma]
      have hc:gc≤1/2:=by unfold gc;have h:=min_le_left 1 |Real.log gBeta|;linarith
      change _≤-gc*w
      have h:=mul_le_mul_of_nonneg_right hc hw.le
      have hs: w/2≤((n-1:ℕ):ℝ)/w:=hsmall
      change -((n-1:ℕ):ℝ)*(1/w)≤_
      rw [mul_one_div,neg_div]
      linarith
    exact he.trans (le_mul_of_one_le_left (Real.exp_pos _).le g_C_ge_one)
  · rw [hγw]
    have h:=g_beta_root w hw2
    have hc:gc≤|Real.log gBeta|/2:=by unfold gc;have h:=min_le_right 1 |Real.log gBeta|;linarith
    have ht:Real.exp (-|Real.log gBeta|/2*w)≤Real.exp (-gc*w):=by
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hc hw.le]
    unfold gC
    have hd:0<1-gBeta:=sub_pos.mpr g_beta_lt_one
    calc _= (2/(1-gBeta))*gBeta^⌊w⌋₊:=by ring
         _≤ (2/(1-gBeta))*Real.exp (-gc*w):=mul_le_mul_of_nonneg_left (h.trans ht) (div_nonneg (by norm_num) hd.le)

theorem g_uniform_root_error (n:ℕ)(hn:4≤n):
    rationalError gAbs (gRatMap n (by omega) (gGamma n))≤gC*Real.exp (-gc*Real.sqrt n):=by
  unfold rationalError
  apply (ContinuousMap.norm_le _ (mul_nonneg (le_trans (by norm_num) g_C_ge_one) (Real.exp_pos _).le)).mpr
  intro x
  change ‖|(x:ℝ)|-gNewman n x‖≤_
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact g_root_error n hn x (abs_le.mpr x.property)

/-- Math Workspace anchor: h-0b62906851e8f569
实际统一误差与真实最佳误差下确界 E_{n+1} 的根指数上界 C·e^{−c√n}，明确正常数和速率比较。 -/
theorem g_best_root_error (n:ℕ)(hn:4≤n):
    gE (n+1)≤rationalError gAbs (gRatMap n (by omega) (gGamma n)) ∧
    rationalError gAbs (gRatMap n (by omega) (gGamma n))≤gC*Real.exp (-gc*Real.sqrt n):=
  ⟨g_E_upper _ _ (g_rat_class n (by omega) _),g_uniform_root_error n hn⟩

-- Root-exponential is faster than every fixed power, and slower than every exponential.
theorem g_root_faster_power (c p:ℝ)(hc:0<c):
    Tendsto (fun n:ℕ=>(n:ℝ)^p*Real.exp (-c*Real.sqrt n)) atTop (𝓝 0):=by
  have ht:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*p) c hc).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ht.congr ?_
  intro n
  change (Real.sqrt (n:ℝ))^(2*p)*Real.exp (-c*Real.sqrt n)=_
  rw [Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem g_root_slower_exponential (a c:ℝ)(ha:0<a)(_hc:0<c):
    Tendsto (fun n:ℕ=>Real.exp (-a*(n:ℝ))/Real.exp (-c*Real.sqrt n)) atTop (𝓝 0):=by
  have ht: Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hE:Tendsto (fun n:ℕ=>Real.exp (-(1:ℝ)*Real.sqrt n)) atTop (𝓝 0):=by
    have h:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    simpa only [Function.comp_apply,neg_mul,one_mul] using h
  refine squeeze_zero' (g:=fun n:ℕ=>Real.exp (-(1:ℝ)*Real.sqrt n)) (Eventually.of_forall (fun n=>by positivity)) ?_ hE
  filter_upwards [ht.eventually_ge_atTop ((c+1)/a)] with n hn
  rw [←Real.exp_sub,Real.exp_le_exp]
  have hs:=Real.sq_sqrt (Nat.cast_nonneg n)
  have hw:=Real.sqrt_nonneg (n:ℝ)
  have he: c+1≤a*Real.sqrt n:=(div_le_iff₀ ha).mp hn |>.trans_eq (mul_comm _ _)
  nlinarith [mul_le_mul_of_nonneg_right he hw]

-- In the generalized mesh, γ=k/√n balances both exponents quantitatively.
/-- Math Workspace anchor: h-42faea23e8450760
一般 γ∈(0,1] 且 n−1≥1/γ，原点 e^{−(n−1)γ}、外区 2β^floor(1/γ)/(1−β)，γ=k/√n 精确上下缩放。 -/
theorem g_gamma_balance (n:ℕ)(hn:4≤n)(k:ℝ)(hk:0<k):
    let γ:=k/Real.sqrt n
    k/2*Real.sqrt n≤((n-1:ℕ):ℝ)*γ ∧
    ((n-1:ℕ):ℝ)*γ≤k*Real.sqrt n ∧
    1/γ=Real.sqrt n/k:=by
  let w:=Real.sqrt (n:ℝ)
  have hw:0<w:=by unfold w;positivity
  have hs:w^2=n:=Real.sq_sqrt (Nat.cast_nonneg _)
  have hn':((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega:1≤n)];norm_num
  have hsmall:w/2≤((n-1:ℕ):ℝ)/w:=(g_sqrt_conditions n hn).2.2
  change k/2*w≤((n-1:ℕ):ℝ)*(k/w)∧ _≤k*w∧1/(k/w)=w/k
  constructor
  · calc _=k*(w/2):=by ring
         _≤k*(((n-1:ℕ):ℝ)/w):=mul_le_mul_of_nonneg_left hsmall hk.le
         _=_:=by ring
  constructor
  · rw [hn']
    have hh:((n:ℝ)-1)/w≤w:=by
      apply (div_le_iff₀ hw).mpr
      rw [←pow_two,hs]
      linarith
    calc _=k*(((n:ℝ)-1)/w):=by ring
         _≤k*w:=mul_le_mul_of_nonneg_left hh hk.le
  · field_simp [hk.ne',hw.ne']

-- Actual polynomial scaling to an arbitrary symmetric interval.
def gScaledNum (n:ℕ)(L:ℝ):ℝ[X]:=C L*((gNum n (gGamma n)).comp (C L⁻¹*X))
def gScaledDen (n:ℕ)(L:ℝ):ℝ[X]:=(gDen n (gGamma n)).comp (C L⁻¹*X)
def gScaled (n:ℕ)(L x:ℝ):ℝ:=(gScaledNum n L).eval x/(gScaledDen n L).eval x

theorem g_scaled_degrees (n:ℕ)(L:ℝ):
    (gScaledNum n L).natDegree≤n+1∧(gScaledDen n L).natDegree≤n:=by
  have hdeg:(C L⁻¹*X:ℝ[X]).natDegree≤1:=(natDegree_C_mul_le _ _).trans (by simp)
  have hn: (gNum n (gGamma n)).natDegree≤n+1:=(g_degrees n _).1
  have hd: (gDen n (gGamma n)).natDegree≤n:=(g_degrees n _).2
  constructor
  · unfold gScaledNum
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    exact (Nat.mul_le_mul hn hdeg).trans_eq (mul_one _)
  · unfold gScaledDen
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hd hdeg).trans_eq (mul_one _))

theorem g_scaled_den_pos (n:ℕ)(hn:0<n)(L x:ℝ):
    0<(gScaledDen n L).eval x:=by
  unfold gScaledDen
  rw [eval_comp,eval_mul,eval_C,eval_X]
  exact g_den_pos n hn _ _

theorem g_scaled_eval (n:ℕ)(L x:ℝ):
    gScaled n L x=L*gNewman n (x/L):=by
  unfold gScaled gScaledNum gScaledDen gNewman gRat
  simp only [eval_mul,eval_C,eval_comp,eval_X]
  rw [show L⁻¹*x=x/L by ring]
  ring

theorem g_scaled_error (n:ℕ)(hn:4≤n)(L:ℝ)(hL:0<L)(x:ℝ)(hx:|x|≤L):
    |gScaled n L x - abs x| ≤L*gC*Real.exp (-gc*Real.sqrt n):=by
  have hx' : |x/L|≤1:=by rw [abs_div,abs_of_pos hL];exact (div_le_one hL).mpr hx
  have h:=g_root_error n hn (x/L) hx'
  rw [g_scaled_eval]
  have he:|x|=L*|x/L|:=by rw [abs_div,abs_of_pos hL];field_simp [hL.ne']
  nth_rw 1 [he]
  rw [←mul_sub,abs_mul,abs_of_pos hL,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hL.le

def gScaledMap (n:ℕ)(hn:0<n)(L:ℝ):C(Icc (-L) L,ℝ):=
  rationalMap (gScaledNum n L) (gScaledDen n L) (fun x _=>g_scaled_den_pos n hn L x)

theorem g_scaled_class (n:ℕ)(hn:0<n)(L:ℝ):
    gScaledMap n hn L∈RationalClass (-L) L (n+1) n:=
  ⟨gScaledNum n L,gScaledDen n L,⟨(g_scaled_degrees n L).1,(g_scaled_degrees n L).2,fun x _=>g_scaled_den_pos n hn L x⟩,rfl⟩

theorem g_scaled_uniform_error (n:ℕ)(hn:4≤n)(L:ℝ)(hL:0<L):
    ‖gScaledMap n (by omega) L-(⟨fun x:Icc (-L) L=>|x|,continuous_subtype_val.abs⟩:C(Icc (-L) L,ℝ))‖
      ≤L*gC*Real.exp (-gc*Real.sqrt n):=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hL.le (le_trans (by norm_num) g_C_ge_one)) (Real.exp_pos _).le)).mpr
  intro x
  change ‖gScaled n L x - |(x:ℝ)|‖≤_
  rw [Real.norm_eq_abs]
  exact g_scaled_error n hn L hL x (abs_le.mpr x.property)

theorem g_gamma_sqrt (n:ℕ)(hn:4≤n):
    0<gGamma n ∧ gGamma n≤1 ∧ 1/gGamma n=Real.sqrt n ∧ 1/gGamma n≤((n-1:ℕ):ℝ):=by
  have h:=g_sqrt_conditions n hn
  have hw:0<Real.sqrt n:=by linarith [h.1]
  have he:1/gGamma n=Real.sqrt n:=by unfold gGamma;field_simp [hw.ne']
  exact ⟨by unfold gGamma;positivity,by unfold gGamma;exact (div_le_one hw).mpr (by linarith [h.1]),he,by rw [he];exact h.2.1⟩

/-- Math Workspace anchor: h-29bd0b161226226a
真实交集合内至少 floor√n 个整数，以及 γ=1/√n 的 β 逐因子收缩。 -/
theorem g_window_sqrt (n:ℕ)(hn:4≤n)(t:ℝ)(ht0:0≤t)(htn:t≤((n-1:ℕ):ℝ)):
    ⌊Real.sqrt n⌋₊≤(gWindow n t (Real.sqrt n)).card:=
  g_window_card n t _ (Real.sqrt_nonneg _) ht0 htn (g_sqrt_conditions n hn).2.1 (by omega)

/-- Math Workspace anchor: h-7efbe23ee4103519
真实节点末项 α^{n−1} 内 0≤r≤x，原点区间显式误差 e^{−(n−1)/√n}。 -/
theorem g_newman_small (n:ℕ)(hn:4≤n)(x:ℝ)(hx:0≤x)(hl:x≤gNode (gGamma n) (n-1)):
    |gNewman n x-x|≤Real.exp (-((n-1:ℕ):ℝ)/Real.sqrt n):=by
  have h:=g_small_error n (by omega) (gGamma n) (g_gamma_sqrt n hn).1 x hx hl
  unfold gGamma at h
  simpa only [mul_one_div] using h

theorem g_newman_window (n:ℕ)(hn:4≤n)(x:ℝ)(hl:gNode (gGamma n) (n-1)≤x)(hu:x≤1):
    |gQ n (gGamma n) x|≤gBeta^⌊Real.sqrt n⌋₊:=by
  have h:=g_gamma_sqrt n hn
  have he:=g_Q_window_bound n (by omega) (gGamma n) h.1 h.2.2.2 x hl hu
  simpa only [h.2.2.1] using he

/-- Math Workspace anchor: h-6ec43f91acb3df1d
实际 Q 比率与严格小于1、真实幂乘积窗口及误差代数式，精确 β^floor√n 及原文两个误差上界。 -/
theorem g_newman_large (n:ℕ)(hn:4≤n)(x:ℝ)(hl:gNode (gGamma n) (n-1)≤x)(hu:x≤1):
    |gNewman n x-x|≤2*gBeta^⌊Real.sqrt n⌋₊/(1-gBeta^⌊Real.sqrt n⌋₊) ∧
    2*gBeta^⌊Real.sqrt n⌋₊/(1-gBeta^⌊Real.sqrt n⌋₊)≤gC*Real.exp (-|Real.log gBeta|/2*Real.sqrt n):=by
  have h2:= (g_sqrt_conditions n hn).1
  have hk:1≤⌊Real.sqrt n⌋₊:=Nat.le_floor (show ((1:ℕ):ℝ)≤Real.sqrt n by push_cast;linarith)
  have hb:gBeta^⌊Real.sqrt n⌋₊≤gBeta:=by simpa using pow_le_pow_of_le_one g_beta_pos.le g_beta_lt_one.le hk
  constructor
  · exact g_error_from_Q n (by omega) (gGamma n) x _ ((g_node_pos _ _).trans_le hl) hu (pow_nonneg g_beta_pos.le _) (hb.trans_lt g_beta_lt_one) (g_newman_window n hn x hl hu)
  · have hB:=g_beta_root (Real.sqrt n) h2
    calc _≤2*gBeta^⌊Real.sqrt n⌋₊/(1-gBeta):=div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg g_beta_pos.le _)) (sub_pos.mpr g_beta_lt_one) (sub_le_sub_left hb _)
         _=gC*gBeta^⌊Real.sqrt n⌋₊:=by unfold gC;ring
         _≤_:=mul_le_mul_of_nonneg_left hB (by unfold gC;exact div_nonneg (by norm_num) (sub_nonneg.mpr g_beta_lt_one.le))

/-- Math Workspace anchor: h-a08df25ed1ab99cf
任意 L>0 的实际多项式伸缩 R_n(x)=Lr_n(x/L)，准确次数上界及全实轴分母正，一致误差恰 L 倍，得到 LC e^{−c√n}。 -/
theorem g_scaled_uniform_exact (n:ℕ)(hn:4≤n)(L:ℝ)(hL:0<L):
    ‖gScaledMap n (by omega) L-(⟨fun x:Icc (-L) L=>|x|,continuous_subtype_val.abs⟩:C(Icc (-L) L,ℝ))‖
     = L*rationalError gAbs (gRatMap n (by omega) (gGamma n)):=by
  let F:C(Icc (-L) L,ℝ):=gScaledMap n (by omega) L-⟨fun x:Icc (-L) L=>|x|,continuous_subtype_val.abs⟩
  let G:C(Icc (-1:ℝ) 1,ℝ):=gAbs-gRatMap n (by omega) (gGamma n)
  change ‖F‖=L*‖G‖
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    let t:Icc (-1:ℝ) 1:=⟨(x:ℝ)/L,⟨(le_div_iff₀ hL).mpr (by linarith [x.property.1]),(div_le_iff₀ hL).mpr (by simpa using x.property.2)⟩⟩
    have he:F x= -L*G t:=by
      change gScaled n L x-|(x:ℝ)|= -L*(|((x:ℝ)/L)|-gNewman n ((x:ℝ)/L))
      rw [g_scaled_eval,abs_div,abs_of_pos hL]
      field_simp [hL.ne']
      ring
    rw [he,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (G.norm_coe_le_norm t) hL.le
  · have H:‖G‖≤‖F‖/L:=by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      let x:Icc (-L) L:=⟨L*(t:ℝ),⟨by nlinarith [mul_le_mul_of_nonneg_left t.property.1 hL.le],by nlinarith [mul_le_mul_of_nonneg_left t.property.2 hL.le]⟩⟩
      have he:F x= -L*G t:=by
        change gScaled n L (L*(t:ℝ))-|L*(t:ℝ)|= -L*(|(t:ℝ)|-gNewman n t)
        rw [g_scaled_eval,show L*(t:ℝ)/L=t by field_simp [hL.ne'],abs_mul,abs_of_pos hL]
        ring
      have h:=F.norm_coe_le_norm x
      rw [he,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_pos hL] at h
      exact (le_div_iff₀ hL).mpr (by simpa [mul_comm] using h)
    simpa only [mul_comm] using (le_div_iff₀ hL).mp H

end
end MathLibrary.ApproximationTheory.NewmanRational
