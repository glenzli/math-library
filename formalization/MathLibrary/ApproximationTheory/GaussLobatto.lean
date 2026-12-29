import MathLibrary.ApproximationTheory.LegendreProjection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter MeasureTheory
open scoped Polynomial BigOperators Topology
noncomputable section

def lobNodes (n : ℕ) : Finset ℝ := insert (-1) (insert 1 (legDerivativeRoots n))

def lobQ (n : ℕ) : ℝ[X] := (X^2-1)*(legP n).derivative

def lobLead (n : ℕ) : ℝ := (n:ℝ)*legL n

def lobMonic (n : ℕ) : ℝ[X] := C ((lobLead n)⁻¹)*lobQ n

def lobCardinal (n : ℕ) (x : ℝ) : ℝ[X] :=
  C (((lobQ n).derivative.eval x)⁻¹)*(lobQ n /ₘ (X-C x))

def lobInt (f : ℝ→ℝ) : ℝ := ∫ x:ℝ in (-1)..1,f x

def lobWeight (n : ℕ) (x : ℝ) : ℝ := lobInt (lobCardinal n x).eval

def lobQuadrature (n : ℕ) (f : ℝ→ℝ) : ℝ := ∑ x∈lobNodes n,lobWeight n x*f x

theorem lob_nodes_mem (n : ℕ) (x : ℝ) :
    x∈lobNodes n ↔ x= -1 ∨ x=1 ∨ x∈legDerivativeRoots n := by simp [lobNodes]

theorem lob_internal_mem (n : ℕ) (hn : 0<n) (x : ℝ) :
    x∈legDerivativeRoots n ↔ x∈Ioo (-1:ℝ) 1 ∧ (legP n).derivative.eval x=0 := by
  classical
  simp only [legDerivativeRoots,Finset.mem_filter,Multiset.mem_toFinset,mem_roots (leg_derivative_ne n hn),IsRoot.def,and_comm]

theorem lob_nodes_card (n : ℕ) (hn : 0<n) : (lobNodes n).card=n+1 := by
  have h1 : (1:ℝ)∉legDerivativeRoots n := by rw [lob_internal_mem n hn]; norm_num
  have h0 : (-1:ℝ)∉insert 1 (legDerivativeRoots n) := by
    norm_num [lob_internal_mem n hn]
  unfold lobNodes
  rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,leg_derivative_roots_card n hn]
  omega

theorem lob_nodes_interval (n : ℕ) (hn : 0<n) : ∀ x∈lobNodes n,x∈Icc (-1:ℝ) 1 := by
  intro x hx
  rcases (lob_nodes_mem n x).mp hx with rfl|rfl|hi
  · constructor <;> norm_num
  · constructor <;> norm_num
  · exact Ioo_subset_Icc_self ((lob_internal_mem n hn x).mp hi).1

def lobNodeIndex (n : ℕ) (hn : 0<n) : Fin (n+1) ↪o ℝ :=
  (lobNodes n).orderEmbOfFin (lob_nodes_card n hn)

theorem lob_node_index_range (n : ℕ) (hn : 0<n) :
    Set.range (lobNodeIndex n hn)=(lobNodes n : Set ℝ) :=
  Finset.range_orderEmbOfFin _ _

theorem lob_node_index_endpoints (n : ℕ) (hn : 0<n) :
    lobNodeIndex n hn 0= -1 ∧ lobNodeIndex n hn (Fin.last n)=1 := by
  have hmem : ∀ i : Fin (n+1),lobNodeIndex n hn i∈lobNodes n :=
    fun i=>Finset.orderEmbOfFin_mem _ _ _
  have hminus : (-1:ℝ)∈lobNodes n := by simp [lobNodes]
  have hplus : (1:ℝ)∈lobNodes n := by simp [lobNodes]
  have hm : (-1:ℝ)∈Set.range (lobNodeIndex n hn) := by rw [lob_node_index_range]; exact hminus
  have hp : (1:ℝ)∈Set.range (lobNodeIndex n hn) := by rw [lob_node_index_range]; exact hplus
  obtain ⟨i,hi⟩:=hm
  obtain ⟨j,hj⟩:=hp
  constructor
  · apply le_antisymm
    · rw [←hi]; exact (lobNodeIndex n hn).monotone (Fin.zero_le i)
    · exact (lob_nodes_interval n hn _ (hmem 0)).1
  · apply le_antisymm
    · exact (lob_nodes_interval n hn _ (hmem _)).2
    · rw [←hj]; exact (lobNodeIndex n hn).monotone (Fin.le_last j)

theorem lob_Q_as_weight (n : ℕ) : lobQ n= -(legW*(legP n).derivative) := by unfold lobQ legW; ring

theorem lob_Q_derivative (n : ℕ) : (lobQ n).derivative=C ((n:ℝ)*((n:ℝ)+1))*legP n := by
  rw [lob_Q_as_weight,derivative_neg]
  exact leg_differential_equation n

theorem lob_P_endpoints (n : ℕ) : (legP n).eval 1=1 ∧ (legP n).eval (-1)=(-1)^n := by
  refine ⟨leg_P_at_one n,?_⟩
  simpa [leg_P_at_one] using leg_P_parity n 1

theorem lob_P_derivative_one (n : ℕ) :
    (legP n).derivative.eval 1=(n:ℝ)*((n:ℝ)+1)/2 := by
  have h := congrArg (Polynomial.eval (1:ℝ)) (leg_differential_equation n)
  rw [leg_ODE_expand] at h
  simp [legW,leg_P_at_one] at h
  linarith

theorem lob_P_derivative_neg_one (n : ℕ) :
    (legP n).derivative.eval (-1)= -((-1:ℝ)^n)*(n:ℝ)*((n:ℝ)+1)/2 := by
  have h := congrArg (Polynomial.eval (-1:ℝ)) (leg_differential_equation n)
  rw [leg_ODE_expand] at h
  simp [legW,(lob_P_endpoints n).2] at h
  linarith

theorem lob_P_node_ne (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) : (legP n).eval x≠0 := by
  rcases (lob_nodes_mem n x).mp hx with rfl|rfl|hi
  · simp [(lob_P_endpoints n).2]
  · rw [leg_P_at_one]; norm_num
  · intro h
    have hh := (lob_internal_mem n hn x).mp hi
    exact leg_simple_internal_root n x hh.1 h hh.2

theorem lob_Q_root_iff (n : ℕ) (hn : 0<n) (x : ℝ) :
    (lobQ n).eval x=0 ↔ x∈lobNodes n := by
  rw [lobQ,eval_mul,eval_sub,eval_pow,eval_X,eval_one,mul_eq_zero,lob_nodes_mem]
  constructor
  · rintro (hh|hh)
    · have he : x= -1 ∨ x=1 := by
        have H : (x-1)*(x+1)=0 := by nlinarith
        rcases mul_eq_zero.mp H with h|h
        · right; linarith
        · left; linarith
      exact he.elim Or.inl (fun h=>Or.inr (Or.inl h))
    · have hroot : (legP n).derivative.IsRoot x := hh
      have hi := leg_derivative_root_multiplicity_one n hn x hroot
      exact Or.inr (Or.inr ((lob_internal_mem n hn x).mpr ⟨hi.1,hh⟩))
  · rintro (rfl|rfl|hi)
    · left; norm_num
    · left; norm_num
    · exact Or.inr ((lob_internal_mem n hn x).mp hi).2

theorem lob_Q_derivative_ne (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) :
    (lobQ n).derivative.eval x≠0 := by
  rw [lob_Q_derivative,eval_mul,eval_C]
  exact mul_ne_zero (by exact ne_of_gt (mul_pos (by exact_mod_cast hn) (by positivity))) (lob_P_node_ne n hn x hx)

theorem lob_lead_pos (n : ℕ) (hn : 0<n) : 0<lobLead n := mul_pos (by exact_mod_cast hn) (leg_L_pos n)

theorem lob_derivative_lead (n : ℕ) (hn : 0<n) : (legP n).derivative.leadingCoeff=lobLead n := by
  rw [←coeff_natDegree,leg_derivative_degree n hn,coeff_derivative]
  rw [show n-1+1=n by omega,leg_P_coeff_top,Nat.cast_sub (by omega : 1≤n)]
  unfold lobLead
  ring

theorem lob_Q_degree (n : ℕ) (hn : 0<n) : (lobQ n).natDegree=n+1 := by
  unfold lobQ
  have h : (X^2-(1:ℝ[X])).natDegree=2 := by simpa using (natDegree_X_pow_sub_C (n:=2) (r:=(1:ℝ)))
  have hne : (X^2-(1:ℝ[X]))≠0 := by intro hz; rw [hz,natDegree_zero] at h; omega
  rw [natDegree_mul hne (leg_derivative_ne n hn),h,leg_derivative_degree n hn]
  omega

theorem lob_Q_lead (n : ℕ) (hn : 0<n) : (lobQ n).leadingCoeff=lobLead n := by
  unfold lobQ
  rw [leadingCoeff_mul,leadingCoeff_X_pow_sub_one (by decide),one_mul,lob_derivative_lead n hn]

theorem lob_monic (n : ℕ) (hn : 0<n) : (lobMonic n).Monic := by
  unfold lobMonic Monic
  rw [leadingCoeff_mul,leadingCoeff_C,lob_Q_lead n hn,inv_mul_cancel₀ (lob_lead_pos n hn).ne']

theorem lob_monic_degree (n : ℕ) (hn : 0<n) : (lobMonic n).natDegree=n+1 := by
  unfold lobMonic
  rw [natDegree_C_mul (inv_ne_zero (lob_lead_pos n hn).ne'),lob_Q_degree n hn]

theorem lob_Q_div_eq (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) :
    lobQ n=(X-C x)*(lobQ n /ₘ (X-C x)) := by
  have hd : X-C x∣lobQ n := (dvd_iff_isRoot).mpr ((lob_Q_root_iff n hn x).mpr hx)
  have h := modByMonic_add_div (lobQ n) (X-C x)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C x)).mpr hd,zero_add] at h
  exact h.symm

theorem lob_Q_div_at (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) :
    (lobQ n /ₘ (X-C x)).eval x=(lobQ n).derivative.eval x := by
  have h := congrArg (Polynomial.eval x ∘ derivative) (lob_Q_div_eq n hn x hx)
  simpa [Function.comp_apply,derivative_mul] using h.symm

theorem lob_cardinal_degree (n : ℕ) (hn : 0<n) (x : ℝ) : (lobCardinal n x).natDegree≤n := by
  unfold lobCardinal
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_divByMonic _ (monic_X_sub_C x),lob_Q_degree n hn,natDegree_X_sub_C]
  omega

/-- Math Workspace anchor: h-19bd14a6fbeb8d9e
真实 Legendre 导数全部 n−1 个内部实根与端点构成 n+1 个互异有序节点，端点导数不为零；Q=(X²−1)P_n′，基数多项式和权重是原公式，求积为真实有限和。 -/
theorem lob_cardinal_formula (n : ℕ) (hn : 0<n) (t x : ℝ) (ht : t∈lobNodes n) (hxt : x≠t) :
    (lobCardinal n t).eval x=(lobQ n).eval x/((x-t)*(lobQ n).derivative.eval t) := by
  have h := congrArg (Polynomial.eval x) (lob_Q_div_eq n hn t ht)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at h
  rw [lobCardinal,eval_mul,eval_C,eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hxt) (lob_Q_derivative_ne n hn t ht))]
  rw [h]
  field_simp [lob_Q_derivative_ne n hn t ht]

theorem lob_cardinal_self (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) :
    (lobCardinal n x).eval x=1 := by
  rw [lobCardinal,eval_mul,eval_C,lob_Q_div_at n hn x hx,inv_mul_cancel₀ (lob_Q_derivative_ne n hn x hx)]

theorem lob_cardinal_other (n : ℕ) (hn : 0<n) (x y : ℝ) (hx : x∈lobNodes n) (hy : y∈lobNodes n) (h : x≠y) :
    (lobCardinal n x).eval y=0 := by
  have hh := congrArg (Polynomial.eval y) (lob_Q_div_eq n hn x hx)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at hh
  rw [(lob_Q_root_iff n hn y).mpr hy] at hh
  have he := (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr h.symm)
  simp [lobCardinal,he]

theorem lob_cardinal_eq_basis (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) :
    lobCardinal n x=Lagrange.basis (lobNodes n) id x := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (lobNodes n)
  · intro y hy
    rcases eq_or_ne x y with rfl|h
    · rw [lob_cardinal_self n hn x hx]
      exact (Lagrange.eval_basis_self (v:=id) (fun _ _ _ _ h=>h) hx).symm
    · rw [lob_cardinal_other n hn x y hx hy h]
      exact (Lagrange.eval_basis_of_ne (v:=id) h hy).symm
  · have hb := Lagrange.natDegree_basis (v:=id) (fun _ _ _ _ h=>h) hx
    rw [lob_nodes_card n hn] at hb ⊢
    rw [hb]
    exact lt_of_le_of_lt (max_le (lob_cardinal_degree n hn x) (by omega)) (by omega)

theorem lob_poly_int_inner (p : ℝ[X]) : lobInt p.eval=legInner p 1 := by simp [lobInt,legInner]

theorem lob_int_poly_add (p q : ℝ[X]) : lobInt (p+q).eval=lobInt p.eval+lobInt q.eval := by simp only [lob_poly_int_inner,leg_inner_add]

theorem lob_int_poly_sub (p q : ℝ[X]) : lobInt (p-q).eval=lobInt p.eval-lobInt q.eval := by simp only [lob_poly_int_inner,leg_inner_sub]

theorem lob_int_poly_C (c : ℝ) (p : ℝ[X]) : lobInt (C c*p).eval=c*lobInt p.eval := by simp only [lob_poly_int_inner,leg_inner_C]

theorem lob_int_poly_sum {ι : Type*} (S : Finset ι) (p : ι→ℝ[X]) :
    lobInt (∑ j∈S,p j).eval=∑ j∈S,lobInt (p j).eval := by simp only [lob_poly_int_inner,leg_inner_sum]

theorem lob_quad_poly_add (n : ℕ) (p q : ℝ[X]) :
    lobQuadrature n (p+q).eval=lobQuadrature n p.eval+lobQuadrature n q.eval := by
  simp [lobQuadrature,eval_add,mul_add,Finset.sum_add_distrib]

theorem lob_quad_poly_sub (n : ℕ) (p q : ℝ[X]) :
    lobQuadrature n (p-q).eval=lobQuadrature n p.eval-lobQuadrature n q.eval := by
  simp [lobQuadrature,eval_sub,mul_sub,Finset.sum_sub_distrib]

theorem lob_quad_vanish (n : ℕ) (f : ℝ→ℝ) (h : ∀ x∈lobNodes n,f x=0) :
    lobQuadrature n f=0 := by
  unfold lobQuadrature
  exact Finset.sum_eq_zero fun x hx=>by rw [h x hx,mul_zero]

theorem lob_exact_low (n : ℕ) (hn : 0<n) (p : ℝ[X]) (hp : p.natDegree≤n) :
    lobQuadrature n p.eval=lobInt p.eval := by
  have hdeg : p.degree<(lobNodes n).card := by
    rw [lob_nodes_card n hn]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self n)
  have h := Lagrange.eq_interpolate (s:=lobNodes n) (v:=id) (by exact fun _ _ _ _ h=>h) hdeg
  rw [Lagrange.interpolate_apply] at h
  have he : p=∑ x∈lobNodes n,C (p.eval x)*lobCardinal n x := by
    calc
      _ = ∑ x∈lobNodes n,C (p.eval x)*Lagrange.basis (lobNodes n) id x := h
      _ = _ := by apply Finset.sum_congr rfl; intro x hx; rw [lob_cardinal_eq_basis n hn x hx]
  conv_rhs => rw [he,lob_int_poly_sum]
  unfold lobQuadrature
  apply Finset.sum_congr rfl
  intro x hx
  rw [lob_int_poly_C,lobWeight,mul_comm]

theorem lob_int_Q_mul_low (n : ℕ) (hn : 2≤n) (b : ℝ[X]) (hb : b.natDegree≤n-2) :
    lobInt (lobQ n*b).eval=0 := by
  let u : ℝ[X] := (X^2-1)*b
  have hu : u.derivative.natDegree<n := by
    have hdeg : u.natDegree≤n := by
      unfold u
      refine natDegree_mul_le.trans ?_
      have h2 : (X^2-(1:ℝ[X])).natDegree=2 := by simpa using (natDegree_X_pow_sub_C (n:=2) (r:=(1:ℝ)))
      rw [h2]
      omega
    have hh := (natDegree_derivative_le u).trans (Nat.sub_le_sub_right hdeg 1)
    omega
  have hparts := leg_integral_parts (legP n) u
  have he0 : u.eval (-1)=0 := by norm_num [u]
  have he1 : u.eval 1=0 := by norm_num [u]
  rw [he0,he1,mul_zero,mul_zero,sub_self,zero_sub,leg_orthogonal_low n u.derivative hu,neg_zero] at hparts
  unfold lobInt legInner at *
  convert hparts using 1
  congr 1
  funext x
  simp [lobQ,u]
  ring

theorem lob_exact (n : ℕ) (hn : 0<n) (p : ℝ[X]) (hp : p.natDegree≤2*n-1) :
    lobQuadrature n p.eval=lobInt p.eval := by
  let a := p %ₘ lobMonic n
  let b := p /ₘ lobMonic n
  have h : p=a+lobMonic n*b := (modByMonic_add_div p (lobMonic n)).symm
  have ha : a.natDegree≤n := by
    have hN : lobMonic n≠1 := by
      intro he; have hh:=lob_monic_degree n hn; rw [he,natDegree_one] at hh; omega
    have hh:=natDegree_modByMonic_lt p (lob_monic n hn) hN
    rw [lob_monic_degree n hn] at hh
    exact Nat.le_of_lt_succ hh
  have hq : lobQuadrature n (lobMonic n*b).eval=0 := by
    apply lob_quad_vanish
    intro x hx
    simp [lobMonic,(lob_Q_root_iff n hn x).mpr hx]
  have hi : lobInt (lobMonic n*b).eval=0 := by
    by_cases hn1 : n=1
    · have hb0 : b=0 := by
        apply (divByMonic_eq_zero_iff (lob_monic n hn)).mpr
        have hdeg : p.degree≤1 := degree_le_of_natDegree_le (by simpa [hn1] using hp)
        rw [degree_eq_natDegree (lob_monic n hn).ne_zero,lob_monic_degree n hn,hn1]
        exact hdeg.trans_lt (by norm_num)
      rw [hb0,mul_zero]; simp [lobInt]
    · have hb : b.natDegree≤n-2 := by
        unfold b
        rw [natDegree_divByMonic p (lob_monic n hn),lob_monic_degree n hn]
        omega
      rw [lobMonic,mul_assoc,lob_int_poly_C,lob_int_Q_mul_low n (by omega) _ hb,mul_zero]
  rw [h,lob_quad_poly_add,lob_int_poly_add,hq,hi,add_zero,add_zero,lob_exact_low n hn a ha]

theorem lob_Q_recurrence (n : ℕ) (x : ℝ) :
    (lobQ n).eval x=((n:ℝ)+1)*((legP (n+1)).eval x-x*(legP n).eval x) := by
  have hrec := congrArg (Polynomial.eval x) (leg_recurrence n)
  have hd := congrArg (Polynomial.eval x) (leg_deriv_formula n)
  simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C] at hrec hd
  rw [lob_Q_as_weight,eval_neg,eval_mul]
  linear_combination hrec-hd

theorem lob_kernel_node (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t∈lobNodes n) :
    legK n t=C (((n:ℝ)+1)/2*(legP n).eval t)*legP n+C ((legP n).eval t/2)*(lobQ n /ₘ (X-C t)) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero t)
  apply Polynomial.funext
  intro x
  simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C]
  have hc := leg_CD_mul n x t
  have hx := lob_Q_recurrence n x
  have ht' := lob_Q_recurrence n t
  rw [(lob_Q_root_iff n hn t).mpr ht] at ht'
  have hdiv := congrArg (Polynomial.eval x) (lob_Q_div_eq n hn t ht)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at hdiv
  linear_combination hc-(legP n).eval t/2*hx+(legP n).eval t/2*hdiv+(legP n).eval x/2*ht'

/-- Math Workspace anchor: h-69943408f64f18ff
对任意 n≥1 和实际实多项式，Gauss–Lobatto 求积精确到 2n−1；真实次数 2n 的非零积分反例证阶数不能再高。每节点严格正权 w=2/(n(n+1)P_n(x_i)²)。 -/
theorem lob_weight_formula (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) :
    lobWeight n x=2/((n:ℝ)*((n:ℝ)+1)*(legP n).eval x^2) := by
  have he : lobInt (legK n x).eval=1 := by
    rw [lob_poly_int_inner,leg_inner_comm,leg_K_reproduces n x (1:ℝ[X]) (by simp),eval_one]
  have hi : lobInt (legP n).eval=0 := by rw [lob_poly_int_inner,leg_orthogonal_low n 1 (by simpa using hn)]
  rw [lob_kernel_node n hn x hx,lob_int_poly_add,lob_int_poly_C,lob_int_poly_C,hi,mul_zero,zero_add] at he
  have hd : (lobQ n /ₘ (X-C x))=C ((lobQ n).derivative.eval x)*lobCardinal n x := by
    unfold lobCardinal
    rw [← mul_assoc,← C_mul,mul_inv_cancel₀ (lob_Q_derivative_ne n hn x hx),C_1,one_mul]
  rw [hd,lob_int_poly_C,←lobWeight,lob_Q_derivative,eval_mul,eval_C] at he
  have hp : (legP n).eval x≠0 := lob_P_node_ne n hn x hx
  have hN : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hN' : (n:ℝ)+1≠0 := by positivity
  field_simp [hN,hN',hp]
  linear_combination 2*he

theorem lob_weight_pos (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) : 0<lobWeight n x := by
  rw [lob_weight_formula n hn x hx]
  exact div_pos (by norm_num) (mul_pos (mul_pos (by exact_mod_cast hn) (by positivity)) (sq_pos_of_ne_zero (lob_P_node_ne n hn x hx)))

theorem lob_weight_sum (n : ℕ) (hn : 0<n) : ∑ x∈lobNodes n,lobWeight n x=2 := by
  have h := lob_exact_low n hn (1:ℝ[X]) (by simp)
  norm_num [lobQuadrature,lobInt] at h
  exact h

/-- Math Workspace anchor: h-123a93332ae1602f
权重和恰为 2；对任意两个实函数输入各节点绝对误差至多 ε，求积误差至多 2ε。 -/
theorem lob_noise (n : ℕ) (hn : 0<n) (f g : ℝ→ℝ) (ε : ℝ) (h : ∀ x∈lobNodes n, |f x-g x|≤ε) :
    |lobQuadrature n f-lobQuadrature n g|≤2*ε := by
  unfold lobQuadrature
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _≤∑ x∈lobNodes n,|lobWeight n x*(f x-g x)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ x∈lobNodes n,lobWeight n x*ε := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul,abs_of_nonneg (lob_weight_pos n hn x hx).le]
      exact mul_le_mul_of_nonneg_left (h x hx) (lob_weight_pos n hn x hx).le
    _=_ := by rw [←Finset.sum_mul,lob_weight_sum n hn]

def lobWitness (n : ℕ) : ℝ[X] := legW*((legP n).derivative)^2

theorem lob_witness_integral (n : ℕ) (_hn : 0<n) :
    lobInt (lobWitness n).eval=2*(n:ℝ)*((n:ℝ)+1)/(2*(n:ℝ)+1) := by
  have h := leg_weighted_derivative_integral n n
  simp [lobWitness,lobInt,legW,pow_two,mul_assoc] at *
  exact h

theorem lob_witness_quad (n : ℕ) (hn : 0<n) : lobQuadrature n (lobWitness n).eval=0 := by
  apply lob_quad_vanish
  intro x hx
  rcases (lob_nodes_mem n x).mp hx with rfl|rfl|hi
  · norm_num [lobWitness,legW]
  · norm_num [lobWitness,legW]
  · simp [lobWitness,(lob_internal_mem n hn x).mp hi |>.2]

theorem lob_witness_degree (n : ℕ) (hn : 0<n) : (lobWitness n).natDegree=2*n := by
  have hw : legW.natDegree=2 := by
    have h : legW= -(X^2-1) := by unfold legW; ring
    rw [h,natDegree_neg]
    simpa using (natDegree_X_pow_sub_C (n:=2) (r:=(1:ℝ)))
  have hne : legW≠0 := by intro h; rw [h,natDegree_zero] at hw; omega
  rw [lobWitness,natDegree_mul hne (pow_ne_zero _ (leg_derivative_ne n hn)),natDegree_pow,hw,leg_derivative_degree n hn]
  omega

theorem lob_not_exact_next_degree (n : ℕ) (hn : 0<n) :
    ∃ p : ℝ[X],p.natDegree=2*n ∧ lobQuadrature n p.eval≠lobInt p.eval := by
  refine ⟨lobWitness n,lob_witness_degree n hn,?_⟩
  rw [lob_witness_quad n hn,lob_witness_integral n hn]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hp : (0:ℝ)<2*(n:ℝ)*((n:ℝ)+1)/(2*(n:ℝ)+1) := by positivity
  exact hp.ne

def lobW (n : ℕ) : ℝ[X] := C (((lobLead n)^2)⁻¹)*(X^2-1)*((legP n).derivative)^2

theorem lob_W_as_witness (n : ℕ) : lobW n= -C (((lobLead n)^2)⁻¹)*lobWitness n := by
  unfold lobW lobWitness legW
  ring

theorem lob_W_degree (n : ℕ) (hn : 0<n) : (lobW n).natDegree=2*n := by
  rw [lob_W_as_witness,show -C (((lobLead n)^2)⁻¹)=C (-((lobLead n)^2)⁻¹) by simp,
    natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (lob_lead_pos n hn).ne'))),lob_witness_degree n hn]

theorem lob_W_monic (n : ℕ) (hn : 0<n) : (lobW n).Monic := by
  unfold Monic lobW
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow_sub_one (by decide),
    mul_one,leadingCoeff_pow,lob_derivative_lead n hn,inv_mul_cancel₀ (pow_ne_zero _ (lob_lead_pos n hn).ne')]

theorem lob_W_product (n : ℕ) (hn : 0<n) :
    lobW n=(X^2-1)*(∏ x∈legDerivativeRoots n,(X-C x))^2 := by
  have hc : (legP n).derivative.roots.card=(legP n).derivative.natDegree := by
    rw [leg_derivative_roots_exact n hn,leg_derivative_degree n hn]
    exact leg_derivative_roots_card n hn
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  rw [leg_derivative_roots_exact n hn,lob_derivative_lead n hn] at h
  have hP : (legP n).derivative=C (lobLead n)*∏ x∈legDerivativeRoots n,(X-C x) := h.symm
  rw [lobW,hP,mul_pow,← C_pow]
  have he : C (((lobLead n)^2)⁻¹)*C ((lobLead n)^2)=1 := by rw [← C_mul,inv_mul_cancel₀ (pow_ne_zero _ (lob_lead_pos n hn).ne'),C_1]
  calc
    _ = (C (((lobLead n)^2)⁻¹)*C ((lobLead n)^2))*(X^2-1)*(∏ x∈legDerivativeRoots n,(X-C x))^2 := by ring
    _ = _ := by rw [he,one_mul]

theorem lob_W_nonpos (n : ℕ) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : (lobW n).eval x≤0 := by
  unfold lobW
  simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one]
  have h : x^2-1≤0 := by nlinarith [mul_nonneg (show 0≤1+x by linarith [hx.1]) (show 0≤1-x by linarith [hx.2])]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (sq_nonneg _)

theorem lob_W_node_zero (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈lobNodes n) : (lobW n).eval x=0 := by
  rcases (lob_nodes_mem n x).mp hx with rfl|rfl|hi
  · norm_num [lobW]
  · norm_num [lobW]
  · simp [lobW,(lob_internal_mem n hn x).mp hi |>.2]

theorem lob_W_internal_deriv_zero (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x∈legDerivativeRoots n) :
    (lobW n).derivative.eval x=0 := by
  simp [lobW,derivative_mul,derivative_pow,(lob_internal_mem n hn x).mp hx |>.2]

theorem lob_W_integral (n : ℕ) (hn : 0<n) :
    lobInt (lobW n).eval= - (2*((n:ℝ)+1))/((n:ℝ)*(2*(n:ℝ)+1)*legL n^2) := by
  rw [lob_W_as_witness,show -C (((lobLead n)^2)⁻¹)=C (-((lobLead n)^2)⁻¹) by simp,
    lob_int_poly_C,lob_witness_integral n hn]
  unfold lobLead
  have hN : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hL : legL n≠0 := (leg_L_pos n).ne'
  field_simp [hN,hL]

def lobConstant (n : ℕ) : ℝ :=
  2*((n:ℝ)+1)/((n:ℝ)*(2*(n:ℝ)+1)*legL n^2*((2*n).factorial:ℝ))

theorem lob_constant_pos (n : ℕ) (hn : 0<n) : 0<lobConstant n := by
  unfold lobConstant
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hL := leg_L_pos n
  positivity

theorem lob_constant_eq (n : ℕ) (hn : 0<n) :
    lobConstant n= -(lobInt (lobW n).eval)/((2*n).factorial:ℝ) := by
  rw [lob_W_integral n hn]
  unfold lobConstant
  have hN : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hL : legL n≠0 := (leg_L_pos n).ne'
  field_simp [hN,hL]

theorem lob_power_difference (n : ℕ) (hn : 0<n) :
    lobQuadrature n (fun x=>x^(2*n))-lobInt (fun x=>x^(2*n))= -lobInt (lobW n).eval := by
  let r := (X:ℝ[X])^(2*n)-lobW n
  have hr : r.natDegree≤2*n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    unfold r
    rw [coeff_sub]
    rcases eq_or_lt_of_le (show 2*n≤k by omega) with rfl|hh
    · rw [coeff_X_pow_self,←lob_W_degree n hn,coeff_natDegree,(lob_W_monic n hn).leadingCoeff,sub_self]
    · have h1 : ((X:ℝ[X])^(2*n)).coeff k=0 := coeff_eq_zero_of_natDegree_lt (by simpa using hh)
      have h2 : (lobW n).coeff k=0 := coeff_eq_zero_of_natDegree_lt (by rwa [lob_W_degree n hn])
      rw [h1,h2,sub_zero]
  have he := lob_exact n hn r hr
  have hq : lobQuadrature n (lobW n).eval=0 := lob_quad_vanish n _ (fun x hx=>lob_W_node_zero n hn x hx)
  dsimp [r] at he
  rw [lob_quad_poly_sub,lob_int_poly_sub,hq,sub_zero] at he
  have hpow : ((X:ℝ[X])^(2*n)).eval=(fun x:ℝ=>x^(2*n)) := by funext x; simp
  rw [hpow] at he
  linarith

theorem lob_interp_deg (s : Finset ℝ) (f : ℝ→ℝ) :
    (Lagrange.interpolate s id f).natDegree≤s.card-1 :=
  natDegree_le_of_degree_le (Lagrange.degree_interpolate_le f (v:=id) (fun _ _ _ _ h=>h))

def lobA (n : ℕ) (f : ℝ→ℝ) : ℝ[X] := Lagrange.interpolate (lobNodes n) id f

def lobB (n : ℕ) (f : ℝ→ℝ) : ℝ[X] :=
  Lagrange.interpolate (legDerivativeRoots n) id
    (fun x=>(iteratedDerivWithin 1 f (Icc (-1) 1) x-(lobA n f).derivative.eval x)/(lobQ n).derivative.eval x)

def lobHermite (n : ℕ) (f : ℝ→ℝ) : ℝ[X] := lobA n f+lobQ n*lobB n f

theorem lob_A_degree (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) : (lobA n f).natDegree≤n := by
  have h := lob_interp_deg (lobNodes n) f
  rw [lob_nodes_card n hn,Nat.add_sub_cancel] at h
  exact h

theorem lob_B_degree (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) : (lobB n f).natDegree≤n-2 := by
  unfold lobB
  have h := lob_interp_deg (legDerivativeRoots n) (fun x=>(iteratedDerivWithin 1 f (Icc (-1) 1) x-(lobA n f).derivative.eval x)/(lobQ n).derivative.eval x)
  rw [leg_derivative_roots_card n hn] at h
  exact h

theorem lob_Hermite_degree (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) :
    (lobHermite n f).natDegree≤2*n-1 := by
  by_cases h1 : n=1
  · have hzero : legDerivativeRoots n=∅ := by
      apply Finset.card_eq_zero.mp
      rw [leg_derivative_roots_card n hn,h1]
    have hB : lobB n f=0 := by simp [lobB,hzero ]
    unfold lobHermite
    rw [hB,mul_zero,add_zero,h1]
    simpa [h1] using lob_A_degree n hn f
  · unfold lobHermite
    refine (natDegree_add_le _ _).trans (max_le (by have h:=lob_A_degree n hn f; omega) ?_)
    refine natDegree_mul_le.trans ?_
    rw [lob_Q_degree n hn]
    have h:=lob_B_degree n hn f
    omega

theorem lob_Hermite_value (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (x : ℝ) (hx : x∈lobNodes n) :
    (lobHermite n f).eval x=f x := by
  rw [lobHermite,eval_add,eval_mul,(lob_Q_root_iff n hn x).mpr hx,zero_mul,add_zero]
  exact Lagrange.eval_interpolate_at_node f (v:=id) (fun _ _ _ _ h=>h) hx

theorem lob_Hermite_derivative (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (x : ℝ) (hx : x∈legDerivativeRoots n) :
    (lobHermite n f).derivative.eval x=iteratedDerivWithin 1 f (Icc (-1) 1) x := by
  have hxN := (lob_nodes_mem n x).mpr (Or.inr (Or.inr hx))
  have hB : (lobB n f).eval x=(iteratedDerivWithin 1 f (Icc (-1) 1) x-(lobA n f).derivative.eval x)/(lobQ n).derivative.eval x :=
    Lagrange.eval_interpolate_at_node _ (v:=id) (fun _ _ _ _ h=>h) hx
  rw [lobHermite,derivative_add,derivative_mul,eval_add,eval_add,eval_mul,eval_mul,
    (lob_Q_root_iff n hn x).mpr hxN,zero_mul,add_zero,hB]
  field_simp [(lob_Q_derivative_ne n hn x hxN)]
  ring

theorem lob_Hermite_difference_zero (n : ℕ) (hn : 0<n) (r : ℝ[X]) (hr : r.natDegree≤2*n-1)
    (hv : ∀ x∈lobNodes n,r.eval x=0) (hd : ∀ x∈legDerivativeRoots n,r.derivative.eval x=0) : r=0 := by
  let a:=r %ₘ lobMonic n
  let b:=r /ₘ lobMonic n
  have he : r=a+lobMonic n*b := (modByMonic_add_div r (lobMonic n)).symm
  have hN : lobMonic n≠1 := by
    intro h; have hh:=lob_monic_degree n hn; rw [h,natDegree_one] at hh; omega
  have ha : a.natDegree≤n := by
    have h:=natDegree_modByMonic_lt r (lob_monic n hn) hN
    rw [lob_monic_degree n hn] at h
    exact Nat.le_of_lt_succ h
  have haV : ∀ x∈lobNodes n,a.eval x=0 := by
    intro x hx
    have h := hv x hx
    rw [he,eval_add,eval_mul,lobMonic,eval_mul,eval_C,(lob_Q_root_iff n hn x).mpr hx,mul_zero,zero_mul,add_zero] at h
    exact h
  have ha0 : a=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' a (lobNodes n) haV (by rw [lob_nodes_card n hn]; omega)
  rw [ha0,zero_add] at he
  have hb0 : b=0 := by
    by_cases h1 : n=1
    · apply (divByMonic_eq_zero_iff (lob_monic n hn)).mpr
      have hdeg : r.degree≤1 := degree_le_of_natDegree_le (by simpa [h1] using hr)
      rw [degree_eq_natDegree (lob_monic n hn).ne_zero,lob_monic_degree n hn,h1]
      exact hdeg.trans_lt (by norm_num)
    · have hbd : b.natDegree≤n-2 := by
        unfold b
        rw [natDegree_divByMonic r (lob_monic n hn),lob_monic_degree n hn]
        omega
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' b (legDerivativeRoots n)
      · intro x hx
        have hxN := (lob_nodes_mem n x).mpr (Or.inr (Or.inr hx))
        have hh := hd x hx
        rw [he,derivative_mul,eval_add,eval_mul,eval_mul,lobMonic,eval_mul,eval_C,
          (lob_Q_root_iff n hn x).mpr hxN,mul_zero,zero_mul,add_zero] at hh
        have hne : (lobMonic n).derivative.eval x≠0 := by
          rw [lobMonic,derivative_C_mul,eval_mul,eval_C]
          exact mul_ne_zero (inv_ne_zero (lob_lead_pos n hn).ne') (lob_Q_derivative_ne n hn x hxN)
        exact (mul_eq_zero.mp hh).resolve_left hne
      · rw [leg_derivative_roots_card n hn]; omega
  rw [he,hb0,mul_zero]

theorem lob_Hermite_unique (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (p : ℝ[X])
    (hp : p.natDegree≤2*n-1) (hv : ∀ x∈lobNodes n,p.eval x=f x)
    (hd : ∀ x∈legDerivativeRoots n,p.derivative.eval x=iteratedDerivWithin 1 f (Icc (-1) 1) x) :
    p=lobHermite n f := by
  apply sub_eq_zero.mp
  apply lob_Hermite_difference_zero n hn _ ((natDegree_sub_le _ _).trans (max_le hp (lob_Hermite_degree n hn f)))
  · intro x hx
    rw [eval_sub,hv x hx,lob_Hermite_value n hn f x hx,sub_self]
  · intro x hx
    rw [derivative_sub,eval_sub,hd x hx,lob_Hermite_derivative n hn f x hx,sub_self]

theorem lob_Hermite_quadrature (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) :
    lobQuadrature n f=lobInt (lobHermite n f).eval := by
  have h : lobQuadrature n f=lobQuadrature n (lobHermite n f).eval := by
    unfold lobQuadrature
    apply Finset.sum_congr rfl
    intro x hx
    change lobWeight n x*f x=lobWeight n x*(lobHermite n f).eval x
    rw [lob_Hermite_value n hn f x hx]
  rw [h,lob_exact n hn _ (lob_Hermite_degree n hn f)]

-- One Rolle step retains a fresh zero in each open gap, disjoint from every old node.
theorem lob_rolle_step (f g : ℝ→ℝ) (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hd : ∀ x∈Ioo (-1:ℝ) 1,HasDerivAt f (g x) x) (S : Finset ℝ) (hS : S.Nonempty)
    (hz : ∀ x∈S,x∈Icc (-1:ℝ) 1 ∧ f x=0) :
    ∃ T : Finset ℝ, T.card+1=S.card ∧ Disjoint S T ∧ ∀ x∈T,x∈Ioo (-1:ℝ) 1 ∧ g x=0 := by
  classical
  let k := S.card-1
  have hk : S.card=k+1 := by dsimp [k]; have h:=Finset.card_pos.mpr hS; omega
  let e := S.orderEmbOfFin hk
  have he (i : Fin (k+1)) : e i∈S := S.orderEmbOfFin_mem hk i
  have hgap (i : Fin k) : ∃ t∈Ioo (e i.castSucc) (e i.succ),g t=0 := by
    have hlt : e i.castSucc<e i.succ := e.strictMono i.castSucc_lt_succ
    have hi1 := hz _ (he i.castSucc)
    have hi2 := hz _ (he i.succ)
    have hsub : Icc (e i.castSucc) (e i.succ) ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc hi1.1.1 hi2.1.2
    apply exists_hasDerivAt_eq_zero hlt (hf.mono hsub) (hi1.2.trans hi2.2.symm)
    intro t ht
    exact hd t ⟨hi1.1.1.trans_lt ht.1,ht.2.trans_le hi2.1.2⟩
  choose z hzi hzg using hgap
  have hinj : Function.Injective z := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hm : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr h
      have hlt := (hzi i).2.trans_le (e.monotone hm)
      have hh := hlt.trans (hzi j).1
      linarith
    · have hm : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr h
      have hlt := (hzi j).2.trans_le (e.monotone hm)
      have hh := hlt.trans (hzi i).1
      linarith
  let T := Finset.univ.image z
  refine ⟨T,?_,?_,?_⟩
  · rw [show T.card=k by simp [T,Finset.card_image_of_injective _ hinj]]
    exact hk.symm
  · apply Finset.disjoint_left.mpr
    intro x hx hTx
    obtain ⟨i,_,hix⟩:=Finset.mem_image.mp hTx
    have hxe : x∈Set.range e := by rw [show Set.range e=(S:Set ℝ) from S.range_orderEmbOfFin hk]; exact hx
    obtain ⟨j,hj⟩ := hxe
    have hji : j ≤ i.castSucc ∨ i.succ ≤ j := by
      rcases Fin.succ_le_or_le_castSucc j i with h|h
      · exact Or.inr h
      · exact Or.inl h
    rcases hji with hl|hl
    · have hh := e.monotone hl
      have hzlt := (hzi i).1
      linarith
    · have hh := e.monotone hl
      have hzlt := (hzi i).2
      linarith
  · intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    have hi1:=hz _ (he i.castSucc)
    have hi2:=hz _ (he i.succ)
    exact ⟨⟨hi1.1.1.trans_lt (hzi i).1,(hzi i).2.trans_le hi2.1.2⟩,hzg i⟩

theorem lob_repeated_Rolle (r : ℕ) (F : ℕ→ℝ→ℝ)
    (hc : ∀ j<r, ContinuousOn (F j) (Icc (-1:ℝ) 1))
    (hd : ∀ j<r,∀ x∈Ioo (-1:ℝ) 1, HasDerivAt (F j) (F (j+1) x) x)
    (S : Finset ℝ) (hcard : r+1≤S.card)
    (hS : ∀ x∈S,x∈Icc (-1:ℝ) 1 ∧ F 0 x=0) :
    ∃ x∈Icc (-1:ℝ) 1,F r x=0 := by
  induction r generalizing F S with
  | zero=>
    obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    exact ⟨x,(hS x hx).1,(hS x hx).2⟩
  | succ r ih=>
    obtain ⟨T,hT,_,hTz⟩:=lob_rolle_step (F 0) (F 1) (hc 0 (by omega)) (hd 0 (by omega))
      S (Finset.card_pos.mp (by omega : 0<S.card)) hS
    obtain ⟨x,hx,hxx⟩:=ih (fun j=>F (j+1))
      (fun j hj=>hc (j+1) (by omega)) (fun j hj=>hd (j+1) (by omega)) T (by omega)
      (fun x hx=>⟨Ioo_subset_Icc_self (hTz x hx).1,(hTz x hx).2⟩)
    exact ⟨x,hx,hxx⟩

theorem lob_analytic_D_chain (r : ℕ) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (r:ℕ) f (Icc (-1) 1)) :
    (∀ j≤r, ContinuousOn (iteratedDerivWithin j f (Icc (-1) 1)) (Icc (-1) 1)) ∧
      (∀ j<r,∀ x∈Ioo (-1:ℝ) 1,
        HasDerivAt (iteratedDerivWithin j f (Icc (-1) 1)) (iteratedDerivWithin (j+1) f (Icc (-1) 1) x) x) := by
  have hu : UniqueDiffOn ℝ (Icc (-1:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  refine ⟨fun j hj=>hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hu,?_⟩
  intro j hj x hx
  have hd := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hu x (Ioo_subset_Icc_self hx)
  rw [iteratedDerivWithin_succ]
  exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds_iff.mpr hx)

theorem lob_poly_top_derivative (p : ℝ[X]) (r : ℕ) (hd : p.natDegree=r) (x : ℝ) :
    (derivative^[r] p).eval x=(r.factorial:ℝ)*p.leadingCoeff := by
  have hzero : (derivative^[r] p).natDegree=0 := Nat.le_zero.mp ((natDegree_iterate_derivative p r).trans (by rw [hd,Nat.sub_self]))
  rw [eq_C_of_natDegree_eq_zero hzero,eval_C,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,←hd,coeff_natDegree,nsmul_eq_mul]

theorem lob_poly_analytic_deriv (p : ℝ[X]) (r : ℕ) (x : ℝ) :
    iteratedDeriv r p.eval x=(derivative^[r] p).eval x := by
  have hs : Function.Semiconj (fun p : ℝ[X]=>p.eval) derivative deriv := by intro p; funext x; exact p.deriv.symm
  rw [iteratedDeriv_eq_iterate]
  exact (congrFun (hs.iterate_right r p) x).symm

theorem lob_Hermite_remainder (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc (-1) 1))
    (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    ∃ ξ∈Icc (-1:ℝ) 1, f x-(lobHermite n f).eval x=
      iteratedDerivWithin (2*n) f (Icc (-1) 1) ξ/((2*n).factorial:ℝ)*(lobW n).eval x := by
  by_cases hxN : x∈lobNodes n
  · refine ⟨x,hx,?_⟩
    rw [lob_Hermite_value n hn f x hxN,lob_W_node_zero n hn x hxN,sub_self,mul_zero]
  let p := lobHermite n f
  let w := lobW n
  have hw : w.eval x≠0 := by
    intro hh
    have hQ0 : (lobQ n).eval x=0 := by
      dsimp [w] at hh
      simp only [lobW,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one,mul_eq_zero,inv_eq_zero] at hh
      have hL := (lob_lead_pos n hn).ne'
      have hfact : x^2-1=0 ∨ (legP n).derivative.eval x=0 := by
        simpa [hL] using hh
      simp [lobQ,mul_eq_zero,hfact]
    exact hxN ((lob_Q_root_iff n hn x).mp hQ0)
  let c := (f x-p.eval x)/w.eval x
  let F : ℕ→ℝ→ℝ := fun j t=>iteratedDerivWithin j f (Icc (-1) 1) t-(derivative^[j] p).eval t-c*(derivative^[j] w).eval t
  have hc : ∀ j≤2*n,ContinuousOn (F j) (Icc (-1) 1) := by
    intro j hj
    exact (((lob_analytic_D_chain (2*n) f hf).1 j hj).sub ((derivative^[j] p).continuous.continuousOn)).sub
      (continuousOn_const.mul ((derivative^[j] w).continuous.continuousOn))
  have hd : ∀ j<2*n,∀ t∈Ioo (-1:ℝ) 1, HasDerivAt (F j) (F (j+1) t) t := by
    intro j hj t ht
    have h := (((lob_analytic_D_chain (2*n) f hf).2 j hj t ht).sub ((derivative^[j] p).hasDerivAt t)).sub
      (((derivative^[j] w).hasDerivAt t).const_mul c)
    simpa [F,Function.iterate_succ_apply'] using h
  let S := insert x (lobNodes n)
  have hS_card : S.card=n+2 := by
    rw [Finset.card_insert_of_notMem hxN,lob_nodes_card n hn]
  have hS : ∀ t∈S,t∈Icc (-1:ℝ) 1 ∧ F 0 t=0 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|htN
    · refine ⟨hx,?_⟩
      simp only [F,iteratedDerivWithin_zero,Function.iterate_zero_apply]
      dsimp [c]
      rw [div_mul_cancel₀ _ hw,sub_self]
    · refine ⟨lob_nodes_interval n hn t htN,?_⟩
      simp only [F,iteratedDerivWithin_zero,Function.iterate_zero_apply]
      dsimp [p,w]
      rw [lob_Hermite_value n hn f t htN,lob_W_node_zero n hn t htN,mul_zero,sub_self,sub_zero]
  obtain ⟨T,hT,hDisj,hTz⟩ := lob_rolle_step (F 0) (F 1) (hc 0 (by omega)) (hd 0 (by omega))
    S (Finset.card_pos.mp (by omega : 0<S.card)) hS
  let U := T ∪ legDerivativeRoots n
  have hDI : Disjoint T (legDerivativeRoots n) := by
    apply Finset.disjoint_left.mpr
    intro t ht hi
    have htS : t∈S := Finset.mem_insert_of_mem ((lob_nodes_mem n t).mpr (Or.inr (Or.inr hi)))
    exact Finset.disjoint_left.mp hDisj htS ht
  have hU : U.card=2*n := by
    unfold U
    rw [Finset.card_union_of_disjoint hDI,leg_derivative_roots_card n hn]
    omega
  have hUz : ∀ t∈U,t∈Icc (-1:ℝ) 1 ∧ F 1 t=0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with htT|htI
    · exact ⟨Ioo_subset_Icc_self (hTz t htT).1,(hTz t htT).2⟩
    · refine ⟨Ioo_subset_Icc_self ((lob_internal_mem n hn t).mp htI).1,?_⟩
      simp only [F,Function.iterate_one]
      dsimp [p,w]
      rw [lob_Hermite_derivative n hn f t htI,lob_W_internal_deriv_zero n hn t htI,mul_zero,sub_self,sub_zero]
  obtain ⟨ξ,hξ,hξ0⟩ := lob_repeated_Rolle (2*n-1) (fun j=>F (j+1))
    (fun j hj=>hc (j+1) (by omega)) (fun j hj=>hd (j+1) (by omega)) U (by omega) hUz
  have heq : 2*n-1+1=2*n := by omega
  rw [heq] at hξ0
  have hp0 : derivative^[2*n] p=0 := iterate_derivative_eq_zero (by dsimp [p]; have h:=lob_Hermite_degree n hn f; omega)
  have hw0 : (derivative^[2*n] w).eval ξ=((2*n).factorial:ℝ) := by
    rw [lob_poly_top_derivative w (2*n) (lob_W_degree n hn),show w.leadingCoeff=1 from (lob_W_monic n hn).leadingCoeff,mul_one]
  dsimp [F] at hξ0
  rw [hp0,eval_zero,sub_zero,hw0] at hξ0
  refine ⟨ξ,hξ,?_⟩
  change f x-p.eval x=_
  dsimp [c] at hξ0
  field_simp [hw] at hξ0
  field_simp
  linear_combination -hξ0

def lobDMap (a b : ℝ) (hab : a<b) (r : ℕ) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (r:ℕ) f (Icc a b)) : C(↥(Icc a b),ℝ) :=
  ⟨fun x=>iteratedDerivWithin r f (Icc a b) x,
    (hf.continuousOn_iteratedDerivWithin (le_refl _) (uniqueDiffOn_Icc hab)).restrict⟩

theorem lobDMap_bound (a b : ℝ) (hab : a<b) (r : ℕ) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (r:ℕ) f (Icc a b)) (x : ℝ) (hx : x∈Icc a b) :
    |iteratedDerivWithin r f (Icc a b) x|≤‖lobDMap a b hab r f hf‖ := by
  exact (show ‖(lobDMap a b hab r f hf) ⟨x,hx⟩‖≤_ from (lobDMap a b hab r f hf).norm_coe_le_norm ⟨x,hx⟩)

theorem lob_signed_error (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc (-1) 1))
    (hpos : ∀ x∈Icc (-1:ℝ) 1,0 ≤ iteratedDerivWithin (2*n) f (Icc (-1) 1) x) :
    lobInt f≤lobQuadrature n f := by
  rw [lob_Hermite_quadrature n hn f]
  unfold lobInt
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hf.continuousOn.intervalIntegrable_of_Icc (by norm_num))
    ((lobHermite n f).continuous.intervalIntegrable (-1) 1)
  intro x hx
  obtain ⟨ξ,hξ,he⟩:=lob_Hermite_remainder n hn f hf x hx
  have hh : iteratedDerivWithin (2*n) f (Icc (-1) 1) ξ/((2*n).factorial:ℝ)*(lobW n).eval x≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hpos ξ hξ) (by positivity)) (lob_W_nonpos n x hx)
  linarith

theorem lob_error_bound_of_derivative_bound (n : ℕ) (hn : 0<n) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc (-1) 1)) (M : ℝ) (_hM : 0≤M)
    (hb : ∀ x∈Icc (-1:ℝ) 1, |iteratedDerivWithin (2*n) f (Icc (-1) 1) x|≤M) :
    |lobInt f-lobQuadrature n f|≤lobConstant n*M := by
  let p := lobHermite n f
  let B := fun x : ℝ=>M/((2*n).factorial:ℝ)*(-(lobW n).eval x)
  have hp (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : |f x-p.eval x|≤ B x := by
    obtain ⟨ξ,hξ,he⟩ := lob_Hermite_remainder n hn f hf x hx
    dsimp [p,B]
    rw [he,abs_mul,abs_div,Nat.abs_cast,abs_of_nonpos (lob_W_nonpos n x hx)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb ξ hξ) (by positivity)) (neg_nonneg.mpr (lob_W_nonpos n x hx))
  have hpcont := hf.continuousOn.sub p.continuous.continuousOn
  have hpI : IntervalIntegrable (fun x=>f x-p.eval x) volume (-1) 1 := hpcont.intervalIntegrable_of_Icc (by norm_num : (-1:ℝ)≤1)
  have hBcont : Continuous B := continuous_const.mul (lobW n).continuous.neg
  have hBint : IntervalIntegrable B volume (-1) 1 := hBcont.intervalIntegrable (-1) 1
  have hbound := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ)≤1) hpI.abs hBint hp
  have hdiff : lobInt f-lobQuadrature n f=∫ x:ℝ in (-1)..1,f x-p.eval x := by
    rw [lob_Hermite_quadrature n hn f,lobInt,lobInt,intervalIntegral.integral_sub
      (hf.continuousOn.intervalIntegrable_of_Icc (by norm_num))
      (p.continuous.intervalIntegrable (-1) 1)]
  have hbi : (∫ x:ℝ in (-1)..1,B x)=lobConstant n*M := by
    dsimp [B]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,←lobInt,lob_constant_eq n hn]
    ring
  rw [hdiff,←hbi]
  exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans hbound

/-- Math Workspace anchor: h-d82264924b850f89
任意 n≥1、任意真实闭区间 C^{2n} 实函数：若第 2n 阶导数非负，I≤Q；一般误差不超过 C_n∥f^{(2n)}∥∞，C_n=2(n+1)/(n(2n+1)L_n²(2n)!)，为最小常数。真实 Hermite 插补存在且唯一，任意非节点逐点 Lagrange 余项成立。 -/
theorem lob_error_bound (n : ℕ) (hn : 0<n) (f : ℝ→ℝ) (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc (-1) 1)) :
    |lobInt f-lobQuadrature n f|≤lobConstant n*‖lobDMap (-1) 1 (by norm_num) (2*n) f hf‖ :=
  lob_error_bound_of_derivative_bound n hn f hf _ (norm_nonneg _) (lobDMap_bound (-1) 1 (by norm_num) (2*n) f hf)

theorem lob_power_contDiff (n : ℕ) : ContDiffOn ℝ (2*n:ℕ) (fun x:ℝ=>x^(2*n)) (Icc (-1) 1) := by fun_prop

theorem lob_power_D (n : ℕ) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    iteratedDerivWithin (2*n) (fun x:ℝ=>x^(2*n)) (Icc (-1) 1) x=((2*n).factorial:ℝ) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (by fun_prop) hx]
  have he : (fun x:ℝ=>x^(2*n))=((X:ℝ[X])^(2*n)).eval := by funext x; simp
  rw [he,lob_poly_analytic_deriv,lob_poly_top_derivative _ _ (by simp),leadingCoeff_X_pow,mul_one]

theorem lob_power_D_norm (n : ℕ) :
    ‖lobDMap (-1) 1 (by norm_num) (2*n) (fun x:ℝ=>x^(2*n)) (lob_power_contDiff n)‖=((2*n).factorial:ℝ) := by
  let g := lobDMap (-1) 1 (by norm_num) (2*n) (fun x:ℝ=>x^(2*n)) (lob_power_contDiff n)
  change ‖g‖=_
  let x0 : ↥(Icc (-1:ℝ) 1) := ⟨0,by norm_num⟩
  have hg (x : ↥(Icc (-1:ℝ) 1)) : g x=((2*n).factorial:ℝ) := lob_power_D n x x.2
  apply le_antisymm
  · haveI : Nonempty ↥(Icc (-1:ℝ) 1) := ⟨x0⟩
    apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro x
    rw [hg,Real.norm_eq_abs,Nat.abs_cast]
  · have h := g.norm_coe_le_norm x0
    rw [hg,Real.norm_eq_abs,Nat.abs_cast] at h
    exact h

theorem lob_error_sharp_power (n : ℕ) (hn : 0<n) :
    |lobInt (fun x:ℝ=>x^(2*n))-lobQuadrature n (fun x:ℝ=>x^(2*n))|=
      lobConstant n*‖lobDMap (-1) 1 (by norm_num) (2*n) (fun x:ℝ=>x^(2*n)) (lob_power_contDiff n)‖ := by
  have h := lob_power_difference n hn
  have hpos := lob_W_integral n hn
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 0<legL n := leg_L_pos n
  have hw : lobInt (lobW n).eval≤0 := by rw [hpos]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have he : lobInt (fun x:ℝ=>x^(2*n))-lobQuadrature n (fun x:ℝ=>x^(2*n))=lobInt (lobW n).eval := by linarith
  rw [he,abs_of_nonpos hw,lob_power_D_norm,lob_constant_eq n hn]
  field_simp

theorem lob_constant_sharp (n : ℕ) (hn : 0<n) (C : ℝ)
    (h : ∀ (f : ℝ→ℝ) (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc (-1) 1)),
      |lobInt f-lobQuadrature n f|≤C*‖lobDMap (-1) 1 (by norm_num) (2*n) f hf‖) :
    lobConstant n≤C := by
  have he := h (fun x:ℝ=>x^(2*n)) (lob_power_contDiff n)
  rw [lob_error_sharp_power n hn,lob_power_D_norm] at he
  exact le_of_mul_le_mul_right he (by positivity)

def lobAffine (a b : ℝ) (t : ℝ) : ℝ := (a+b)/2+(b-a)/2*t

def lobHalfLength (a b : ℝ) : ℝ := (b-a)/2

def lobAffineRule (n : ℕ) (a b : ℝ) (f : ℝ→ℝ) : ℝ :=
  ∑ x∈lobNodes n,(lobHalfLength a b*lobWeight n x)*f (lobAffine a b x)

theorem lob_affine_maps (a b : ℝ) (hab : a<b) :
    MapsTo (lobAffine a b) (Icc (-1:ℝ) 1) (Icc a b) := by
  intro x hx
  have h := sub_nonneg.mpr hab.le
  unfold lobAffine
  constructor
  · nlinarith [mul_nonneg h (show 0≤x+1 by linarith [hx.1])]
  · nlinarith [mul_nonneg h (show 0≤1-x by linarith [hx.2])]

theorem lob_affine_contDiff (a b : ℝ) (hab : a<b) (r : ℕ) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (r:ℕ) f (Icc a b)) :
    ContDiffOn ℝ (r:ℕ) (fun t=>f (lobAffine a b t)) (Icc (-1) 1) :=
  hf.comp (by unfold lobAffine; fun_prop) (lob_affine_maps a b hab)

theorem lob_affine_D (a b : ℝ) (hab : a<b) (r : ℕ) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (r:ℕ) f (Icc a b)) (k : ℕ) (hk : k≤r) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    iteratedDerivWithin k (fun t=>f (lobAffine a b t)) (Icc (-1) 1) x=
      (lobHalfLength a b)^k*iteratedDerivWithin k f (Icc a b) (lobAffine a b x) := by
  let T := lobAffine a b
  let s := lobHalfLength a b
  have hm : MapsTo T (Icc (-1:ℝ) 1) (Icc a b) := lob_affine_maps a b hab
  have hu : UniqueDiffOn ℝ (Icc (-1:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hu' : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  induction k generalizing x with
  | zero=>simp
  | succ k ih=>
    rw [iteratedDerivWithin_succ]
    have heq : EqOn (iteratedDerivWithin k (fun t=>f (T t)) (Icc (-1) 1))
        (fun t=>s^k*iteratedDerivWithin k f (Icc a b) (T t)) (Icc (-1) 1) := fun t ht=>ih (by omega) t ht
    change derivWithin (iteratedDerivWithin k (fun t=>f (T t)) (Icc (-1) 1)) (Icc (-1) 1) x=
      s^(k+1)*iteratedDerivWithin (k+1) f (Icc a b) (T x)
    rw [derivWithin_congr heq (heq hx)]
    have hd := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (show k<r by omega)) hu' (T x) (hm hx)
    have hT : HasDerivAt T s x := by
      simpa [T,s,lobAffine,lobHalfLength,Pi.add_apply] using (hasDerivAt_const x ((a+b)/2)).add ((hasDerivAt_id x).const_mul ((b-a)/2))
    have hcomp := (hd.hasDerivWithinAt.comp x hT.hasDerivWithinAt hm).const_mul (s^k)
    have hcon := hcomp.derivWithin (hu x hx)
    change derivWithin (fun t=>s^k*iteratedDerivWithin k f (Icc a b) (T t)) (Icc (-1) 1) x=
      s^k*(derivWithin (iteratedDerivWithin k f (Icc a b)) (Icc a b) (T x)*s) at hcon
    rw [hcon,iteratedDerivWithin_succ,pow_succ]
    ring

theorem lob_affine_quad (n : ℕ) (a b : ℝ) (f : ℝ→ℝ) :
    lobAffineRule n a b f=lobHalfLength a b*lobQuadrature n (fun t=>f (lobAffine a b t)) := by
  simp only [lobAffineRule,lobQuadrature,Finset.mul_sum,mul_assoc]

theorem lob_affine_integral (a b : ℝ) (f : ℝ→ℝ) :
    (∫ x in a..b,f x)=lobHalfLength a b*lobInt (fun t=>f (lobAffine a b t)) := by
  unfold lobHalfLength lobInt lobAffine
  rw [←smul_eq_mul,intervalIntegral.smul_integral_comp_add_mul f]
  congr 1 <;> ring

theorem lob_affine_weight_sum (n : ℕ) (hn : 0<n) (a b : ℝ) :
    ∑ x∈lobNodes n,lobHalfLength a b*lobWeight n x=b-a := by
  rw [← Finset.mul_sum,lob_weight_sum n hn,lobHalfLength]
  ring

/-- Math Workspace anchor: h-bd4da53a922cd998
任意非退化区间 a<b，真实节点变为 (a+b)/2+s x_i，权重 s w_i，s=(b−a)/2，权重和 b−a；误差常数乘 s^{2n+1}、导数符号保持。 -/
theorem lob_affine_error_bound (n : ℕ) (hn : 0<n) (a b : ℝ) (hab : a<b) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc a b)) :
    |(∫ x in a..b,f x)-lobAffineRule n a b f|≤
      lobHalfLength a b^(2*n+1)*lobConstant n*‖lobDMap a b hab (2*n) f hf‖ := by
  let s:=lobHalfLength a b
  let g:=fun t=>f (lobAffine a b t)
  have hs : 0<s := by dsimp [s,lobHalfLength]; linarith
  have hg := lob_affine_contDiff a b hab (2*n) f hf
  let M := ‖lobDMap a b hab (2*n) f hf‖
  have hM : ∀ x∈Icc (-1:ℝ) 1,|iteratedDerivWithin (2*n) g (Icc (-1) 1) x|≤s^(2*n)*M := by
    intro x hx
    have h := lob_affine_D a b hab (2*n) f hf (2*n) le_rfl x hx
    change iteratedDerivWithin (2*n) g (Icc (-1) 1) x=_ at h
    rw [h,abs_mul,abs_of_nonneg (by positivity : 0≤lobHalfLength a b^(2*n))]
    exact mul_le_mul_of_nonneg_left (lobDMap_bound a b hab (2*n) f hf _ (lob_affine_maps a b hab hx)) (by positivity)
  have h := lob_error_bound_of_derivative_bound n hn g hg (s^(2*n)*M) (by positivity) hM
  rw [lob_affine_quad,lob_affine_integral,←mul_sub,abs_mul,abs_of_nonneg hs.le]
  calc
    _≤s*(lobConstant n*(s^(2*n)*M)) := mul_le_mul_of_nonneg_left h hs.le
    _=_ := by dsimp [s,M]; rw [pow_succ]; ring

theorem lob_affine_signed (n : ℕ) (hn : 0<n) (a b : ℝ) (hab : a<b) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ (2*n:ℕ) f (Icc a b))
    (hpos : ∀ x∈Icc a b, 0 ≤ iteratedDerivWithin (2*n) f (Icc a b) x) :
    (∫ x in a..b,f x)≤lobAffineRule n a b f := by
  have hs : 0≤lobHalfLength a b := by unfold lobHalfLength; linarith
  have h := lob_signed_error n hn (fun t=>f (lobAffine a b t)) (lob_affine_contDiff a b hab (2*n) f hf)
    (fun x hx=>by rw [lob_affine_D a b hab (2*n) f hf (2*n) le_rfl x hx]; exact mul_nonneg (by positivity) (hpos _ (lob_affine_maps a b hab hx)))
  rw [lob_affine_integral,lob_affine_quad]
  exact mul_le_mul_of_nonneg_left h hs

theorem lob_weight_endpoints (n : ℕ) (hn : 0<n) :
    lobWeight n (-1)=2/((n:ℝ)*((n:ℝ)+1)) ∧ lobWeight n 1=2/((n:ℝ)*((n:ℝ)+1)) := by
  have h1 : (-1:ℝ)∈lobNodes n := (lob_nodes_mem n (-1)).mpr (Or.inl rfl)
  have h2 : (1:ℝ)∈lobNodes n := (lob_nodes_mem n 1).mpr (Or.inr (Or.inl rfl))
  rw [lob_weight_formula n hn _ h1,lob_weight_formula n hn _ h2,(lob_P_endpoints n).1,(lob_P_endpoints n).2]
  have he : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num
  rw [he,one_pow,mul_one]
  exact ⟨rfl,rfl⟩

theorem lob_nodes_one : lobNodes 1={(-1:ℝ),1} := by
  have h : legDerivativeRoots 1=∅ := Finset.card_eq_zero.mp (by rw [leg_derivative_roots_card 1 (by decide)])
  simp [lobNodes,h]

theorem lob_trapezoid (f : ℝ→ℝ) : lobQuadrature 1 f=f (-1)+f 1 := by
  have h := lob_weight_endpoints 1 (by decide)
  norm_num at h
  rw [lobQuadrature,lob_nodes_one,Finset.sum_insert,Finset.sum_singleton,h.1,h.2,one_mul,one_mul]
  norm_num

/-- Math Workspace anchor: h-d3541c806d11fb25
n=1 实际梯形公式 Q=f(−1)+f(1)，x² 真实带符号误差 −4/3。 -/
theorem lob_trapezoid_error :
    lobQuadrature 1 (fun x:ℝ=>x^2)=2 ∧ lobInt (fun x:ℝ=>x^2)=2/3 ∧
      lobInt (fun x:ℝ=>x^2)-lobQuadrature 1 (fun x:ℝ=>x^2)= -4/3 := by
  rw [lob_trapezoid]
  unfold lobInt
  rw [integral_pow]
  norm_num

theorem lob_P2_derivative (x : ℝ) : (legP 2).derivative.eval x=3*x := by
  have hp : legP 2=C (3/2)*X^2-C (1/2) := by
    apply Polynomial.funext
    intro t; simp [leg_P2_eval]; ring
  rw [hp]
  simp [derivative_pow]
  ring

theorem lob_nodes_two : lobNodes 2={(-1:ℝ),0,1} := by
  have h0 : (0:ℝ)∈legDerivativeRoots 2 := by
    rw [lob_internal_mem 2 (by decide)]
    norm_num [lob_P2_derivative]
  have hcard := leg_derivative_roots_card 2 (by decide)
  have he : ({0}:Finset ℝ)=legDerivativeRoots 2 :=
    Finset.eq_of_subset_of_card_le (by simpa using h0) (by simp [hcard])
  rw [lobNodes,←he]
  ext x; simp; tauto

theorem lob_weight_two_zero : lobWeight 2 0=4/3 := by
  have h : (0:ℝ)∈lobNodes 2 := by simp [lob_nodes_two]
  rw [lob_weight_formula 2 (by decide) _ h,leg_P2_eval]
  norm_num

theorem lob_simpson (f : ℝ→ℝ) : lobQuadrature 2 f=(f (-1)+4*f 0+f 1)/3 := by
  have he := lob_weight_endpoints 2 (by decide)
  norm_num at he
  rw [lobQuadrature,lob_nodes_two,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton,
    he.1,he.2,lob_weight_two_zero]
  · ring
  · norm_num
  · norm_num

/-- Math Workspace anchor: h-656fc800dd3d07ff
n=2 实际 Simpson 公式 (f(−1)+4 f(0)+f(1))/3，x⁴ 带符号误差 −4/15 且一般误差界精确取等。 -/
theorem lob_simpson_error :
    lobInt (fun x:ℝ=>x^4)-lobQuadrature 2 (fun x:ℝ=>x^4)= -4/15 ∧
    lobConstant 2*‖lobDMap (-1) 1 (by norm_num) (2*2:ℕ) (fun x:ℝ=>x^(2*2:ℕ)) (lob_power_contDiff 2)‖=4/15 := by
  constructor
  · rw [lob_simpson]; unfold lobInt; rw [integral_pow]; norm_num
  · rw [lob_power_D_norm 2]
    norm_num [lobConstant,legL,Nat.factorial]

def lobThirdNode : ℝ := 1/Real.sqrt 5

theorem lob_third_node_properties : 0<lobThirdNode ∧ lobThirdNode<1 ∧ lobThirdNode^2=1/5 := by
  have h0 : 0<Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  have h1 : 1<Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  unfold lobThirdNode
  refine ⟨by positivity,(div_lt_one h0).mpr h1,?_⟩
  rw [div_pow,hs,one_pow]

theorem lob_P3_derivative (x : ℝ) : (legP 3).derivative.eval x=(15*x^2-3)/2 := by
  have hp : legP 3=C (5/2)*X^3-C (3/2)*X := by
    apply Polynomial.funext
    intro t; simp [leg_P3_eval]; ring
  rw [hp]
  simp [derivative_pow]
  ring

theorem lob_nodes_three : lobNodes 3={(-1:ℝ), -lobThirdNode, lobThirdNode, 1} := by
  have hh:=lob_third_node_properties
  have hm : (-lobThirdNode)∈legDerivativeRoots 3 := by
    rw [lob_internal_mem 3 (by decide),lob_P3_derivative,neg_sq,hh.2.2]
    refine ⟨⟨by linarith [hh.2.1],by linarith [hh.1]⟩,by norm_num⟩
  have hp : lobThirdNode∈legDerivativeRoots 3 := by
    rw [lob_internal_mem 3 (by decide),lob_P3_derivative,hh.2.2]
    refine ⟨⟨by linarith [hh.1],hh.2.1⟩,by norm_num⟩
  have hne : -lobThirdNode≠lobThirdNode := by linarith [hh.1]
  have hcard := leg_derivative_roots_card 3 (by decide)
  have he : ({-lobThirdNode,lobThirdNode}:Finset ℝ)=legDerivativeRoots 3 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hm
      · rw [Finset.mem_singleton] at hx
        rwa [hx]
    · simp [Finset.card_insert_of_notMem,hne,hcard]
  rw [lobNodes,←he]
  ext x; simp; tauto

theorem lob_weight_three_inner (x : ℝ) (hx : x= -lobThirdNode ∨ x=lobThirdNode) :
    lobWeight 3 x=5/6 := by
  have hs := lob_third_node_properties
  have hsq : x^2=1/5 := by rcases hx with rfl|rfl <;> simp [hs.2.2]
  have hxN : x∈lobNodes 3 := by rw [lob_nodes_three]; rcases hx with rfl|rfl <;> simp
  have hp : (legP 3).eval x= -x := by
    rw [leg_P3_eval,pow_succ x 2,hsq]
    ring
  rw [lob_weight_formula 3 (by decide) _ hxN,hp,neg_sq,hsq]
  norm_num

theorem lob_rule_three (f : ℝ→ℝ) :
    lobQuadrature 3 f=(f (-1)+5*f (-lobThirdNode)+5*f lobThirdNode+f 1)/6 := by
  have hs:=lob_third_node_properties
  have he := lob_weight_endpoints 3 (by decide)
  norm_num at he
  have hn0 : -lobThirdNode≠lobThirdNode := by linarith [hs.1]
  have hn1 : -lobThirdNode≠1 := by linarith [hs.1]
  have hp1 : lobThirdNode≠1 := by linarith [hs.2.1]
  have h0m : (-1:ℝ)≠-lobThirdNode := by linarith [hs.2.1]
  have h0p : (-1:ℝ)≠lobThirdNode := by linarith [hs.1]
  rw [lobQuadrature,lob_nodes_three,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton,
    he.1,he.2,lob_weight_three_inner _ (Or.inl rfl),lob_weight_three_inner _ (Or.inr rfl)]
  · ring
  · simp [hp1]
  · simp [hn0,hn1]
  · norm_num [h0m,h0p]

/-- Math Workspace anchor: h-af0cd7925f661aea
n=3 四节点 −1,−1/√5,1/√5,1，权重 1/6,5/6,5/6,1/6。x⁴ 求积且积分 2/5；x⁶ 求积26/75，带符号误差 −32/525。 -/
theorem lob_rule_three_errors :
    lobQuadrature 3 (fun x:ℝ=>x^4)=2/5 ∧ lobInt (fun x:ℝ=>x^4)=2/5 ∧
    lobQuadrature 3 (fun x:ℝ=>x^6)=26/75 ∧ lobInt (fun x:ℝ=>x^6)-lobQuadrature 3 (fun x:ℝ=>x^6)= -32/525 := by
  have h2 := lob_third_node_properties.2.2
  have h4 : lobThirdNode^4=1/25 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,h2]; norm_num
  have h6 : lobThirdNode^6=1/125 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,h2]; norm_num
  have hneg4 : (-lobThirdNode)^4=1/25 := by rw [(show Even 4 by decide).neg_pow,h4]
  have hneg6 : (-lobThirdNode)^6=1/125 := by rw [(show Even 6 by decide).neg_pow,h6]
  simp only [lob_rule_three,h4,h6,hneg4,hneg6,lobInt,integral_pow]
  norm_num

/-- Math Workspace anchor: h-4f750cfe51ee8975
任意 n≥1，Q(x^{2n})−I(x^{2n}) 正好为 ∫(1−x²)(P_n′)²/(nL_n)²。 -/
theorem lob_monomial_error_witness (n : ℕ) (hn : 0<n) :
    lobQuadrature n (fun x:ℝ=>x^(2*n))-lobInt (fun x:ℝ=>x^(2*n))=
      (∫ x:ℝ in (-1)..1,(1-x^2)*((legP n).derivative.eval x)^2)/(lobLead n)^2 := by
  rw [lob_power_difference n hn,lob_W_as_witness,
    show -C (((lobLead n)^2)⁻¹)=C (-((lobLead n)^2)⁻¹) by simp,
    lob_int_poly_C]
  simp only [lobInt,lobWitness,legW,eval_mul,eval_sub,eval_pow,eval_X,eval_one]
  ring
