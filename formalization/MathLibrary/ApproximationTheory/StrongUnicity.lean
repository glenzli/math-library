import MathLibrary.ApproximationTheory.Alternation
import MathLibrary.ApproximationTheory.LagrangeStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter ContinuousMap
open scoped Polynomial BigOperators Topology
noncomputable section

variable {n : ℕ} {a b : ℝ}

def snDenom (v : Fin (n+2)→ℝ) (i : Fin (n+2)) : ℝ := ∏ j∈Finset.univ.erase i,(v i-v j)
def snGamma (v : Fin (n+2)→ℝ) (i : Fin (n+2)) : ℝ := (snDenom v i)⁻¹
def snTotal (v : Fin (n+2)→ℝ) : ℝ := ∑ i,|snGamma v i|
def snWeight (v : Fin (n+2)→ℝ) (i : Fin (n+2)) : ℝ := |snGamma v i|/snTotal v

def snSign (σ : ℝ) (i : Fin (n+2)) : ℝ := σ*(-1:ℝ)^i.val

theorem sn_denom_ne (v : Fin (n+2)→ℝ) (hv : Function.Injective v) (i : Fin (n+2)) : snDenom v i≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h=>(Finset.mem_erase.mp hj).1 (hv h).symm)

theorem sn_total_pos (v : Fin (n+2)→ℝ) (hv : Function.Injective v) : 0<snTotal v := by
  apply Finset.sum_pos
  · intro i _; exact abs_pos.mpr (inv_ne_zero (sn_denom_ne v hv i))
  · exact Finset.univ_nonempty

theorem sn_weight_pos (v : Fin (n+2)→ℝ) (hv : Function.Injective v) (i : Fin (n+2)) : 0<snWeight v i :=
  div_pos (abs_pos.mpr (inv_ne_zero (sn_denom_ne v hv i))) (sn_total_pos v hv)

/-- Math Workspace anchor: h-27ab758831585b1d
真实互异递增区间节点、重心逆积、归一化绝对值正权、交错符号、连续函数空间上的有界线性泛函，正权之和为一。 -/
theorem sn_weight_sum (v : Fin (n+2)→ℝ) (hv : Function.Injective v) : ∑ i,snWeight v i=1 := by
  simp only [snWeight,←Finset.sum_div]
  change snTotal v/snTotal v=1
  exact div_self (sn_total_pos v hv).ne'

theorem sn_sign_sq (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (i : Fin (n+2)) : (snSign σ i)^2=1 := by
  unfold snSign
  rcases hσ with rfl|rfl <;> rw [mul_pow,←pow_mul] <;> norm_num [Nat.mul_comm i.val 2,pow_mul]

theorem sn_sign_abs (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (i : Fin (n+2)) : |snSign σ i|=1 := by
  rcases hσ with rfl|rfl <;> simp [snSign,abs_pow]

theorem sn_denom_signed (v : Fin (n+2)→ℝ) (hv : StrictMono v) (i : Fin (n+2)) :
    snDenom v i=(-1:ℝ)^(n+1-i.val)*(∏ j∈Finset.univ.erase i,|v i-v j|) := by
  classical
  unfold snDenom
  calc
    _ = ∏ j∈Finset.univ.erase i,((if i < j then (-1:ℝ) else 1)*|v i-v j|) := by
      apply Finset.prod_congr rfl; intro j hj
      by_cases h:i < j
      · rw [if_pos h,abs_of_neg (sub_neg.mpr (hv h))]; ring
      · have hj' : j < i := lt_of_le_of_ne (le_of_not_gt h) (Finset.mem_erase.mp hj).1
        rw [if_neg h,abs_of_pos (sub_pos.mpr (hv hj')),one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite]
      simp only [Finset.prod_const_one,mul_one,Finset.prod_const]
      have hs : ((Finset.univ.erase i).filter (fun j=>i < j))=Finset.Ioi i := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi]
        exact ⟨fun h=>h.2,fun h=>⟨ne_of_gt h,h⟩⟩
      rw [hs,Fin.card_Ioi]
      congr 2

theorem sn_gamma_abs (v : Fin (n+2)→ℝ) (hv : StrictMono v) (i : Fin (n+2)) :
    |snGamma v i|=((∏ j∈Finset.univ.erase i,|v i-v j|))⁻¹ := by
  rw [snGamma,sn_denom_signed v hv i,abs_inv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [abs_of_nonneg (Finset.prod_nonneg (fun j _=>abs_nonneg _))]

theorem sn_gamma_signed (v : Fin (n+2)→ℝ) (hv : StrictMono v) (i : Fin (n+2)) :
    snGamma v i=(-1:ℝ)^(n+1-i.val)*|snGamma v i| := by
  rw [sn_gamma_abs v hv i,snGamma,sn_denom_signed v hv i]
  have hs : ((-1:ℝ)^(n+1-i.val))^2=1 := by rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]; norm_num
  have hp : (∏ j∈Finset.univ.erase i,|v i-v j|)≠0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj=>abs_ne_zero.mpr (sub_ne_zero.mpr (fun h=>(Finset.mem_erase.mp hj).1 (hv.injective h).symm))
  field_simp [hp,pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)]
  nlinarith

theorem sn_signed_weight_gamma (v : Fin (n+2)→ℝ) (hv : StrictMono v) (σ : ℝ) (i : Fin (n+2)) :
    snWeight v i*snSign σ i=(σ*(-1:ℝ)^(n+1)/snTotal v)*snGamma v i := by
  have hs : ((-1:ℝ)^(n+1-i.val))^2=1 := by rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]; norm_num
  have he : (-1:ℝ)^(n+1)=(-1)^i.val*(-1)^(n+1-i.val) := by rw [←pow_add]; congr 1; omega
  rw [snWeight,snSign,he]
  conv_rhs => rw [sn_gamma_signed v hv i]
  calc
    _ = (σ*(-1:ℝ)^i.val*|snGamma v i|)/snTotal v := by ring
    _ = (σ*(-1:ℝ)^i.val*|snGamma v i|)*((-1:ℝ)^(n+1-i.val))^2/snTotal v := by rw [hs,mul_one]
    _ = _ := by ring

theorem sn_gamma_annihilates (v : Fin (n+2)→ℝ) (hv : Function.Injective v)
    (p : ℝ[X]) (hp : p.natDegree≤n) : ∑ i,snGamma v i*p.eval (v i)=0 := by
  have hcard : p.degree<(Finset.univ : Finset (Fin (n+2))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hp) (by exact_mod_cast (show n<n+2 by omega))
  have h := Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=v) hv.injOn hcard
  simp only [Finset.card_univ,Fintype.card_fin] at h
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree<n+2-1 by omega)] at h
  rw [show (∑ i,snGamma v i*p.eval (v i))=∑ i,p.eval (v i)/(∏ j∈Finset.univ.erase i,(v i-v j)) by
    apply Finset.sum_congr rfl; intro i _; simp only [snGamma,snDenom,div_eq_mul_inv]; ring]
  exact h.symm

def snNorm {a b : ℝ} (p : ℝ[X]) : ℝ := ‖p.toContinuousMapOn (Icc a b)‖

def snL (x : Fin (n+2)→Icc a b) (σ : ℝ) : C(Icc a b,ℝ) →L[ℝ] ℝ :=
  ∑ i, (snWeight (fun j=>(x j).val) i*snSign σ i) • ContinuousMap.evalCLM ℝ (x i)

theorem sn_L_eval (x : Fin (n+2)→Icc a b) (σ : ℝ) (f : C(Icc a b,ℝ)) :
    snL x σ f=∑ i,snWeight (fun j=>(x j).val) i*snSign σ i*f (x i) := by
  simp [snL,smul_eq_mul]

theorem sn_L_annihilates (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun j=>(x j).val)) (σ : ℝ)
    (p : ℝ[X]) (hp : p.natDegree≤n) : snL x σ (p.toContinuousMapOn (Icc a b))=0 := by
  rw [sn_L_eval]
  change (∑ i,snWeight _ i*snSign σ i*p.eval (x i).val)=0
  simp only [sn_signed_weight_gamma _ hx σ,mul_assoc,←Finset.mul_sum,sn_gamma_annihilates _ hx.injective p hp,mul_zero]

theorem sn_L_bound (x : Fin (n+2)→Icc a b) (hx : Function.Injective (fun j=>(x j).val)) (σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) (f : C(Icc a b,ℝ)) : |snL x σ f|≤‖f‖ := by
  rw [sn_L_eval]
  calc
    _≤∑ i,|snWeight (fun j=>(x j).val) i*snSign σ i*f (x i)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,snWeight (fun j=>(x j).val) i*‖f‖ := by
      apply Finset.sum_le_sum; intro i _
      rw [abs_mul,abs_mul,abs_of_pos (sn_weight_pos _ hx i),sn_sign_abs σ hσ i,mul_one]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (x i)) (sn_weight_pos _ hx i).le
    _=_ := by rw [←Finset.sum_mul,sn_weight_sum _ hx,one_mul]

def snTest (x : Fin (n+2)→Icc a b) (σ : ℝ) : C(Icc a b,ℝ) where
  toFun t:=max (-1) (min 1 ((Lagrange.interpolate Finset.univ (fun i=>(x i).val) (snSign σ)).eval t.val))
  continuous_toFun := continuous_const.max (continuous_const.min
    ((Lagrange.interpolate Finset.univ (fun i=>(x i).val) (snSign σ)).continuous.comp continuous_subtype_val))

theorem sn_test_at (x : Fin (n+2)→Icc a b) (hx : Function.Injective (fun j=>(x j).val)) (σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) (i : Fin (n+2)) : snTest x σ (x i)=snSign σ i := by
  change max (-1) (min 1 ((Lagrange.interpolate Finset.univ (fun i=>(x i).val) (snSign σ)).eval (x i).val))=_
  rw [Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)]
  have h := abs_le.mp (le_of_eq (sn_sign_abs σ hσ i))
  rw [min_eq_right h.2,max_eq_right h.1]

theorem sn_test_norm_le (x : Fin (n+2)→Icc a b) (σ : ℝ) : ‖snTest x σ‖≤1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  rw [Real.norm_eq_abs,abs_le]
  change -1≤max (-1) (min 1 _) ∧ max (-1) (min 1 _)≤1
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem sn_L_test (x : Fin (n+2)→Icc a b) (hx : Function.Injective (fun j=>(x j).val)) (σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) : snL x σ (snTest x σ)=1 := by
  rw [sn_L_eval]
  simp_rw [sn_test_at x hx σ hσ,mul_assoc,←pow_two,sn_sign_sq σ hσ,mul_one]
  exact sn_weight_sum _ hx

/-- Math Workspace anchor: h-3ec6934fd8b6d30c
交错泛函消灭真正的所有次数≤n多项式，其真实连续线性算子范数严格等于1；对任意连续 f，|L(f)|≤实际最佳误差 E。 -/
theorem sn_L_operator_norm (x : Fin (n+2)→Icc a b) (hx : Function.Injective (fun j=>(x j).val)) (σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) : ‖snL x σ‖=1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    simpa [Real.norm_eq_abs] using sn_L_bound x hx σ hσ f
  · have h: ‖snL x σ (snTest x σ)‖≤‖snL x σ‖*‖snTest x σ‖ := ContinuousLinearMap.le_opNorm _ _
    rw [sn_L_test x hx σ hσ,norm_one] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (sn_test_norm_le x σ) (norm_nonneg (snL x σ))).trans_eq (mul_one _))

theorem sn_best_eq {f : C(Icc a b,ℝ)} {p : ℝ[X]} (hp : IsBestPolynomial n f p) :
    intervalError f p=best_error a b n f := by
  obtain ⟨q,hq,he,hmin⟩:=best_polynomial a b n f
  exact (le_antisymm (hp.2 q hq) (hmin p hp.1)).trans he

theorem sn_L_residual (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun j=>(x j).val)) (σ : ℝ)
    (f : C(Icc a b,ℝ)) (p : ℝ[X]) (hp : p.natDegree≤n) :
    snL x σ (f-p.toContinuousMapOn (Icc a b))=snL x σ f := by
  rw [map_sub,sn_L_annihilates x hx σ p hp,sub_zero]

theorem sn_L_lower (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun j=>(x j).val)) (σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) (f : C(Icc a b,ℝ)) : |snL x σ f|≤best_error a b n f := by
  obtain ⟨p,hp,he,_⟩:=best_polynomial a b n f
  rw [←sn_L_residual x hx σ f p hp,←he]
  exact sn_L_bound x hx.injective σ hσ _

/-- Math Workspace anchor: h-b92f63e85d140ad1
对任意实际低阶候选和真实带号节点余量下界 m（包括原文 m>0），m≤L(f)≤E。 -/
theorem sn_sample_lower (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun j=>(x j).val)) (σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) (f : C(Icc a b,ℝ)) (p : ℝ[X]) (hp : p.natDegree≤n) (m : ℝ)
    (hm : ∀ i,m≤snSign σ i*(f (x i)-p.eval (x i).val)) :
    m≤snL x σ f ∧ snL x σ f≤best_error a b n f := by
  refine ⟨?_,(le_abs_self _).trans (sn_L_lower x hx σ hσ f)⟩
  rw [←sn_L_residual x hx σ f p hp,sn_L_eval]
  calc
    m=∑ i,snWeight (fun j=>(x j).val) i*m := by rw [←Finset.sum_mul,sn_weight_sum _ hx.injective,one_mul]
    _≤_ := by
      apply Finset.sum_le_sum; intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm i) (sn_weight_pos _ hx.injective i).le

def snV (v : Fin (n+2)→ℝ) (σ : ℝ) (d : ℝ[X]) (i : Fin (n+2)) : ℝ := -snSign σ i*d.eval (v i)

def snM (v : Fin (n+2)→ℝ) (σ : ℝ) (d : ℝ[X]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (snV v σ d)

def snFactor (v : Fin (n+2)→ℝ) (i : Fin (n+2)) : ℝ := max 1 ((1-snWeight v i)/snWeight v i)

def snJFactor (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j=>snFactor v (J j))

def snC (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2)) (a b : ℝ) : ℝ :=
  lebesgueConstant (v ∘ J) a b*snJFactor v J

theorem sn_M_ge (v : Fin (n+2)→ℝ) (σ : ℝ) (d : ℝ[X]) (i : Fin (n+2)) :
    snV v σ d i≤ snM v σ d := Finset.le_sup' _ (Finset.mem_univ i)

theorem sn_M_le (v : Fin (n+2)→ℝ) (σ : ℝ) (d : ℝ[X]) (B : ℝ)
    (h : ∀ i,snV v σ d i≤B) : snM v σ d≤B :=
  (Finset.sup'_le_iff _ _).mpr (fun i _=>h i)

theorem sn_weighted_V_zero (v : Fin (n+2)→ℝ) (hv : StrictMono v) (σ : ℝ) (d : ℝ[X])
    (hd : d.natDegree≤n) : ∑ i,snWeight v i*snV v σ d i=0 := by
  have h : (∑ i,snWeight v i*snV v σ d i)= -(∑ i,snWeight v i*snSign σ i*d.eval (v i)) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; simp [snV]; ring
  rw [h]
  simp only [sn_signed_weight_gamma v hv σ,mul_assoc,←Finset.mul_sum,sn_gamma_annihilates v hv.injective d hd,mul_zero,neg_zero]

theorem sn_M_nonneg (v : Fin (n+2)→ℝ) (hv : StrictMono v) (σ : ℝ) (d : ℝ[X]) (hd : d.natDegree≤n) :
    0≤ snM v σ d := by
  calc
    0=∑ i,snWeight v i*snV v σ d i := (sn_weighted_V_zero v hv σ d hd).symm
    _≤∑ i,snWeight v i*snM v σ d := by
      apply Finset.sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_left (sn_M_ge v σ d i) (sn_weight_pos v hv.injective i).le
    _=_ := by rw [←Finset.sum_mul,sn_weight_sum v hv.injective,one_mul]

theorem sn_weight_erase_sum (v : Fin (n+2)→ℝ) (hv : Function.Injective v) (i : Fin (n+2)) :
    ∑ j∈Finset.univ.erase i,snWeight v j=1-snWeight v i := by
  classical
  have h := Finset.sum_erase_add Finset.univ (snWeight v) (Finset.mem_univ i)
  rw [sn_weight_sum v hv] at h
  linarith

theorem sn_V_lower (v : Fin (n+2)→ℝ) (hv : StrictMono v) (σ : ℝ) (d : ℝ[X]) (hd : d.natDegree≤n)
    (i : Fin (n+2)) :
    -((1-snWeight v i)/snWeight v i)*snM v σ d≤snV v σ d i := by
  classical
  have h:=Finset.sum_erase_add Finset.univ (fun j=>snWeight v j*snV v σ d j) (Finset.mem_univ i)
  rw [sn_weighted_V_zero v hv σ d hd] at h
  have hu : (∑ j∈Finset.univ.erase i,snWeight v j*snV v σ d j)≤(1-snWeight v i)*snM v σ d := by
    calc
      _≤∑ j∈Finset.univ.erase i,snWeight v j*snM v σ d := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (sn_M_ge v σ d j) (sn_weight_pos v hv.injective j).le
      _=_ := by rw [←Finset.sum_mul,sn_weight_erase_sum v hv.injective i]
  have hw: 0<snWeight v i := sn_weight_pos v hv.injective i
  apply le_of_mul_le_mul_right _ hw
  calc
    _=-(1-snWeight v i)*snM v σ d := by field_simp [hw.ne']
    _≤snWeight v i*snV v σ d i := by linarith
    _=_ := by ring

theorem sn_node_bound (v : Fin (n+2)→ℝ) (hv : StrictMono v) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (d : ℝ[X]) (hd : d.natDegree≤n) (i : Fin (n+2)) :
    |d.eval (v i)|≤snFactor v i*snM v σ d := by
  have he : |snV v σ d i|=|d.eval (v i)| := by simp [snV,abs_mul,sn_sign_abs σ hσ i]
  rw [←he,abs_le]
  have hm:=sn_M_nonneg v hv σ d hd
  refine ⟨?_,(sn_M_ge v σ d i).trans ?_⟩
  · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)) (by simpa [snFactor,neg_mul] using sn_V_lower v hv σ d hd i)
  · calc
      snM v σ d=1*snM v σ d := (one_mul _).symm
      _≤_ := mul_le_mul_of_nonneg_right (le_max_left _ _) hm

theorem sn_factor_ge (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2)) (j : Fin (n+1)) :
    snFactor v (J j)≤snJFactor v J := by
  exact Finset.le_sup' (fun j=>snFactor v (J j)) (Finset.mem_univ j)

theorem sn_Jfactor_ge_one (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2)) : 1≤snJFactor v J :=
  (le_max_left _ _).trans (sn_factor_ge v J 0)

theorem sn_lebesgue_ge_one (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2))
    (hv : Function.Injective v) (hJ : Function.Injective J) (hab : a≤b) :
    1≤lebesgueConstant (v ∘ J) a b := by
  let τ : Icc a b:=⟨a,le_rfl,hab⟩
  have h : ∑ j : Fin (n+1),(Lagrange.basis Finset.univ (v ∘ J) j).eval τ.val=1 := by
    rw [←eval_finset_sum,Lagrange.sum_basis (hv.comp hJ).injOn Finset.univ_nonempty,eval_one]
  have h1:=Finset.abs_sum_le_sum_abs (fun j : Fin (n+1)=>(Lagrange.basis Finset.univ (v ∘ J) j).eval τ.val) Finset.univ
  rw [h,abs_one] at h1
  exact h1.trans (lebesgue_pointwise (v ∘ J) τ)

theorem sn_C_pos (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2))
    (hv : Function.Injective v) (hJ : Function.Injective J) (hab : a≤b) : 0<snC v J a b :=
  mul_pos ((by norm_num : (0:ℝ)<1).trans_le (sn_lebesgue_ge_one v J hv hJ hab))
    ((by norm_num : (0:ℝ)<1).trans_le (sn_Jfactor_ge_one v J))

theorem sn_poly_interp (v : Fin (n+2)→ℝ) (J : Fin (n+1)→Fin (n+2)) (hv : Function.Injective v)
    (hJ : Function.Injective J) (d : ℝ[X]) (hd : d.natDegree≤n) (t : ℝ) :
    d.eval t=∑ j,d.eval (v (J j))*(Lagrange.basis Finset.univ (v ∘ J) j).eval t := by
  have hcard : d.degree<(Finset.univ : Finset (Fin (n+1))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hd) (by exact_mod_cast Nat.lt_succ_self n)
  have h := Lagrange.eq_interpolate (s:=Finset.univ) (v:=v ∘ J) (hv.comp hJ).injOn hcard
  rw [Lagrange.interpolate_apply] at h
  have he := congrArg (Polynomial.eval t) h
  simpa [eval_finset_sum,eval_mul,eval_C,Function.comp_apply] using he

/-- Math Workspace anchor: h-a5c793fdd287815b
任选 n+1 个互异实际交错节点组成 J，真实 Lebesgue 常数及显式正系数 C_J，任意 d∈P_n 满足 ||d||∞≤C_J M(d)。 -/
theorem sn_reverse_bound (v : Fin (n+2)→ℝ) (hv : StrictMono v) (J : Fin (n+1)→Fin (n+2))
    (hJ : Function.Injective J) (hab : a≤b) (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (d : ℝ[X])
    (hd : d.natDegree≤n) : snNorm (a:=a) (b:=b) d≤snC v J a b*snM v σ d := by
  have hm : 0≤ snM v σ d := sn_M_nonneg v hv σ d hd
  have hC:=sn_C_pos (a:=a) (b:=b) v J hv.injective hJ hab
  apply (ContinuousMap.norm_le _ (mul_nonneg hC.le hm)).mpr
  intro t
  change |d.eval t.val|≤_
  rw [sn_poly_interp v J hv.injective hJ d hd t.val]
  calc
    _≤∑ j,|d.eval (v (J j))*(Lagrange.basis Finset.univ (v ∘ J) j).eval t.val| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ j,(snJFactor v J*snM v σ d)*|(Lagrange.basis Finset.univ (v ∘ J) j).eval t.val| := by
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (sn_node_bound v hv σ hσ d hd (J j)).trans (mul_le_mul_of_nonneg_right (sn_factor_ge v J j) hm)
    _=(snJFactor v J*snM v σ d)*lebesgueFunction (v ∘ J) t := by
      rw [←Finset.mul_sum]; rfl
    _≤(snJFactor v J*snM v σ d)*lebesgueConstant (v ∘ J) a b :=
      mul_le_mul_of_nonneg_left (lebesgue_pointwise (v ∘ J) t)
        (mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (sn_Jfactor_ge_one v J)) hm)
    _=_ := by unfold snC; ring

theorem sn_difference_degree (p q : ℝ[X]) (hp : p.natDegree≤n) (hq : q.natDegree≤n) :
    (p-q).natDegree≤n := (natDegree_sub_le _ _).trans (max_le hp hq)

theorem sn_norm_poly_sub (p q : ℝ[X]) :
    snNorm (a:=a) (b:=b) (p-q)=‖p.toContinuousMapOn (Icc a b)-q.toContinuousMapOn (Icc a b)‖ := by
  unfold snNorm
  congr 1
  ext t
  simp

theorem sn_norm_poly_sub_comm (p q : ℝ[X]) :
    snNorm (a:=a) (b:=b) (p-q)=snNorm (a:=a) (b:=b) (q-p) := by rw [sn_norm_poly_sub,sn_norm_poly_sub,norm_sub_rev]

theorem sn_sample_error_le (x : Fin (n+2)→Icc a b) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (f : C(Icc a b,ℝ)) (p : ℝ[X]) (i : Fin (n+2)) :
    snSign σ i*(f (x i)-p.eval (x i).val)≤ intervalError f p := by
  have h := ContinuousMap.norm_coe_le_norm (f-p.toContinuousMapOn (Icc a b)) (x i)
  change |f (x i)-p.eval (x i).val|≤ intervalError f p at h
  calc
    _≤|snSign σ i*(f (x i)-p.eval (x i).val)| := le_abs_self _
    _=_ := by rw [abs_mul,sn_sign_abs σ hσ i,one_mul]
    _≤_ := h

theorem sn_strong_unicity (hab : a<b) (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (J : Fin (n+1)→Fin (n+2)) (hJ : Function.Injective J) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (f : C(Icc a b,ℝ)) (pstar p : ℝ[X]) (hpstar : IsBestPolynomial n f pstar) (hp : p.natDegree≤n)
    (he : ∀ i,snSign σ i*(f (x i)-pstar.eval (x i).val)=best_error a b n f) :
    best_error a b n f+(snC (fun i=>(x i).val) J a b)⁻¹*snNorm (a:=a) (b:=b) (p-pstar)≤ intervalError f p := by
  let v:=fun i=>(x i).val
  let d:=p-pstar
  have h := sn_reverse_bound v hx J hJ hab.le σ hσ d (sn_difference_degree p pstar hp hpstar.1)
  have hC := sn_C_pos (a:=a) (b:=b) v J hx.injective hJ hab.le
  have hm : snM v σ d≤ intervalError f p-best_error a b n f := by
    apply sn_M_le
    intro i
    have hh := sn_sample_error_le x σ hσ f p i
    dsimp [snV,d,v]
    rw [eval_sub]
    linarith [he i]
  have hdiv : snNorm (a:=a) (b:=b) d/(snC v J a b)≤ snM v σ d := (div_le_iff₀ hC).mpr (by rwa [mul_comm])
  rw [div_eq_mul_inv,mul_comm] at hdiv
  change best_error a b n f+(snC v J a b)⁻¹*snNorm (a:=a) (b:=b) d≤_
  linarith

theorem sn_posterior (hab : a<b) (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (J : Fin (n+1)→Fin (n+2)) (hJ : Function.Injective J) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (f : C(Icc a b,ℝ)) (pstar p : ℝ[X]) (hpstar : IsBestPolynomial n f pstar) (hp : p.natDegree≤n)
    (m U : ℝ) (hm : ∀ i,m≤snSign σ i*(f (x i)-p.eval (x i).val)) (hU : intervalError f p≤U) :
    m≤snL x σ f ∧ snL x σ f≤best_error a b n f ∧ best_error a b n f≤U ∧
    snNorm (a:=a) (b:=b) (p-pstar)≤snC (fun i=>(x i).val) J a b*(U-m) := by
  have hL:=sn_sample_lower x hx σ hσ f p hp m hm
  have hE : best_error a b n f≤U := by
    rw [←sn_best_eq hpstar]; exact (hpstar.2 p hp).trans hU
  refine ⟨hL.1,hL.2,hE,?_⟩
  rw [sn_norm_poly_sub_comm]
  let v:=fun i=>(x i).val
  let d:=pstar-p
  have h := sn_reverse_bound v hx J hJ hab.le σ hσ d (sn_difference_degree pstar p hpstar.1 hp)
  have hM : snM v σ d≤U-m := by
    apply sn_M_le
    intro i
    have hh:=sn_sample_error_le x σ hσ f pstar i
    rw [sn_best_eq hpstar] at hh
    dsimp [snV,d,v]
    rw [eval_sub]
    linarith [hm i]
  exact h.trans (mul_le_mul_of_nonneg_left hM (sn_C_pos v J hx.injective hJ hab.le).le)

def snMin (x : Fin (n+2)→Icc a b) (σ : ℝ) (f : C(Icc a b,ℝ)) (p : ℝ[X]) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i=>snSign σ i*(f (x i)-p.eval (x i).val))

theorem sn_Min_le (x : Fin (n+2)→Icc a b) (σ : ℝ) (f : C(Icc a b,ℝ)) (p : ℝ[X]) (i : Fin (n+2)) :
    snMin x σ f p≤snSign σ i*(f (x i)-p.eval (x i).val) :=
  Finset.inf'_le (fun j=>snSign σ j*(f (x j)-p.eval (x j).val)) (Finset.mem_univ i)

/-- Math Workspace anchor: h-11c1f063a1e93ad3
一般真实最佳多项式等幅交错推出强唯一不等式 E+C_J⁻¹||p−p*||≤实际误差；任意可核实整区间 U、实际节点最小带号余量 m 推出 m≤L(f)≤E≤U 和 ||p−p*||≤C_J(U−m)。 -/
theorem sn_posterior_min (hab : a<b) (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (J : Fin (n+1)→Fin (n+2)) (hJ : Function.Injective J) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (f : C(Icc a b,ℝ)) (pstar p : ℝ[X]) (hpstar : IsBestPolynomial n f pstar) (hp : p.natDegree≤n)
    (U : ℝ) (hU : intervalError f p≤U) :
    snMin x σ f p≤snL x σ f ∧ snL x σ f≤best_error a b n f ∧ best_error a b n f≤U ∧
      snNorm (a:=a) (b:=b) (p-pstar)≤snC (fun i=>(x i).val) J a b*(U-snMin x σ f p) :=
  sn_posterior hab x hx J hJ σ hσ f pstar p hpstar hp (snMin x σ f p) U (sn_Min_le x σ f p) hU

def snStrong (n : ℕ) (f : C(Icc a b,ℝ)) (pstar : ℝ[X]) (c : ℝ) : Prop :=
  ∀ p : ℝ[X], p.natDegree≤n→best_error a b n f+c*snNorm (a:=a) (b:=b) (p-pstar)≤ intervalError f p

theorem sn_exact_target_strong (f : C(Icc a b,ℝ)) (pstar : ℝ[X]) (hpstar : IsBestPolynomial n f pstar)
    (hE : best_error a b n f=0) : snStrong n f pstar 1 := by
  have hf : f=pstar.toContinuousMapOn (Icc a b) := by
    have h:=sn_best_eq hpstar
    rw [hE] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp h)
  intro p _
  rw [hE,zero_add,one_mul,sn_norm_poly_sub,intervalError,hf,norm_sub_rev]

/-- Math Workspace anchor: h-6f096e8ac099a1d8
对任意非退化实区间及任意连续目标 f 的真实最优多项式，存在严格正的强唯一常数；E=0 时可取1。 -/
theorem sn_strong_exists (hab : a<b) (n : ℕ) (f : C(Icc a b,ℝ)) (pstar : ℝ[X])
    (hpstar : IsBestPolynomial n f pstar) : ∃ c>0,snStrong n f pstar c := by
  by_cases hE:best_error a b n f=0
  · exact ⟨1,by norm_num,sn_exact_target_strong f pstar hpstar hE⟩
  have hn : ∀ q : ℝ[X],q.natDegree≤n→f≠q.toContinuousMapOn (Icc a b) := by
    intro q hq he
    have hh:=hpstar.2 q hq
    rw [sn_best_eq hpstar,intervalError,he,sub_self,norm_zero] at hh
    rw [←he] at hh
    exact hE (le_antisymm hh (best_error_bounds a b n f).1)
  obtain ⟨_,x,hx,σ,hσ,he⟩:=((best_polynomial_alternation hab n f).2 hn pstar hpstar.1).mp hpstar
  let J : Fin (n+1)→Fin (n+2) := Fin.castSucc
  have hJ : Function.Injective J := Fin.castSucc_injective _
  refine ⟨(snC (fun i=>(x i).val) J a b)⁻¹,inv_pos.mpr (sn_C_pos (fun i=>(x i).val) J hx.injective hJ hab.le),?_⟩
  intro p hp
  apply sn_strong_unicity hab x hx J hJ σ hσ f pstar p hpstar hp
  intro i
  have hh:=he i
  change f (x i)-pstar.eval (x i).val=snSign σ i*intervalError f pstar at hh
  rw [hh,←mul_assoc,←pow_two,sn_sign_sq σ hσ i,one_mul,sn_best_eq hpstar]

/-- Math Workspace anchor: h-54b61388dfdecb63
对任意真实连续 f,g，给定 f 的任意严格正强唯一常数 c，真实最佳解改变范数≤2c⁻¹||g−f||。 -/
theorem sn_sensitivity (f g : C(Icc a b,ℝ)) (pstar qstar : ℝ[X])
    (hpstar : IsBestPolynomial n f pstar) (hqstar : IsBestPolynomial n g qstar) (c : ℝ) (hc : 0<c)
    (hs : snStrong n f pstar c) :
    snNorm (a:=a) (b:=b) (qstar-pstar)≤2*c⁻¹*‖g-f‖ := by
  have h := hs qstar hqstar.1
  have htri : intervalError f qstar≤‖f-g‖+intervalError g qstar := by
    unfold intervalError
    rw [show f-qstar.toContinuousMapOn (Icc a b)=f-g+(g-qstar.toContinuousMapOn (Icc a b)) by abel]
    exact norm_add_le _ _
  have h2 : intervalError g qstar≤‖g-f‖+intervalError f pstar := by
    refine (hqstar.2 pstar hpstar.1).trans ?_
    unfold intervalError
    rw [show g-pstar.toContinuousMapOn (Icc a b)=g-f+(f-pstar.toContinuousMapOn (Icc a b)) by abel]
    exact norm_add_le _ _
  rw [sn_best_eq hpstar] at h2
  rw [norm_sub_rev f g] at htri
  have he : c*snNorm (a:=a) (b:=b) (qstar-pstar)≤2*‖g-f‖ := by linarith
  apply le_of_mul_le_mul_left _ hc
  rw [show c*(2*c⁻¹*‖g-f‖)=2*‖g-f‖ by field_simp]
  linarith

theorem sn_poly_add_map (p q : ℝ[X]) :
    (p+q).toContinuousMapOn (Icc a b)=p.toContinuousMapOn (Icc a b)+q.toContinuousMapOn (Icc a b) := by ext t; simp

theorem sn_poly_sub_map (p q : ℝ[X]) :
    (p-q).toContinuousMapOn (Icc a b)=p.toContinuousMapOn (Icc a b)-q.toContinuousMapOn (Icc a b) := by ext t; simp

theorem sn_translation_best (f : C(Icc a b,ℝ)) (p q : ℝ[X]) (hp : IsBestPolynomial n f p)
    (hq : q.natDegree≤n) : IsBestPolynomial n (f+q.toContinuousMapOn (Icc a b)) (p+q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq),?_⟩
  intro r hr
  have h:=hp.2 (r-q) (sn_difference_degree r q hr hq)
  unfold intervalError at h ⊢
  rw [sn_poly_add_map,sn_poly_sub_map] at *
  convert h using 1 <;> congr 1 <;> abel

theorem sn_translation_error (f : C(Icc a b,ℝ)) (p q : ℝ[X]) (hp : IsBestPolynomial n f p)
    (hq : q.natDegree≤n) : best_error a b n (f+q.toContinuousMapOn (Icc a b))=best_error a b n f := by
  rw [←sn_best_eq (sn_translation_best f p q hp hq),←sn_best_eq hp]
  unfold intervalError
  rw [sn_poly_add_map]
  congr 1
  abel

theorem sn_translation_unique (hab : a<b) (f : C(Icc a b,ℝ)) (p q r : ℝ[X]) (hp : IsBestPolynomial n f p)
    (hq : q.natDegree≤n) (hr : IsBestPolynomial n (f+q.toContinuousMapOn (Icc a b)) r) : r=p+q := by
  obtain ⟨z,hz,hunique⟩:=(best_polynomial_alternation hab n (f+q.toContinuousMapOn (Icc a b))).1
  exact (hunique r hr).trans (hunique (p+q) (sn_translation_best f p q hp hq)).symm

theorem sn_norm_nonzero (hab : a<b) (p : ℝ[X]) (hp : p≠0) : 0<snNorm (a:=a) (b:=b) p := by
  apply norm_pos_iff.mpr
  intro h
  have he : ∀ x∈Icc a b,p.eval x=0 := by
    intro x hx
    have hh:=congrArg (fun f : C(Icc a b,ℝ)=>f ⟨x,hx⟩) h
    exact hh
  exact hp (eq_zero_of_infinite_isRoot p ((Set.Icc_infinite hab).mono he))

/-- Math Workspace anchor: h-5a4136f1fb52347b
任意实际 q∈P_n，真实目标 f+q 的最佳误差不变，唯一最佳多项式 p*+q，若 q≠0 则实际距离等于非零目标改变量；任一普遍 Lipschitz 常数≥1。 -/
theorem sn_translation_lipschitz_lower (hab : a<b) (f : C(Icc a b,ℝ)) (p q r : ℝ[X])
    (hp : IsBestPolynomial n f p) (hq : q.natDegree≤n) (hqne : q≠0)
    (hr : IsBestPolynomial n (f+q.toContinuousMapOn (Icc a b)) r) (K : ℝ)
    (hK : snNorm (a:=a) (b:=b) (r-p)≤K*‖(f+q.toContinuousMapOn (Icc a b))-f‖) : 1≤K := by
  rw [sn_translation_unique hab f p q r hp hq hr,
    show p+q-p=q by abel,show f+q.toContinuousMapOn (Icc a b)-f=q.toContinuousMapOn (Icc a b) by abel] at hK
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hK) (sn_norm_nonzero hab q hqne)

def snThree (i : Fin 3) : ℝ := (i.val:ℝ)-1

theorem sn_three_mono : StrictMono snThree := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [snThree] at *

def snThreeNodes (i : Fin 3) : Icc (-1:ℝ) 1 :=
  ⟨snThree i,by fin_cases i <;> norm_num [snThree]⟩

theorem sn_three_gamma :
    snGamma snThree 0=1/2 ∧ snGamma snThree 1= -1 ∧ snGamma snThree 2=1/2 := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0={1,2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1={0,2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2={0,1} := by decide
  simp only [snGamma,snDenom,he0,he1,he2]
  rw [Finset.prod_pair (by decide : (1:Fin 3)≠2),Finset.prod_pair (by decide : (0:Fin 3)≠2),Finset.prod_pair (by decide : (0:Fin 3)≠1)]
  norm_num [snThree]

theorem sn_three_weights :
    snWeight snThree 0=1/4 ∧ snWeight snThree 1=1/2 ∧ snWeight snThree 2=1/4 := by
  have h:=sn_three_gamma
  unfold snWeight snTotal
  rw [Fin.sum_univ_three,h.1,h.2.1,h.2.2]
  norm_num

theorem sn_three_L (f : C(Icc (-1:ℝ) 1,ℝ)) :
    snL snThreeNodes 1 f=(f (snThreeNodes 0)-2*f (snThreeNodes 1)+f (snThreeNodes 2))/4 := by
  rw [sn_L_eval,Fin.sum_univ_three]
  change snWeight snThree 0*snSign 1 0*f (snThreeNodes 0)+snWeight snThree 1*snSign 1 1*f (snThreeNodes 1)+snWeight snThree 2*snSign 1 2*f (snThreeNodes 2)=_
  have h:=sn_three_weights
  rw [h.1,h.2.1,h.2.2]
  norm_num [snSign]
  ring

def snSquare : C(Icc (-1:ℝ) 1,ℝ) := ((X:ℝ[X])^2).toContinuousMapOn (Icc (-1:ℝ) 1)

def snHalf : ℝ[X] := C (1/2)

theorem sn_square_L : snL snThreeNodes 1 snSquare=1/2 := by
  rw [sn_three_L]
  norm_num [snSquare,snThreeNodes,snThree]

theorem sn_square_half_norm : intervalError snSquare snHalf=1/2 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ)≤1/2)).mpr
    intro t
    rw [Real.norm_eq_abs]
    simp only [ContinuousMap.sub_apply,snSquare,snHalf,Polynomial.toContinuousMapOn_apply,toContinuousMap_apply,eval_pow,eval_X,eval_C]
    have h := t.property
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg t.val],by nlinarith [mul_nonneg (show 0≤1-t.val by linarith [h.2]) (show 0≤1+t.val by linarith [h.1])]⟩
  · let t : Icc (-1:ℝ) 1 := ⟨1,by norm_num,le_rfl⟩
    have h := ContinuousMap.norm_coe_le_norm (snSquare-snHalf.toContinuousMapOn (Icc (-1:ℝ) 1)) t
    change |snSquare t-snHalf.eval t.val|≤ intervalError snSquare snHalf at h
    simp only [snSquare,snHalf,Polynomial.toContinuousMapOn_apply,toContinuousMap_apply,eval_pow,eval_X,eval_C,t] at h
    norm_num at h
    exact h

theorem sn_square_best_error : best_error (-1) 1 1 snSquare=1/2 := by
  have h:=sn_L_lower snThreeNodes sn_three_mono 1 (Or.inl rfl) snSquare
  rw [sn_square_L,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at h
  refine le_antisymm ?_ h
  obtain ⟨p,hp,he,hmin⟩:=best_polynomial (-1) 1 1 snSquare
  rw [←he,←sn_square_half_norm]
  exact hmin snHalf (by simp [snHalf])

/-- Math Workspace anchor: h-1c788719d3ddf090
[-1,1] 的真实节点−1,0,1，原始带号权1/2,−1,1/2，归一化权1/4,1/2,1/4，完整连续泛函 L(f)=(f(-1)−2f(0)+f(1))/4。x²真实最佳一次逼近误差1/2，常数1/2取到，节点带号误差1/2。 -/
theorem sn_square_best : IsBestPolynomial 1 snSquare snHalf := by
  refine ⟨by simp [snHalf],?_⟩
  intro q hq
  obtain ⟨p,hp,he,hmin⟩:=best_polynomial (-1) 1 1 snSquare
  rw [sn_square_half_norm,←sn_square_best_error,←he]
  exact hmin q hq

theorem sn_square_alt_samples (i : Fin 3) :
    snSign 1 i*(snSquare (snThreeNodes i)-snHalf.eval (snThreeNodes i).val)=1/2 := by
  fin_cases i <;> norm_num [snSign,snSquare,snHalf,snThreeNodes,snThree]

def snLinear (A B : ℝ) : ℝ[X] := C A+C B*X

theorem sn_linear_eval (A B x : ℝ) : (snLinear A B).eval x=A+B*x := by simp [snLinear]

theorem sn_linear_degree (A B : ℝ) : (snLinear A B).natDegree≤1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem sn_linear_rep (p : ℝ[X]) (hp : p.natDegree≤1) : p=snLinear (p.coeff 0) (p.coeff 1) := by
  apply Polynomial.ext
  intro j
  rcases j with _|j
  · simp [snLinear,coeff_add]
  rcases j with _|j
  · simp [snLinear,coeff_add]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [snLinear,coeff_add]

theorem sn_linear_norm (A B : ℝ) : snNorm (a:=(-1)) (b:=1) (snLinear A B)=|A|+|B| := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
    intro t
    change |(snLinear A B).eval t.val|≤_
    rw [sn_linear_eval]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht : |t.val|≤1 := abs_le.mpr t.property
    nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg B)]
  · let t1 : Icc (-1:ℝ) 1:=⟨1,by norm_num,le_rfl⟩
    let t0 : Icc (-1:ℝ) 1:=⟨-1,le_rfl,by norm_num⟩
    have h1:=ContinuousMap.norm_coe_le_norm ((snLinear A B).toContinuousMapOn (Icc (-1:ℝ) 1)) t1
    have h0:=ContinuousMap.norm_coe_le_norm ((snLinear A B).toContinuousMapOn (Icc (-1:ℝ) 1)) t0
    change |(snLinear A B).eval 1|≤snNorm (a:=(-1)) (b:=1) (snLinear A B) at h1
    change |(snLinear A B).eval (-1)|≤snNorm (a:=(-1)) (b:=1) (snLinear A B) at h0
    rw [sn_linear_eval,mul_one] at h1
    rw [sn_linear_eval,mul_neg_one] at h0
    by_cases ha : 0≤A <;> by_cases hb : 0≤B
    · rw [abs_of_nonneg ha,abs_of_nonneg hb]
      exact (le_abs_self _).trans h1
    · rw [abs_of_nonneg ha,abs_of_neg (lt_of_not_ge hb)]
      exact (le_abs_self _).trans h0
    · rw [abs_of_neg (lt_of_not_ge ha),abs_of_nonneg hb]
      rw [abs_of_neg (by linarith : A+ -B<0)] at h0
      linarith
    · rw [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge hb)]
      rw [abs_of_neg (by linarith : A+B<0)] at h1
      linarith

theorem sn_linear_M (A B : ℝ) : snM snThree 1 (snLinear A B)=max A (|B|-A) := by
  have h0 : snV snThree 1 (snLinear A B) 0= B-A := by norm_num [snV,snThree,snSign,sn_linear_eval]; ring
  have h1 : snV snThree 1 (snLinear A B) 1=A := by norm_num [snV,snThree,snSign,sn_linear_eval]
  have h2 : snV snThree 1 (snLinear A B) 2= -B-A := by norm_num [snV,snThree,snSign,sn_linear_eval]; ring
  apply le_antisymm
  · apply sn_M_le
    intro i
    fin_cases i
    · change snV snThree 1 (snLinear A B) 0≤_
      rw [h0]; exact (sub_le_sub_right (le_abs_self B) A).trans (le_max_right _ _)
    · change snV snThree 1 (snLinear A B) 1≤_
      rw [h1]; exact le_max_left _ _
    · change snV snThree 1 (snLinear A B) 2≤_
      rw [h2]; exact (sub_le_sub_right (by linarith [neg_abs_le B] : -B≤|B|) A).trans (le_max_right _ _)
  · apply max_le
    · have hh:=sn_M_ge snThree 1 (snLinear A B) 1
      rw [h1] at hh; exact hh
    · by_cases hb:0≤B
      · rw [abs_of_nonneg hb]
        exact h0 ▸ sn_M_ge snThree 1 (snLinear A B) 0
      · rw [abs_of_neg (lt_of_not_ge hb)]
        exact h2 ▸ sn_M_ge snThree 1 (snLinear A B) 2

theorem sn_linear_M_lower (A B : ℝ) : (|A|+|B|)/3≤snM snThree 1 (snLinear A B) := by
  rw [sn_linear_M]
  by_cases ha:0≤A
  · rw [abs_of_nonneg ha]
    by_cases h:|B|≤2*A
    · have hh : (A+|B|)/3≤A := by linarith
      exact hh.trans (le_max_left _ _)
    · have hh : (A+|B|)/3≤|B|-A := by linarith
      exact hh.trans (le_max_right _ _)
  · rw [abs_of_neg (lt_of_not_ge ha)]
    have hh : (-A+|B|)/3≤|B|-A := by linarith [abs_nonneg B]
    exact hh.trans (le_max_right _ _)

theorem sn_square_strong_third : snStrong 1 snSquare snHalf (1/3) := by
  intro p hp
  let d:=p-snHalf
  have hd:=sn_difference_degree p snHalf hp (by simp [snHalf])
  have hm : snM snThree 1 d≤ intervalError snSquare p-1/2 := by
    apply sn_M_le
    intro i
    have h:=sn_sample_error_le snThreeNodes 1 (Or.inl rfl) snSquare p i
    have hh:=sn_square_alt_samples i
    change snV snThree 1 d i≤_
    dsimp [snV,d]
    rw [eval_sub]
    change snSign 1 i*(snSquare (snThreeNodes i)-snHalf.eval (snThree i))=1/2 at hh
    change snSign 1 i*(snSquare (snThreeNodes i)-p.eval (snThree i))≤_ at h
    linarith
  have he := sn_linear_rep d hd
  have hlo:=sn_linear_M_lower (d.coeff 0) (d.coeff 1)
  rw [←sn_linear_norm,←he] at hlo
  rw [sn_square_best_error]
  change 1/2+(1/3)*snNorm (a:=(-1)) (b:=1) d≤_
  linarith

def snSharpD (t : ℝ) : ℝ[X] := snLinear (t/2) t

theorem sn_sharp_residual (t : ℝ) (ht : 0<t) (ht2 : t≤2) :
    intervalError snSquare (snHalf+snSharpD t)=1/2+t/2+t^2/4 := by
  have hpos : 0≤1/2+t/2+t^2/4 := by positivity
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ hpos).mpr; intro x
    rw [Real.norm_eq_abs]
    simp only [ContinuousMap.sub_apply,snSquare,snHalf,Polynomial.toContinuousMapOn_apply,toContinuousMap_apply,eval_pow,eval_X,eval_add,eval_C]
    rw [snSharpD,sn_linear_eval,abs_le]
    have hh:=x.property
    constructor
    · nlinarith [sq_nonneg (x.val-t/2)]
    · have hsq : (x.val-t/2)^2≤(1+t/2)^2 := by
        apply sq_le_sq'
        · linarith [hh.1]
        · linarith [hh.2]
      nlinarith [sq_nonneg t]
  · let x : Icc (-1:ℝ) 1 := ⟨t/2,by linarith,by linarith⟩
    have h:=ContinuousMap.norm_coe_le_norm (snSquare-(snHalf+snSharpD t).toContinuousMapOn (Icc (-1:ℝ) 1)) x
    change |snSquare x-(snHalf+snSharpD t).eval x.val|≤ intervalError snSquare (snHalf+snSharpD t) at h
    simp only [snSquare,snHalf,Polynomial.toContinuousMapOn_apply,toContinuousMap_apply,eval_pow,eval_X,eval_add,eval_C,x] at h
    rw [snSharpD,sn_linear_eval,show (t/2)^2-(1/2+(t/2+t*(t/2)))= -(1/2+t/2+t^2/4) by ring,abs_neg,abs_of_nonneg hpos] at h
    exact h

theorem sn_sharp_ratio (t : ℝ) (ht : 0<t) (ht2 : t≤2) :
    (intervalError snSquare (snHalf+snSharpD t)-1/2)/snNorm (a:=(-1)) (b:=1) (snSharpD t)=1/3+t/6 := by
  rw [sn_sharp_residual t ht ht2,snSharpD,sn_linear_norm,abs_of_nonneg ht.le,abs_of_nonneg (by positivity : 0≤t/2)]
  field_simp [ht.ne']
  ring

theorem sn_sharp_ratio_limit :
    Tendsto (fun t:ℝ=>(intervalError snSquare (snHalf+snSharpD t)-1/2)/snNorm (a:=(-1)) (b:=1) (snSharpD t))
      (𝓝[>] 0) (𝓝 (1/3)) := by
  have h : Tendsto (fun t:ℝ=>1/3+t/6) (𝓝[>] 0) (𝓝 (1/3)) := by
    have hc : Continuous (fun t:ℝ=>1/3+t/6) := by fun_prop
    have hh := hc.continuousWithinAt (s:=Ioi 0) (x:=0)
    unfold ContinuousWithinAt at hh
    simpa using hh
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<2 by norm_num))] with t ht ht2
  exact (sn_sharp_ratio t ht ht2.le).symm

/-- Math Workspace anchor: h-00ede1e8157878ca
任意实际 d=A+Bx，真实一致范数=|A|+|B|，M=max(A,|B|−A)，一般强唯一最佳常数恰1/3。正 t≤2 的真实锐性族 d=t(1/2+x)，误差=(1/2+t/2+t²/4)，比值=1/3+t/6、真实右极限1/3，排除一切更大常数。 -/
theorem sn_sharp_third_optimal (c : ℝ) (hs : snStrong 1 snSquare snHalf c) : c≤1/3 := by
  by_contra! hc
  let t:=min 1 (3*(c-1/3))
  have ht : 0<t := lt_min (by norm_num) (by linarith)
  have ht2 : t≤2 := (min_le_left _ _).trans (by norm_num)
  have hdeg : (snHalf+snSharpD t).natDegree≤1 := (natDegree_add_le _ _).trans (max_le (by simp [snHalf]) (sn_linear_degree _ _))
  have h:=hs (snHalf+snSharpD t) hdeg
  rw [sn_square_best_error,show snHalf+snSharpD t-snHalf=snSharpD t by abel,sn_sharp_residual t ht ht2,snSharpD,sn_linear_norm,
    abs_of_nonneg ht.le,abs_of_nonneg (by positivity : 0≤t/2)] at h
  have hb : c≤1/3+t/6 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<t)
    nlinarith
  have hle : t≤3*(c-1/3) := min_le_right _ _
  linarith

def snEndpoints (i : Fin 2) : Fin 3 := if i=0 then 0 else 2

theorem sn_endpoints_inj : Function.Injective snEndpoints := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [snEndpoints] at * <;> contradiction

theorem sn_endpoints_basis (x : ℝ) :
    (Lagrange.basis Finset.univ (snThree ∘ snEndpoints) 0).eval x=(1-x)/2 ∧
    (Lagrange.basis Finset.univ (snThree ∘ snEndpoints) 1).eval x=(1+x)/2 := by
  have hU : (Finset.univ : Finset (Fin 2))={0,1} := by decide
  rw [hU,Lagrange.basis_pair_left (by decide : (0:Fin 2)≠1),Lagrange.basis_pair_right (by decide : (0:Fin 2)≠1)]
  norm_num [Lagrange.basisDivisor,Function.comp_apply,snThree,snEndpoints]
  constructor <;> ring

theorem sn_endpoints_lebesgue : lebesgueConstant (snThree ∘ snEndpoints) (-1) 1=1 := by
  apply le_antisymm _ (sn_lebesgue_ge_one snThree snEndpoints sn_three_mono.injective sn_endpoints_inj (by norm_num))
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ)≤1)).mpr
  intro x
  change |(∑ j : Fin 2, |(Lagrange.basis Finset.univ (snThree ∘ snEndpoints) j).eval x.val|)| ≤ 1
  rw [Fin.sum_univ_two,(sn_endpoints_basis x.val).1,(sn_endpoints_basis x.val).2,
    abs_of_nonneg (by linarith [x.property.2] : 0≤(1-x.val)/2),
    abs_of_nonneg (by linarith [x.property.1] : 0≤(1+x.val)/2)]
  rw [show (1-x.val)/2+(1+x.val)/2=1 by ring,abs_one]

theorem sn_endpoints_factor : snJFactor snThree snEndpoints=3 := by
  have hh:=sn_three_weights
  apply Finset.sup'_eq_of_forall
  intro i _
  fin_cases i <;> norm_num [snFactor,snEndpoints,hh.1,hh.2.2]

theorem sn_endpoints_C : snC snThree snEndpoints (-1) 1=3 := by
  rw [snC,sn_endpoints_lebesgue,sn_endpoints_factor,one_mul]

def snCandidate : ℝ[X] := snLinear (51/100) (1/50)

theorem sn_candidate_samples :
    snSign 1 (0:Fin 3)*(snSquare (snThreeNodes 0)-snCandidate.eval (snThreeNodes 0).val)=51/100 ∧
    snSign 1 (1:Fin 3)*(snSquare (snThreeNodes 1)-snCandidate.eval (snThreeNodes 1).val)=51/100 ∧
    snSign 1 (2:Fin 3)*(snSquare (snThreeNodes 2)-snCandidate.eval (snThreeNodes 2).val)=47/100 := by
  norm_num [snSign,snSquare,snThreeNodes,snThree,snCandidate,sn_linear_eval]

theorem sn_candidate_min : snMin snThreeNodes 1 snSquare snCandidate=47/100 := by
  have h:=sn_candidate_samples
  apply le_antisymm
  · exact (sn_Min_le snThreeNodes 1 snSquare snCandidate 2).trans_eq h.2.2
  · apply Finset.le_inf'
    intro i _
    fin_cases i
    · change (47/100:ℝ)≤snSign 1 (0:Fin 3)*(snSquare (snThreeNodes 0)-snCandidate.eval (snThreeNodes 0).val)
      rw [h.1]; norm_num
    · change (47/100:ℝ)≤snSign 1 (1:Fin 3)*(snSquare (snThreeNodes 1)-snCandidate.eval (snThreeNodes 1).val)
      rw [h.2.1]; norm_num
    · change (47/100:ℝ)≤snSign 1 (2:Fin 3)*(snSquare (snThreeNodes 2)-snCandidate.eval (snThreeNodes 2).val)
      rw [h.2.2]

theorem sn_candidate_shift : snCandidate=snHalf+snSharpD (1/50) := by
  apply Polynomial.funext; intro x
  simp [snCandidate,snHalf,snSharpD,sn_linear_eval]; ring

theorem sn_candidate_upper : intervalError snSquare snCandidate=5101/10000 := by
  rw [sn_candidate_shift,sn_sharp_residual (1/50) (by norm_num) (by norm_num)]
  norm_num

theorem sn_candidate_distance : snNorm (a:=(-1)) (b:=1) (snCandidate-snHalf)=3/100 := by
  rw [sn_candidate_shift,show snHalf+snSharpD (1/50)-snHalf=snSharpD (1/50) by abel,snSharpD,sn_linear_norm]
  norm_num

/-- Math Workspace anchor: h-1278c2140342fa77
真实候选0.51+0.02x，带号余量0.51,0.51,0.47，m=0.47，真实整区间误差U=0.5101；两端点插值 Λ_J=1、C_J=3，距离证书≤0.1203，实际距离0.03，额外 L(f)=0.5 已由29.1证。 -/
theorem sn_candidate_certificate :
    snNorm (a:=(-1)) (b:=1) (snCandidate-snHalf)≤1203/10000 := by
  have hf := sn_posterior_min (a:=(-1)) (b:=1) (n:=1) (by norm_num) snThreeNodes sn_three_mono snEndpoints sn_endpoints_inj
    1 (Or.inl rfl) snSquare snHalf snCandidate sn_square_best (sn_linear_degree _ _) (5101/10000)
    (by rw [sn_candidate_upper])
  have h:=hf.2.2.2
  change snNorm (a:=(-1)) (b:=1) (snCandidate-snHalf)≤
    snC snThree snEndpoints (-1) 1*(5101/10000-snMin snThreeNodes 1 snSquare snCandidate) at h
  rw [sn_endpoints_C,sn_candidate_min] at h
  norm_num at h
  exact h

def snExtAngle (n : ℕ) (i : Fin (n+2)) : ℝ := (i.val:ℝ)*Real.pi/(n+1:ℝ)
def snExt (n : ℕ) (i : Fin (n+2)) : ℝ := Real.cos (snExtAngle n i)

theorem sn_ext_angle_bounds (n : ℕ) (i : Fin (n+2)) : snExtAngle n i∈Icc 0 Real.pi := by
  have hi : (i.val:ℝ)≤(n+1:ℝ) := by exact_mod_cast (show i.val≤n+1 by omega)
  refine ⟨by unfold snExtAngle; positivity,?_⟩
  unfold snExtAngle
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [Real.pi_pos]

theorem sn_ext_inj (n : ℕ) : Function.Injective (snExt n) := by
  intro i j h
  have he := Real.strictAntiOn_cos.injOn (sn_ext_angle_bounds n i) (sn_ext_angle_bounds n j) h
  unfold snExtAngle at he
  have hh:(i.val:ℝ)=(j.val:ℝ) := by field_simp at he; nlinarith [Real.pi_pos]
  exact Fin.ext (by exact_mod_cast hh)

theorem sn_ext_phase (n : ℕ) (i : Fin (n+2)) :
    (n+1:ℝ)*snExtAngle n i=(i.val:ℝ)*Real.pi := by
  unfold snExtAngle; field_simp

theorem sn_ext_zero (n : ℕ) : snExt n 0=1 := by simp [snExt,snExtAngle]
theorem sn_ext_last (n : ℕ) : snExt n (Fin.last (n+1))= -1 := by
  have h : snExtAngle n (Fin.last (n+1))=Real.pi := by
    unfold snExtAngle
    push_cast
    field_simp
  rw [snExt,h,Real.cos_pi]

theorem sn_ext_sin_pos (n : ℕ) (i : Fin (n+2)) (hi : i≠0) (hl : i≠Fin.last (n+1)) :
    0<Real.sin (snExtAngle n i) := by
  have hi' : 0 < i.val := by
    have hne : i.val≠0 := fun h=>hi (Fin.ext h)
    omega
  have hl' : i.val<n+1 := by
    have hne : i.val≠n+1 := fun h=>hl (Fin.ext h)
    omega
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold snExtAngle
    have hv : (0:ℝ) < i.val := by exact_mod_cast hi'
    positivity
  · unfold snExtAngle
    have hv : (i.val:ℝ)<(n+1:ℝ) := by exact_mod_cast hl'
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]

def snExtW (n : ℕ) : ℝ[X] := (X^2-1)*Polynomial.Chebyshev.U ℝ (n:ℤ)

theorem sn_ext_W_zero (n : ℕ) (i : Fin (n+2)) : (snExtW n).eval (snExt n i)=0 := by
  by_cases hi:i=0
  · subst i; simp [snExtW,sn_ext_zero]
  by_cases hl:i=Fin.last (n+1)
  · subst i; simp [snExtW,sn_ext_last]
  have hs := sn_ext_sin_pos n i hi hl
  have h := Polynomial.Chebyshev.U_real_cos (θ:=snExtAngle n i) (n:=(n:ℤ))
  push_cast at h
  rw [sn_ext_phase,Real.sin_nat_mul_pi] at h
  have hzero : (Polynomial.Chebyshev.U ℝ (n:ℤ)).eval (snExt n i)=0 :=
    (mul_eq_zero.mp h).resolve_right hs.ne'
  simp [snExtW,hzero]

theorem sn_ext_W_degree (n : ℕ) : (snExtW n).natDegree=n+2 := by
  unfold snExtW
  have h : (X^2-(1:ℝ[X])).natDegree=2 := by simpa using (natDegree_X_pow_sub_C (n:=2) (r:=(1:ℝ)))
  have he : (X^2-(1:ℝ[X]))≠0 := by intro h0; rw [h0,natDegree_zero] at h; omega
  have hu : Polynomial.Chebyshev.U ℝ (n:ℤ)≠0 := by
    intro hz; have hl:=Polynomial.Chebyshev.leadingCoeff_U_natCast (R:=ℝ) n
    rw [hz,leadingCoeff_zero] at hl
    exact (by positivity : (2:ℝ)^n≠0) hl.symm
  rw [natDegree_mul he hu,h,Polynomial.Chebyshev.natDegree_U_natCast]
  omega

theorem sn_ext_W_lead (n : ℕ) : (snExtW n).leadingCoeff=(2:ℝ)^n := by
  simp [snExtW,leadingCoeff_mul,leadingCoeff_X_pow_sub_one (n:=2) (by decide),Polynomial.Chebyshev.leadingCoeff_U_natCast]

theorem sn_ext_W_nodal (n : ℕ) :
    snExtW n=C ((2:ℝ)^n)*Lagrange.nodal Finset.univ (snExt n) := by
  have hd : (snExtW n).degree=(n+2:ℕ) := by
    rw [degree_eq_natDegree (by intro hz; have hl:=sn_ext_W_lead n; rw [hz,leadingCoeff_zero] at hl; exact (by positivity : (2:ℝ)^n≠0) hl.symm),sn_ext_W_degree]
  apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ (sn_ext_inj n).injOn
  · rw [hd,Finset.card_univ,Fintype.card_fin]
  · rw [hd,degree_mul,degree_C (by positivity),zero_add,Lagrange.degree_nodal,Finset.card_univ,Fintype.card_fin]
  · rw [sn_ext_W_lead,leadingCoeff_mul,leadingCoeff_C,Lagrange.nodal_monic.leadingCoeff,mul_one]
  · intro i hi
    rw [sn_ext_W_zero,eval_mul,Lagrange.eval_nodal_at_node hi,mul_zero]

theorem sn_ext_U_deriv_chain (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ (n:ℤ)).derivative.eval (Real.cos θ)*(-Real.sin θ)*Real.sin θ+
      (Polynomial.Chebyshev.U ℝ (n:ℤ)).eval (Real.cos θ)*Real.cos θ=(n+1:ℝ)*Real.cos ((n+1:ℝ)*θ) := by
  let P:=Polynomial.Chebyshev.U ℝ (n:ℤ)
  have hF := ((P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).mul (Real.hasDerivAt_sin θ)
  have hG := (Real.hasDerivAt_sin ((n+1:ℝ)*θ)).comp θ ((hasDerivAt_id θ).const_mul (n+1:ℝ))
  have he : (fun θ:ℝ=>P.eval (Real.cos θ)*Real.sin θ)=fun θ=>Real.sin ((n+1:ℝ)*θ) := by
    funext t
    dsimp [P]
    rw [Polynomial.Chebyshev.U_real_cos]
    push_cast
    rfl
  change HasDerivAt (fun θ:ℝ=>P.eval (Real.cos θ)*Real.sin θ)
    (P.derivative.eval (Real.cos θ)*(-Real.sin θ)*Real.sin θ+P.eval (Real.cos θ)*Real.cos θ) θ at hF
  rw [he] at hF
  have hh := hF.unique hG
  dsimp [P] at hh
  simpa [mul_comm,Function.comp_apply] using hh

theorem sn_ext_W_deriv_interior (n : ℕ) (i : Fin (n+2)) (hi : i≠0) (hl : i≠Fin.last (n+1)) :
    (snExtW n).derivative.eval (snExt n i)=(n+1:ℝ)*(-1:ℝ)^i.val := by
  have h := Polynomial.Chebyshev.U_real_cos (θ:=snExtAngle n i) (n:=(n:ℤ))
  push_cast at h
  rw [sn_ext_phase,Real.sin_nat_mul_pi] at h
  have hu := (mul_eq_zero.mp h).resolve_right (sn_ext_sin_pos n i hi hl).ne'
  have hd := sn_ext_U_deriv_chain n (snExtAngle n i)
  rw [hu,zero_mul,add_zero,sn_ext_phase,Real.cos_nat_mul_pi] at hd
  unfold snExtW snExt
  simp only [derivative_mul,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_one,hu,mul_zero,zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (snExtAngle n i),
    congrArg (fun z=>z*(Polynomial.Chebyshev.U ℝ (n:ℤ)).derivative.eval (Real.cos (snExtAngle n i)))
      (Real.sin_sq_add_cos_sq (snExtAngle n i))]

theorem sn_ext_W_deriv_ends (n : ℕ) :
    |(snExtW n).derivative.eval (snExt n 0)|=2*(n+1:ℝ) ∧
    |(snExtW n).derivative.eval (snExt n (Fin.last (n+1)))|=2*(n+1:ℝ) := by
  rw [sn_ext_zero,sn_ext_last]
  unfold snExtW
  simp [derivative_mul,derivative_sub,derivative_pow,Polynomial.Chebyshev.U_eval_one,abs_mul,abs_pow]
  positivity

theorem sn_gamma_nodal (v : Fin (n+2)→ℝ) (i : Fin (n+2)) :
    snGamma v i=((Lagrange.nodal Finset.univ v).derivative.eval (v i))⁻¹ := by
  have he:=Lagrange.nodalWeight_eq_eval_derivative_nodal (s:=Finset.univ) (v:=v) (Finset.mem_univ i)
  unfold Lagrange.nodalWeight at he
  rw [Finset.prod_inv_distrib] at he
  exact he

theorem sn_gamma_perm (v : Fin (n+2)→ℝ) (e : Equiv.Perm (Fin (n+2))) (i : Fin (n+2)) :
    snGamma (v ∘ e) i=snGamma v (e i) := by
  have hN : Lagrange.nodal Finset.univ (v∘e)=Lagrange.nodal Finset.univ v := by
    unfold Lagrange.nodal
    exact Equiv.prod_comp e (fun i=>X-Polynomial.C (v i))
  rw [sn_gamma_nodal,sn_gamma_nodal,hN]
  rfl

theorem sn_total_perm (v : Fin (n+2)→ℝ) (e : Equiv.Perm (Fin (n+2))) :
    snTotal (v ∘ e)=snTotal v := by
  unfold snTotal
  simp_rw [sn_gamma_perm]
  exact Equiv.sum_comp e (fun i=>|snGamma v i|)

theorem sn_weight_perm (v : Fin (n+2)→ℝ) (e : Equiv.Perm (Fin (n+2))) (i : Fin (n+2)) :
    snWeight (v ∘ e) i=snWeight v (e i) := by
  rw [snWeight,snWeight,sn_gamma_perm,sn_total_perm]

theorem sn_ext_strictAnti (n : ℕ) : StrictAnti (snExt n) := by
  intro i j hij
  apply Real.strictAntiOn_cos (sn_ext_angle_bounds n i) (sn_ext_angle_bounds n j)
  unfold snExtAngle
  have h : (i.val:ℝ) < j.val := by exact_mod_cast hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h Real.pi_pos) (by positivity)

theorem sn_ext_sorted (n : ℕ) : StrictMono (snExt n ∘ Fin.revPerm) := by
  intro i j hij
  exact sn_ext_strictAnti n (Fin.rev_lt_rev.mpr hij)

theorem sn_ext_gamma_abs (n : ℕ) (i : Fin (n+2)) :
    |snGamma (snExt n) i|=(2:ℝ)^n/|(snExtW n).derivative.eval (snExt n i)| := by
  have h:=congrArg derivative (sn_ext_W_nodal n)
  rw [derivative_C_mul] at h
  have he:=congrArg (Polynomial.eval (snExt n i)) h
  rw [eval_mul,eval_C] at he
  rw [sn_gamma_nodal,abs_inv,he,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^n)]
  have hne : (2:ℝ)^n≠0 := by positivity
  rw [div_mul_eq_div_div,div_self hne,one_div]

theorem sn_ext_abs_end (n : ℕ) :
    |snGamma (snExt n) 0|=(2:ℝ)^n/(2*(n+1:ℝ)) ∧
    |snGamma (snExt n) (Fin.last (n+1))|=(2:ℝ)^n/(2*(n+1:ℝ)) := by
  rw [sn_ext_gamma_abs,sn_ext_gamma_abs,(sn_ext_W_deriv_ends n).1,(sn_ext_W_deriv_ends n).2]
  exact ⟨rfl,rfl⟩

theorem sn_ext_abs_interior (n : ℕ) (i : Fin (n+2)) (hi : i≠0) (hl : i≠Fin.last (n+1)) :
    |snGamma (snExt n) i|=(2:ℝ)^n/(n+1:ℝ) := by
  rw [sn_ext_gamma_abs,sn_ext_W_deriv_interior n i hi hl,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),
    abs_pow,abs_neg,abs_one,one_pow,mul_one]

theorem sn_ext_total (n : ℕ) : snTotal (snExt n)=(2:ℝ)^n := by
  classical
  let l : Fin (n+2):=Fin.last (n+1)
  have hl : l≠(0:Fin (n+2)) := by intro h; have hh:=congrArg Fin.val h; simp [l] at hh
  let S := ((Finset.univ : Finset (Fin (n+2))).erase 0).erase l
  have hS : S.card=n := by
    dsimp [S]
    rw [Finset.card_erase_of_mem (by simp [hl]),Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  have hsum : (∑ i∈S,|snGamma (snExt n) i|)=(n:ℝ)*((2:ℝ)^n/(n+1:ℝ)) := by
    have h : (∑ i∈S,|snGamma (snExt n) i|)=∑ i∈S,(2:ℝ)^n/(n+1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h1 : i≠0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have h2 : i≠l := (Finset.mem_erase.mp hi).1
      exact sn_ext_abs_interior n i h1 h2
    rw [h,Finset.sum_const,hS,nsmul_eq_mul]
  have h0:=Finset.sum_erase_add Finset.univ (fun i=>|snGamma (snExt n) i|) (Finset.mem_univ (0:Fin (n+2)))
  have h1:=Finset.sum_erase_add (Finset.univ.erase (0:Fin (n+2))) (fun i=>|snGamma (snExt n) i|) (by simp [hl] : l∈Finset.univ.erase 0)
  change (∑ i∈S,|snGamma (snExt n) i|)+|snGamma (snExt n) l|=∑ i∈Finset.univ.erase (0:Fin (n+2)),|snGamma (snExt n) i| at h1
  unfold snTotal
  rw [←h0,←h1,hsum]
  dsimp only
  rw [(sn_ext_abs_end n).1,show |snGamma (snExt n) l|=(2:ℝ)^n/(2*(n+1:ℝ)) from (sn_ext_abs_end n).2]
  field_simp
  ring

theorem sn_ext_weights_ends (n : ℕ) :
    snWeight (snExt n) 0=1/(2*(n+1:ℝ)) ∧
    snWeight (snExt n) (Fin.last (n+1))=1/(2*(n+1:ℝ)) := by
  rw [snWeight,snWeight,sn_ext_total,(sn_ext_abs_end n).1,(sn_ext_abs_end n).2]
  have h : (2:ℝ)^n≠0 := by positivity
  constructor <;> field_simp [h]

/-- Math Workspace anchor: h-051777a2c94e14d5
任意 n≥0 的实际 Chebyshev 极值节点 cos(iπ/(n+1)) 互异，升序可取真实反索引且归一化权在任意排列下等变。W=(X²−1)U_n 与实际首一节点多项式差精确常数 2^n；|W’| 端点=2(n+1)，内部=n+1；原始绝对权的总和=2^n，归一化端点=1/[2(n+1)]、内部=1/(n+1)，包含 n=0 无内部点。 -/
theorem sn_ext_weights_interior (n : ℕ) (i : Fin (n+2)) (hi : i≠0) (hl : i≠Fin.last (n+1)) :
    snWeight (snExt n) i=1/(n+1:ℝ) := by
  rw [snWeight,sn_ext_total,sn_ext_abs_interior n i hi hl]
  field_simp [show (2:ℝ)^n≠0 by positivity]

end
end MathLibrary.ApproximationTheory
