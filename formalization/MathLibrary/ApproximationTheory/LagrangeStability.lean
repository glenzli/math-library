import MathLibrary.ApproximationTheory.BestPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Polynomial.Chebyshev

/-! # Exact interpolation stability

The polynomial basis, interpolant, nodal polynomial and barycentric weights
are the actual Mathlib Lagrange constructions. This module builds the
operators on the actual uniform-norm spaces and proves their exact norms.
-/

namespace MathLibrary.ApproximationTheory
open Polynomial Set
open scoped BigOperators
noncomputable section

variable {n : ℕ} {a b : ℝ}

private abbrev Index (n : ℕ) := Fin (n+1)
private abbrev Interval (a b : ℝ) := Icc a b

/-- The actual Lebesgue function on the closed interval, a sum of absolute
values of the Lagrange cardinal polynomials. -/
def lebesgueFunction (x : Index n → ℝ) : C(Interval a b,ℝ) where
  toFun t := ∑ j, |(Lagrange.basis Finset.univ x j).eval t.val|
  continuous_toFun := continuous_finset_sum _ fun j _ =>
    ((Lagrange.basis Finset.univ x j).continuous.comp continuous_subtype_val).abs

/-- The actual uniform norm of the nonnegative Lebesgue function. -/
def lebesgueConstant (x : Index n → ℝ) (a b : ℝ) : ℝ :=
  ‖lebesgueFunction (a:=a) (b:=b) x‖

private theorem lebesgue_nonneg (x : Index n → ℝ) (t : Interval a b) :
    0≤lebesgueFunction x t := by
  change 0≤∑ j, |(Lagrange.basis Finset.univ x j).eval t.val|
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lebesgue_pointwise (x : Index n → ℝ) (t : Interval a b) :
    lebesgueFunction x t≤lebesgueConstant x a b := by
  have h := ContinuousMap.norm_coe_le_norm (lebesgueFunction x) t
  rwa [Real.norm_eq_abs,abs_of_nonneg (lebesgue_nonneg x t)] at h

theorem lebesgue_max_attained (hab : a≤b) (x : Index n → ℝ) :
    ∃ t : Interval a b, lebesgueFunction x t=lebesgueConstant x a b := by
  letI : Nonempty (Interval a b) := ⟨⟨a,le_rfl,hab⟩⟩
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (Interval a b)).Nonempty)
    (lebesgueFunction (a:=a) (b:=b) x).continuous.continuousOn
  refine ⟨t,le_antisymm (lebesgue_pointwise x t) ?_⟩
  apply (ContinuousMap.norm_le _ (lebesgue_nonneg x t)).mpr
  intro u
  rw [Real.norm_eq_abs,abs_of_nonneg (lebesgue_nonneg x u)]
  exact ht (Set.mem_univ u)

private theorem lebesgue_ge_one {x : Index n → ℝ} (hx : Function.Injective x) (t : Interval a b) :
    1≤lebesgueFunction (n:=n) x t := by
  have hh : ∑ j : Index n, (Lagrange.basis Finset.univ x j).eval t.val=1 := by
    rw [← eval_finset_sum,Lagrange.sum_basis hx.injOn Finset.univ_nonempty,eval_one]
  change 1≤∑ j, |(Lagrange.basis Finset.univ x j).eval t.val|
  simpa [hh] using Finset.abs_sum_le_sum_abs
    (fun j : Index n => (Lagrange.basis Finset.univ x j).eval t.val) Finset.univ

/-- The actual interpolating data-to-function linear map, with no auxiliary
norm replacing the true uniform norm. -/
def lagrangeDataLinear (x : Index n → ℝ) :
    (Index n → ℝ) →ₗ[ℝ] C(Interval a b,ℝ) :=
  (Polynomial.toContinuousMapOnAlgHom (Icc a b)).toLinearMap.comp
    (Lagrange.interpolate Finset.univ x)

private theorem lagrange_data_apply (x : Index n → ℝ) (y : Index n → ℝ) (t : Interval a b) :
    lagrangeDataLinear x y t=∑ j,y j*(Lagrange.basis Finset.univ x j).eval t.val := by
  change (Lagrange.interpolate Finset.univ x y).eval t.val=_
  simp [Lagrange.interpolate_apply,eval_finset_sum,eval_mul]

private theorem lagrange_data_pointwise (x : Index n → ℝ) (y : Index n → ℝ)
    (t : Interval a b) :
    |lagrangeDataLinear x y t|≤‖y‖*lebesgueFunction x t := by
  rw [lagrange_data_apply]
  calc
    _ ≤ ∑ j, |y j*(Lagrange.basis Finset.univ x j).eval t.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖y‖*|(Lagrange.basis Finset.univ x j).eval t.val| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j)
        (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; rfl

private theorem lagrange_data_bound (x : Index n → ℝ) (y : Index n → ℝ) :
    ‖lagrangeDataLinear (a:=a) (b:=b) x y‖≤lebesgueConstant x a b*‖y‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro t
  rw [Real.norm_eq_abs,mul_comm]
  exact (lagrange_data_pointwise x y t).trans
    (mul_le_mul_of_nonneg_left (lebesgue_pointwise x t) (norm_nonneg _))

/-- Data-to-function continuous linear map induced by actual interpolation. -/
def lagrangeData (x : Index n → ℝ) :
    (Index n → ℝ) →L[ℝ] C(Interval a b,ℝ) :=
  (lagrangeDataLinear x).mkContinuous (lebesgueConstant x a b) (lagrange_data_bound x)

/-- Evaluation at the actual nodes. -/
def lagrangeSample (x : Index n → Interval a b) :
    C(Interval a b,ℝ) →L[ℝ] (Index n → ℝ) :=
  ( { toFun := fun f j => f (x j)
      map_add' := by intro f g; ext j; rfl
      map_smul' := by intro c f; ext j; rfl } :
    C(Interval a b,ℝ) →ₗ[ℝ] (Index n → ℝ)).mkContinuous 1 (by
      intro f
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j =>
        ContinuousMap.norm_coe_le_norm f (x j))

/-- The genuine interpolation operator on continuous functions. -/
def lagrangeOperator (x : Index n → Interval a b) : C(Interval a b,ℝ) →L[ℝ] C(Interval a b,ℝ) :=
  (lagrangeData (fun j => (x j).val)).comp (lagrangeSample x)

private theorem lagrange_sample_bound (x : Index n → Interval a b) (f : C(Interval a b,ℝ)) :
    ‖lagrangeSample x f‖≤‖f‖ := by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j =>
    ContinuousMap.norm_coe_le_norm f (x j)

private theorem lagrange_operator_bound (x : Index n → Interval a b) (f : C(Interval a b,ℝ)) :
    ‖lagrangeOperator x f‖≤lebesgueConstant (fun j => (x j).val) a b*‖f‖ :=
  (lagrange_data_bound _ _).trans
    (mul_le_mul_of_nonneg_left (lagrange_sample_bound x f) (norm_nonneg _))

private def signData (x : Index n → ℝ) (t : ℝ) (j : Index n) : ℝ :=
  if 0≤(Lagrange.basis Finset.univ x j).eval t then 1 else -1

private theorem sign_data_abs (x : Index n → ℝ) (t : ℝ) (j : Index n) :
    |signData x t j|=1 := by unfold signData; split <;> norm_num

private theorem sign_data_norm (x : Index n → ℝ) (t : ℝ) : ‖signData x t‖=1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    rw [Real.norm_eq_abs,sign_data_abs]
  · have hh := norm_le_pi_norm (signData x t) (0 : Index n)
    rwa [Real.norm_eq_abs,sign_data_abs] at hh

private theorem sign_data_attains (x : Index n → ℝ) (t : Interval a b) :
    lagrangeData x (signData x t.val) t=lebesgueFunction x t := by
  change lagrangeDataLinear x (signData x t.val) t=_
  rw [lagrange_data_apply]
  apply Finset.sum_congr rfl
  intro j _
  unfold signData
  split
  · rw [one_mul,abs_of_nonneg ‹_›]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]

private theorem lagrange_data_nodes (x : Index n → Interval a b) (hx : Function.Injective x)
    (y : Index n → ℝ) (j : Index n) :
    lagrangeData (fun i => (x i).val) y (x j)=y j := by
  change (Lagrange.interpolate Finset.univ (fun i => (x i).val) y).eval (x j).val=y j
  exact Lagrange.eval_interpolate_at_node y
    (fun i _ k _ h => hx (Subtype.ext h)) (Finset.mem_univ j)

/-- Extend bounded finite data to a genuine continuous function without
increasing the uniform norm, by clipping the interpolating polynomial. -/
private def boundedExtension (x : Index n → Interval a b) (y : Index n → ℝ) :
    C(Interval a b,ℝ) where
  toFun t := min 1 (max (-1) (lagrangeData (fun j => (x j).val) y t))
  continuous_toFun := continuous_const.min
    (continuous_const.max (lagrangeData (fun j => (x j).val) y).continuous)

private theorem bounded_extension_norm (x : Index n → Interval a b) (y : Index n → ℝ) :
    ‖boundedExtension x y‖≤1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

private theorem bounded_extension_samples (x : Index n → Interval a b) (hx : Function.Injective x)
    (y : Index n → ℝ) (hy : ‖y‖≤1) : lagrangeSample x (boundedExtension x y)=y := by
  funext j
  change min 1 (max (-1) (lagrangeData (fun j => (x j).val) y (x j)))=y j
  rw [lagrange_data_nodes x hx]
  have h := (norm_le_pi_norm y j).trans hy
  rw [Real.norm_eq_abs,abs_le] at h
  rw [max_eq_right h.1,min_eq_right h.2]

/-- Math Workspace anchor: h-8ab2c569309f4d87
Both actual operator norms attain the exact Lebesgue constant. -/
theorem lebesgue_exact_operator_norm (hab : a<b) (x : Index n → Interval a b)
    (hx : Function.Injective x) :
    let v := fun j => (x j).val
    1≤lebesgueConstant v a b ∧
    ‖lagrangeData (a:=a) (b:=b) v‖=lebesgueConstant v a b ∧
    ‖lagrangeOperator x‖=lebesgueConstant v a b ∧
    (∃ t : Interval a b, ∃ y : Index n → ℝ, ∃ f : C(Interval a b,ℝ),
      ‖y‖=1 ∧ ‖f‖=1 ∧ lagrangeSample x f=y ∧
      lagrangeData v y t=lebesgueConstant v a b) := by
  dsimp
  let v := fun j => (x j).val
  obtain ⟨t,ht⟩ := lebesgue_max_attained hab.le v
  have hv : Function.Injective v := fun i j h => hx (Subtype.ext h)
  have hL : 1≤lebesgueConstant v a b := by rw [← ht]; exact lebesgue_ge_one hv t
  let y := signData v t.val
  have hy : ‖y‖=1 := sign_data_norm _ _
  have hyt : lagrangeData v y t=lebesgueConstant v a b := (sign_data_attains v t).trans ht
  let f := boundedExtension x y
  have hf : ‖f‖≤1 := bounded_extension_norm x y
  have hfy : lagrangeSample x f=y := bounded_extension_samples x hx y hy.le
  have hf1 : ‖f‖=1 := le_antisymm hf (by
    have h := lagrange_sample_bound x f
    rwa [hfy,hy] at h)
  have hnorm : lebesgueConstant v a b≤‖lagrangeData (a:=a) (b:=b) v y‖ := by
    have hh := ContinuousMap.norm_coe_le_norm (lagrangeData v y) t
    rw [hyt,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hdata : ‖lagrangeData (a:=a) (b:=b) v‖=lebesgueConstant v a b := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (lagrange_data_bound v)
    · have hh := (lagrangeData (a:=a) (b:=b) v).le_opNorm y
      rw [hy,mul_one] at hh
      exact hnorm.trans hh
  have hop : ‖lagrangeOperator x‖=lebesgueConstant v a b := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (lagrange_operator_bound x)
    · have hh := (lagrangeOperator x).le_opNorm f
      rw [hf1,mul_one] at hh
      change ‖lagrangeData v (lagrangeSample x f)‖≤_ at hh
      rw [hfy] at hh
      exact hnorm.trans hh
  exact ⟨hL,hdata,hop,t,y,f,hy,hf1,hfy,hyt⟩


private theorem lagrange_reproduces (x : Index n → Interval a b) (hx : Function.Injective x)
    (p : ℝ[X]) (hp : p.natDegree≤n) :
    lagrangeOperator x (p.toContinuousMapOn (Icc a b))=p.toContinuousMapOn (Icc a b) := by
  have hdeg : p.degree < (Finset.univ : Finset (Index n)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have he := Lagrange.eq_interpolate
    (s:=Finset.univ) (v:=fun j => (x j).val)
    (fun i _ j _ e => hx (Subtype.ext e)) hdeg
  ext t
  change (Lagrange.interpolate Finset.univ (fun j => (x j).val)
      (fun j => p.eval (x j).val)).eval t.val=p.eval t.val
  rw [← he]

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-0fbb6a9768cd331f
The actual best approximation error and sample perturbation bounds are
separated, with sharp coefficient for sample perturbation alone. -/
theorem lagrange_data_error (_hab : a<b) (x : Index n → Interval a b) (hx : Function.Injective x)
    (f : C(Interval a b,ℝ)) (δ : Index n → ℝ) :
    let v := fun j => (x j).val
    ‖f-lagrangeData v (lagrangeSample x f+δ)‖≤
      (1+lebesgueConstant v a b)*best_error a b n f+lebesgueConstant v a b*‖δ‖ := by
  dsimp
  let v := fun j => (x j).val
  obtain ⟨p,hp,hopt,_⟩ := best_polynomial a b n f
  let q := p.toContinuousMapOn (Icc a b)
  have hrepro : lagrangeOperator x q=q := lagrange_reproduces x hx p hp
  have heq : f-lagrangeOperator x f=(f-q)-lagrangeOperator x (f-q) := by
    rw [map_sub,hrepro]
    abel
  have happrox : ‖f-lagrangeOperator x f‖≤(1+lebesgueConstant v a b)*best_error a b n f := by
    rw [heq]
    calc
      _ ≤ ‖f-q‖+‖lagrangeOperator x (f-q)‖ := norm_sub_le _ _
      _ ≤ ‖f-q‖+lebesgueConstant v a b*‖f-q‖ := by
        have hb := lagrange_operator_bound x (f-q)
        change ‖lagrangeOperator x (f-q)‖≤lebesgueConstant v a b*‖f-q‖ at hb
        linarith
      _ = _ := by rw [show ‖f-q‖=best_error a b n f from hopt]; ring
  have hEq : f-lagrangeData v (lagrangeSample x f+δ)=
      (f-lagrangeOperator x f)-lagrangeData v δ := by
    rw [map_add]
    change f-(lagrangeData v (lagrangeSample x f)+lagrangeData v δ)=_
    change _=f-lagrangeData v (lagrangeSample x f)-lagrangeData v δ
    abel
  rw [show (fun j => (x j).val)=v from rfl,hEq]
  exact (norm_sub_le _ _).trans
    (add_le_add happrox (lagrange_data_bound v δ))

theorem lagrange_noise_sharp (hab : a<b) (x : Index n → Interval a b) (hx : Function.Injective x) :
    ∃ δ : Index n → ℝ, ‖δ‖=1 ∧
      ‖lagrangeData (a:=a) (b:=b) (fun j => (x j).val) δ‖=
      lebesgueConstant (fun j => (x j).val) a b := by
  obtain ⟨_,_,_,t,δ,f,hδ,_,_,ht⟩ := lebesgue_exact_operator_norm hab x hx
  refine ⟨δ,hδ,le_antisymm ?_ ?_⟩
  · simpa only [hδ,mul_one] using lagrange_data_bound (fun j => (x j).val) δ (a:=a) (b:=b)
  · have h := ContinuousMap.norm_coe_le_norm (lagrangeData (fun j => (x j).val) δ) t
    rw [ht,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h


/-- Math Workspace anchor: h-c8907eb3ce420e51
The actual scaled barycentric weights give the same non-nodal value;
the denominator is nonzero, and nodal evaluation is the exact data. -/
theorem barycentric_common_scale (x : Index n → ℝ) (hx : Function.Injective x)
    (y : Index n → ℝ) (t c : ℝ) (hc : c≠0) (ht : ∀ j,t≠x j) :
    let w := Lagrange.nodalWeight Finset.univ x
    (∑ j,c*w j/(t-x j))≠0 ∧
    (Lagrange.interpolate Finset.univ x y).eval t=
      (∑ j,c*w j*y j/(t-x j))/(∑ j,c*w j/(t-x j)) := by
  dsimp
  have hd := Lagrange.sum_nodalWeight_mul_inv_sub_ne_zero
    (s:=Finset.univ) hx.injOn (fun i _ => ht i) Finset.univ_nonempty
  have hden : (∑ j,c*Lagrange.nodalWeight Finset.univ x j/(t-x j))=
      c*(∑ j,Lagrange.nodalWeight Finset.univ x j*(t-x j)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv,mul_assoc]
  have hnum : (∑ j,c*Lagrange.nodalWeight Finset.univ x j*y j/(t-x j))=
      c*(∑ j,Lagrange.nodalWeight Finset.univ x j*(t-x j)⁻¹*y j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv]
    ring
  constructor
  · rw [hden]
    exact mul_ne_zero hc hd
  · rw [hden,hnum,mul_div_mul_left _ _ hc]
    exact Lagrange.eval_interpolate_not_at_node' y hx.injOn Finset.univ_nonempty (fun i _ => ht i)

private def evalBasis (x : Index n → ℝ) (t : ℝ) (j : Index n) : ℝ :=
  (Lagrange.basis Finset.univ x j).eval t

def lebesgueEuclideanGain (x : Index n → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (∑ j, evalBasis x t j^2)

private def euclideanDataNorm (y : Index n → ℝ) : ℝ := Real.sqrt (∑ j,(y j)^2)

private theorem eval_basis_sum (x : Index n → ℝ) (hx : Function.Injective x) (t : ℝ) :
    ∑ j, evalBasis x t j=1 := by
  unfold evalBasis
  rw [← eval_finset_sum,Lagrange.sum_basis hx.injOn Finset.univ_nonempty,eval_one]

private theorem lebesgue_euclidean_pos (x : Index n → ℝ) (hx : Function.Injective x) (t : ℝ) :
    0 < lebesgueEuclideanGain x t := by
  apply Real.sqrt_pos_of_pos
  by_contra! hn
  have hz : ∑ j,evalBasis x t j^2=0 :=
    le_antisymm hn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hall : ∀ j,evalBasis x t j=0 := fun j => by
    have hle : evalBasis x t j^2≤∑ i,evalBasis x t i^2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (evalBasis x t i)) (Finset.mem_univ j)
    rw [hz] at hle
    nlinarith
  have hh := eval_basis_sum x hx t
  simp [hall] at hh

/-- Math Workspace anchor: h-0c9185b05fcb2fc4
Exact Euclidean data gain at a point; a unit Euclidean data vector attains it.
At nodes the gain is one, and it is always bounded by the Lebesgue function. -/
theorem lebesgue_euclidean_exact (x : Index n → ℝ) (hx : Function.Injective x) :
    (∀ t : ℝ, ∀ y : Index n → ℝ,
      |(Lagrange.interpolate Finset.univ x y).eval t|≤
        lebesgueEuclideanGain x t*euclideanDataNorm y) ∧
    (∀ t : ℝ, ∃ y : Index n → ℝ,
      euclideanDataNorm y=1 ∧ (Lagrange.interpolate Finset.univ x y).eval t=
        lebesgueEuclideanGain x t) ∧
    (∀ j,lebesgueEuclideanGain x (x j)=1) ∧
    (∀ t,lebesgueEuclideanGain x t≤∑ j, |evalBasis x t j|) := by
  have he (y : Index n → ℝ) (t : ℝ) :
      (Lagrange.interpolate Finset.univ x y).eval t=∑ j,y j*evalBasis x t j := by
    simp [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,evalBasis]
  refine ⟨?_,?_,?_,?_⟩
  · intro t y
    rw [he]
    calc
      _ ≤ ∑ j, |y j*evalBasis x t j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |y j| * |evalBasis x t j| := by simp only [abs_mul]
      _ ≤ _ := by
        have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun j => |evalBasis x t j|) (fun j => |y j|)
        simp only [sq_abs] at hh
        simpa [lebesgueEuclideanGain,euclideanDataNorm,mul_comm] using hh
  · intro t
    let G := lebesgueEuclideanGain x t
    have hG : 0<G := lebesgue_euclidean_pos x hx t
    have hGs : G^2=∑ j,evalBasis x t j^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let y : Index n → ℝ := fun j => evalBasis x t j/G
    refine ⟨y,?_,?_⟩
    · unfold euclideanDataNorm
      have hh : ∑ j,y j^2=1 := by
        simp only [y,div_pow]
        rw [← Finset.sum_div,← hGs,div_self (pow_ne_zero _ hG.ne')]
      rw [hh,Real.sqrt_one]
    · rw [he]
      change ∑ j, evalBasis x t j/G*evalBasis x t j=G
      calc
        _ = (∑ j,evalBasis x t j^2)/G := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [← hGs,pow_two,mul_div_cancel_right₀ _ hG.ne']
  · intro j
    unfold lebesgueEuclideanGain
    have hh : ∑ k,evalBasis x (x j) k^2=1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hj : evalBasis x (x j) j=1 := Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)
      rw [hj,one_pow]
      have hzero : ∑ k∈Finset.univ.erase j,evalBasis x (x j) k^2=0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' : k≠j := (Finset.mem_erase.mp hk).1
        rw [show evalBasis x (x j) k=0 from Lagrange.eval_basis_of_ne hk' (Finset.mem_univ j),zero_pow (by decide : 2≠0)]
      rw [hzero,add_zero]
    rw [hh,Real.sqrt_one]
  · intro t
    unfold lebesgueEuclideanGain
    apply (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s:=Finset.univ) (f:=fun j => |evalBasis x t j|) (fun _ _ => abs_nonneg _)


private theorem f3_01 : (0:Index 2)≠1 := by decide
private theorem f3_02 : (0:Index 2)≠2 := by decide
private theorem f3_10 : (1:Index 2)≠0 := by decide
private theorem f3_12 : (1:Index 2)≠2 := by decide
private theorem f3_20 : (2:Index 2)≠0 := by decide
private theorem f3_21 : (2:Index 2)≠1 := by decide

private def symmetricNodes : Index 2 → ℝ := fun j => if j=0 then -1 else if j=1 then 0 else 1

private theorem sym_node_inj : Function.Injective symmetricNodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [symmetricNodes] at h

private theorem erase_zero : (Finset.univ : Finset (Fin 3)).erase 0={1,2} := by decide
private theorem erase_one : (Finset.univ : Finset (Fin 3)).erase 1={0,2} := by decide
private theorem erase_two : (Finset.univ : Finset (Fin 3)).erase 2={0,1} := by decide

private theorem symmetric_basis (t : ℝ) :
    evalBasis symmetricNodes t 0=t*(t-1)/2 ∧
    evalBasis symmetricNodes t 1=1-t^2 ∧
    evalBasis symmetricNodes t 2=t*(t+1)/2 := by
  unfold evalBasis
  constructor
  · rw [Lagrange.basis,eval_prod,erase_zero,Finset.prod_pair f3_12]
    norm_num [Lagrange.basisDivisor,symmetricNodes,f3_10,f3_20,f3_21]
    ring
  · constructor
    · rw [Lagrange.basis,eval_prod,erase_one,Finset.prod_pair f3_02]
      norm_num [Lagrange.basisDivisor,symmetricNodes,f3_10,f3_20,f3_21]
      ring
    · rw [Lagrange.basis,eval_prod,erase_two,Finset.prod_pair f3_01]
      norm_num [Lagrange.basisDivisor,symmetricNodes,f3_10,f3_20,f3_21]
      ring

private theorem symmetric_lebesgue (t : Interval (-1) 1) :
    lebesgueFunction symmetricNodes t=1+|t.val|-t.val^2 := by
  obtain ⟨h0,h1,h2⟩ := symmetric_basis t.val
  change ∑ j, |evalBasis symmetricNodes t.val j|=_
  rw [Fin.sum_univ_three,h0,h1,h2]
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hmid : 0≤1-t.val^2 := by nlinarith
  by_cases hn : 0≤t.val
  · rw [abs_of_nonpos (by nlinarith : t.val*(t.val-1)/2≤0),
      abs_of_nonneg hmid,abs_of_nonneg (by nlinarith : 0≤t.val*(t.val+1)/2),
      abs_of_nonneg hn]
    ring
  · have hn' : t.val≤0 := le_of_not_ge hn
    rw [abs_of_nonneg (by nlinarith : 0≤t.val*(t.val-1)/2),
      abs_of_nonneg hmid,abs_of_nonpos (by nlinarith : t.val*(t.val+1)/2≤0),
      abs_of_nonpos hn']
    ring

private theorem symmetric_lambda : lebesgueConstant symmetricNodes (-1) 1=5/4 := by
  obtain ⟨t, ht⟩ := lebesgue_max_attained (by norm_num : (-1:ℝ)≤1) symmetricNodes
  apply le_antisymm
  · rw [← ht,symmetric_lebesgue]
    nlinarith [sq_abs t.val,sq_nonneg (|t.val|-1/2)]
  · let u : Interval (-1) 1 := ⟨1/2,by constructor <;> norm_num⟩
    have h := lebesgue_pointwise symmetricNodes u
    rw [symmetric_lebesgue] at h
    norm_num [u] at h
    linarith

/-- Math Workspace anchor: h-1ff10560394d9546
The exact three-node Lebesgue function and constant, with explicit sign
data at the point 1/2 attaining the worst uniform amplification. -/
theorem symmetric_three_node_gain :
    (∀ t : ℝ,
      evalBasis symmetricNodes t 0=t*(t-1)/2 ∧
      evalBasis symmetricNodes t 1=1-t^2 ∧
      evalBasis symmetricNodes t 2=t*(t+1)/2) ∧
    (∀ t : Interval (-1) 1,lebesgueFunction symmetricNodes t=1+|t.val|-t.val^2) ∧
    lebesgueConstant symmetricNodes (-1) 1=5/4 ∧
    let y : Index 2 → ℝ := (fun j : Index 2 => if j=0 then (-1:ℝ) else 1)
    ‖y‖≤1 ∧
      lagrangeData (a:=(-1)) (b:=1) symmetricNodes y ⟨1/2,by constructor <;> norm_num⟩=5/4 := by
  refine ⟨symmetric_basis,symmetric_lebesgue,symmetric_lambda,?_⟩
  dsimp
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    fin_cases j <;> norm_num
  · change lagrangeDataLinear symmetricNodes ((fun j : Index 2 => if j=0 then (-1:ℝ) else 1)) _=_
    rw [lagrange_data_apply,Fin.sum_univ_three]
    obtain ⟨h0,h1,h2⟩ := symmetric_basis (1/2)
    change (-1:ℝ)*evalBasis symmetricNodes (1/2) 0+1*evalBasis symmetricNodes (1/2) 1+1*evalBasis symmetricNodes (1/2) 2=_
    rw [h0,h1,h2]
    norm_num

private def unequalNodes : Index 2 → ℝ := fun j => if j=0 then 0 else if j=1 then 1 else 3
private def unequalData : Index 2 → ℝ := fun j => if j=2 then 5 else 1

private theorem unequal_inj : Function.Injective unequalNodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [unequalNodes] at h

private theorem unequal_weights :
    Lagrange.nodalWeight Finset.univ unequalNodes 0=1/3 ∧
    Lagrange.nodalWeight Finset.univ unequalNodes 1= -1/2 ∧
    Lagrange.nodalWeight Finset.univ unequalNodes 2=1/6 := by
  unfold Lagrange.nodalWeight
  constructor
  · rw [erase_zero,Finset.prod_pair f3_12]
    norm_num [unequalNodes,f3_10,f3_20,f3_21]
  · constructor
    · rw [erase_one,Finset.prod_pair f3_02]
      norm_num [unequalNodes,f3_10,f3_20,f3_21]
    · rw [erase_two,Finset.prod_pair f3_01]
      norm_num [unequalNodes,f3_10,f3_20,f3_21]

/-- Math Workspace anchor: h-346d8a6d4ab1641c
The actual nodes (0,1,3), weights, exact barycentric value and unique
interpolating polynomial in Exercise 9.2. -/
theorem unequal_three_node_exact :
    Lagrange.nodalWeight Finset.univ unequalNodes 0=1/3 ∧
    Lagrange.nodalWeight Finset.univ unequalNodes 1= -1/2 ∧
    Lagrange.nodalWeight Finset.univ unequalNodes 2=1/6 ∧
    (Lagrange.interpolate Finset.univ unequalNodes unequalData).eval 2=7/3 ∧
    Lagrange.interpolate Finset.univ unequalNodes unequalData=
      1+Polynomial.C (2/3)*(X:ℝ[X])*(X-1) := by
  obtain ⟨h0,h1,h2⟩ := unequal_weights
  refine ⟨h0,h1,h2,?_,?_⟩
  · rw [Lagrange.eval_interpolate_not_at_node' unequalData unequal_inj.injOn Finset.univ_nonempty
      (by intro i _; fin_cases i <;> norm_num [unequalNodes])]
    rw [Fin.sum_univ_three,Fin.sum_univ_three,h0,h1,h2]
    norm_num [unequalNodes,unequalData,f3_02,f3_12,f3_10,f3_20,f3_21]
  · symm
    apply Lagrange.eq_interpolate_of_eval_eq _ unequal_inj.injOn
    · apply lt_of_le_of_lt (degree_le_of_natDegree_le (n:=2) ?_) (by norm_num)
      have h1 : (Polynomial.C (2/3:ℝ)*(X:ℝ[X])).natDegree≤1 := by
        exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
      have h2 : ((X:ℝ[X])-1).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
      have hh : (Polynomial.C (2/3:ℝ)*(X:ℝ[X])*(X-1)).natDegree≤2 :=
        natDegree_mul_le.trans (by omega)
      exact (natDegree_add_le_of_le (by simp : (1:ℝ[X]).natDegree≤0) hh).trans (by decide)
    · intro i _
      fin_cases i <;> norm_num [unequalNodes,unequalData,eval_add,eval_mul,eval_C,eval_sub] <;> decide


theorem lagrange_degree_next_error (x : Index n → ℝ) (hx : Function.Injective x)
    (p : ℝ[X]) (hp : p.natDegree=n+1) :
    p-Lagrange.interpolate Finset.univ x (fun j => p.eval (x j))=
      Polynomial.C p.leadingCoeff*Lagrange.nodal Finset.univ x := by
  let q := Lagrange.interpolate Finset.univ x (fun j => p.eval (x j))
  let W := Lagrange.nodal Finset.univ x
  have hp0 : p≠0 := by intro h; rw [h,natDegree_zero] at hp; omega
  have hpd : p.degree = (n+1:ℕ) := by rw [degree_eq_natDegree hp0,hp]
  have hqd : q.degree<p.degree := by
    rw [hpd]
    simpa [q] using Lagrange.degree_interpolate_lt (s:=Finset.univ) (fun j => p.eval (x j)) hx.injOn
  have hw : W.degree=(n+1:ℕ) := by simp [W]
  have hc : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hp0
  apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hx.injOn
  · rw [show (Lagrange.interpolate Finset.univ x fun j => p.eval (x j))=q from rfl,
      degree_sub_eq_left_of_degree_lt hqd,hpd,Finset.card_univ,Fintype.card_fin]
  · change (p-q).degree=(Polynomial.C p.leadingCoeff*W).degree
    rw [degree_sub_eq_left_of_degree_lt hqd,degree_mul,degree_C hc,zero_add,hpd,hw]
  · change (p-q).leadingCoeff=(Polynomial.C p.leadingCoeff*W).leadingCoeff
    rw [leadingCoeff_sub_of_degree_lt hqd,leadingCoeff_mul,leadingCoeff_C,
      show W.leadingCoeff=1 from Lagrange.nodal_monic, mul_one]
  · intro j hj
    rw [eval_sub,Lagrange.eval_interpolate_at_node _ hx.injOn hj,sub_self,eval_mul,
      Lagrange.eval_nodal_at_node hj,mul_zero]

private def chebThreeNodes : Index 2 → ℝ := fun j => if j=0 then -Real.sqrt 3/2 else if j=1 then 0 else Real.sqrt 3/2

private theorem cheb_three_inj : Function.Injective chebThreeNodes := by
  have h : 0<Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [chebThreeNodes] at hij <;> linarith

private theorem cubic_equispaced_nodal (t : ℝ) :
    (Lagrange.nodal Finset.univ symmetricNodes).eval t=t^3-t := by
  rw [Lagrange.eval_nodal,Fin.prod_univ_three]
  norm_num [symmetricNodes,f3_10,f3_20,f3_21]
  ring

private theorem cubic_cheb_nodal (t : ℝ) :
    (Lagrange.nodal Finset.univ chebThreeNodes).eval t=t^3-3/4*t := by
  rw [Lagrange.eval_nodal,Fin.prod_univ_three]
  have h : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  norm_num [chebThreeNodes,f3_10,f3_20,f3_21]
  linear_combination (-t/4)*h

/-- The actual nodal polynomial of these three nodes is exactly one fourth
of the third Chebyshev polynomial; hence they are its three distinct roots. -/
theorem cheb_three_nodal_T :
    Lagrange.nodal Finset.univ chebThreeNodes =
      Polynomial.C (1/4:ℝ)*Polynomial.Chebyshev.T ℝ 3 := by
  have hT : Polynomial.Chebyshev.T ℝ (3:ℤ)=4*(X:ℝ[X])^3-3*X := by
    rw [show (3:ℤ)=1+2 by norm_num,Polynomial.Chebyshev.T_add_two]
    norm_num [Polynomial.Chebyshev.T_two,Polynomial.Chebyshev.T_one]
    ring
  apply Polynomial.funext
  intro t
  rw [cubic_cheb_nodal,hT,eval_mul,eval_C,eval_sub,eval_mul,eval_pow,eval_mul,eval_X]
  norm_num
  ring

private theorem cubic_equi_bound (t : Interval (-1) 1) :
    |t.val^3-t.val|≤2/(3*Real.sqrt 3) := by
  let r : ℝ := Real.sqrt 3/3
  have hr : 0<r := by dsimp [r]; positivity
  have hr2 : r^2=1/3 := by dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have hc : 2/(3*Real.sqrt 3)=2*r/3 := by
    dsimp [r]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  let u := |t.val|
  have hu : 0≤u := abs_nonneg _
  have hu1 : u≤1 := abs_le.mpr t.property
  have ht2 : t.val^2≤1 := by
    rw [← sq_abs t.val]
    simpa only [one_pow] using pow_le_pow_left₀ hu hu1 2
  have hup : |t.val^3-t.val|=u-u^3 := by
    rcases le_total 0 t.val with ht|ht
    · dsimp [u]
      have hsign : t.val^3-t.val≤0 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht2)]
      rw [abs_of_nonneg ht,abs_of_nonpos hsign]
      ring
    · dsimp [u]
      have hsign : 0≤t.val^3-t.val := by nlinarith [mul_nonneg (neg_nonneg.mpr ht) (sub_nonneg.mpr ht2)]
      rw [abs_of_nonpos ht,abs_of_nonneg hsign]
      ring
  rw [hc,hup]
  have hprod : 0≤(u-r)^2*(u+2*r) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [congrArg (fun z : ℝ => u*z) hr2,congrArg (fun z : ℝ => r*z) hr2]

private theorem cubic_cheb_bound (t : Interval (-1) 1) :
    |t.val^3-3/4*t.val|≤1/4 := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (show 0≤1+t.val by linarith [t.property.1]) (sq_nonneg (t.val-1/2))]
  · nlinarith [mul_nonneg (show 0≤1-t.val by linarith [t.property.2]) (sq_nonneg (t.val+1/2))]

/-- Math Workspace anchor: h-2bdcb8b1f5404545
The actual cubic interpolation errors in Exercise 9.5: exact uniform norms
for both equispaced nodes and the three Chebyshev roots. -/
theorem cubic_interpolation_error_comparison :
    let p : ℝ[X] := X^3
    let q₁ := Lagrange.interpolate Finset.univ symmetricNodes (fun j => p.eval (symmetricNodes j))
    let q₂ := Lagrange.interpolate Finset.univ chebThreeNodes (fun j => p.eval (chebThreeNodes j))
    ‖(p-q₁).toContinuousMapOn (Icc (-1:ℝ) 1)‖=2/(3*Real.sqrt 3) ∧
    ‖(p-q₂).toContinuousMapOn (Icc (-1:ℝ) 1)‖=1/4 ∧
    1/4<2/(3*Real.sqrt 3) := by
  dsimp only
  rw [lagrange_degree_next_error symmetricNodes sym_node_inj _ (by simp),
      lagrange_degree_next_error chebThreeNodes cheb_three_inj _ (by simp)]
  simp only [leadingCoeff_pow,leadingCoeff_X,one_pow,Polynomial.C_1,one_mul]
  refine ⟨?_,?_,?_⟩
  · apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      change |(Lagrange.nodal Finset.univ symmetricNodes).eval t.val|≤_
      rw [cubic_equispaced_nodal]
      exact cubic_equi_bound t
    · let r : ℝ := Real.sqrt 3/3
      have hr : 0<r := by dsimp [r]; positivity
      have hr2 : r^2=1/3 := by dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      have hr1 : r≤1 := by nlinarith
      let t : Interval (-1) 1 := ⟨r,by linarith,hr1⟩
      have h := ContinuousMap.norm_coe_le_norm
        ((Lagrange.nodal Finset.univ symmetricNodes).toContinuousMapOn (Icc (-1:ℝ) 1)) t
      change |(Lagrange.nodal Finset.univ symmetricNodes).eval r|≤_ at h
      rw [cubic_equispaced_nodal] at h
      have he : r^3-r= -(2*r/3) := by nlinarith [congrArg (fun z : ℝ => r*z) hr2]
      rw [he,abs_of_nonpos (by linarith),neg_neg] at h
      have hc : 2/(3*Real.sqrt 3)=2*r/3 := by
        dsimp [r]
        field_simp
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      rw [hc]
      exact h
  · apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
      intro t
      change |(Lagrange.nodal Finset.univ chebThreeNodes).eval t.val|≤_
      rw [cubic_cheb_nodal]
      exact cubic_cheb_bound t
    · let t : Interval (-1) 1 := ⟨1,by norm_num,le_rfl⟩
      have hh := ContinuousMap.norm_coe_le_norm
        ((Lagrange.nodal Finset.univ chebThreeNodes).toContinuousMapOn (Icc (-1:ℝ) 1)) t
      change |(Lagrange.nodal Finset.univ chebThreeNodes).eval 1|≤_ at hh
      rw [cubic_cheb_nodal] at hh
      norm_num at hh
      exact hh
  · apply (lt_div_iff₀ (by positivity : 0<3*Real.sqrt 3)).mpr
    have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
    have hnon := Real.sqrt_nonneg 3
    have hh : Real.sqrt 3≤2 := by nlinarith
    linarith


/-- Math Workspace anchor: h-c18f57e598251c76
The exact weights and both interpolants for the distinct data sets in Example 9.5. -/
theorem symmetric_barycentric_example :
    Lagrange.nodalWeight Finset.univ symmetricNodes 0=1/2 ∧
    Lagrange.nodalWeight Finset.univ symmetricNodes 1= -1 ∧
    Lagrange.nodalWeight Finset.univ symmetricNodes 2=1/2 ∧
    (∀ t : ℝ,(Lagrange.interpolate Finset.univ symmetricNodes (fun j : Index 2 => if j=1 then 0 else 1)).eval t=t^2) ∧
    (∀ t : ℝ,(Lagrange.interpolate Finset.univ symmetricNodes (fun j : Index 2 => if j=1 then -1 else 1)).eval t=2*t^2-1) := by
  have hw : Lagrange.nodalWeight Finset.univ symmetricNodes 0=1/2 ∧
    Lagrange.nodalWeight Finset.univ symmetricNodes 1= -1 ∧
    Lagrange.nodalWeight Finset.univ symmetricNodes 2=1/2 := by
    unfold Lagrange.nodalWeight
    constructor
    · rw [erase_zero,Finset.prod_pair f3_12]
      norm_num [symmetricNodes,f3_10,f3_20,f3_21]
    · constructor
      · rw [erase_one,Finset.prod_pair f3_02]
        norm_num [symmetricNodes,f3_10,f3_20,f3_21]
      · rw [erase_two,Finset.prod_pair f3_01]
        norm_num [symmetricNodes,f3_10,f3_20,f3_21]
  refine ⟨hw.1,hw.2.1,hw.2.2,?_,?_⟩
  · intro t
    obtain ⟨h0,h1,h2⟩ := symmetric_basis t
    simp only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C]
    rw [Fin.sum_univ_three]
    norm_num [f3_01,f3_21]
    change evalBasis symmetricNodes t 0+evalBasis symmetricNodes t 2=_
    rw [h0,h2]
    ring
  · intro t
    obtain ⟨h0,h1,h2⟩ := symmetric_basis t
    simp only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C]
    rw [Fin.sum_univ_three]
    norm_num [f3_01,f3_21]
    change evalBasis symmetricNodes t 0+(-evalBasis symmetricNodes t 1)+evalBasis symmetricNodes t 2=_
    rw [h0,h1,h2]
    ring


/-- Actual image interval endpoints under a nonzero-slope affine map,
including orientation reversal. -/
private def affLeft (a b k l : ℝ) : ℝ := min (k*a+l) (k*b+l)
private def affRight (a b k l : ℝ) : ℝ := max (k*a+l) (k*b+l)

private def affPoint {a b : ℝ} (k l : ℝ) (t : Interval a b) :
    Interval (affLeft a b k l) (affRight a b k l) where
  val := k*t.val+l
  property := by
    have ha := t.property.1
    have hb := t.property.2
    unfold affLeft affRight
    rcases le_total 0 k with hk|hk
    · have h₁ := mul_le_mul_of_nonneg_left ha hk
      have h₂ := mul_le_mul_of_nonneg_left hb hk
      exact ⟨(min_le_left _ _).trans (by linarith),(show k*t.val+l≤k*b+l by linarith).trans (le_max_right _ _)⟩
    · have h₁ := mul_le_mul_of_nonpos_left ha hk
      have h₂ := mul_le_mul_of_nonpos_left hb hk
      exact ⟨(min_le_right _ _).trans (by linarith),(show k*t.val+l≤k*a+l by linarith).trans (le_max_left _ _)⟩

private theorem aff_surjective (hab : a≤b) {k : ℝ} (hk : k≠0) (l : ℝ) :
    Function.Surjective (affPoint (a:=a) (b:=b) k l) := by
  intro y
  let t := (y.val-l)/k
  have hval : k*t+l=y.val := by dsimp [t]; field_simp; ring
  have hy1 : min (k*a+l) (k*b+l)≤y.val := y.property.1
  have hy2 : y.val≤ max (k*a+l) (k*b+l) := y.property.2
  have ht : t∈Icc a b := by
    rcases lt_or_gt_of_ne hk with hneg|hpos
    · have h₀ : k*b+l≤k*a+l := by nlinarith [mul_le_mul_of_nonpos_left hab hneg.le]
      rw [min_eq_right h₀] at hy1
      rw [max_eq_left h₀] at hy2
      constructor
      · by_contra! h
        have hh := mul_lt_mul_of_neg_left h hneg
        linarith [hy2]
      · by_contra! h
        have hh := mul_lt_mul_of_neg_left h hneg
        linarith [hy1]
    · have h₀ : k*a+l≤k*b+l := by nlinarith [mul_le_mul_of_nonneg_left hab hpos.le]
      rw [min_eq_left h₀] at hy1
      rw [max_eq_right h₀] at hy2
      constructor
      · by_contra! h
        have hh := mul_lt_mul_of_pos_left h hpos
        linarith [hy1]
      · by_contra! h
        have hh := mul_lt_mul_of_pos_left h hpos
        linarith [hy2]
  exact ⟨⟨t,ht⟩,Subtype.ext hval⟩

private theorem aff_inj {k : ℝ} (hk : k≠0) (l : ℝ) :
    Function.Injective (affPoint (a:=a) (b:=b) k l) := by
  intro t u h
  have hh : k*t.val+l=k*u.val+l := congrArg Subtype.val h
  apply Subtype.ext
  exact mul_left_cancel₀ hk (by linarith)

private theorem aff_basis (x : Index n → ℝ) (t k l : ℝ) (hk : k≠0) (j : Index n) :
    evalBasis (fun i => k*x i+l) (k*t+l) j=evalBasis x t j := by
  unfold evalBasis Lagrange.basis
  rw [eval_prod,eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X]
  rw [show k*x j+l-(k*x i+l)=k*(x j-x i) by ring,
      show k*t+l-(k*x i+l)=k*(t-x i) by ring,mul_inv_rev]
  by_cases h : x j-x i=0
  · simp [h]
  · field_simp [hk,h]

private theorem aff_norm_eq (hab : a≤b) {k : ℝ} (hk : k≠0) (l : ℝ)
    (f : C(Interval a b,ℝ)) (g : C(Interval (affLeft a b k l) (affRight a b k l),ℝ))
    (h : ∀ t,f t=g (affPoint k l t)) : ‖f‖=‖g‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    rw [h]
    exact ContinuousMap.norm_coe_le_norm g _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro u
    obtain ⟨t,rfl⟩ := aff_surjective hab hk l u
    rw [← h]
    exact ContinuousMap.norm_coe_le_norm f _

private theorem aff_poly_degree (k l : ℝ) :
    (Polynomial.C k*(X:ℝ[X])+Polynomial.C l).natDegree≤1 :=
  (natDegree_add_le_of_le ((natDegree_C_mul_le _ _).trans_eq natDegree_X) (by simp : (Polynomial.C l).natDegree≤0)).trans (by decide)

private theorem aff_comp_degree (p : ℝ[X]) (hp : p.natDegree≤n) (k l : ℝ) :
    (p.comp (Polynomial.C k*X+Polynomial.C l)).natDegree≤n := by
  exact natDegree_comp_le.trans (by
    have hh := Nat.mul_le_mul hp (aff_poly_degree k l)
    simpa using hh)

/-- Math Workspace anchor: h-f50d28c803c77d30
Exact Lebesgue constant and best approximation error are invariant under
every invertible affine transformation of the interval and all its nodes. -/
theorem affine_interpolation_invariance (hab : a<b) (x : Index n → Interval a b)
    {k : ℝ} (hk : k≠0) (l : ℝ)
    (f : C(Interval a b,ℝ)) (g : C(Interval (affLeft a b k l) (affRight a b k l),ℝ))
    (hg : ∀ t,f t=g (affPoint k l t)) :
    lebesgueConstant (fun j => (x j).val) a b=
      lebesgueConstant (fun j => (affPoint k l (x j)).val)
        (affLeft a b k l) (affRight a b k l) ∧
    best_error a b n f=best_error (affLeft a b k l) (affRight a b k l) n g := by
  constructor
  · unfold lebesgueConstant
    apply aff_norm_eq hab.le hk l
    intro t
    change ∑ j, |evalBasis (fun i => (x i).val) t.val j|=
      ∑ j, |evalBasis (fun i => k*(x i).val+l) (k*t.val+l) j|
    simp only [aff_basis _ _ _ _ hk]
  · obtain ⟨p,hp,hval,hbest⟩ := best_polynomial a b n f
    obtain ⟨q,hq,hqval,hqbest⟩ := best_polynomial (affLeft a b k l) (affRight a b k l) n g
    let p' := p.comp (Polynomial.C k⁻¹*X+Polynomial.C (-l/k))
    let q' := q.comp (Polynomial.C k*X+Polynomial.C l)
    have hp' : p'.natDegree≤n := aff_comp_degree p hp _ _
    have hq' : q'.natDegree≤n := aff_comp_degree q hq _ _
    have h₁ : ‖f-p.toContinuousMapOn (Icc a b)‖=
        ‖g-p'.toContinuousMapOn (Icc (affLeft a b k l) (affRight a b k l))‖ := by
      apply aff_norm_eq hab.le hk l
      intro t
      change f t-p.eval t.val=g (affPoint k l t)-p'.eval (k*t.val+l)
      rw [hg]
      unfold p'
      rw [eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X]
      congr 2
      field_simp [hk]
      ring
    have h₂ : ‖f-q'.toContinuousMapOn (Icc a b)‖=
        ‖g-q.toContinuousMapOn (Icc (affLeft a b k l) (affRight a b k l))‖ := by
      apply aff_norm_eq hab.le hk l
      intro t
      change f t-q'.eval t.val=g (affPoint k l t)-q.eval (k*t.val+l)
      rw [hg]
      simp [q',eval_comp,eval_add,eval_mul]
    apply le_antisymm
    · rw [← hval,← hqval,← h₂]
      exact hbest q' hq'
    · rw [← hqval,← hval,h₁]
      exact hqbest p' hp'

end
end MathLibrary.ApproximationTheory
