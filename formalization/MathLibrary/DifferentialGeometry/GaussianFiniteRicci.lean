import MathLibrary.DifferentialGeometry.GaussianWeightedBochner
import Mathlib.Data.Matrix.Mul

namespace MathLibrary.DifferentialGeometry.GaussianFiniteRicci
open InnerProductSpace Matrix
open scoped InnerProductSpace Real BigOperators
open MathLibrary.DifferentialGeometry.GaussianSoliton
  (potential potential_hasGradient potential_gradient potential_hessian)
open MathLibrary.DifferentialGeometry.GaussianWeightedBochner
  (actualRicci actual_ricci_zero weightedRicci weighted_ricci_read hessian potential_hessian_read)
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Genuine f(x)=|x|² on real Euclidean four-space. -/
def weight : E→ℝ := potential 2

theorem weight_read (x : E) : weight x=‖x‖^2 := by norm_num [weight,potential]

theorem weight_gradient (x : E) : gradient weight x=(2:ℝ) • x :=
  potential_gradient 2 x

theorem weight_hessian (x v w : E) : hessian weight x v w=2*inner ℝ v w :=
  potential_hessian_read 2 x v w

theorem weight_differential (x v : E) : fderiv ℝ weight x v=2*inner ℝ x v := by
  rw [weight,(potential_hasGradient 2 x).hasFDerivAt.fderiv,toDual_apply_apply,real_inner_smul_left]

/-- Actual infinite-dimensional Bakry–Émery Ricci, of the true flat
Cartesian metric, was constructed in the preceding formalized chapter. -/
theorem infinite_ricci (x v w : E) : weightedRicci 2 x v w=2*inner ℝ v w :=
  weighted_ricci_read 2 x v w

/-- Literal finite-dimensional tensor for N−n=8−4=4. -/
def finiteRicci (x v w : E) : ℝ :=
  weightedRicci 2 x v w-(fderiv ℝ weight x v)*(fderiv ℝ weight x w)/4

theorem finite_read (x v w : E) :
    finiteRicci x v w=2*inner ℝ v w-inner ℝ x v*inner ℝ x w := by
  rw [finiteRicci,infinite_ricci,weight_differential,weight_differential]
  ring

/-- The actual matrix in the canonical orthonormal Cartesian basis. -/
def finiteMatrix (x : E) : Matrix (Fin 4) (Fin 4) ℝ := fun i j=>
  finiteRicci x (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

theorem finite_matrix_read (x : E) :
    finiteMatrix x=(2:ℝ) • (1:Matrix (Fin 4) (Fin 4) ℝ)-Matrix.vecMulVec (fun i=>x i) (fun j=>x j) := by
  ext i j
  unfold finiteMatrix
  have H : inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i : E)
      (EuclideanSpace.basisFun (Fin 4) ℝ j : E)=(if i=j then 1 else 0) :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal i j
  have Hx (k : Fin 4) : inner ℝ x (EuclideanSpace.basisFun (Fin 4) ℝ k : E)=x k := by
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (Fin 4) ℝ x k
  rw [finite_read,H,Hx,Hx]
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]

/-- The genuine (1,1) operator obtained by metric raising of an index. -/
def finiteEndo (x v : E) : E := (2:ℝ) • v-inner ℝ x v • x

theorem endo_pair (x v w : E) : inner ℝ (finiteEndo x v) w=finiteRicci x v w := by
  rw [finiteEndo,inner_sub_left,real_inner_smul_left,real_inner_smul_left,finite_read]

theorem endo_smul (x v : E) (r : ℝ) : finiteEndo x (r • v)=r • finiteEndo x v := by
  simp [finiteEndo,smul_sub,smul_smul,real_inner_smul_right,mul_comm]

theorem transverse_eigen (x v : E) (hv : inner ℝ x v=0) :
    finiteEndo x v=(2:ℝ) • v := by simp [finiteEndo,hv]

theorem radial_eigen (x : E) : finiteEndo x x=(2-‖x‖^2) • x := by
  rw [finiteEndo,real_inner_self_eq_norm_sq,sub_smul]

def radialUnit (x : E) : E := ‖x‖⁻¹ • x

theorem radial_unit_eigen {x : E} (hx : x≠0) :
    ‖radialUnit x‖=1 ∧ finiteEndo x (radialUnit x)=(2-‖x‖^2) • radialUnit x := by
  refine ⟨norm_smul_inv_norm (𝕜:=ℝ) hx,?_⟩
  simp only [radialUnit,endo_smul,radial_eigen,smul_smul,mul_comm]

theorem origin_eigen (v : E) : finiteEndo 0 v=(2:ℝ) • v := by simp [finiteEndo]

theorem radial_quadratic (x : E) : finiteRicci x x x=(2-‖x‖^2)*‖x‖^2 := by
  rw [finite_read,real_inner_self_eq_norm_sq]
  ring

/-- Genuine Hilbert Cauchy bound for every vector, rather than a
stipulated minimum eigenvalue. -/
theorem quadratic_lower (x v : E) :
    (2-‖x‖^2)*‖v‖^2≤finiteRicci x v v := by
  have hc := abs_real_inner_le_norm x v
  have hn : 0≤‖x‖*‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : (inner ℝ x v)^2≤‖x‖^2*‖v‖^2 := by
    calc
      _ = |inner ℝ x v| * |inner ℝ x v| := by rw [←sq_abs,pow_two]
      _ ≤ (‖x‖*‖v‖)*(‖x‖*‖v‖) := mul_le_mul hc hc (abs_nonneg _) hn
      _ = _ := by ring
  rw [finite_read,real_inner_self_eq_norm_sq]
  nlinarith

/-- The tensor is positive definite precisely inside the sphere of
radius sqrt(2); positive definiteness is checked on all actual vectors. -/
theorem positive_iff (x : E) : (∀ v : E,v≠0→0<finiteRicci x v v) ↔ ‖x‖<Real.sqrt 2 := by
  have hp : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    by_contra! hx
    have hx0 : x≠0 := by
      intro hz
      rw [hz,norm_zero] at hx
      linarith
    have hsq : 2≤‖x‖^2 := by
      rw [←hs]
      exact sq_le_sq' (by linarith [norm_nonneg x]) hx
    have H := h x hx0
    rw [radial_quadratic] at H
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sq_nonneg _))) H
  · intro hx v hv
    have hsq : ‖x‖^2<2 := by
      rw [←hs]
      exact sq_lt_sq' (by linarith [norm_nonneg x]) hx
    exact (mul_pos (sub_pos.mpr hsq) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (quadratic_lower x v)

theorem radial_eigen_at_boundary {x : E} (hx : ‖x‖=Real.sqrt 2) : 2-‖x‖^2=0 := by
  rw [hx,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sub_self]

theorem radial_eigen_negative {x : E} (hx : Real.sqrt 2<‖x‖) : 2-‖x‖^2<0 := by
  have hs : (Real.sqrt 2)^2<‖x‖^2 := sq_lt_sq' (by linarith [norm_nonneg x,Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]) hx
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hs
  exact sub_neg.mpr hs

/-- Math Workspace anchor: h-023b3749ff6814bc
Exact exercise 51.4 including the true tensor, all radial and
transverse eigenvalues and the exact positive-definiteness threshold. -/
theorem original_exercise (x : E) :
    weight x=‖x‖^2 ∧
    (∀ v w,actualRicci x v w=0 ∧ hessian weight x v w=2*inner ℝ v w ∧
      weightedRicci 2 x v w=2*inner ℝ v w ∧
      finiteRicci x v w=2*inner ℝ v w-inner ℝ x v*inner ℝ x w ∧
      inner ℝ (finiteEndo x v) w=finiteRicci x v w) ∧
    finiteMatrix x=(2:ℝ) • (1:Matrix (Fin 4) (Fin 4) ℝ)-Matrix.vecMulVec (fun i=>x i) (fun j=>x j) ∧
    (∀ v,inner ℝ x v=0→finiteEndo x v=(2:ℝ) • v) ∧
    (x≠0→‖radialUnit x‖=1 ∧ finiteEndo x (radialUnit x)=(2-‖x‖^2) • radialUnit x) ∧
    (x=0→∀ v,finiteEndo x v=(2:ℝ) • v) ∧
    ((∀ v : E,v≠0→0<finiteRicci x v v) ↔ ‖x‖<Real.sqrt 2) ∧
    (‖x‖=Real.sqrt 2→2-‖x‖^2=0) ∧
    (Real.sqrt 2<‖x‖→2-‖x‖^2<0) := by
  refine ⟨weight_read x,?_,finite_matrix_read x,transverse_eigen x,radial_unit_eigen,?_,
    positive_iff x,radial_eigen_at_boundary,radial_eigen_negative⟩
  · intro v w
    exact ⟨actual_ricci_zero x v w,weight_hessian x v w,infinite_ricci x v w,
      finite_read x v w,endo_pair x v w⟩
  · intro hx v
    rw [hx,origin_eigen]

end
end MathLibrary.DifferentialGeometry.GaussianFiniteRicci
