import MathLibrary.DifferentialGeometry.GeodesicPlaneExamples

namespace MathLibrary.DifferentialGeometry.ProjectiveDifference
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.ConnectionExamples hiding J
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicReparam
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples

noncomputable section
variable {I : Opens ℝ}

/-- Math Workspace anchor: h-91c47bab77cf04a2
The actual coefficients of the specified symmetric connection difference.
Only the first component of the mixed term is changed in the second case. -/
def entry (changed : Bool) (k i j : Fin 2) : ℝ :=
  if k=0 then
    if i=j then (if i=0 then 2 else 0) else (if changed then -1 else -2)
  else
    if i=j then (if i=1 then -4 else 0) else 1

def projectiveConnection (changed : Bool) : Connection wholeDomain :=
  ofCoefficients (fun k i j => realScalar (entry changed k i j))

theorem coefficient_reading (changed : Bool) (p : Whole) (k i j : Fin 2) :
    coefficients (projectiveConnection changed) k i j p = entry changed k i j := by
  rw [projectiveConnection,ofCoefficients_coefficients,realScalar_apply]

theorem connection_torsion_free (changed : Bool) : TorsionFree (projectiveConnection changed) := by
  apply (torsion_iff _).mpr
  intro i j k
  apply ContMDiffMap.ext
  intro p
  rw [coefficient_reading,coefficient_reading]
  fin_cases i <;> fin_cases j <;> rfl

def tensor (changed : Bool) (p : Whole) (v w : Tangent Plane p) : Tangent Plane p :=
  ∑ k, (∑ i, ∑ j, entry changed k i j * (tangentBasis p).repr v i *
      (tangentBasis p).repr w j) • tangentBasis p k

theorem tensor_reading (changed : Bool) (p : Whole) (v w : Tangent Plane p) (k : Fin 2) :
    (tangentBasis p).repr (tensor changed p v w) k =
      ∑ i, ∑ j, entry changed k i j * (tangentBasis p).repr v i * (tangentBasis p).repr w j := by
  fin_cases k <;> simp [tensor,smul_eq_mul,Basis.repr_self]

theorem tensor_add_first (changed : Bool) (p : Whole) (u v w : Tangent Plane p) :
    tensor changed p (u+v) w = tensor changed p u w + tensor changed p v w := by
  apply (tangentBasis p).repr.injective
  ext k
  simp only [tensor_reading,map_add,Finsupp.add_apply,Fin.sum_univ_two]
  ring

theorem tensor_add_second (changed : Bool) (p : Whole) (u v w : Tangent Plane p) :
    tensor changed p u (v+w) = tensor changed p u v + tensor changed p u w := by
  apply (tangentBasis p).repr.injective
  ext k
  simp only [tensor_reading,map_add,Finsupp.add_apply,Fin.sum_univ_two]
  ring

theorem tensor_smul_first (changed : Bool) (p : Whole) (r : ℝ) (v w : Tangent Plane p) :
    tensor changed p (r • v) w = r • tensor changed p v w := by
  apply (tangentBasis p).repr.injective
  ext k
  simp only [tensor_reading,map_smul,Finsupp.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem tensor_smul_second (changed : Bool) (p : Whole) (r : ℝ) (v w : Tangent Plane p) :
    tensor changed p v (r • w) = r • tensor changed p v w := by
  apply (tangentBasis p).repr.injective
  ext k
  simp only [tensor_reading,map_smul,Finsupp.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem tensor_symmetric (changed : Bool) (p : Whole) (v w : Tangent Plane p) :
    tensor changed p v w = tensor changed p w v := by
  apply (tangentBasis p).repr.injective
  ext k
  simp only [tensor_reading,Fin.sum_univ_two]
  cases changed <;> fin_cases k <;> norm_num [entry] <;> ring

theorem tensor_basis_reading (changed : Bool) (p : Whole) (k i j : Fin 2) :
    (tangentBasis p).repr (tensor changed p (tangentBasis p i) (tangentBasis p j)) k =
      entry changed k i j := by
  rw [tensor_reading]
  simp only [Basis.repr_self,Finsupp.single_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- It is indeed the pointwise difference of the two genuine connections. -/
theorem tensor_actual (changed : Bool) (p : Whole)
    (X Y : CoordinateConnection.Field wholeDomain) :
    tensor changed p (realize X p) (realize Y p) =
      realize ((projectiveConnection changed).nabla X Y) p - realize (D.nabla X Y) p := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [tensor_reading,map_sub,Finsupp.sub_apply,realize_coordinate,realize_coordinate,
    nabla_formula,D_formula]
  simp only [realize_coordinate,connectionFormula,Fin.sum_univ_two,ContMDiffMap.coe_add,ContMDiffMap.coe_mul,Pi.add_apply,Pi.mul_apply,coefficient_reading]
  ring

/-- Actual cotangent field dx¹−2dx² on the true curve-quotient tangent spaces. -/
def psi (p : Whole) : Tangent Plane p →ₗ[ℝ] ℝ :=
  wholeDx 0 p - (2:ℝ) • wholeDx 1 p

theorem psi_reading (p : Whole) (v : Tangent Plane p) :
    psi p v = (tangentBasis p).repr v 0 - 2*(tangentBasis p).repr v 1 := by
  simp only [psi,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,wholeDx_actual,
    dx_component,tangent_reading]

theorem psi_basis (p : Whole) :
    psi p (tangentBasis p 0)=1 ∧ psi p (tangentBasis p 1)= -2 := by
  simp [psi_reading,Basis.repr_self]

theorem tensor_pure_trace (p : Whole) (v w : Tangent Plane p) :
    tensor false p v w = psi p v • w + psi p w • v := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [tensor_reading]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    psi_reading,Fin.sum_univ_two]
  fin_cases k <;> norm_num [entry] <;> ring

theorem original_tensor_values (p : Whole) :
    tensor false p (tangentBasis p 0) (tangentBasis p 0) = (2:ℝ) • tangentBasis p 0 ∧
    tensor false p (tangentBasis p 1) (tangentBasis p 1) = (-4:ℝ) • tangentBasis p 1 ∧
    tensor false p (tangentBasis p 0) (tangentBasis p 1) =
      (-2:ℝ) • tangentBasis p 0 + tangentBasis p 1 := by
  rcases psi_basis p with ⟨h0,h1⟩
  rw [tensor_pure_trace,tensor_pure_trace,tensor_pure_trace,h0,h1]
  constructor
  · rw [← add_smul]; norm_num
  constructor
  · rw [← add_smul]; norm_num
  · rw [one_smul,add_comm]

theorem changed_mixed_value (p : Whole) :
    tensor true p (tangentBasis p 0) (tangentBasis p 1) =
      -(tangentBasis p 0) + tangentBasis p 1 := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [tensor_basis_reading]
  fin_cases k <;> norm_num [entry,Basis.repr_self,Finsupp.single_apply]

theorem psi_smooth_coordinates (i : Fin 2) :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞ (fun p : Whole => psi p (tangentBasis p i)) := by
  fin_cases i
  · exact (contMDiff_const : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞
      (fun _ : Whole => (1:ℝ))).congr (fun p => (psi_basis p).1)
  · exact (contMDiff_const : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞
      (fun _ : Whole => (-2:ℝ))).congr (fun p => (psi_basis p).2)

theorem psi_unique (p : Whole) (q : Tangent Plane p →ₗ[ℝ] ℝ)
    (h : ∀ v w, tensor false p v w = q v • w + q w • v) : q = psi p := by
  apply (tangentBasis p).ext
  intro i
  have H := congrArg (fun v : Tangent Plane p => (tangentBasis p).repr v i)
    (h (tangentBasis p i) (tangentBasis p i))
  dsimp only at H
  rw [tensor_basis_reading] at H
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Basis.repr_self,Finsupp.single_apply] at H
  fin_cases i <;> norm_num [entry,psi_reading,Basis.repr_self,Finsupp.single_apply] at H ⊢ <;> linarith

def diagonalVelocity (p : Whole) : Tangent Plane p :=
  tangentBasis p 0 + tangentBasis p 1

theorem diagonal_components (p : Whole) (i : Fin 2) :
    (tangentBasis p).repr (diagonalVelocity p) i=1 := by
  fin_cases i <;> simp [diagonalVelocity,Basis.repr_self]

theorem changed_tensor_diagonal (p : Whole) :
    tensor true p (diagonalVelocity p) (diagonalVelocity p) = (-2:ℝ) • tangentBasis p 1 := by
  apply (tangentBasis p).repr.injective
  ext i
  rw [tensor_reading]
  simp only [diagonal_components,Fin.sum_univ_two,map_smul,Finsupp.smul_apply,smul_eq_mul,
    Basis.repr_self,Finsupp.single_apply]
  fin_cases i <;> norm_num [entry]

theorem changed_not_parallel (p : Whole) :
    ¬ ∃ r : ℝ, tensor true p (diagonalVelocity p) (diagonalVelocity p) = r • diagonalVelocity p := by
  rintro ⟨r,hr⟩
  rw [changed_tensor_diagonal] at hr
  have h0 := congrArg (fun v : Tangent Plane p => (tangentBasis p).repr v 0) hr
  have h1 := congrArg (fun v : Tangent Plane p => (tangentBasis p).repr v 1) hr
  simp [map_smul,Finsupp.smul_apply,smul_eq_mul,Basis.repr_self,diagonal_components] at h0 h1
  linarith

/-- The actual straight diagonal of the original flat connection. -/
def diagonalLine : C2Curve wholeDomain realTime :=
  planeCurve realTime id id contDiff_id.contDiffOn contDiff_id.contDiffOn

theorem diagonal_velocity (t : ℝ) : deriv diagonalLine.x t = planePoint 1 1 :=
  (plane_hasDeriv (hasDerivAt_id t) (hasDerivAt_id t)).deriv

theorem diagonal_second (t : ℝ) (k : Fin 2) :
    deriv (fun r => deriv diagonalLine.x r k) t=0 := by
  simp only [diagonal_velocity,deriv_const]

def isAffine (c : Connection wholeDomain) (γ : C2Curve wholeDomain I) : Prop :=
  ∀ t : ↥I, covDerivative c γ.toC1Curve (velocityAlong γ) t=0

theorem acceleration_components (c : Connection wholeDomain) (γ : C2Curve wholeDomain I)
    (t : ↥I) (k : Fin 2) :
    (tangentBasis (point γ.toC1Curve t)).repr
      (covDerivative c γ.toC1Curve (velocityAlong γ) t) k =
      deriv (fun s => deriv γ.x s k) t +
      ∑ i, ∑ j, coefficients c k i j (point γ.toC1Curve t) * deriv γ.x t i * deriv γ.x t j := by
  rw [velocityAlong,covDerivative_formula]

theorem acceleration_difference (changed : Bool) (γ : C2Curve wholeDomain I) (t : ↥I) :
    covDerivative (projectiveConnection changed) γ.toC1Curve (velocityAlong γ) t -
      covDerivative D γ.toC1Curve (velocityAlong γ) t =
      tensor changed (point γ.toC1Curve t) (curveVelocity γ.toC1Curve t)
        (curveVelocity γ.toC1Curve t) := by
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  rw [map_sub,Finsupp.sub_apply,acceleration_components,acceleration_components,
    tensor_reading, D_coeff]
  simp only [coefficient_reading,velocity_reading,Fin.sum_univ_two,Pi.zero_apply,
    ContMDiffMap.coe_zero,zero_mul,add_zero]
  ring

theorem pure_trace_acceleration (γ : C2Curve wholeDomain I) (t : ↥I) :
    covDerivative (projectiveConnection false) γ.toC1Curve (velocityAlong γ) t -
      covDerivative D γ.toC1Curve (velocityAlong γ) t =
      (2 * psi (point γ.toC1Curve t) (curveVelocity γ.toC1Curve t)) • curveVelocity γ.toC1Curve t := by
  rw [acceleration_difference,tensor_pure_trace,← add_smul,two_mul]

theorem diagonal_flat_affine : isAffine D diagonalLine := by
  intro t
  apply (tangentBasis (point diagonalLine.toC1Curve t)).repr.injective
  ext k
  rw [acceleration_components,diagonal_second,D_coeff,map_zero,Finsupp.zero_apply]
  simp

/-- No actual regular local reparameterization of the straight diagonal can
be affine for the changed connection.  The two component equations force
φ'²=0 at every affine point. -/
theorem changed_reparam_not_affine (φ : TimeMap realTime I) (t : ↥I)
    (h : deriv φ.f t ≠ 0) :
    ¬ isAffine (projectiveConnection true) (reparam diagonalLine φ) := by
  intro H
  have h0 := congrArg (fun v : Tangent Plane (point (reparam diagonalLine φ).toC1Curve t) =>
    (tangentBasis (point (reparam diagonalLine φ).toC1Curve t)).repr v 0) (H t)
  have h1 := congrArg (fun v : Tangent Plane (point (reparam diagonalLine φ).toC1Curve t) =>
    (tangentBasis (point (reparam diagonalLine φ).toC1Curve t)).repr v 1) (H t)
  dsimp only at h0 h1
  rw [acceleration_components,reparam_second,diagonal_second] at h0 h1
  simp only [coefficient_reading,reparam_velocity_component,diagonal_velocity,Fin.sum_univ_two] at h0 h1
  norm_num [entry,point_x,point_y] at h0 h1
  exact h (by nlinarith)

end
end MathLibrary.DifferentialGeometry.ProjectiveDifference
