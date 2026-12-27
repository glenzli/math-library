import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A change of torsion with the same affinely parametrized geodesics

The global coordinates on the real plane identify tangent vectors with
pairs of reals. A constant Christoffel term is a bilinear map on pairs.
We use the ordinary Fréchet derivative for vector fields and the
one-variable derivative for curves. The original connection has zero
Christoffel term.
-/

namespace MathLibrary.Geometry.ProjectiveConnections.FlatCounterexamples

noncomputable section

abbrev Plane := ℝ × ℝ

/-- Christoffel data for a connection with constant coefficients in these coordinates. -/
abbrev ConstantChristoffel := Plane →ₗ[ℝ] Plane →ₗ[ℝ] Plane

def e1 : Plane := (1, 0)

def e2 : Plane := (0, 1)

def flat_coefficients : ConstantChristoffel := 0

/-- Math Workspace anchor: #h-aa712ffdce9f552b

The determinant of the two input vectors, in the first coordinate direction. -/
def skew_tensor : ConstantChristoffel :=
  LinearMap.mk₂ ℝ (fun u v => (u.1 * v.2 - u.2 * v.1, 0))
    (fun u v w => by
      apply Prod.ext
      · simp
        ring
      · simp)
    (fun c u v => by
      apply Prod.ext
      · simp [smul_eq_mul]
        ring
      · simp)
    (fun u v w => by
      apply Prod.ext
      · simp
        ring
      · simp)
    (fun c u v => by
      apply Prod.ext
      · simp [smul_eq_mul]
        ring
      · simp)

theorem skew_tensor_apply (u v : Plane) :
    skew_tensor u v = (u.1 * v.2 - u.2 * v.1, 0) := rfl

@[simp] theorem skew_tensor_self (v : Plane) : skew_tensor v v = 0 := by
  simp [skew_tensor_apply, mul_comm]

theorem skew_tensor_swap (u v : Plane) : skew_tensor v u = -skew_tensor u v := by
  apply Prod.ext
  · simp [skew_tensor_apply]
    ring
  · simp [skew_tensor_apply]

def skew_coefficients : ConstantChristoffel := flat_coefficients + skew_tensor

/-- The covariant derivative of Y along X in the global coordinate chart. -/
def covariant_derivative (Γ : ConstantChristoffel) (X Y : Plane → Plane) (p : Plane) : Plane :=
  fderiv ℝ Y p (X p) + Γ (X p) (Y p)

theorem skew_covariant_derivative (X Y : Plane → Plane) (p : Plane) :
    covariant_derivative skew_coefficients X Y p =
      covariant_derivative flat_coefficients X Y p + skew_tensor (X p) (Y p) := by
  simp only [covariant_derivative, skew_coefficients, LinearMap.add_apply]
  abel

/-- Covariant acceleration, using the derivatives within the parameter set. -/
def covariant_acceleration_within (Γ : ConstantChristoffel) (γ : ℝ → Plane)
    (s : Set ℝ) (t : ℝ) : Plane :=
  let velocity := derivWithin γ s
  derivWithin velocity s t + Γ (velocity t) (velocity t)

theorem flat_covariant_acceleration_within (γ : ℝ → Plane) (s : Set ℝ) (t : ℝ) :
    covariant_acceleration_within flat_coefficients γ s t =
      derivWithin (derivWithin γ s) s t := by
  simp [covariant_acceleration_within, flat_coefficients]

/-- Math Workspace anchor: #h-aa712ffdce9f552b

The two covariant accelerations along a curve agree at each parameter. -/
theorem skew_covariant_acceleration_eq_flat (γ : ℝ → Plane) (s : Set ℝ) (t : ℝ) :
    covariant_acceleration_within skew_coefficients γ s t =
      covariant_acceleration_within flat_coefficients γ s t := by
  simp only [covariant_acceleration_within, skew_coefficients, LinearMap.add_apply,
    skew_tensor_self, add_zero]

/-- The affine geodesic equation on a parameter set with unique within derivatives. -/
def IsAffineGeodesicOn (Γ : ConstantChristoffel) (γ : ℝ → Plane) (s : Set ℝ) : Prop :=
  UniqueDiffOn ℝ s ∧ ContDiffOn ℝ 2 γ s ∧
    ∀ t ∈ s, covariant_acceleration_within Γ γ s t = 0

/-- Math Workspace anchor: #h-aa712ffdce9f552b

The very same C² parameterized curve solves the geodesic equation for either connection. -/
theorem skew_affine_geodesic_iff_flat (γ : ℝ → Plane) (s : Set ℝ) :
    IsAffineGeodesicOn skew_coefficients γ s ↔ IsAffineGeodesicOn flat_coefficients γ s := by
  simp only [IsAffineGeodesicOn, skew_covariant_acceleration_eq_flat]

/-- Torsion computed from the coordinate covariant derivative and the actual vector-field bracket. -/
def coordinate_torsion (Γ : ConstantChristoffel) (X Y : Plane → Plane) (p : Plane) : Plane :=
  covariant_derivative Γ X Y p - covariant_derivative Γ Y X p - VectorField.lieBracket ℝ X Y p

theorem coordinate_torsion_eq_antisym (Γ : ConstantChristoffel) (X Y : Plane → Plane) (p : Plane) :
    coordinate_torsion Γ X Y p = Γ (X p) (Y p) - Γ (Y p) (X p) := by
  simp only [coordinate_torsion, covariant_derivative, VectorField.lieBracket_eq]
  abel

theorem flat_torsion (X Y : Plane → Plane) (p : Plane) :
    coordinate_torsion flat_coefficients X Y p = 0 := by
  simp [coordinate_torsion_eq_antisym, flat_coefficients]

theorem coordinate_torsion_difference (Γ B : ConstantChristoffel)
    (X Y : Plane → Plane) (p : Plane) :
    coordinate_torsion (Γ + B) X Y p - coordinate_torsion Γ X Y p =
      B (X p) (Y p) - B (Y p) (X p) := by
  simp only [coordinate_torsion_eq_antisym, LinearMap.add_apply]
  abel

/-- Math Workspace anchor: #h-aa712ffdce9f552b

The skew perturbation contributes twice its value to torsion. -/
theorem skew_torsion (X Y : Plane → Plane) (p : Plane) :
    coordinate_torsion skew_coefficients X Y p = (2 : ℝ) • skew_tensor (X p) (Y p) := by
  have change_torsion := coordinate_torsion_difference flat_coefficients skew_tensor X Y p
  rw [flat_torsion, sub_zero, skew_tensor_swap (X p) (Y p), sub_neg_eq_add,
    ← two_smul ℝ] at change_torsion
  exact change_torsion

/-- Math Workspace anchor: #h-aa712ffdce9f552b

The torsion on the ordered pair of coordinate fields is twice the first basis vector. -/
theorem skew_torsion_on_basis (p : Plane) :
    coordinate_torsion skew_coefficients (fun _ => e1) (fun _ => e2) p = (2 : ℝ) • e1 := by
  rw [skew_torsion, skew_tensor_apply]
  apply Prod.ext <;> norm_num [e1, e2, smul_eq_mul]

/-- Math Workspace anchor: #h-aa712ffdce9f552b

The new torsion differs from the flat torsion at every point on this ordered basis pair. -/
theorem skew_torsion_on_basis_ne_flat (p : Plane) :
    coordinate_torsion skew_coefficients (fun _ => e1) (fun _ => e2) p ≠
      coordinate_torsion flat_coefficients (fun _ => e1) (fun _ => e2) p := by
  rw [skew_torsion_on_basis, flat_torsion]
  intro h
  have hfirst := congrArg Prod.fst h
  norm_num [e1, smul_eq_mul] at hfirst

end

end MathLibrary.Geometry.ProjectiveConnections.FlatCounterexamples
