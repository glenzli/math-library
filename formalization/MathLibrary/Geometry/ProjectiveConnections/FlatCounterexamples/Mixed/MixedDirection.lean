import MathLibrary.Geometry.ProjectiveConnections.FlatCounterexamples.Skew.SkewTorsion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-!
# Axis lines and the mixed-direction obstruction in the flat plane

For the specified constant perturbation of the flat connection, the two
coordinate-axis directions are geodesic. The difference of the two
acceleration coordinates detects the transverse acceleration of any
regular parametrization of a diagonal line.
-/

open Filter
open scoped Topology

namespace MathLibrary.Geometry.ProjectiveConnections.FlatCounterexamples

noncomputable section

/-- The symmetric constant tensor with mixed basis terms both equal to (1, 0). -/
def mixedDirectionTensor : Plane →ₗ[ℝ] Plane →ₗ[ℝ] Plane :=
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  x.smulRight (y.smulRight ((1, 0) : Plane)) +
    y.smulRight (x.smulRight ((1, 0) : Plane))

theorem mixed_direction_tensor_apply (v w : Plane) :
    mixedDirectionTensor v w = (v.1 * w.2 + v.2 * w.1, 0) := by
  simp [mixedDirectionTensor, smul_eq_mul]

theorem mixed_direction_tensor_symmetric (v w : Plane) :
    mixedDirectionTensor v w = mixedDirectionTensor w v := by
  rw [mixed_direction_tensor_apply, mixed_direction_tensor_apply]
  congr 1
  ring

/-- The covariant acceleration for the connection D + A in the flat coordinates. -/
def mixedDirectionAcceleration (γ : ℝ → Plane) (s : ℝ) : Plane :=
  deriv (deriv γ) s + mixedDirectionTensor (deriv γ s) (deriv γ s)

/-- A line through q with direction v and scalar parameter u. -/
def lineWithParameter (q v : Plane) (u : ℝ → ℝ) (s : ℝ) : Plane :=
  q + u s • v

private theorem line_velocity (q v : Plane) {u : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) :
    deriv (lineWithParameter q v u) s = deriv u s • v := by
  have hcurve : HasDerivAt (lineWithParameter q v u) (deriv u s • v) s :=
    (hu.hasDerivAt.smul_const v).const_add q
  exact hcurve.deriv

private theorem affine_line_velocity (q v : Plane) :
    deriv (fun t : ℝ => q + t • v) = fun _ => v := by
  funext t
  have hcurve : HasDerivAt (fun s : ℝ => q + s • v) ((1 : ℝ) • v) t :=
    ((hasDerivAt_id t).smul_const v).const_add q
  simpa only [one_smul] using hcurve.deriv

theorem flat_affine_line_acceleration (q v : Plane) (s : ℝ) :
    deriv (deriv (fun t : ℝ => q + t • v)) s = 0 := by
  rw [affine_line_velocity]
  simp

/--
Math Workspace anchor: #h-42dfdabca0414aa0

Affine straight lines with either coordinate-axis direction still have
zero covariant acceleration, at every base point and constant speed.
-/
theorem coordinate_axis_lines_geodesic (q : Plane) (speed s : ℝ) :
    mixedDirectionAcceleration (fun t : ℝ => q + t • ((speed, 0) : Plane)) s = 0 ∧
      mixedDirectionAcceleration (fun t : ℝ => q + t • ((0, speed) : Plane)) s = 0 := by
  constructor <;> rw [mixedDirectionAcceleration, affine_line_velocity] <;>
    simp [mixed_direction_tensor_apply]

theorem mixed_diagonal_tensor :
    mixedDirectionTensor ((1, 1) : Plane) ((1, 1) : Plane) = ((2, 0) : Plane) := by
  norm_num [mixed_direction_tensor_apply]

theorem mixed_diagonal_tensor_not_collinear (k : ℝ) :
    mixedDirectionTensor ((1, 1) : Plane) ((1, 1) : Plane) ≠ k • ((1, 1) : Plane) := by
  intro heq
  rw [mixed_diagonal_tensor] at heq
  have hk : k = 0 := by
    simpa [smul_eq_mul] using (congrArg Prod.snd heq).symm
  rw [hk, zero_smul] at heq
  have h₂ : (2 : ℝ) = 0 := congrArg Prod.fst heq
  norm_num at h₂

private theorem line_acceleration (q v : Plane) {u : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u s) :
    mixedDirectionAcceleration (lineWithParameter q v u) s =
      deriv (deriv u) s • v + mixedDirectionTensor (deriv u s • v) (deriv u s • v) := by
  have near : deriv (lineWithParameter q v u) =ᶠ[𝓝 s] fun t => deriv u t • v := by
    filter_upwards [hu.eventually (by norm_num)] with t ht
    exact line_velocity q v (ht.differentiableAt (by norm_num))
  have hderiv : DifferentiableAt ℝ (deriv u) s :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hsecond := near.deriv_eq.trans (hderiv.hasDerivAt.smul_const v).deriv
  rw [mixedDirectionAcceleration, hsecond, line_velocity q v (hu.differentiableAt (by norm_num))]

/--
Math Workspace anchor: #h-42dfdabca0414aa0

The diagonal line has the stated covariant acceleration for every C²
scalar change of parameter at the point.
-/
theorem mixed_direction_acceleration_coordinates (q : Plane) {u : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u s) :
    mixedDirectionAcceleration (lineWithParameter q ((1, 1) : Plane) u) s =
      (deriv (deriv u) s + 2 * (deriv u s) ^ 2, deriv (deriv u) s) := by
  rw [line_acceleration q ((1, 1) : Plane) hu, mixed_direction_tensor_apply]
  ext <;> simp [smul_eq_mul]
  ring

theorem mixed_direction_transverse_acceleration (q : Plane) {u : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u s) :
    let a := mixedDirectionAcceleration (lineWithParameter q ((1, 1) : Plane) u) s
    a.1 - a.2 = 2 * (deriv u s) ^ 2 := by
  dsimp only
  rw [mixed_direction_acceleration_coordinates q hu]
  ring

/--
Math Workspace anchor: #h-42dfdabca0414aa0

At each point with nonzero speed, a C² parametrization of the diagonal
line has nonzero covariant acceleration in the perturbed connection.
-/
theorem mixed_direction_reparametrization_not_geodesic_at (q : Plane)
    {u : ℝ → ℝ} {s : ℝ} (hu : ContDiffAt ℝ 2 u s) (hreg : deriv u s ≠ 0) :
    mixedDirectionAcceleration (lineWithParameter q ((1, 1) : Plane) u) s ≠ 0 := by
  intro hzero
  have hz : 2 * (deriv u s) ^ 2 = 0 := by
    simpa [hzero] using (mixed_direction_transverse_acceleration q hu).symm
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hreg)) hz

/--
Math Workspace anchor: #h-42dfdabca0414aa0

No regular C² reparametrization on a nonempty open interval turns the
flat diagonal line into an affine geodesic for D + A.
-/
theorem mixed_direction_no_geodesic_reparametrization (q : Plane)
    {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u I) (hreg : ∀ s ∈ I, deriv u s ≠ 0) :
    ¬ ∀ s ∈ I, mixedDirectionAcceleration (lineWithParameter q ((1, 1) : Plane) u) s = 0 := by
  intro hgeodesic
  obtain ⟨s, hs⟩ := hIne
  exact mixed_direction_reparametrization_not_geodesic_at q (hu.contDiffAt (hI.mem_nhds hs))
    (hreg s hs) (hgeodesic s hs)

end

end MathLibrary.Geometry.ProjectiveConnections.FlatCounterexamples
