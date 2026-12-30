import MathLibrary.DifferentialGeometry.FiberMoment
import MathLibrary.DifferentialGeometry.SphereTube

namespace MathLibrary.DifferentialGeometry.CurveTube4
open Set MeasureTheory Metric Matrix
open scoped Topology Interval ContDiff

noncomputable section

open MathLibrary.DifferentialGeometry.FiberMoment
  (E ballMeasure omega mass actual_mass onBall_integrable ball_invariant)
abbrev Normal := E 2
abbrev Ambient := E 3
abbrev Mat1 := Matrix (Fin 1) (Fin 1) ℝ

/-- The true one-dimensional shape-operator matrix is linear in the actual
three-dimensional normal displacement z. -/
abbrev Shape := Normal→ₗ[ℝ] Mat1

def density (S : Shape) (z : Normal) : ℝ := Matrix.det (1-S z)

theorem density_expand (S : Shape) (z : Normal) :
    density S z=1-Matrix.trace (S z) := by
  rw [density,Matrix.det_fin_one,Matrix.trace_fin_one]
  simp

theorem trace_odd (S : Shape) (z : Normal) :
    Matrix.trace (S (-z))= -Matrix.trace (S z) := by
  rw [map_neg,Matrix.trace_neg]

theorem trace_continuous (S : Shape) : Continuous (fun z=>Matrix.trace (S z)) := by
  simp_rw [Matrix.trace_fin_one]
  have H : Continuous S := S.continuous_of_finiteDimensional
  exact (continuous_apply 0).comp ((continuous_apply 0).comp H)

/-- A genuine volume-preserving linear isometry z↦−z preserves the disk
but negates its linear trace, hence the actual odd integral is zero. -/
theorem trace_integral_zero (S : Shape) (e : ℝ) :
    (∫ z,Matrix.trace (S z) ∂ballMeasure 2 e)=0 := by
  have H := ball_invariant (LinearIsometryEquiv.neg ℝ : Normal ≃ₗᵢ[ℝ] Normal)
    e (fun z=>Matrix.trace (S z))
  change (∫ z,Matrix.trace (S (-z)) ∂ballMeasure 2 e)=_ at H
  simp_rw [trace_odd] at H
  rw [integral_neg] at H
  linarith

theorem omega_three : omega 2=4*Real.pi/3 := by
  unfold omega
  have H := MathLibrary.DifferentialGeometry.SphereTube.ball_volume (0:Normal)
    (r:=1) one_pos
  simpa using H

theorem fiber_mass (S : Shape) {e : ℝ} (he : 0<e) :
    (∫ z,density S z ∂ballMeasure 2 e)=4*Real.pi/3*e^3 := by
  have hC : Integrable (fun _ : Normal=>(1:ℝ)) (ballMeasure 2 e) :=
    onBall_integrable e continuous_const
  have hS : Integrable (fun z=>Matrix.trace (S z)) (ballMeasure 2 e) :=
    onBall_integrable e (trace_continuous S)
  simp_rw [density_expand]
  rw [integral_sub hC hS,integral_const,smul_eq_mul,mul_one,actual_mass 2 he,
    trace_integral_zero,sub_zero,mass,omega_three]

/-- The numerical fiber integral needs no preferred normal basis, since
normal coordinate changes are true linear isometries. -/
theorem fiber_basis_invariant (S : Shape) (Q : Normal ≃ₗᵢ[ℝ] Normal) (e : ℝ) :
    (∫ z,density S (Q z) ∂ballMeasure 2 e)=(∫ z,density S z ∂ballMeasure 2 e) :=
  ball_invariant Q e (density S)

/-- The source formula (37.1) integrates its actual Jacobian over genuine
arc-length measure; a local normal frame may be chosen independently in
each fiber, as its integral is independent of these choices. -/
def normalVolume (l : ℝ) (S : ℝ→Shape) (e : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..l,∫ z,density (S t) z ∂ballMeasure 2 e

/-- Math Workspace anchor: h-dd2b0e33cf33bd99
The exact three-dimensional disk factor times the curve length, with no
curvature correction. Formula (37.1) is the stated normal-coordinate
premise of this exercise, not a newly assumed equality to the answer. -/
theorem curve_volume_formula (l : ℝ) (S : ℝ→Shape) {e : ℝ} (he : 0<e) :
    normalVolume l S e=4*Real.pi*e^3*l/3 := by
  unfold normalVolume
  simp_rw [fiber_mass _ he]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

/-- True smooth embedded closed unit-speed curve in ambient ℝ⁴. The
coordinate integration theorem is applied only at an admissible radius,
as in the textbook. -/
structure ClosedArc where
  l : ℝ
  length_pos : 0<l
  γ : ℝ→Ambient
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ l
  unit_speed : ∀ t∈Icc 0 l, ‖deriv γ t‖=1
  embedded : InjOn γ (Ico 0 l)

def actualLength (C : ClosedArc) : ℝ := ∫ t in (0:ℝ)..C.l,‖deriv C.γ t‖

theorem actual_length (C : ClosedArc) : actualLength C=C.l := by
  unfold actualLength
  have H : (∫ t in (0:ℝ)..C.l,‖deriv C.γ t‖)=(∫ _ in (0:ℝ)..C.l,(1:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le C.length_pos.le] at ht
    exact C.unit_speed t ht
  rw [H,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

def curveSet (C : ClosedArc) : Set Ambient := C.γ '' Icc 0 C.l

def actualTube (C : ClosedArc) (e : ℝ) : Set Ambient :=
  {x|infDist x (curveSet C)<e}

/-- Actual metric tube volume whenever the preceding source normal-coordinate
formula is valid (small injective tube with positive determinant). The
exercise calculates its Jacobian integral, not a new general tubular-
neighborhood theorem. -/
theorem actual_tube_volume (C : ClosedArc) (S : ℝ→Shape) {e : ℝ} (he : 0<e)
    (hCoord : (volume : Measure Ambient).real (actualTube C e)=normalVolume C.l S e) :
    (volume : Measure Ambient).real (actualTube C e)=4*Real.pi*e^3*actualLength C/3 := by
  rw [hCoord,curve_volume_formula C.l S he,actual_length]

end
end MathLibrary.DifferentialGeometry.CurveTube4
