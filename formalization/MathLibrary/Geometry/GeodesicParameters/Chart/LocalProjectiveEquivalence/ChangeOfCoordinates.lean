import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference

/-!
# Change of coordinates for the trace covector

A linear change of coordinates conjugates the endomorphism obtained by
fixing one input of the connection difference tensor. The trace is therefore
unchanged and the normalized trace transforms as a covector.
-/

namespace MathLibrary.Geometry.ProjectiveConnections.TraceCovector.ChangeOfCoordinates

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Transport both inputs and the output of the bilinear difference tensor. -/
def changeTensor (T : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    F →ₗ[ℝ] F →ₗ[ℝ] F :=
  T.conj.toLinearMap.comp (A.comp T.symm.toLinearMap)

theorem changeTensor_apply (T : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E →ₗ[ℝ] E) (v w : F) :
    changeTensor T A v w = T (A (T.symm v) (T.symm w)) :=
  rfl

theorem changeTensor_symmetric (T : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hA : ∀ v w, A v w = A w v) (v w : F) :
    changeTensor T A v w = changeTensor T A w v := by
  rw [changeTensor_apply, changeTensor_apply, hA (T.symm v) (T.symm w)]

/-- At corresponding first arguments the endomorphisms have equal trace by conjugacy. -/
theorem trace_changeTensor (T : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E →ₗ[ℝ] E) (v : E) :
    LinearMap.trace ℝ F (changeTensor T A (T v)) = LinearMap.trace ℝ E (A v) := by
  change LinearMap.trace ℝ F (T.conj (A (T.symm (T v)))) = _
  rw [T.symm_apply_apply]
  exact LinearMap.trace_conj' (A v) T

/-- Recover the linear covector by taking the trace in the second slot and
dividing by the dimension plus one. -/
noncomputable def traceCovector [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    E →ₗ[ℝ] ℝ :=
  ((Module.finrank ℝ E : ℝ) + 1)⁻¹ • (LinearMap.trace ℝ E).comp A

theorem traceCovector_apply [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E →ₗ[ℝ] E) (v : E) :
    traceCovector A v = LinearMap.trace ℝ E (A v) / ((Module.finrank ℝ E : ℝ) + 1) := by
  change ((Module.finrank ℝ E : ℝ) + 1)⁻¹ * LinearMap.trace ℝ E (A v) = _
  rw [div_eq_inv_mul]

theorem traceCovector_changeTensor_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E →ₗ[ℝ] E) (v : E) :
    traceCovector (changeTensor T A) (T v) = traceCovector A v := by
  rw [traceCovector_apply, traceCovector_apply, trace_changeTensor, T.finrank_eq]

/-- Math Workspace anchor: #h-05486124629eace5

Pulling back the trace covector computed in the new coordinates recovers
the trace covector in the original coordinates. -/
theorem traceCovector_natural [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    (traceCovector (changeTensor T A)).comp T.toLinearMap = traceCovector A :=
  LinearMap.ext fun v => traceCovector_changeTensor_apply T A v

/-- For a projective difference tensor the trace construction agrees with
its original projective covector. -/
theorem traceCovector_eq_projective [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (α : E →ₗ[ℝ] ℝ) (form : ∀ v w, A v w = α v • w + α w • v) :
    traceCovector A = α := by
  apply LinearMap.ext
  intro v
  rw [traceCovector_apply]
  exact (ProjectiveConnections.projective_covector_eq_trace A α form v).symm

end MathLibrary.Geometry.ProjectiveConnections.TraceCovector.ChangeOfCoordinates
