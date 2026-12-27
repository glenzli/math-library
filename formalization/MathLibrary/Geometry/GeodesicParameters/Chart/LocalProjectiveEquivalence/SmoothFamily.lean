import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The trace covector of a smooth family

In a chart, a continuous bilinear connection difference is a curried
continuous linear map. The trace on its endomorphism values is continuous
linear in finite dimension. Composing with this trace and dividing by
the dimension factor recovers the projective covector.
-/

open scoped ContDiff

namespace MathLibrary.Geometry.ProjectiveConnections.TraceCovector

noncomputable section

universe u w

/-- A continuous bilinear difference tensor, curried in the first argument. -/
abbrev DifferenceTensor (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] V

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The usual trace of endomorphisms as a continuous linear functional. -/
def continuous_trace : (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))

@[simp] theorem continuous_trace_apply (T : V →L[ℝ] V) :
    continuous_trace T = LinearMap.trace ℝ V T.toLinearMap := rfl

/--
Math Workspace anchor: #h-05486124629eace5

The normalized trace is a continuous linear operator from difference
tensors to continuous covectors.
-/
def trace_covector : DifferenceTensor V →L[ℝ] (V →L[ℝ] ℝ) :=
  ((Module.finrank ℝ V : ℝ) + 1)⁻¹ •
    ContinuousLinearMap.compL ℝ V (V →L[ℝ] V) ℝ (continuous_trace (V := V))

/-- Math Workspace anchor: #h-05486124629eace5 -/
theorem trace_covector_apply (A : DifferenceTensor V) (v : V) :
    trace_covector A v = LinearMap.trace ℝ V (A v).toLinearMap / ((Module.finrank ℝ V : ℝ) + 1) := by
  change ((Module.finrank ℝ V : ℝ) + 1)⁻¹ * LinearMap.trace ℝ V (A v).toLinearMap = _
  rw [div_eq_mul_inv, mul_comm]

private def algebraic_difference (A : DifferenceTensor V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap

/--
Math Workspace anchor: #h-05486124629eace5

On a symmetric tensor whose diagonal is pointwise collinear, the trace
covector gives the projective expression of the tensor.
-/
theorem trace_covector_projective_form (A : DifferenceTensor V)
    (symmetric : ∀ v w : V, A v w = A w v)
    (collinear : ∀ v : V, v ≠ 0 → ∃ c : ℝ, A v v = c • v) :
    ∀ v w : V, A v w = trace_covector A v • w + trace_covector A w • v := by
  let Aₗ := algebraic_difference A
  obtain ⟨α, form, _⟩ := (projective_bilinear_iff Aₗ symmetric).mp collinear
  have value (v : V) : α v = trace_covector A v := by
    rw [trace_covector_apply]
    exact projective_covector_eq_trace Aₗ α form v
  intro v w
  rw [← value v, ← value w]
  exact form v w

/--
Math Workspace anchor: #h-05486124629eace5

Every continuous covector giving the required pointwise expression equals
the recovered one.
-/
theorem eq_trace_covector_of_projective_form (A : DifferenceTensor V) (α : V →L[ℝ] ℝ)
    (form : ∀ v w : V, A v w = α v • w + α w • v) :
    α = trace_covector A := by
  apply ContinuousLinearMap.ext
  intro v
  rw [trace_covector_apply]
  exact projective_covector_eq_trace (algebraic_difference A) α.toLinearMap form v

/-- The normalized trace operator is smooth at every differentiability order. -/
theorem contDiff_trace_covector_operator {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : DifferenceTensor V => trace_covector A) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := DifferenceTensor V) (F := V →L[ℝ] ℝ)
    (trace_covector (V := V))

variable {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

/-- Math Workspace anchor: #h-05486124629eace5 -/
theorem contDiff_trace_covector (A : X → DifferenceTensor V) (smooth : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => trace_covector (A x)) :=
  ContDiff.fun_comp contDiff_trace_covector_operator smooth

/-- Math Workspace anchor: #h-05486124629eace5 -/
theorem contDiffOn_trace_covector (A : X → DifferenceTensor V) {s : Set X}
    (smooth : ContDiffOn ℝ n A s) : ContDiffOn ℝ n (fun x => trace_covector (A x)) s :=
  ContDiff.fun_comp_contDiffOn contDiff_trace_covector_operator smooth

/--
Math Workspace anchor: #h-05486124629eace5

On the coordinate domain the recovered family has the regularity of the
tensor, gives its projective expression, and is uniquely determined there.
-/
theorem trace_covector_family_on (A : X → DifferenceTensor V) {s : Set X}
    (smooth : ContDiffOn ℝ n A s)
    (symmetric : ∀ x ∈ s, ∀ v w : V, A x v w = A x w v)
    (collinear : ∀ x ∈ s, ∀ v : V, v ≠ 0 → ∃ c : ℝ, A x v v = c • v) :
    ContDiffOn ℝ n (fun x => trace_covector (A x)) s ∧
      (∀ x ∈ s, ∀ v w : V, A x v w = trace_covector (A x) v • w + trace_covector (A x) w • v) ∧
      ∀ β : X → V →L[ℝ] ℝ, (∀ x ∈ s, ∀ v w : V, A x v w = β x v • w + β x w • v) →
        Set.EqOn β (fun x => trace_covector (A x)) s := by
  refine ⟨contDiffOn_trace_covector A smooth, ?_, ?_⟩
  · intro x hx
    exact trace_covector_projective_form (A x) (symmetric x hx) (collinear x hx)
  · intro β form x hx
    exact eq_trace_covector_of_projective_form (A x) (β x) (form x hx)

/--
Math Workspace anchor: #h-05486124629eace5

A globally defined regular family with the pointwise projective conditions
admits a unique covector family of the same regularity.
-/
theorem existsUnique_contDiff_projective_covector (A : X → DifferenceTensor V)
    (smooth : ContDiff ℝ n A)
    (symmetric : ∀ (x : X) (v w : V), A x v w = A x w v)
    (collinear : ∀ (x : X) (v : V), v ≠ 0 → ∃ c : ℝ, A x v v = c • v) :
    ∃! α : X → V →L[ℝ] ℝ, ContDiff ℝ n α ∧
      ∀ (x : X) (v w : V), A x v w = α x v • w + α x w • v := by
  refine ⟨fun x => trace_covector (A x), ⟨contDiff_trace_covector A smooth, ?_⟩, ?_⟩
  · intro x
    exact trace_covector_projective_form (A x) (symmetric x) (collinear x)
  · intro β hβ
    exact funext (fun x => eq_trace_covector_of_projective_form (A x) (β x) (hβ.2 x))

end

end MathLibrary.Geometry.ProjectiveConnections.TraceCovector
