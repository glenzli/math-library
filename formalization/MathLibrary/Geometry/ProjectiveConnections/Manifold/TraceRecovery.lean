import MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.Trace

/-!
# Trace recovery for tangent-bundle connection differences

Mathlib places the section before the differentiating direction in
`CovariantDerivative.difference`. The recovered covector fixes the direction,
as in the textbook, so the tensor is flipped before taking its trace.
-/

open Bundle FiberBundle Filter Module NormedSpace
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.TraceRecovery

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private noncomputable def continuous_trace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] V) →L[ℝ] ℝ :=
  let e : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap
  ((LinearMap.trace ℝ V).comp e.symm.toLinearMap).toContinuousLinearMap

private theorem continuous_trace_apply (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V) :
    continuous_trace V A = LinearMap.trace ℝ V A.toLinearMap := rfl

omit [FiniteDimensional ℝ E] in
/--
Math Workspace anchor: #h-bf27393499cb9f7a

The trace of a tangent endomorphism agrees with the trace in every valid local trivialization.
-/
theorem tangent_trace_in_coordinates (x y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet)
    (A : TangentSpace I y →L[ℝ] TangentSpace I y) :
    LinearMap.trace ℝ E (ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _)
      E (TangentSpace I : M → Type _) x y x y A).toLinearMap =
    LinearMap.trace ℝ (TangentSpace I y) A.toLinearMap := by
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  let e := (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ y hy
  change LinearMap.trace ℝ E (e.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' A.toLinearMap e.toLinearEquiv

/--
Math Workspace anchor: #h-bf27393499cb9f7a

Taking the trace of a smooth section of the actual tangent endomorphism bundle is smooth.
-/
theorem tangent_trace_contMDiff {A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, A x⟩ : TotalSpace (E →L[ℝ] E)
        (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap) := by
  intro x
  have hlocal := ((contMDiffAt_hom_bundle _).1 (hA x)).2
  have hcomputed := (continuous_trace E).contDiff.comp_contMDiffAt hlocal
  apply hcomputed.congr_of_eventuallyEq
  have hnear : (trivializationAt E (TangentSpace I : M → Type _) x).baseSet ∈ 𝓝 x :=
    (trivializationAt E (TangentSpace I : M → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt' x)
  filter_upwards [hnear] with y hy
  simpa only [Function.comp_apply, continuous_trace_apply] using
    (tangent_trace_in_coordinates x y hy (A y)).symm

/-- The genuine difference tensor with the differentiating direction as its first argument. -/
noncomputable def directional_difference
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  change E →L[ℝ] E →L[ℝ] E
  exact (show E →L[ℝ] E →L[ℝ] E from cov.difference cov' x).flip

theorem directional_difference_apply
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (v w : TangentSpace I x) :
    directional_difference cov cov' x v w = cov.difference cov' x w v := rfl

/--
Math Workspace anchor: #h-bf27393499cb9f7a

The covector recovered by taking the trace over the section argument of the actual connection
difference, with the differentiating direction held fixed.
-/
noncomputable def connection_trace_covector
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) : TangentSpace I x →L[ℝ] ℝ := by
  change E →L[ℝ] ℝ
  let D : E →L[ℝ] E →L[ℝ] E := directional_difference cov cov' x
  exact ((finrank ℝ E : ℝ) + 1)⁻¹ • (continuous_trace E).comp D

/--
Math Workspace anchor: #h-bf27393499cb9f7a

The recovered covector uses the fiberwise trace divided by the dimension plus one.
-/
theorem connection_trace_covector_apply
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    connection_trace_covector cov cov' x v =
      LinearMap.trace ℝ (TangentSpace I x) (directional_difference cov cov' x v).toLinearMap /
        ((finrank ℝ E : ℝ) + 1) := by
  change ((finrank ℝ E : ℝ) + 1)⁻¹ * continuous_trace E (directional_difference cov cov' x v) = _
  rw [continuous_trace_apply, div_eq_mul_inv, mul_comm]
  rfl

/--
Math Workspace anchor: #h-bf27393499cb9f7a

Taking the trace of the actual projective difference recovers the original covector field.
-/
theorem connection_trace_covector_projectivelyChanged
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    connection_trace_covector (Difference.projectivelyChanged cov α) cov = α := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  letI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [connection_trace_covector_apply]
  have hsplit : (directional_difference (Difference.projectivelyChanged cov α) cov x v).toLinearMap =
      α x v • LinearMap.id + (α x).toLinearMap.smulRight v := by
    apply LinearMap.ext
    intro w
    change directional_difference (Difference.projectivelyChanged cov α) cov x v w = _
    rw [directional_difference_apply, Difference.projectivelyChanged_difference]
    exact Difference.projectiveCorrection_apply α x w v
  rw [hsplit, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
  change (α x v * (finrank ℝ E : ℝ) + α x v) / ((finrank ℝ E : ℝ) + 1) = α x v
  apply (div_eq_iff (by positivity : ((finrank ℝ E : ℝ) + 1) ≠ 0)).2
  ring

private theorem connection_trace_covector_in_coordinates_apply
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (x y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet) (v : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)
      x y x y (connection_trace_covector cov cov' y) v =
      LinearMap.trace ℝ E (ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _)
        E (TangentSpace I : M → Type _) x y x y (directional_difference cov cov' y
          ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ y v))).toLinearMap /
        ((finrank ℝ E : ℝ) + 1) := by
  rw [tangent_trace_in_coordinates x y hy]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivial.fiberBundle_trivializationAt', Trivialization.continuousLinearMapAt_apply,
    Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  exact connection_trace_covector_apply cov cov' y _

/--
Math Workspace anchor: #h-bf27393499cb9f7a

On a Hausdorff smooth real manifold, the normalized trace of the difference of any two smooth
connections is a smooth section of the actual cotangent bundle. A smooth bump function extends
one local frame globally near each point; the trace is then the sum of its diagonal coefficients.
-/
theorem connection_trace_covector_contMDiff [T2Space M]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (Difference.covectorSection (connection_trace_covector cov cov')) := by
  classical
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hnear : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' x)
  obtain ⟨ρ, hρ, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := x) hnear).mem_iff.1 hnear
  let σ (i : Fin (finrank ℝ E)) (y : M) : TangentSpace I y := ρ y • e.localFrame b i y
  have hσ (i : Fin (finrank ℝ E)) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, σ i y⟩ : TangentBundle I M)) := by
    exact ContMDiffOn.smul_section_of_tsupport ρ.contMDiff.contMDiffOn e.open_baseSet hρ
      (e.contMDiffOn_localFrame_baseSet ∞ b i)
  let D (i : Fin (finrank ℝ E)) (y : M) : E →L[ℝ] E :=
    ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) E
      (TangentSpace I : M → Type _) x y x y (cov (σ i) y - cov' (σ i) y)
  have hD (i : Fin (finrank ℝ E)) : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (D i) x := by
    have hs := (hcov.contMDiff.contMDiff (hσ i).contMDiffOn).sub_section
      (hcov'.contMDiff.contMDiff (hσ i).contMDiffOn)
    exact ((contMDiffAt_hom_bundle _).1 ((contMDiffOn_univ.mp hs) x)).2
  let terms (i : Fin (finrank ℝ E)) (y : M) : E →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap.comp (D i y)
  have hterms (i : Fin (finrank ℝ E)) : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (terms i) x := by
    let postcomp := ContinuousLinearMap.compL ℝ E E ℝ (b.coord i).toContinuousLinearMap
    exact postcomp.contDiff.comp_contMDiffAt (hD i)
  have hsum : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun y => ∑ i, terms i y) x :=
    contMDiffAt_finset_sum fun i _ => hterms i
  have hcomputed := (contMDiffAt_const (c := ((finrank ℝ E : ℝ) + 1)⁻¹)).smul hsum
  refine hcomputed.congr_of_eventuallyEq ?_
  filter_upwards [hnear, ρ.eventuallyEq_one] with y hy hone
  have hone' : ρ y = 1 := hone
  have hσval (i : Fin (finrank ℝ E)) : σ i y = e.symmL ℝ y (b i) := by
    change ρ y • e.localFrame b i y = _
    rw [hone', one_smul, e.localFrame_apply_of_mem_baseSet b hy]
    exact e.linearEquivAt_symm_apply (R := ℝ) y hy (b i)
  have hσdiff (i : Fin (finrank ℝ E)) :
      cov.difference cov' y (σ i y) = cov (σ i) y - cov' (σ i) y := by
    exact IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOnUniv
      cov'.isCovariantDerivativeOnUniv (x := y) (σ := σ i) (by simp)
      ((hσ i y).mdifferentiableAt (by simp))
  apply ContinuousLinearMap.ext
  intro v
  change ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)
    x y x y (connection_trace_covector cov cov' y) v =
    (((finrank ℝ E : ℝ) + 1)⁻¹ • ∑ i, terms i y) v
  rw [connection_trace_covector_in_coordinates_apply cov cov' x y hy, div_eq_mul_inv,
    LinearMap.trace_eq_matrix_trace ℝ b, mul_comm]
  simp only [Matrix.trace, ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.coord i (e.continuousLinearMapAt ℝ y (directional_difference cov cov' y
      (e.symmL ℝ y v) (e.symmL ℝ y (b i)))) =
    b.coord i (e.continuousLinearMapAt ℝ y ((cov (σ i) y - cov' (σ i) y) (e.symmL ℝ y v)))
  rw [directional_difference_apply, ← hσval i, hσdiff i]

end MathLibrary.Geometry.ProjectiveConnections.Manifold.TraceRecovery
