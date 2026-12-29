import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Linarith

/-! # Dilation of the genuine local shape operator -/

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter Set
open scoped Topology

abbrev NormalTubeEuclidean (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The range of the actual chart derivative at a point of its parameter space. -/
def normalTubeChartTangent {m : ℕ} (x : NormalTubeEuclidean m → NormalTubeEuclidean (m + 1))
    (p : NormalTubeEuclidean m) : Submodule ℝ (NormalTubeEuclidean (m + 1)) :=
  (fderiv ℝ x p).toLinearMap.range

def normalTubeTangentLift {m : ℕ} (x : NormalTubeEuclidean m → NormalTubeEuclidean (m + 1))
    (p v : NormalTubeEuclidean m) : normalTubeChartTangent x p :=
  ⟨fderiv ℝ x p v, ⟨v, rfl⟩⟩

/-- A shape operator differentiates the actual normal in chart parameters. -/
def NormalTubeChartShapeCompatible {m : ℕ}
    (x n : NormalTubeEuclidean m → NormalTubeEuclidean (m + 1)) (p : NormalTubeEuclidean m)
    (S : normalTubeChartTangent x p →ₗ[ℝ] normalTubeChartTangent x p) : Prop :=
  ∀ v : NormalTubeEuclidean m, (S (normalTubeTangentLift x p v) : NormalTubeEuclidean (m + 1)) =
    fderiv ℝ n p v

variable {m : ℕ} {x n : NormalTubeEuclidean m → NormalTubeEuclidean (m + 1)} {p : NormalTubeEuclidean m}

private theorem normal_tube_chart_shape_ext {S T : normalTubeChartTangent x p →ₗ[ℝ] normalTubeChartTangent x p}
    (hS : NormalTubeChartShapeCompatible x n p S) (hT : NormalTubeChartShapeCompatible x n p T) : S = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, hv⟩ := w.property
  have hLift : normalTubeTangentLift x p v = w := Subtype.ext hv
  apply Subtype.ext
  rw [← hLift]
  exact (hS v).trans (hT v).symm

/-- At a regular hypersurface chart, a nonzero normal determines the genuine tangent space. -/
theorem normal_tube_chart_tangent_eq_orthogonal
    (hRegular : Function.Injective (fderiv ℝ x p)) (hNonzero : n p ≠ 0)
    (hOrthogonal : ∀ v, inner ℝ (n p) (fderiv ℝ x p v) = 0) :
    normalTubeChartTangent x p = (ℝ ∙ n p)ᗮ := by
  have hLe : normalTubeChartTangent x p ≤ (ℝ ∙ n p)ᗮ := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hOrthogonal v)
  have hRangeDim : Module.finrank ℝ (normalTubeChartTangent x p) = m := by
    calc
      _ = Module.finrank ℝ (NormalTubeEuclidean m) :=
        (LinearEquiv.ofInjective (fderiv ℝ x p).toLinearMap hRegular).symm.finrank_eq
      _ = m := finrank_euclideanSpace_fin
  have hPerpDim : Module.finrank ℝ ((ℝ ∙ n p)ᗮ : Submodule ℝ (NormalTubeEuclidean (m + 1))) = m := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [finrank_span_singleton hNonzero, finrank_euclideanSpace_fin, Nat.add_comm]
  exact Submodule.eq_of_le_of_finrank_le hLe (by rw [hPerpDim, hRangeDim])

private theorem normal_tube_unit_normal_derivative_orthogonal (hDiffNormal : DifferentiableAt ℝ n p)
    (hUnitNear : ∀ᶠ q in 𝓝 p, ‖n q‖ = 1) (v : NormalTubeEuclidean m) :
    inner ℝ (n p) (fderiv ℝ n p v) = 0 := by
  have hEq : (fun q => ‖n q‖ ^ 2) =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) :=
    hUnitNear.mono (fun q hq => by
      change ‖n q‖ ^ 2 = 1
      rw [hq, one_pow])
  have hZero := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).congr_of_eventuallyEq hEq
  have hDerivative := (hasStrictFDerivAt_norm_sq (n p)).hasFDerivAt.comp p hDiffNormal.hasFDerivAt
  have hAt := congrArg (fun L : NormalTubeEuclidean m →L[ℝ] ℝ => L v)
    (hDerivative.fderiv.symm.trans hZero.fderiv)
  change ((2 • innerSL ℝ (n p)).comp (fderiv ℝ n p)) v = 0 at hAt
  simp only [ContinuousLinearMap.comp_apply, two_smul, ContinuousLinearMap.add_apply, innerSL_apply_apply] at hAt
  linarith

/-- A unit normal along a regular hypersurface chart determines a unique shape operator. -/
theorem existsUnique_normal_tube_chart_shape
    (hRegular : Function.Injective (fderiv ℝ x p)) (hDiffNormal : DifferentiableAt ℝ n p)
    (hUnitNear : ∀ᶠ q in 𝓝 p, ‖n q‖ = 1)
    (hOrthogonal : ∀ v, inner ℝ (n p) (fderiv ℝ x p v) = 0) :
    ∃! S : normalTubeChartTangent x p →ₗ[ℝ] normalTubeChartTangent x p,
      NormalTubeChartShapeCompatible x n p S := by
  have hNonzero : n p ≠ 0 := norm_ne_zero_iff.mp (hUnitNear.self_of_nhds.trans_ne one_ne_zero)
  have hTangent : ∀ v, fderiv ℝ n p v ∈ normalTubeChartTangent x p := by
    intro v
    rw [normal_tube_chart_tangent_eq_orthogonal hRegular hNonzero hOrthogonal]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (normal_tube_unit_normal_derivative_orthogonal hDiffNormal hUnitNear v)
  let e : NormalTubeEuclidean m ≃ₗ[ℝ] normalTubeChartTangent x p :=
    LinearEquiv.ofInjective (fderiv ℝ x p).toLinearMap hRegular
  let S := (LinearMap.codRestrict (normalTubeChartTangent x p) (fderiv ℝ n p).toLinearMap hTangent).comp
    e.symm.toLinearMap
  have hS : NormalTubeChartShapeCompatible x n p S := by
    intro v
    have hLift : e v = normalTubeTangentLift x p v := Subtype.ext rfl
    change fderiv ℝ n p (e.symm (normalTubeTangentLift x p v)) = _
    rw [← hLift, LinearEquiv.symm_apply_apply]
  exact ⟨S, hS, fun _ hT => normal_tube_chart_shape_ext hT hS⟩

/-- The actual chart obtained by multiplying the embedding by the dilation factor. -/
def normalTubeDilatedChart (s : ℝ) (x : NormalTubeEuclidean m → NormalTubeEuclidean (m + 1))
    (q : NormalTubeEuclidean m) : NormalTubeEuclidean (m + 1) := s • x q

theorem normal_tube_dilation_fderiv (s : ℝ) (hx : DifferentiableAt ℝ x p) :
    fderiv ℝ (normalTubeDilatedChart s x) p = s • fderiv ℝ x p :=
  (hx.hasFDerivAt.const_smul s).fderiv

theorem normal_tube_dilation_regular {s : ℝ} (hs : 0 < s) (hx : DifferentiableAt ℝ x p)
    (hRegular : Function.Injective (fderiv ℝ x p)) : Function.Injective (fderiv ℝ (normalTubeDilatedChart s x) p) := by
  rw [normal_tube_dilation_fderiv s hx]
  intro v w h
  apply hRegular
  have hRescaled := congrArg (fun z : NormalTubeEuclidean (m + 1) => s⁻¹ • z) h
  simpa only [ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using hRescaled

theorem normal_tube_dilation_tangent_eq {s : ℝ} (hs : 0 < s) (hx : DifferentiableAt ℝ x p) :
    normalTubeChartTangent (normalTubeDilatedChart s x) p = normalTubeChartTangent x p := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨s • v, ?_⟩
    change fderiv ℝ x p (s • v) = fderiv ℝ (normalTubeDilatedChart s x) p v
    rw [normal_tube_dilation_fderiv s hx, ContinuousLinearMap.smul_apply, map_smul]
  · rintro ⟨v, rfl⟩
    refine ⟨s⁻¹ • v, ?_⟩
    change fderiv ℝ (normalTubeDilatedChart s x) p (s⁻¹ • v) = fderiv ℝ x p v
    rw [normal_tube_dilation_fderiv s hx, ContinuousLinearMap.smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]

/-- A positive dilation has the same unit normal after normalizing its pushforward. -/
theorem normal_tube_dilation_unit_normal {s : ℝ} (hs : 0 < s) {v : NormalTubeEuclidean (m + 1)}
    (hUnit : ‖v‖ = 1) : ‖s • v‖⁻¹ • (s • v) = v := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hUnit, mul_one, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- The two actual tangent spaces are equal as ambient subspaces. -/
def normalTubeDilationTangentEquiv {s : ℝ} (hs : 0 < s) (hx : DifferentiableAt ℝ x p) :
    normalTubeChartTangent (normalTubeDilatedChart s x) p ≃ₗ[ℝ] normalTubeChartTangent x p :=
  LinearEquiv.ofEq _ _ (normal_tube_dilation_tangent_eq hs hx)

/-- The same parameterized unit normal gives the inverse scale factor on the dilated chart. -/
theorem normal_tube_dilation_shape_compatible {s : ℝ} (hs : 0 < s) (hx : DifferentiableAt ℝ x p)
    {S : normalTubeChartTangent x p →ₗ[ℝ] normalTubeChartTangent x p}
    (hS : NormalTubeChartShapeCompatible x n p S) :
    let e := normalTubeDilationTangentEquiv hs hx
    NormalTubeChartShapeCompatible (normalTubeDilatedChart s x) n p
      (s⁻¹ • (e.symm.toLinearMap.comp (S.comp e.toLinearMap))) := by
  let e := normalTubeDilationTangentEquiv hs hx
  change NormalTubeChartShapeCompatible (normalTubeDilatedChart s x) n p
    (s⁻¹ • (e.symm.toLinearMap.comp (S.comp e.toLinearMap)))
  intro v
  have hE (w : normalTubeChartTangent (normalTubeDilatedChart s x) p) :
      (e w : NormalTubeEuclidean (m + 1)) = w := rfl
  have hBack (w : normalTubeChartTangent x p) : (e.symm w : NormalTubeEuclidean (m + 1)) = w := by
    simpa only [LinearEquiv.apply_symm_apply] using (hE (e.symm w)).symm
  have hLift : e (normalTubeTangentLift (normalTubeDilatedChart s x) p v) =
      normalTubeTangentLift x p (s • v) := by
    apply Subtype.ext
    rw [hE]
    change fderiv ℝ (normalTubeDilatedChart s x) p v = fderiv ℝ x p (s • v)
    rw [normal_tube_dilation_fderiv s hx, ContinuousLinearMap.smul_apply, map_smul]
  change s⁻¹ • (e.symm (S (e (normalTubeTangentLift (normalTubeDilatedChart s x) p v))) :
    NormalTubeEuclidean (m + 1)) = fderiv ℝ n p v
  rw [hLift, hBack, hS (s • v), map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- Transporting the true shape operator across the common tangent plane multiplies it by `s⁻¹`. -/
theorem normal_tube_dilation_shape_eq {s : ℝ} (hs : 0 < s) (hx : DifferentiableAt ℝ x p)
    {S : normalTubeChartTangent x p →ₗ[ℝ] normalTubeChartTangent x p}
    {T : normalTubeChartTangent (normalTubeDilatedChart s x) p →ₗ[ℝ]
      normalTubeChartTangent (normalTubeDilatedChart s x) p}
    (hS : NormalTubeChartShapeCompatible x n p S)
    (hT : NormalTubeChartShapeCompatible (normalTubeDilatedChart s x) n p T) :
    let e := normalTubeDilationTangentEquiv hs hx
    T = s⁻¹ • (e.symm.toLinearMap.comp (S.comp e.toLinearMap)) :=
  normal_tube_chart_shape_ext hT (normal_tube_dilation_shape_compatible hs hx hS)

/-- Each genuine tangent eigenpair is transported, with its eigenvalue divided by the dilation. -/
theorem normal_tube_dilation_shape_eigenvector {s : ℝ} (hs : 0 < s) (hx : DifferentiableAt ℝ x p)
    {S : normalTubeChartTangent x p →ₗ[ℝ] normalTubeChartTangent x p}
    {T : normalTubeChartTangent (normalTubeDilatedChart s x) p →ₗ[ℝ]
      normalTubeChartTangent (normalTubeDilatedChart s x) p}
    (hS : NormalTubeChartShapeCompatible x n p S)
    (hT : NormalTubeChartShapeCompatible (normalTubeDilatedChart s x) n p T)
    {κ : ℝ} {v : normalTubeChartTangent x p} (hv : Module.End.HasEigenvector S κ v) :
    Module.End.HasEigenvector T (s⁻¹ * κ) ((normalTubeDilationTangentEquiv hs hx).symm v) := by
  let e := normalTubeDilationTangentEquiv hs hx
  change Module.End.HasEigenvector T (s⁻¹ * κ) (e.symm v)
  refine ⟨?_, fun hZero => hv.2 (e.symm.injective (hZero.trans (map_zero e.symm).symm))⟩
  have hScaled : T = s⁻¹ • (e.symm.toLinearMap.comp (S.comp e.toLinearMap)) :=
    normal_tube_dilation_shape_eq hs hx hS hT
  rw [Module.End.mem_eigenspace_iff, hScaled]
  change s⁻¹ • e.symm (S (e (e.symm v))) = _
  rw [LinearEquiv.apply_symm_apply, hv.apply_eq_smul, map_smul, smul_smul]

end MathLibrary.GeometricMeasureTheory
