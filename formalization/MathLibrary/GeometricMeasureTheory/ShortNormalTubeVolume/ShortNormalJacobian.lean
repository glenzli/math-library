import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalPairCoordinates
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalCalculus
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilationShape
import MathLibrary.Analysis.Area.LinearHausdorffArea
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The pointwise Jacobian of genuine normal coordinates -/

open MathLibrary.Analysis Module
open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

/-- At any signed displacement, the actual tangent derivative includes the
derivative of the normal field, multiplied by the displacement. -/
theorem hasFDerivAt_shortNormalChartMap_at {m : ℕ} {f n : V[m] → V[m + 1]} {p : V[m]}
    (hf : DifferentiableAt ℝ f p) (hn : DifferentiableAt ℝ n p) (t : ℝ) :
    HasFDerivAt (shortNormalChartMap f n)
      (shortNormalChartDerivative (fderiv ℝ f p + t • fderiv ℝ n p) (n p)) (p, t) := by
  have hFst : HasFDerivAt (Prod.fst : V[m] × ℝ → V[m])
      (ContinuousLinearMap.fst ℝ V[m] ℝ) (p, t) := hasFDerivAt_fst
  have hSnd : HasFDerivAt (Prod.snd : V[m] × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ V[m] ℝ) (p, t) := hasFDerivAt_snd
  have hTangent := hf.hasFDerivAt.comp (p, t) hFst
  have hNormalAlong := hn.hasFDerivAt.comp (p, t) hFst
  convert hTangent.add (hSnd.smul hNormalAlong) using 1
  apply ContinuousLinearMap.ext
  intro w
  exact add_assoc (fderiv ℝ f p w.1) (t • fderiv ℝ n p w.1) (w.2 • n p)

private theorem short_normal_pair_inner {m : ℕ} (x y : V[m + 1]) :
    inner ℝ x y =
      inner ℝ (shortNormalPairCoordinates m x).1 (shortNormalPairCoordinates m y).1 +
        (shortNormalPairCoordinates m x).2 * (shortNormalPairCoordinates m y).2 := by
  let σ : (Fin m ⊕ Fin 1) ≃ Fin (m + 1) := finSumFinEquiv
  rw [PiLp.inner_apply, ← σ.sum_comp (fun i : Fin (m + 1) => inner ℝ (x i) (y i)),
    Fintype.sum_sum_type, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [shortNormalPairCoordinates_apply_fst, shortNormalPairCoordinates_apply_snd]
  change _ + y (σ (Sum.inr 0)) * x (σ (Sum.inr 0)) = _
  rw [mul_comm (y (σ (Sum.inr 0)))]

private theorem short_normal_augmented_inner {m : ℕ} (A : V[m] →L[ℝ] V[m + 1])
    (v : V[m + 1]) (hUnit : ‖v‖ = 1) (hOrth : ∀ u, inner ℝ v (A u) = 0)
    (x y : V[m] × ℝ) :
    inner ℝ (shortNormalChartDerivative A v x) (shortNormalChartDerivative A v y) =
      inner ℝ (A x.1) (A y.1) + x.2 * y.2 := by
  have hOrth' (u) : inner ℝ (A u) v = 0 := by rw [real_inner_comm, hOrth]
  change inner ℝ (A x.1 + x.2 • v) (A y.1 + y.2 • v) = _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hOrth, hOrth', real_inner_self_eq_norm_sq, hUnit, one_pow, mul_zero, mul_one, zero_add, add_zero]
  rw [mul_comm y.2]

/-- Adding the unit orthogonal normal column transforms the true rectangular
Gram Jacobian into the absolute determinant in physical Euclidean coordinates. -/
theorem abs_det_short_normal_augmented {m : ℕ} (A : V[m] →L[ℝ] V[m + 1])
    (v : V[m + 1]) (hUnit : ‖v‖ = 1) (hOrth : ∀ u, inner ℝ v (A u) = 0) :
    |LinearMap.det ((shortNormalChartDerivative A v).comp
        (shortNormalPairCoordinates m).toContinuousLinearMap).toLinearMap| =
      rectangular_gram_jacobian A := by
  let e := (shortNormalPairCoordinates m).toLinearEquiv
  let B := (shortNormalChartDerivative A v).comp (shortNormalPairCoordinates m).toContinuousLinearMap
  change |LinearMap.det B.toLinearMap| = _
  let C := A.toLinearMap.adjoint.comp A.toLinearMap
  have hGram : B.toLinearMap.adjoint.comp B.toLinearMap =
      e.symm.conj (C.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    change inner ℝ (shortNormalChartDerivative A v (shortNormalPairCoordinates m x))
        (shortNormalChartDerivative A v (shortNormalPairCoordinates m y)) = _
    rw [short_normal_augmented_inner A v hUnit hOrth, short_normal_pair_inner x]
    have hC : shortNormalPairCoordinates m
        (e.symm.conj (C.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) y) =
          (C ((shortNormalPairCoordinates m y).1), (shortNormalPairCoordinates m y).2) := by
      change e (e.symm (C.prodMap LinearMap.id (e y))) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hC]
    rw [show C ((shortNormalPairCoordinates m y).1) =
        A.toLinearMap.adjoint (A.toLinearMap ((shortNormalPairCoordinates m y).1)) from rfl,
      LinearMap.adjoint_inner_right]
    rfl
  rw [← rectangular_gram_jacobian_eq_abs_det B,
    rectangular_gram_jacobian_eq_sqrt_det_adjoint_comp B,
    rectangular_gram_jacobian_eq_sqrt_det_adjoint_comp A, hGram,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_id, mul_one]

/-- The actual derivative after the same Euclidean coordinate split used
to express product Lebesgue measure. -/
theorem fderiv_short_normal_physical_apply {m : ℕ} {f n : V[m] → V[m + 1]} {p : V[m]}
    (hf : DifferentiableAt ℝ f p) (hn : DifferentiableAt ℝ n p) (t : ℝ) (w : V[m + 1]) :
    fderiv ℝ (shortNormalChartMap f n ∘ shortNormalPairCoordinates m)
        ((shortNormalPairCoordinates m).symm (p, t)) w =
      shortNormalChartDerivative (fderiv ℝ f p + t • fderiv ℝ n p) (n p)
        (shortNormalPairCoordinates m w) := by
  let e := shortNormalPairCoordinates m
  have hProduct : HasFDerivAt (shortNormalChartMap f n)
      (shortNormalChartDerivative (fderiv ℝ f p + t • fderiv ℝ n p) (n p)) (e (e.symm (p, t))) := by
    rw [e.apply_symm_apply]
    exact hasFDerivAt_shortNormalChartMap_at hf hn t
  have hSplit : HasFDerivAt (e : V[m + 1] → V[m] × ℝ) e.toContinuousLinearMap (e.symm (p, t)) :=
    e.toContinuousLinearMap.hasFDerivAt
  exact congrArg (fun D : V[m + 1] →L[ℝ] V[m + 1] => D w)
    (hProduct.comp (e.symm (p, t)) hSplit).fderiv

/-- The genuine pointwise Jacobian of the normal chart equals the surface
Gram factor times the absolute determinant of its tangent stretching. -/
theorem abs_det_fderiv_short_normal_physical {m : ℕ} {f n : V[m] → V[m + 1]} {p : V[m]}
    (hf : DifferentiableAt ℝ f p) (hn : DifferentiableAt ℝ n p)
    (hRegular : Function.Injective (fderiv ℝ f p)) (hUnit : ‖n p‖ = 1)
    (hOrth : ∀ u, inner ℝ (n p) (fderiv ℝ f p u) = 0)
    {S : normalTubeChartTangent f p →ₗ[ℝ] normalTubeChartTangent f p}
    (hS : NormalTubeChartShapeCompatible f n p S) (t : ℝ) :
    |LinearMap.det (fderiv ℝ (shortNormalChartMap f n ∘ shortNormalPairCoordinates m)
        ((shortNormalPairCoordinates m).symm (p, t))).toLinearMap| =
      rectangular_gram_jacobian (fderiv ℝ f p) * |LinearMap.det (LinearMap.id + t • S)| := by
  let A := fderiv ℝ f p
  let e := (shortNormalPairCoordinates m).toLinearEquiv
  let base := (shortNormalChartDerivative A (n p)).comp (shortNormalPairCoordinates m).toContinuousLinearMap
  let T : normalTubeChartTangent f p →ₗ[ℝ] normalTubeChartTangent f p := LinearMap.id + t • S
  let tangentCoordinate := LinearEquiv.ofInjective A.toLinearMap hRegular
  let tangential := tangentCoordinate.symm.conj T
  let rescale := e.symm.conj (tangential.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hTangential (u : V[m]) : A (tangential u) = A u + t • fderiv ℝ n p u := by
    change (tangentCoordinate (tangentCoordinate.symm (T (tangentCoordinate u))) : V[m + 1]) = _
    rw [tangentCoordinate.apply_symm_apply]
    change (↑((LinearMap.id + t • S : normalTubeChartTangent f p →ₗ[ℝ]
        normalTubeChartTangent f p) (normalTubeTangentLift f p u)) : V[m + 1]) = _
    rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, hS u]
    rfl
  have hFactor :
      (fderiv ℝ (shortNormalChartMap f n ∘ shortNormalPairCoordinates m)
        ((shortNormalPairCoordinates m).symm (p, t))).toLinearMap =
        base.toLinearMap.comp rescale := by
    apply LinearMap.ext
    intro w
    change fderiv ℝ (shortNormalChartMap f n ∘ shortNormalPairCoordinates m)
        ((shortNormalPairCoordinates m).symm (p, t)) w = base (rescale w)
    rw [fderiv_short_normal_physical_apply hf hn t w]
    have hSplitRescale : e (rescale w) = (tangential (e w).1, (e w).2) := by
      change e (e.symm (tangential.prodMap LinearMap.id (e w))) = _
      rw [e.apply_symm_apply]
      rfl
    change shortNormalChartDerivative (A + t • fderiv ℝ n p) (n p) (e w) =
      shortNormalChartDerivative A (n p) (e (rescale w))
    rw [hSplitRescale]
    change (A + t • fderiv ℝ n p) (e w).1 + (e w).2 • n p =
      A (tangential (e w).1) + (e w).2 • n p
    rw [hTangential, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  have hDetRescale : LinearMap.det rescale = LinearMap.det T := by
    change LinearMap.det (e.symm.conj (tangential.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = _
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    change LinearMap.det (tangentCoordinate.symm.conj T) = _
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
    rfl
  rw [hFactor, LinearMap.det_comp, abs_mul, hDetRescale]
  exact congrArg (fun a : ℝ => a * |LinearMap.det T|) (abs_det_short_normal_augmented A (n p) hUnit hOrth)

/-- In an orthonormal eigenbasis of a symmetric shape operator, the
actual tangent determinant is the product of the principal stretches. -/
theorem det_short_normal_shape_eq_prod {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {S : W →ₗ[ℝ] W} (hS : S.IsSymmetric) {m : ℕ}
    (hm : Module.finrank ℝ W = m) (t : ℝ) :
    LinearMap.det (LinearMap.id + t • S) = ∏ i : Fin m, (1 + t * hS.eigenvalues hm i) := by
  classical
  let b := (hS.eigenvectorBasis hm).toBasis
  let stretch (i : Fin m) := 1 + t * hS.eigenvalues hm i
  have hEigen (i : Fin m) :
      ((LinearMap.id + t • S : W →ₗ[ℝ] W)) (b i) = stretch i • b i := by
    have h : S (b i) = hS.eigenvalues hm i • b i := hS.apply_eigenvectorBasis hm i
    rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, h, smul_smul]
    change b i + (t * hS.eigenvalues hm i) • b i =
      (1 + t * hS.eigenvalues hm i) • b i
    rw [add_smul, one_smul]
  have hMatrix : LinearMap.toMatrix b b (LinearMap.id + t • S) = Matrix.diagonal stretch := by
    ext i j
    rw [LinearMap.toMatrix_apply, hEigen, map_smul, Finsupp.smul_apply, Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [← LinearMap.det_toMatrix b, hMatrix, Matrix.det_diagonal]

end MathLibrary.GeometricMeasureTheory
