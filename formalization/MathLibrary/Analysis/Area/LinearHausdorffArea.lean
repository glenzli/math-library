import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Geometry.Euclidean.Volume.Measure

namespace MathLibrary.Analysis

open MeasureTheory Set Matrix
open scoped ENNReal Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The Gram Jacobian of a rectangular Euclidean linear map, computed in the
standard orthonormal coordinates of its domain and codomain. -/
noncomputable def rectangular_gram_jacobian {m n : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[n]) : ℝ :=
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap
  Real.sqrt (M.transpose * M).det

private theorem det_euclidean_gram {m n : ℕ} (A : 𝔼[m] →ₗ[ℝ] 𝔼[n]) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A
    (M.transpose * M).det = LinearMap.det (A.adjoint.comp A) := by
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  let C := EuclideanSpace.basisFun (Fin n) ℝ
  let M := LinearMap.toMatrix B.toBasis C.toBasis A
  change (M.transpose * M).det = _
  have hAdj := (LinearMap.toMatrix_adjoint B C A).trans
    (Matrix.conjTranspose_eq_transpose_of_trivial _)
  have hComp := LinearMap.toMatrix_comp B.toBasis C.toBasis B.toBasis A.adjoint A
  calc
    (M.transpose * M).det = (LinearMap.toMatrix C.toBasis B.toBasis A.adjoint * M).det :=
      congrArg Matrix.det (congrArg (fun T => T * M) hAdj.symm)
    _ = (LinearMap.toMatrix B.toBasis B.toBasis (A.adjoint.comp A)).det :=
      congrArg Matrix.det hComp.symm
    _ = LinearMap.det (A.adjoint.comp A) := LinearMap.det_toMatrix _ _

/-- The Gram Jacobian is the square root of the determinant of the adjoint
composed with the original map. -/
theorem rectangular_gram_jacobian_eq_sqrt_det_adjoint_comp {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) :
    rectangular_gram_jacobian A = Real.sqrt (LinearMap.det (A.toLinearMap.adjoint.comp A.toLinearMap)) :=
  congrArg Real.sqrt (det_euclidean_gram A.toLinearMap)

/-- In the square case the Gram Jacobian equals the absolute determinant. -/
theorem rectangular_gram_jacobian_eq_abs_det {m : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[m]) :
    rectangular_gram_jacobian A = |LinearMap.det A.toLinearMap| := by
  simp only [rectangular_gram_jacobian, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix, ← pow_two, Real.sqrt_sq_eq_abs]

/-- The Gram Jacobian is positive exactly when the map is injective. -/
theorem rectangular_gram_jacobian_pos_iff {m n : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[n]) :
    0 < rectangular_gram_jacobian A ↔ Function.Injective A := by
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap
  have hNonneg : 0 ≤ (M.transpose * M).det := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M]
    exact (Matrix.posSemidef_conjTranspose_mul_self M).det_nonneg
  have hDet : (M.transpose * M).det = LinearMap.det (A.toLinearMap.adjoint.comp A.toLinearMap) :=
    det_euclidean_gram A.toLinearMap
  change 0 < Real.sqrt (M.transpose * M).det ↔ _
  rw [Real.sqrt_pos, lt_iff_le_and_ne, and_iff_right hNonneg, ne_comm, hDet, ne_eq,
    LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.ker_adjoint_comp_self, not_ne_iff,
    LinearMap.ker_eq_bot]
  rfl

/-- A linear map with a nontrivial kernel has zero Gram Jacobian. -/
theorem rectangular_gram_jacobian_eq_zero_of_not_injective {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) (hA : ¬ Function.Injective A) :
    rectangular_gram_jacobian A = 0 :=
  le_antisymm (not_lt.mp (hA ∘ (rectangular_gram_jacobian_pos_iff A).mp)) (Real.sqrt_nonneg _)

private theorem euclidean_hausdorff_measure_submodule_eq_zero {m n : ℕ}
    (P : Submodule ℝ 𝔼[n]) (hP : Module.finrank ℝ P < m) : (μHE[m] : Measure 𝔼[n]) P = 0 := by
  let r := Module.finrank ℝ P
  let e : P ≃ₗᵢ[ℝ] 𝔼[r] := (stdOrthonormalBasis ℝ P).repr
  let j : 𝔼[r] → 𝔼[n] := fun z => (e.symm z : P).val
  have hj : Isometry j := isometry_subtype_coe.comp e.symm.isometry
  have himage : j '' univ = (P : Set 𝔼[n]) := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (e.symm y : P).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  let μ : Measure 𝔼[r] := volume
  have hNull : (μHE[m] : Measure 𝔼[r]) (univ : Set 𝔼[r]) = 0 := by
    rw [← iUnion_spanningSets μ]
    apply measure_iUnion_null
    intro k
    have hFinite : (μHE[r] : Measure 𝔼[r]) (spanningSets μ k) ≠ ⊤ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact (measure_spanningSets_lt_top μ k).ne
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (show r < m from hP)
      (spanningSets μ k)).resolve_right hFinite
  rw [← himage, hj.euclideanHausdorffMeasure_image]
  exact hNull

/-- The normalized source-dimensional Hausdorff measure of a Euclidean
linear image is the Gram Jacobian times Lebesgue measure of the source set.

Math Workspace anchor: h-c06a01f098470819
-/
theorem euclidean_hausdorff_measure_image_linear_map {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) (S : Set 𝔼[m]) :
    μHE[m] (A '' S) = ENNReal.ofReal (rectangular_gram_jacobian A) * volume S := by
  let L := A.toLinearMap
  let P := LinearMap.range L
  by_cases hA : Function.Injective A
  · have hdim : Module.finrank ℝ P = m :=
      (LinearMap.finrank_range_of_inj hA).trans finrank_euclideanSpace_fin
    let e : P ≃ₗᵢ[ℝ] 𝔼[m] := ((stdOrthonormalBasis ℝ P).reindex (finCongr hdim)).repr
    let F : 𝔼[m] →ₗ[ℝ] 𝔼[m] := e.toLinearMap.comp L.rangeRestrict
    let j : 𝔼[m] → 𝔼[n] := fun z => (e.symm z : P).val
    have hj : Isometry j := isometry_subtype_coe.comp e.symm.isometry
    have himage : L '' S = j '' (F '' S) := by
      rw [Set.image_image]
      congr 1
      funext x
      change L x = (e.symm (e (L.rangeRestrict x)) : P).val
      rw [e.symm_apply_apply]
      rfl
    have hGram : F.adjoint.comp F = L.adjoint.comp L := by
      apply LinearMap.ext
      intro x
      apply ext_inner_left ℝ
      intro y
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      exact e.inner_map_map (L.rangeRestrict y) (L.rangeRestrict x)
    have hScale : |LinearMap.det F| = rectangular_gram_jacobian A := by
      calc
        |LinearMap.det F| = rectangular_gram_jacobian F.toContinuousLinearMap :=
          (rectangular_gram_jacobian_eq_abs_det F.toContinuousLinearMap).symm
        _ = rectangular_gram_jacobian A := by
          rw [rectangular_gram_jacobian_eq_sqrt_det_adjoint_comp,
            rectangular_gram_jacobian_eq_sqrt_det_adjoint_comp A]
          change Real.sqrt (LinearMap.det (F.adjoint.comp F)) =
            Real.sqrt (LinearMap.det (L.adjoint.comp L))
          exact congrArg (Real.sqrt ∘ LinearMap.det) hGram
    change μHE[m] (L '' S) = _
    rw [himage, hj.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      Measure.addHaar_image_linearMap, hScale]
  · have hker : L.ker ≠ ⊥ := fun h => hA (LinearMap.ker_eq_bot.mp h)
    have hkerpos : 1 ≤ Module.finrank ℝ L.ker := Submodule.one_le_finrank_iff.mpr hker
    have hsum := L.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace_fin] at hsum
    have hdim : Module.finrank ℝ P < m := by
      change Module.finrank ℝ L.range < m
      omega
    have hNull : μHE[m] (A '' S) = 0 :=
      measure_mono_null (Set.image_subset_range A S) (euclidean_hausdorff_measure_submodule_eq_zero P hdim)
    rw [hNull, rectangular_gram_jacobian_eq_zero_of_not_injective A hA, ENNReal.ofReal_zero, zero_mul]

end MathLibrary.Analysis
