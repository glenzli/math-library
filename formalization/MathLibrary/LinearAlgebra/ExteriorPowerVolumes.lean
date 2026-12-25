import MathLibrary.LinearAlgebra.ExteriorPowers
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Exterior volume as Euclidean Hausdorff measure

The algebraic volume of a real simple wedge is the measured volume of its
closed parallelepiped. The ambient Euclidean Hausdorff measure is taken in
the degree of the wedge, including when the span is smaller.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.ExteriorPowerVolumes

open MeasureTheory Module Matrix
open scoped MeasureTheory Matrix.Norms.L2Operator
open MathLibrary.LinearAlgebra.ExteriorPowers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem volume_parallelepiped_of_finrank {k : ℕ} (hd : finrank ℝ E = k)
    (v : Fin k → E) :
    (μHE[k] : Measure E) (parallelepiped v) =
      ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ v).det) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  have hmeasure : (μHE[k] : Measure E) = volume := by
    simpa only [hd] using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [hmeasure, ← b.addHaar_eq_volume, MeasureTheory.Measure.addHaar_parallelepiped, Basis.det_apply,
    Matrix.gram_eq_conjTranspose_mul b v, Matrix.det_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gram_det_eq_zero_of_finrank_lt {k : ℕ} (h : finrank ℝ E < k) (v : Fin k → E) :
    (Matrix.gram ℝ v).det = 0 := by
  let b := stdOrthonormalBasis ℝ E
  haveI : IsEmpty (Set.powersetCard (Fin (finrank ℝ E)) k) :=
    ⟨fun J => by
      have hJ := Finset.card_le_univ J.val
      rw [J.property, Fintype.card_fin] at hJ
      exact (not_le_of_gt h) hJ⟩
  let y := wedgeCoordinates k b (exteriorPower.ιMulti ℝ k v)
  have hy : y = 0 := by
    apply WithLp.ofLp_injective
    funext i
    exact isEmptyElim i
  have hd : ‖y‖ ^ 2 = (Matrix.gram ℝ v).det := exteriorPower_wedge_norm_sq_eq_gram k b v
  simpa [hy] using hd.symm

set_option backward.isDefEq.respectTransparency false in
/-- The square root of the Gram determinant is the actual k-dimensional
Euclidean Hausdorff volume of the closed real parallelepiped. -/
theorem euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram {k : ℕ}
    (v : Fin k → E) :
    (μHE[k] : Measure E) (parallelepiped v) =
      ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ v).det) := by
  let S := Submodule.span ℝ (Set.range v)
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let w : Fin k → S := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hspan : finrank ℝ S ≤ k := by
    simpa using (finrank_range_le_card (R := ℝ) v)
  have hgram : Matrix.gram ℝ w = Matrix.gram ℝ v := rfl
  have hvol : (μHE[k] : Measure E) (parallelepiped v) =
      (μHE[k] : Measure S) (parallelepiped w) := by
    have h := (isometry_subtype_coe : Isometry (fun x : S => (x : E))).euclideanHausdorffMeasure_image
      (d := k) (parallelepiped w)
    have himage : (Subtype.val : S → E) '' parallelepiped w = parallelepiped v :=
      image_parallelepiped S.subtype w
    exact (congrArg (fun Z : Set E => (μHE[k] : Measure E) Z) himage.symm).trans h
  rw [hvol, ← hgram]
  rcases lt_or_eq_of_le hspan with hlt | heq
  · have hzero : (μHE[k] : Measure S) = 0 := by
      rw [Measure.euclideanHausdorffMeasure_def, Real.hausdorffMeasure_of_finrank_lt
        (E := S) (d := (k : ℝ)) (by exact_mod_cast hlt), smul_zero]
    simp [hzero, gram_det_eq_zero_of_finrank_lt hlt w]
  · exact volume_parallelepiped_of_finrank heq w

/-- The induced Euclidean norm of a real simple wedge measures its closed parallelepiped. -/
theorem euclideanHausdorffMeasure_parallelepiped_eq_wedge_norm {ι : Type*}
    [LinearOrder ι] [Fintype ι] (b : OrthonormalBasis ι ℝ E) {k : ℕ} (v : Fin k → E) :
    (μHE[k] : Measure E) (parallelepiped v) =
      ENNReal.ofReal ‖wedgeCoordinates k b (exteriorPower.ιMulti ℝ k v)‖ := by
  have h : ‖wedgeCoordinates k b (exteriorPower.ιMulti ℝ k v)‖ ^ 2 =
      (Matrix.gram ℝ v).det := exteriorPower_wedge_norm_sq_eq_gram k b v
  rw [euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram, ← h,
    Real.sqrt_sq (norm_nonneg _)]

/-- The largest measured k-volume on orthonormal inputs is attainable, with
input volume one and output volume the product of the first k singular values. -/
theorem euclideanHausdorffMeasure_maximum_volume_gain {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (T : E →ₗ[ℝ] F) {k : ℕ} (hk : k ≤ finrank ℝ E) :
    let d := ∏ i : Fin k, T.singularValues i
    (∀ v : Fin k → E, Orthonormal ℝ v →
      (μHE[k] : Measure F) (parallelepiped (T ∘ v)) ≤ ENNReal.ofReal d) ∧
    ∃ v : Fin k → E, Orthonormal ℝ v ∧
      (μHE[k] : Measure E) (parallelepiped v) = 1 ∧
      (μHE[k] : Measure F) (parallelepiped (T ∘ v)) = ENNReal.ofReal d := by
  intro d
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  let A := LinearMap.toMatrix b.toBasis c.toBasis T
  obtain ⟨hnorm, v, hv, hunit, hout⟩ := exteriorPower_maximum_volume_gain T b c hk
  refine ⟨?_, v, hv, ?_, ?_⟩
  · intro w hw
    have hGram : Matrix.gram ℝ w = 1 := by
      ext i j
      rw [Matrix.gram_apply, orthonormal_iff_ite.mp hw, Matrix.one_apply]
    have hin : ‖wedgeCoordinates k b (exteriorPower.ιMulti ℝ k w)‖ = 1 := by
      have hs : ‖wedgeCoordinates k b (exteriorPower.ιMulti ℝ k w)‖ ^ 2 =
          (Matrix.gram ℝ w).det := exteriorPower_wedge_norm_sq_eq_gram k b w
      rw [hGram, Matrix.det_one] at hs
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hs)
    have hle := (compoundMatrix k A).toEuclideanLin.toContinuousLinearMap.le_opNorm
      (wedgeCoordinates k b (exteriorPower.ιMulti ℝ k w))
    change ‖(compoundMatrix k A).toEuclideanLin (wedgeCoordinates k b (exteriorPower.ιMulti ℝ k w))‖ ≤
      ‖(compoundMatrix k A).toEuclideanLin.toContinuousLinearMap‖ *
        ‖wedgeCoordinates k b (exteriorPower.ιMulti ℝ k w)‖ at hle
    have he := compoundMatrix_toEuclideanLin_apply_wedgeCoordinates k b c T (exteriorPower.ιMulti ℝ k w)
    change (compoundMatrix k A).toEuclideanLin _ = _ at he
    rw [exteriorPower.map_apply_ιMulti] at he
    change ‖compoundMatrix k A‖ = d at hnorm
    have hnorm' : ‖(compoundMatrix k A).toEuclideanLin.toContinuousLinearMap‖ = d :=
      (Matrix.l2_opNorm_def (compoundMatrix k A)).symm.trans hnorm
    rw [he, hnorm', hin, mul_one] at hle
    rw [euclideanHausdorffMeasure_parallelepiped_eq_wedge_norm c]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [euclideanHausdorffMeasure_parallelepiped_eq_wedge_norm b, hunit, ENNReal.ofReal_one]
  · rw [euclideanHausdorffMeasure_parallelepiped_eq_wedge_norm c, hout]

/-- The specified parallelogram has two-dimensional Hausdorff measure three in R³. -/
theorem parallelogram_hausdorff_area :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 2; 1, -1]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j => WithLp.toLp 2 (fun i => X i j)
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (parallelepiped v) = 3 := by
  intro X v
  obtain ⟨_, _, _, h⟩ := parallelogram_wedge_coordinates_and_area
  change ‖wedgeCoordinates 2 (EuclideanSpace.basisFun (Fin 3) ℝ)
    (exteriorPower.ιMulti ℝ 2 v)‖ = 3 at h
  rw [euclideanHausdorffMeasure_parallelepiped_eq_wedge_norm (EuclideanSpace.basisFun (Fin 3) ℝ), h]
  norm_num

end MathLibrary.LinearAlgebra.ExteriorPowerVolumes
