import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioClassification

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveNormalizationExercise

open ProjectiveCrossRatio ProjectiveNormalization ProjectiveCrossRatioClassification
open scoped Matrix

noncomputable section

private theorem source_distinct : TripleDistinct (finite 0) (finite 2) (finite 4) := by
  simp [TripleDistinct, finite_eq_finite_iff]

/-- The normalization matrix for the triple `(0,2,4)`. -/
abbrev sourceNormalization : ProjectiveMatrix := normalizationMatrix (finite 0) (finite 2) (finite 4) source_distinct

/-- In the exercise, normalization acts as `[x:y] ↦ [2(x-2y):x]`. -/
theorem exercise_normalization (z : Coordinates) (hz : z ≠ 0) :
    ∃ h : (![2 * (z 0 - 2 * z 1), z 0] : Coordinates) ≠ 0,
      transform sourceNormalization (Projectivization.mk ℝ z hz) =
        Projectivization.mk ℝ ![2 * (z 0 - 2 * z 1), z 0] h := by
  obtain ⟨hrep, he⟩ := normalization_formula source_distinct (finiteRep_ne_zero 0) (finiteRep_ne_zero 2)
    (finiteRep_ne_zero 4) hz rfl rfl rfl
  have heq : (![bracket ![0, 1] ![4, 1] * bracket ![2, 1] z,
      bracket ![2, 1] ![4, 1] * bracket ![0, 1] z] : Coordinates) =
      (2 : ℝ) • ![2 * (z 0 - 2 * z 1), z 0] := by
    funext i
    fin_cases i <;> simp [bracket, smul_eq_mul] <;> ring
  refine ⟨fun h => hrep (by rw [heq, h, smul_zero]), he.trans ?_⟩
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨2, heq.symm⟩

private theorem fourthVector_ne_zero (r : ℝ) : (![4, 2 - r] : Coordinates) ≠ 0 := by
  intro he
  have hx := congrFun he 0
  norm_num at hx

/-- The point `[4:2-r]` with prescribed cross ratio `r`. -/
def fourthPoint (r : ℝ) : Point := Projectivization.mk ℝ ![4, 2 - r] (fourthVector_ne_zero r)

/-- The proposed point normalizes to the given finite readout. -/
theorem fourthPoint_image (r : ℝ) : transform sourceNormalization (fourthPoint r) = finite r := by
  obtain ⟨hn, he⟩ := exercise_normalization ![4, 2 - r] (fourthVector_ne_zero r)
  have hden : (![2 * ((![4, 2 - r] : Coordinates) 0 - 2 * (![4, 2 - r] : Coordinates) 1),
      (![4, 2 - r] : Coordinates) 0] : Coordinates) 1 ≠ 0 := by norm_num
  rw [fourthPoint, he, mk_eq_finite hn hden]
  change finite (2 * (4 - 2 * (2 - r)) / 4) = finite r
  congr 1
  ring

/-- For allowed cross ratios, the proposed point is distinct from each of the three given points. -/
theorem fourthPoint_distinct (r : ℝ) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    FourDistinct (finite 0) (finite 2) (finite 4) (fourthPoint r) := by
  have h := normalization_standard source_distinct
  refine ⟨source_distinct.1, source_distinct.2.1, ?_, source_distinct.2.2, ?_, ?_⟩
  · intro he
    have he' := congrArg (transform sourceNormalization) he
    rw [h.1, fourthPoint_image] at he'
    exact infinity_ne_finite r he'
  · intro he
    have he' := congrArg (transform sourceNormalization) he
    rw [h.2.1, fourthPoint_image] at he'
    exact hr₀ ((finite_eq_finite_iff _ _).mp he').symm
  · intro he
    have he' := congrArg (transform sourceNormalization) he
    rw [h.2.2, fourthPoint_image] at he'
    exact hr₁ ((finite_eq_finite_iff _ _).mp he').symm

/-- The unique fourth point of cross ratio `r` has the stated representative. -/
theorem exercise_crossRatio_iff (r : ℝ) {D : Point}
    (hD : FourDistinct (finite 0) (finite 2) (finite 4) D) :
    crossRatio (finite 0) (finite 2) (finite 4) D hD = r ↔ D = fourthPoint r := by
  have h := normalization_crossRatio source_distinct hD
  constructor
  · intro he
    apply transform_injective sourceNormalization
    rw [h, he, fourthPoint_image]
  · rintro rfl
    exact (finite_eq_finite_iff _ _).mp (h.symm.trans (fourthPoint_image r))

/-- Math Workspace anchor: h-e59fda15a6b97edc. For each permitted ratio the fourth point is unique. -/
theorem exercise_exists_unique (r : ℝ) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    ∃! D, ∃ hD : FourDistinct (finite 0) (finite 2) (finite 4) D, crossRatio (finite 0) (finite 2) (finite 4) D hD = r := by
  let hD := fourthPoint_distinct r hr₀ hr₁
  refine ⟨fourthPoint r, ⟨hD, (exercise_crossRatio_iff r hD).mpr rfl⟩, ?_⟩
  rintro D ⟨h, he⟩
  exact (exercise_crossRatio_iff r h).mp he

/-- The prescribed fourth point is at infinity exactly when the prescribed ratio is two. -/
theorem fourthPoint_eq_infinity_iff (r : ℝ) : fourthPoint r = infinity ↔ r = 2 := by
  rw [fourthPoint, mk_eq_infinity_iff]
  change 2 - r = 0 ↔ r = 2
  exact sub_eq_zero.trans eq_comm

/-- Away from ratio two, the point has finite affine coordinate `4/(2-r)`. -/
theorem fourthPoint_finite (r : ℝ) (hr : r ≠ 2) : fourthPoint r = finite (4 / (2 - r)) :=
  mk_eq_finite (fourthVector_ne_zero r) (sub_ne_zero.mpr hr.symm)

/-- The invertible matrix carrying the source triple to `(1,∞,0)`. -/
def reorderMatrix : ProjectiveMatrix := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -4; 2, -4]
  (by rw [Matrix.det_fin_two_of]; norm_num)

theorem reorderMatrix_det : (reorderMatrix : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by
  change Matrix.det (!![1, -4; 2, -4] : Matrix (Fin 2) (Fin 2) ℝ) = 4
  rw [Matrix.det_fin_two_of]
  norm_num

/-- The chosen matrix acts on columns by `(x,y) ↦ (x-4y,2x-4y)`. -/
theorem reorderMatrix_mulVec (z : Coordinates) : (reorderMatrix : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z =
    ![z 0 - 4 * z 1, 2 * z 0 - 4 * z 1] := by
  funext i
  fin_cases i <;> simp [reorderMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem reorderColumn_ne_zero (x : ℝ) : (![x - 4, 2 * x - 4] : Coordinates) ≠ 0 := by
  intro he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  change x - 4 = 0 at h₀
  change 2 * x - 4 = 0 at h₁
  linarith only [h₀, h₁]

private theorem reorderMatrix_finite (x : ℝ) : transform reorderMatrix (finite x) =
    Projectivization.mk ℝ ![x - 4, 2 * x - 4] (reorderColumn_ne_zero x) := by
  simpa [reorderMatrix_mulVec, finite] using transform_mk reorderMatrix (finiteRep_ne_zero x)

/-- The matrix sends the three stated source points to the stated targets. -/
theorem reorderMatrix_images : transform reorderMatrix (finite 0) = finite 1 ∧
    transform reorderMatrix (finite 2) = infinity ∧ transform reorderMatrix (finite 4) = finite 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reorderMatrix_finite, mk_eq_finite (reorderColumn_ne_zero 0) (by norm_num)]
    norm_num
  · rw [reorderMatrix_finite, mk_eq_infinity_iff]
    norm_num
  · rw [reorderMatrix_finite, mk_eq_finite (reorderColumn_ne_zero 4) (by norm_num)]
    norm_num

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveNormalizationExercise
