import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatio

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioExercise

open ProjectiveCrossRatio
open scoped Matrix

noncomputable section

private theorem vector_nonzero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : (![x, y] : Coordinates) ≠ 0 := by
  intro he
  rcases h with h | h
  · exact h (congrFun he 0)
  · exact h (congrFun he 1)

private theorem finite_eq_finite_iff (a b : ℝ) : finite a = finite b ↔ a = b := by
  unfold finite
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨k, hk⟩
    have hy := congrFun hk 1
    change k * 1 = 1 at hy
    rw [mul_one] at hy
    have hx := congrFun hk 0
    change k * b = a at hx
    simpa [hy] using hx.symm
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

private theorem finite_ne_infinity (a : ℝ) : finite a ≠ infinity := by
  unfold finite
  rw [ne_eq, mk_eq_infinity_iff]
  norm_num

private theorem infinity_ne_finite (a : ℝ) : infinity ≠ finite a := (finite_ne_infinity a).symm

/-- The fourth point of exercise 3.1 in the chosen homogeneous coordinates. -/
def exerciseD : Point := Projectivization.mk ℝ ![3, 2] (vector_nonzero (Or.inl (by norm_num)))

theorem exerciseD_finite : exerciseD = finite (3 / 2) :=
  mk_eq_finite (vector_nonzero (Or.inl (by norm_num))) (by norm_num)

/-- The original four points lie in the domain of the cross ratio. -/
theorem original_distinct : FourDistinct (finite 2) infinity (finite (-1)) exerciseD := by
  rw [exerciseD_finite]
  simp [FourDistinct, finite_eq_finite_iff, finite_ne_infinity, infinity_ne_finite]
  norm_num

/-- The four determinants computed on the representatives of the exercise. -/
theorem exercise_brackets :
    bracket ![2, 1] ![-1, 1] = 3 ∧ bracket ![1, 0] ![3, 2] = 2 ∧
      bracket ![2, 1] ![3, 2] = 1 ∧ bracket ![1, 0] ![-1, 1] = 1 := by
  norm_num [bracket]

/-- Math Workspace anchor: h-60c29db24b3e400a. The four given representatives give cross ratio six. -/
theorem original_crossRatio_determinants : crossRatio (finite 2) infinity (finite (-1)) exerciseD original_distinct = 6 := by
  have h := crossRatio_mk (vector_nonzero (x := 2) (y := 1) (Or.inl (by norm_num)))
    (vector_nonzero (x := 1) (y := 0) (Or.inl (by norm_num)))
    (vector_nonzero (x := -1) (y := 1) (Or.inl (by norm_num)))
    (vector_nonzero (x := 3) (y := 2) (Or.inl (by norm_num))) original_distinct
  rw [show crossRatio (finite 2) infinity (finite (-1)) exerciseD original_distinct =
    crossRatioOfVectors ![2, 1] ![1, 0] ![-1, 1] ![3, 2] from h]
  norm_num [crossRatioOfVectors, bracket]

/-- The formula with infinity in the second position independently gives the same value. -/
theorem original_crossRatio_finite : crossRatio (finite 2) infinity (finite (-1)) exerciseD original_distinct = 6 := by
  have h : FourDistinct (finite 2) infinity (finite (-1)) (finite (3 / 2)) := by
    simpa only [exerciseD_finite] using original_distinct
  have he := crossRatio_infinity_second 2 (-1) (3 / 2) h
  norm_num at he
  simpa only [← exerciseD_finite] using he

/-- The matrix specified in exercise 3.1, with determinant `-1`. -/
def exerciseMatrix : ProjectiveMatrix := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -2]
  (by rw [Matrix.det_fin_two_of]; norm_num)

theorem exerciseMatrix_det : (exerciseMatrix : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  change Matrix.det (!![0, 1; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) = -1
  rw [Matrix.det_fin_two_of]
  norm_num

/-- Applying this matrix takes the column `(x,y)` to `(y,x-2y)`. -/
theorem exerciseMatrix_mulVec (x y : ℝ) :
    (exerciseMatrix : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![x, y] = ![y, x - 2 * y] := by
  funext i
  fin_cases i <;> simp [exerciseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem transform_vector (x y : ℝ) (h : (![x, y] : Coordinates) ≠ 0)
    (h' : (![y, x - 2 * y] : Coordinates) ≠ 0) :
    transform exerciseMatrix (Projectivization.mk ℝ ![x, y] h) =
      Projectivization.mk ℝ ![y, x - 2 * y] h' := by
  simpa only [exerciseMatrix_mulVec] using transform_mk exerciseMatrix h

/-- The four images are infinity, zero, `-1/3`, and `-2`, in that order. -/
theorem exercise_images : transform exerciseMatrix (finite 2) = infinity ∧ transform exerciseMatrix infinity = finite 0 ∧
    transform exerciseMatrix (finite (-1)) = finite (-1 / 3) ∧ transform exerciseMatrix exerciseD = finite (-2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [finite, infinity] using transform_vector 2 1
      (vector_nonzero (Or.inl (by norm_num))) (vector_nonzero (Or.inl (by norm_num)))
  · simpa [finite, infinity] using transform_vector 1 0
      (vector_nonzero (Or.inl (by norm_num))) (vector_nonzero (Or.inr (by norm_num)))
  · unfold finite at ⊢
    have h := transform_vector (-1) 1 (vector_nonzero (Or.inl (by norm_num)))
      (vector_nonzero (Or.inl (by norm_num)))
    norm_num at h
    rw [h]
    change Projectivization.mk ℝ ![1, -3] _ = finite (-1 / 3)
    rw [mk_eq_finite (vector_nonzero (Or.inl (by norm_num))) (by norm_num)]
    norm_num
  · unfold exerciseD
    have h := transform_vector 3 2 (vector_nonzero (Or.inl (by norm_num)))
      (vector_nonzero (Or.inl (by norm_num)))
    norm_num at h
    rw [h, mk_eq_finite (vector_nonzero (Or.inl (by norm_num))) (by norm_num)]
    norm_num

/-- The four image coordinates directly give cross ratio six. -/
theorem image_crossRatio_finite :
    ∃ h : FourDistinct infinity (finite 0) (finite (-1 / 3)) (finite (-2)),
      crossRatio infinity (finite 0) (finite (-1 / 3)) (finite (-2)) h = 6 := by
  obtain ⟨hA, hB, hC, hD⟩ := exercise_images
  have h : FourDistinct infinity (finite 0) (finite (-1 / 3)) (finite (-2)) := by
    simpa only [hA, hB, hC, hD] using original_distinct.transform exerciseMatrix
  refine ⟨h, ?_⟩
  rw [crossRatio_infinity_first]
  norm_num

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioExercise
