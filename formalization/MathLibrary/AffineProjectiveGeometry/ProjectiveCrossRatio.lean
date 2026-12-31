import MathLibrary.AffineProjectiveGeometry.AffineLinesAndPlanes
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Projectivization.Action

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatio

open scoped Matrix

noncomputable section

abbrev Coordinates := Fin 2 → ℝ
abbrev Point := Projectivization ℝ Coordinates
abbrev ProjectiveMatrix := Matrix.GeneralLinearGroup (Fin 2) ℝ

section ProjectiveLine

/-- Math Workspace anchor: h-ed8b66964249dbb0. The point transformation induced by a matrix. -/
def transform (M : ProjectiveMatrix) (P : Point) : Point := Matrix.GeneralLinearGroup.toLin M • P

private theorem matrix_mulVec_ne_zero (M : ProjectiveMatrix) {u : Coordinates} (hu : u ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u ≠ 0 := by
  let f := (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
  change f u ≠ 0
  exact fun h => hu (f.injective (h.trans f.map_zero.symm))

/-- The action multiplies every nonzero homogeneous representative by the matrix. -/
theorem transform_mk (M : ProjectiveMatrix) {u : Coordinates} (hu : u ≠ 0) :
    transform M (Projectivization.mk ℝ u hu) =
      Projectivization.mk ℝ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) (matrix_mulVec_ne_zero M hu) := by
  rw [transform, Projectivization.smul_mk]
  rfl

/-- Matrix multiplication represents composition of projective transformations. -/
theorem transform_mul (M N : ProjectiveMatrix) (P : Point) :
    transform (M * N) P = transform M (transform N P) := by
  simp [transform, mul_smul]

@[simp] theorem transform_one (P : Point) : transform 1 P = P := by simp [transform]

/-- The inverse matrix induces the inverse point transformation. -/
theorem transform_inv_left (M : ProjectiveMatrix) (P : Point) : transform M⁻¹ (transform M P) = P := by
  rw [← transform_mul, inv_mul_cancel, transform_one]

/-- A projective matrix maps distinct points to distinct points. -/
theorem transform_injective (M : ProjectiveMatrix) : Function.Injective (transform M) :=
  Function.LeftInverse.injective (f := transform M) (g := transform M⁻¹) (transform_inv_left M)

theorem finiteRep_ne_zero (x : ℝ) : (![x, 1] : Coordinates) ≠ 0 := by
  intro h
  have he := congrFun h 1
  norm_num at he

theorem infinityRep_ne_zero : (![1, 0] : Coordinates) ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num at he

/-- The projective point represented by `[x:1]`. -/
def finite (x : ℝ) : Point := Projectivization.mk ℝ ![x, 1] (finiteRep_ne_zero x)

/-- The projective point at infinity, represented by `[1:0]`. -/
def infinity : Point := Projectivization.mk ℝ ![1, 0] infinityRep_ne_zero

/-- Divide by the second coordinate whenever it is nonzero. -/
theorem mk_eq_finite {u : Coordinates} (hu : u ≠ 0) (h : u 1 ≠ 0) :
    Projectivization.mk ℝ u hu = finite (u 0 / u 1) := by
  unfold finite
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨u 1, funext fun i => ?_⟩
  fin_cases i
  · change u 1 * (u 0 / u 1) = u 0
    field_simp
  · change u 1 * 1 = u 1
    simp

/-- The second coordinate vanishes exactly at infinity. -/
theorem mk_eq_infinity_iff {u : Coordinates} (hu : u ≠ 0) :
    Projectivization.mk ℝ u hu = infinity ↔ u 1 = 0 := by
  unfold infinity
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨k, hk⟩
    have h := congrFun hk 1
    change k * 0 = u 1 at h
    simpa using h.symm
  · intro hz
    refine ⟨u 0, funext fun i => ?_⟩
    fin_cases i
    · change u 0 * 1 = u 0
      simp
    · change u 0 * 0 = u 1
      simp [hz]

/-- Two finite projective points agree exactly when their finite coordinates agree. -/
theorem finite_eq_finite_iff (a b : ℝ) : finite a = finite b ↔ a = b := by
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

theorem finite_ne_infinity (a : ℝ) : finite a ≠ infinity := by
  unfold finite
  rw [ne_eq, mk_eq_infinity_iff]
  norm_num

theorem infinity_ne_finite (a : ℝ) : infinity ≠ finite a := (finite_ne_infinity a).symm

end ProjectiveLine

/-- The determinant of the matrix with columns `u` and `v`. -/
def bracket (u v : Coordinates) : ℝ := u 0 * v 1 - v 0 * u 1

theorem bracket_eq_zero_iff {u v : Coordinates} (hu : u ≠ 0) (hv : v ≠ 0) :
    bracket u v = 0 ↔ Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · intro h
    change u 0 * v 1 - v 0 * u 1 = 0 at h
    by_cases hx : v 0 = 0
    · have hy : v 1 ≠ 0 := by
        intro hy
        apply hv
        funext i
        fin_cases i <;> assumption
      have hux : u 0 = 0 := (mul_eq_zero.mp (by simpa [hx] using h)).resolve_right hy
      refine ⟨u 1 / v 1, funext fun i => ?_⟩
      fin_cases i
      · change u 1 / v 1 * v 0 = u 0
        simp [hx, hux]
      · change u 1 / v 1 * v 1 = u 1
        exact div_mul_cancel₀ _ hy
    · refine ⟨u 0 / v 0, funext fun i => ?_⟩
      fin_cases i
      · change u 0 / v 0 * v 0 = u 0
        exact div_mul_cancel₀ _ hx
      · change u 0 / v 0 * v 1 = u 1
        rw [div_mul_eq_mul_div, div_eq_iff hx]
        linarith only [h]
  · rintro ⟨k, rfl⟩
    change k * v 0 * v 1 - v 0 * (k * v 1) = 0
    ring

section CrossRatio

/-- Four projective points in the domain of the textbook cross ratio. -/
def FourDistinct (A B C D : Point) : Prop := A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D

/-- The specified determinant quotient on homogeneous representatives. -/
def crossRatioOfVectors (u v w z : Coordinates) : ℝ := bracket u w * bracket v z / (bracket u z * bracket v w)

/-- Math Workspace anchor: h-6302c45882e0ef2f. The cross ratio in the textbook convention. -/
def crossRatio (A B C D : Point) (_ : FourDistinct A B C D) : ℝ := crossRatioOfVectors A.rep B.rep C.rep D.rep

/-- Distinctness makes every cross-ratio denominator nonzero. -/
theorem crossRatio_denominator_ne_zero {A B C D : Point} (h : FourDistinct A B C D) :
    bracket A.rep D.rep * bracket B.rep C.rep ≠ 0 := by
  apply mul_ne_zero
  · intro he
    exact h.2.2.1 (by simpa using (bracket_eq_zero_iff A.rep_nonzero D.rep_nonzero).mp he)
  · intro he
    exact h.2.2.2.1 (by simpa using (bracket_eq_zero_iff B.rep_nonzero C.rep_nonzero).mp he)

private theorem bracket_smul_left (k : ℝ) (u v : Coordinates) : bracket (k • u) v = k * bracket u v := by
  simp [bracket, smul_eq_mul]
  ring

private theorem bracket_smul_right (k : ℝ) (u v : Coordinates) : bracket u (k • v) = k * bracket u v := by
  simp [bracket, smul_eq_mul]
  ring

/-- The same nonzero scale factor occurs in both parts of the determinant quotient. -/
theorem crossRatioOfVectors_scale {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (u v w z : Coordinates) : crossRatioOfVectors (a • u) (b • v) (c • w) (d • z) = crossRatioOfVectors u v w z := by
  simp only [crossRatioOfVectors, bracket_smul_left, bracket_smul_right]
  rw [show c * (a * bracket u w) * (d * (b * bracket v z)) = (a * b * c * d) * (bracket u w * bracket v z) by ring,
    show d * (a * bracket u z) * (c * (b * bracket v w)) = (a * b * c * d) * (bracket u z * bracket v w) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)

/-- The actual projective cross ratio can be evaluated on any nonzero representatives. -/
theorem crossRatio_mk {u v w z : Coordinates} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (h : FourDistinct (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv)
      (Projectivization.mk ℝ w hw) (Projectivization.mk ℝ z hz)) :
    crossRatio (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv)
      (Projectivization.mk ℝ w hw) (Projectivization.mk ℝ z hz) h = crossRatioOfVectors u v w z := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ w hw
  obtain ⟨d, hd⟩ := Projectivization.exists_smul_eq_mk_rep ℝ z hz
  rw [crossRatio, ← ha, ← hb, ← hc, ← hd]
  exact crossRatioOfVectors_scale a.ne_zero b.ne_zero c.ne_zero d.ne_zero u v w z

/-- The determinant of a pair of columns scales by the matrix determinant. -/
theorem bracket_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Coordinates) :
    bracket (M *ᵥ u) (M *ᵥ v) = M.det * bracket u v := by
  simp only [bracket, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Transforming four distinct points preserves their distinctness. -/
theorem FourDistinct.transform {A B C D : Point} (h : FourDistinct A B C D) (M : ProjectiveMatrix) :
    FourDistinct (transform M A) (transform M B) (transform M C) (transform M D) := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
  exact ⟨(transform_injective M).ne hab, (transform_injective M).ne hac, (transform_injective M).ne had,
    (transform_injective M).ne hbc, (transform_injective M).ne hbd, (transform_injective M).ne hcd⟩

/-- Math Workspace anchor: h-f665f160af80c896. Cross ratio is invariant under invertible matrices. -/
theorem crossRatio_transform {A B C D : Point} (h : FourDistinct A B C D) (M : ProjectiveMatrix) :
    crossRatio (transform M A) (transform M B) (transform M C) (transform M D) (h.transform M) =
      crossRatio A B C D h := by
  have hA := transform_mk M A.rep_nonzero
  have hB := transform_mk M B.rep_nonzero
  have hC := transform_mk M C.rep_nonzero
  have hD := transform_mk M D.rep_nonzero
  simp only [Projectivization.mk_rep] at hA hB hC hD
  have hrep := crossRatio_mk (matrix_mulVec_ne_zero M A.rep_nonzero) (matrix_mulVec_ne_zero M B.rep_nonzero)
    (matrix_mulVec_ne_zero M C.rep_nonzero) (matrix_mulVec_ne_zero M D.rep_nonzero)
    (by simpa only [hA, hB, hC, hD] using h.transform M)
  simp only [← hA, ← hB, ← hC, ← hD] at hrep
  rw [hrep]
  simp only [crossRatio, crossRatioOfVectors, bracket_mulVec]
  let k := (M : Matrix (Fin 2) (Fin 2) ℝ).det
  change (k * bracket A.rep C.rep) * (k * bracket B.rep D.rep) /
      ((k * bracket A.rep D.rep) * (k * bracket B.rep C.rep)) = _
  rw [show (k * bracket A.rep C.rep) * (k * bracket B.rep D.rep) =
      (k * k) * (bracket A.rep C.rep * bracket B.rep D.rep) by ring,
    show (k * bracket A.rep D.rep) * (k * bracket B.rep C.rep) =
      (k * k) * (bracket A.rep D.rep * bracket B.rep C.rep) by ring]
  have hk : k ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero M
  exact mul_div_mul_left _ _ (mul_ne_zero hk hk)

end CrossRatio

section CoordinateFormulas

/-- Math Workspace anchor: h-793a84f08d02be0b. The cross ratio of four finite coordinates. -/
theorem crossRatio_finite (a b c d : ℝ) (h : FourDistinct (finite a) (finite b) (finite c) (finite d)) :
    crossRatio (finite a) (finite b) (finite c) (finite d) h = (a - c) * (b - d) / ((a - d) * (b - c)) := by
  simpa [finite, crossRatioOfVectors, bracket] using
    crossRatio_mk (finiteRep_ne_zero a) (finiteRep_ne_zero b) (finiteRep_ne_zero c) (finiteRep_ne_zero d) h

/-- The coordinate formula when the first point is at infinity. -/
theorem crossRatio_infinity_first (b c d : ℝ) (h : FourDistinct infinity (finite b) (finite c) (finite d)) :
    crossRatio infinity (finite b) (finite c) (finite d) h = (b - d) / (b - c) := by
  simpa [finite, infinity, crossRatioOfVectors, bracket] using
    crossRatio_mk infinityRep_ne_zero (finiteRep_ne_zero b) (finiteRep_ne_zero c) (finiteRep_ne_zero d) h

/-- The coordinate formula when the second point is at infinity. -/
theorem crossRatio_infinity_second (a c d : ℝ) (h : FourDistinct (finite a) infinity (finite c) (finite d)) :
    crossRatio (finite a) infinity (finite c) (finite d) h = (a - c) / (a - d) := by
  simpa [finite, infinity, crossRatioOfVectors, bracket] using
    crossRatio_mk (finiteRep_ne_zero a) infinityRep_ne_zero (finiteRep_ne_zero c) (finiteRep_ne_zero d) h

/-- The coordinate formula when the third point is at infinity. -/
theorem crossRatio_infinity_third (a b d : ℝ) (h : FourDistinct (finite a) (finite b) infinity (finite d)) :
    crossRatio (finite a) (finite b) infinity (finite d) h = (b - d) / (a - d) := by
  have he : crossRatio (finite a) (finite b) infinity (finite d) h = (d - b) / (d - a) := by
    simpa [finite, infinity, crossRatioOfVectors, bracket] using
      crossRatio_mk (finiteRep_ne_zero a) (finiteRep_ne_zero b) infinityRep_ne_zero (finiteRep_ne_zero d) h
  rw [he, ← neg_sub b d, ← neg_sub a d, neg_div_neg_eq]

/-- The coordinate formula when the fourth point is at infinity. -/
theorem crossRatio_infinity_fourth (a b c : ℝ) (h : FourDistinct (finite a) (finite b) (finite c) infinity) :
    crossRatio (finite a) (finite b) (finite c) infinity h = (a - c) / (b - c) := by
  have he : crossRatio (finite a) (finite b) (finite c) infinity h = (c - a) / (c - b) := by
    simpa [finite, infinity, crossRatioOfVectors, bracket] using
      crossRatio_mk (finiteRep_ne_zero a) (finiteRep_ne_zero b) (finiteRep_ne_zero c) infinityRep_ne_zero h
  rw [he, ← neg_sub a c, ← neg_sub b c, neg_div_neg_eq]

end CoordinateFormulas

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatio
