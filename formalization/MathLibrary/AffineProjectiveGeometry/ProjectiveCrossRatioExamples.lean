import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioClassification

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioExamples

open ProjectiveCrossRatio ProjectiveNormalization ProjectiveCrossRatioClassification
open scoped Matrix

noncomputable section

section FinitePointToInfinity

/-- The matrix of the opening change of readings. -/
def changeOfReadings : ProjectiveMatrix := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1]
  (by rw [Matrix.det_fin_two_of]; norm_num)

theorem changeOfReadings_det : (changeOfReadings : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  change Matrix.det (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [Matrix.det_fin_two_of]
  norm_num

private theorem changeOfReadings_rep_ne_zero (t : ℝ) : (![t, t + 1] : Coordinates) ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  change t = 0 at h₀
  change t + 1 = 0 at h₁
  linarith only [h₀, h₁]

/-- Every finite point `[t:1]` goes to `[t:t+1]`. -/
theorem changeOfReadings_apply (t : ℝ) : transform changeOfReadings (finite t) =
    Projectivization.mk ℝ ![t, t + 1] (changeOfReadings_rep_ne_zero t) := by
  have he : (changeOfReadings : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![t, 1] = ![t, t + 1] := by
    funext i
    fin_cases i <;> simp [changeOfReadings, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simpa only [he, finite] using transform_mk changeOfReadings (finiteRep_ne_zero t)

/-- The exceptional finite point moves to infinity. -/
theorem changeOfReadings_infinity_iff (t : ℝ) : transform changeOfReadings (finite t) = infinity ↔ t = -1 := by
  rw [changeOfReadings_apply, mk_eq_infinity_iff]
  change t + 1 = 0 ↔ t = -1
  constructor <;> intro h <;> linarith only [h]

/-- Every other finite reading becomes `t/(t+1)`. -/
theorem changeOfReadings_finite (t : ℝ) (h : t ≠ -1) : transform changeOfReadings (finite t) = finite (t / (t + 1)) := by
  have hz : t + 1 ≠ 0 := fun he => h (by linarith only [he])
  rw [changeOfReadings_apply]
  exact mk_eq_finite (changeOfReadings_rep_ne_zero t) hz

/-- The four image points are the given infinity and three finite readings. -/
theorem changeOfReadings_sample : transform changeOfReadings (finite (-1)) = infinity ∧
    transform changeOfReadings (finite 0) = finite 0 ∧ transform changeOfReadings (finite 1) = finite (1 / 2) ∧
    transform changeOfReadings (finite 2) = finite (2 / 3) := by
  refine ⟨(changeOfReadings_infinity_iff _).mpr rfl, ?_, ?_, ?_⟩
  · simpa using changeOfReadings_finite 0 (by norm_num)
  · rw [changeOfReadings_finite 1 (by norm_num)]
    norm_num
  · rw [changeOfReadings_finite 2 (by norm_num)]
    norm_num

private theorem sample_distinct : FourDistinct (finite (-1)) (finite 0) (finite 1) (finite 2) := by
  norm_num [FourDistinct, finite_eq_finite_iff]

/-- Math Workspace anchor: h-2ef7f8bf299f81aa. Before and after the change the cross ratio is `4/3`. -/
theorem changeOfReadings_crossRatio : crossRatio (finite (-1)) (finite 0) (finite 1) (finite 2) sample_distinct = 4 / 3 ∧
    ∃ h : FourDistinct infinity (finite 0) (finite (1 / 2)) (finite (2 / 3)),
      crossRatio infinity (finite 0) (finite (1 / 2)) (finite (2 / 3)) h = 4 / 3 := by
  obtain ⟨hA, hB, hC, hD⟩ := changeOfReadings_sample
  have h : FourDistinct infinity (finite 0) (finite (1 / 2)) (finite (2 / 3)) := by
    simpa only [hA, hB, hC, hD] using sample_distinct.transform changeOfReadings
  refine ⟨?_, h, ?_⟩
  · rw [crossRatio_finite]
    norm_num
  · rw [crossRatio_infinity_first]
    norm_num

end FinitePointToInfinity

section Degeneracy

/-- Math Workspace anchor: h-322bae602138a937. A repeated finite point can cause a zero denominator. -/
theorem repeated_finite_determinants :
    bracket ![0, 1] ![2, 1] * bracket ![1, 1] ![0, 1] = -2 ∧
    bracket ![0, 1] ![0, 1] * bracket ![1, 1] ![2, 1] = 0 := by norm_num [bracket]

/-- The repeated finite tuple is outside the domain of the cross ratio. -/
theorem repeated_finite_outside_domain : ¬ FourDistinct (finite 0) (finite 1) (finite 2) (finite 0) :=
  fun h => h.2.2.1 rfl

/-- Repeating the third point as the fourth gives a raw quotient of one with nonzero denominator. -/
theorem repeated_last_raw (A B C : Point) (h : TripleDistinct A B C) :
    bracket A.rep C.rep * bracket B.rep C.rep ≠ 0 ∧ crossRatioOfVectors A.rep B.rep C.rep C.rep = 1 := by
  have ha : bracket A.rep C.rep ≠ 0 := fun he => h.2.1 (by
    simpa using (bracket_eq_zero_iff A.rep_nonzero C.rep_nonzero).mp he)
  have hb : bracket B.rep C.rep ≠ 0 := fun he => h.2.2 (by
    simpa using (bracket_eq_zero_iff B.rep_nonzero C.rep_nonzero).mp he)
  exact ⟨mul_ne_zero ha hb, div_self (mul_ne_zero ha hb)⟩

/-- Even with nonzero denominator, repeating the third point is outside the stated domain. -/
theorem repeated_last_outside_domain (A B C : Point) : ¬ FourDistinct A B C C :=
  fun h => h.2.2.2.2.2 rfl

/-- The singular matrix used to show why an invertible matrix is required. -/
def singularExample : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The singular matrix sends one legal representative to zero and two others to the same direction. -/
theorem singularExample_images : singularExample *ᵥ ![0, 1] = 0 ∧
    singularExample *ᵥ ![1, 1] = ![1, 0] ∧ singularExample *ᵥ ![2, 1] = ![2, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [singularExample, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix cannot induce a projective transformation through the invertible matrix group. -/
theorem singularExample_no_unit : ¬ ∃ M : ProjectiveMatrix, (M : Matrix (Fin 2) (Fin 2) ℝ) = singularExample := by
  rintro ⟨M, h⟩
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero M
  rw [h, singularExample, Matrix.det_fin_two_of] at hdet
  norm_num at hdet

end Degeneracy

section InfinityToFinite

private theorem laterTriple_distinct : TripleDistinct (finite 1) (finite 2) (finite 4) := by
  norm_num [TripleDistinct, finite_eq_finite_iff]

/-- The normalization sending `(1,2,4)` to `(∞,0,1)`. -/
abbrev laterNormalization : ProjectiveMatrix := normalizationMatrix (finite 1) (finite 2) (finite 4) laterTriple_distinct

/-- The normalized transformation of the three given finite points. -/
theorem laterNormalization_standard : transform laterNormalization (finite 1) = infinity ∧
    transform laterNormalization (finite 2) = finite 0 ∧ transform laterNormalization (finite 4) = finite 1 :=
  normalization_standard laterTriple_distinct

/-- Math Workspace anchor: h-e03c5a0f762f01fe. This normalization has formula `[3(x-2y):2(x-y)]`. -/
theorem laterNormalization_rep (z : Coordinates) (hz : z ≠ 0) :
    ∃ h : (![3 * (z 0 - 2 * z 1), 2 * (z 0 - z 1)] : Coordinates) ≠ 0,
      transform laterNormalization (Projectivization.mk ℝ z hz) =
        Projectivization.mk ℝ ![3 * (z 0 - 2 * z 1), 2 * (z 0 - z 1)] h := by
  obtain ⟨hn, he⟩ := normalization_formula laterTriple_distinct (finiteRep_ne_zero 1) (finiteRep_ne_zero 2)
    (finiteRep_ne_zero 4) hz rfl rfl rfl
  have hrep : (![bracket ![1, 1] ![4, 1] * bracket ![2, 1] z,
      bracket ![2, 1] ![4, 1] * bracket ![1, 1] z] : Coordinates) =
      ![3 * (z 0 - 2 * z 1), 2 * (z 0 - z 1)] := by
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  exact ⟨hrep ▸ hn, by simpa only [hrep] using he⟩

/-- Infinity goes to the finite point `[3:2]`. -/
theorem laterNormalization_infinity : transform laterNormalization infinity = finite (3 / 2) := by
  obtain ⟨hn, he⟩ := laterNormalization_rep ![1, 0] infinityRep_ne_zero
  have hz : (![3 * ((![1, 0] : Coordinates) 0 - 2 * (![1, 0] : Coordinates) 1),
      2 * ((![1, 0] : Coordinates) 0 - (![1, 0] : Coordinates) 1)] : Coordinates) 1 ≠ 0 := by norm_num
  rw [infinity, he, mk_eq_finite hn hz]
  norm_num

private theorem laterQuadruple_distinct : FourDistinct (finite 1) (finite 2) (finite 4) infinity := by
  norm_num [FourDistinct, finite_eq_finite_iff, finite_ne_infinity]

/-- The normalized reading gives the cross ratio `[1,2;4,∞] = 3/2`. -/
theorem laterNormalization_crossRatio : crossRatio (finite 1) (finite 2) (finite 4) infinity laterQuadruple_distinct = 3 / 2 := by
  apply (finite_eq_finite_iff _ _).mp
  exact (normalization_crossRatio laterTriple_distinct laterQuadruple_distinct).symm.trans laterNormalization_infinity

end InfinityToFinite

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioExamples
