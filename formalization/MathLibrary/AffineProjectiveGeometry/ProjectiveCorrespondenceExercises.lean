import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioReordering

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCorrespondenceExercises

open ProjectiveCrossRatio ProjectiveCrossRatioClassification ProjectiveCrossRatioReordering
open scoped Matrix

noncomputable section

/-- The two ordered quadruples correspond by a projective transformation. -/
def Correspond (P Q : Fin 4 → Point) : Prop := ∃ M : ProjectiveMatrix, ∀ i, transform M (P i) = Q i

/-- Equality of ordered cross ratios characterizes projective correspondence. -/
theorem correspond_iff {P Q : Fin 4 → Point} (hp : Function.Injective P) (hq : Function.Injective Q) :
    Correspond P Q ↔ orderedCrossRatio P hp = orderedCrossRatio Q hq := by
  constructor
  · rintro ⟨M, hM⟩
    exact crossRatio_eq_of_correspondence (injective_fourDistinct hp) (injective_fourDistinct hq) M
      (hM 0) (hM 1) (hM 2) (hM 3)
  · intro he
    obtain ⟨_, ⟨⟨M, rfl⟩, h₀, h₁, h₂, h₃⟩, _⟩ :=
      (exists_unique_correspondence_iff (injective_fourDistinct hp) (injective_fourDistinct hq)).mpr he
    refine ⟨M, fun i => ?_⟩
    fin_cases i <;> assumption

private theorem mk_image_of_mulVec {M : ProjectiveMatrix} {v w : Coordinates} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = w) :
    transform M (Projectivization.mk ℝ v hv) = Projectivization.mk ℝ w hw := by
  simpa only [he] using transform_mk M hv

private theorem nonzero_of_second {x y : ℝ} (hy : y ≠ 0) : (![x, y] : Coordinates) ≠ 0 :=
  fun h => hy (congrFun h 1)

section SwapExercise

/-- The given source quadruple `(∞,0,1,3)`. -/
def source : Fin 4 → Point := ![infinity, finite 0, finite 1, finite 3]

/-- The given target quadruple `(0,1,2,4)`. -/
def target : Fin 4 → Point := ![finite 0, finite 1, finite 2, finite 4]

private theorem source_injective : Function.Injective source := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [source, finite_eq_finite_iff, finite_ne_infinity, infinity_ne_finite] at h

private theorem target_injective : Function.Injective target := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [target, finite_eq_finite_iff] at h

/-- The source cross ratio is three. -/
theorem source_ratio : orderedCrossRatio source source_injective = 3 := by
  change crossRatio infinity (finite 0) (finite 1) (finite 3) (injective_fourDistinct source_injective) = 3
  rw [crossRatio_infinity_first]
  norm_num

/-- The target cross ratio is three halves. -/
theorem target_ratio : orderedCrossRatio target target_injective = 3 / 2 := by
  change crossRatio (finite 0) (finite 1) (finite 2) (finite 4) (injective_fourDistinct target_injective) = 3 / 2
  rw [crossRatio_finite]
  norm_num

/-- No transformation sends the given source to the unmodified target in order. -/
theorem original_no_correspondence : ¬ Correspond source target := by
  rw [correspond_iff source_injective target_injective, source_ratio, target_ratio]
  norm_num

/-- Math Workspace anchor: h-b51c80f515212dff. Exactly two swaps allow a projective correspondence. -/
theorem allowed_single_swaps (i j : Fin 4) (hij : i ≠ j) :
    Correspond source (target ∘ Equiv.swap i j) ↔
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  rw [correspond_iff source_injective (target_injective.comp (Equiv.swap i j).injective), source_ratio]
  change 3 = reorderedCrossRatio target target_injective (Equiv.swap i j) ↔ _
  have htable := reorderedCrossRatio_swaps target target_injective
  dsimp only at htable
  rw [target_ratio] at htable
  obtain ⟨h01, h23, h02, h13, h03, h12⟩ := htable
  have iCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have jCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases iCases with rfl | rfl | rfl | rfl <;> rcases jCases with rfl | rfl | rfl | rfl <;> try contradiction
  all_goals norm_num [h01, h23, h02, h13, h03, h12, Fin.ext_iff,
    Equiv.swap_comm (1 : Fin 4) 0, Equiv.swap_comm (2 : Fin 4) 0, Equiv.swap_comm (3 : Fin 4) 0,
    Equiv.swap_comm (2 : Fin 4) 1, Equiv.swap_comm (3 : Fin 4) 1, Equiv.swap_comm (3 : Fin 4) 2]

/-- The matrix chosen in the solution for the first and third positions swapped. -/
def chosenMatrix : ProjectiveMatrix := Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, -2; 1, -2]
  (by rw [Matrix.det_fin_two_of]; norm_num)

theorem chosenMatrix_det : (chosenMatrix : Matrix (Fin 2) (Fin 2) ℝ).det = -2 := by
  change Matrix.det (!![2, -2; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) = -2
  rw [Matrix.det_fin_two_of]
  norm_num

/-- The chosen matrix acts on any column by the indicated two linear expressions. -/
theorem chosenMatrix_mulVec (w : Coordinates) : (chosenMatrix : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w =
    ![2 * w 0 - 2 * w 1, w 0 - 2 * w 1] := by
  funext i
  fin_cases i <;> simp [chosenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The chosen matrix indeed realizes the indicated four images. -/
theorem chosenMatrix_images : ∀ i, transform chosenMatrix (source i) = (target ∘ Equiv.swap 0 2) i := by
  have h0 := mk_image_of_mulVec (M := chosenMatrix) infinityRep_ne_zero (finiteRep_ne_zero 2) (by
    rw [chosenMatrix_mulVec]
    funext i
    fin_cases i <;> norm_num)
  have hv1 := nonzero_of_second (x := -2) (y := -2) (by norm_num)
  have h1 := mk_image_of_mulVec (M := chosenMatrix) (finiteRep_ne_zero 0) hv1 (by
    rw [chosenMatrix_mulVec]
    funext i
    fin_cases i <;> norm_num)
  have hv2 := nonzero_of_second (x := 0) (y := -1) (by norm_num)
  have h2 := mk_image_of_mulVec (M := chosenMatrix) (finiteRep_ne_zero 1) hv2 (by
    rw [chosenMatrix_mulVec]
    funext i
    fin_cases i <;> norm_num)
  have h3 := mk_image_of_mulVec (M := chosenMatrix) (finiteRep_ne_zero 3) (finiteRep_ne_zero 4) (by
    rw [chosenMatrix_mulVec]
    funext i
    fin_cases i <;> norm_num)
  intro i
  fin_cases i
  · exact h0
  · change transform chosenMatrix (finite 0) = finite 1
    rw [show transform chosenMatrix (finite 0) = Projectivization.mk ℝ ![-2, -2] hv1 from h1,
      mk_eq_finite hv1 (by norm_num)]
    norm_num
  · change transform chosenMatrix (finite 1) = finite 0
    rw [show transform chosenMatrix (finite 1) = Projectivization.mk ℝ ![0, -1] hv2 from h2,
      mk_eq_finite hv2 (by norm_num)]
    norm_num
  · exact h3

end SwapExercise

section HarmonicExercise

/-- Math Workspace anchor: h-0ac7a3d2828f1e7d. The last pair can be exchanged while fixing the first pair at ratio `-1`. -/
theorem harmonic_correspondence_iff (P : Fin 4 → Point) (hp : Function.Injective P) :
    Correspond P (P ∘ Equiv.swap 2 3) ↔ orderedCrossRatio P hp = -1 := by
  rw [correspond_iff hp (hp.comp (Equiv.swap 2 3).injective)]
  change orderedCrossRatio P hp = reorderedCrossRatio P hp (Equiv.swap 2 3) ↔ _
  rw [(reorderedCrossRatio_swaps P hp).2.1]
  let r := orderedCrossRatio P hp
  have hr := crossRatio_ne_zero_one (injective_fourDistinct hp)
  change r = 1 / r ↔ r = -1
  constructor
  · intro he
    have hr₀ : r ≠ 0 := hr.1
    have hmul : r * r = 1 := (eq_div_iff hr₀).mp he
    have hz : (r - 1) * (r + 1) = 0 := by nlinarith only [hmul]
    have hrplus := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hr.2)
    linarith only [hrplus]
  · intro he
    rw [he]
    norm_num

/-- When the first point is infinity, the harmonic condition gives `d = 2b - c`. -/
theorem harmonic_finite_iff {b c d : ℝ} (h : FourDistinct infinity (finite b) (finite c) (finite d)) :
    crossRatio infinity (finite b) (finite c) (finite d) h = -1 ↔ d = 2 * b - c := by
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr fun he => h.2.2.2.1 ((finite_eq_finite_iff _ _).mpr he)
  rw [crossRatio_infinity_first, div_eq_iff hbc]
  constructor <;> intro he <;> linarith only [he]

/-- The harmonic condition says that the second coordinate is the midpoint of the last two. -/
theorem harmonic_finite_iff_midpoint {b c d : ℝ} (h : FourDistinct infinity (finite b) (finite c) (finite d)) :
    crossRatio infinity (finite b) (finite c) (finite d) h = -1 ↔ b = (c + d) / 2 := by
  rw [harmonic_finite_iff]
  constructor <;> intro he <;> linarith only [he]

/-- The general fourth point in the stated affine chart is `2b-c`. -/
theorem harmonic_fourthPoint_iff {b c : ℝ} {D : Point} (h : FourDistinct infinity (finite b) (finite c) D) :
    crossRatio infinity (finite b) (finite c) D h = -1 ↔ D = finite (2 * b - c) := by
  have hd : D.rep 1 ≠ 0 := by
    intro he
    exact h.2.2.1 ((Projectivization.mk_rep D).symm.trans ((mk_eq_infinity_iff D.rep_nonzero).mpr he)).symm
  have hfinite : D = finite (D.rep 0 / D.rep 1) := (Projectivization.mk_rep D).symm.trans (mk_eq_finite D.rep_nonzero hd)
  obtain ⟨d, rfl⟩ : ∃ d : ℝ, D = finite d := ⟨_, hfinite⟩
  rw [harmonic_finite_iff, finite_eq_finite_iff]

/-- For two distinct finite inputs, the four harmonic points are genuinely distinct. -/
theorem harmonic_points_distinct {b c : ℝ} (hbc : b ≠ c) :
    FourDistinct infinity (finite b) (finite c) (finite (2 * b - c)) := by
  refine ⟨infinity_ne_finite _, infinity_ne_finite _, infinity_ne_finite _, (finite_eq_finite_iff _ _).not.mpr hbc, ?_, ?_⟩
  · intro h
    exact hbc (by linarith only [(finite_eq_finite_iff _ _).mp h])
  · intro h
    exact hbc (by linarith only [(finite_eq_finite_iff _ _).mp h])

/-- The coordinate reflection in `b` is given by the matrix from the solution. -/
def reflectionMatrix (b : ℝ) : ProjectiveMatrix := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 2*b; 0, 1]
  (by rw [Matrix.det_fin_two_of]; norm_num)

theorem reflectionMatrix_det (b : ℝ) : (reflectionMatrix b : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  change Matrix.det (!![-1, 2*b; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = -1
  rw [Matrix.det_fin_two_of]
  norm_num

/-- The matrix acts on finite readings by `t ↦ 2b-t`. -/
theorem reflectionMatrix_finite (b t : ℝ) : transform (reflectionMatrix b) (finite t) = finite (2*b - t) := by
  apply mk_image_of_mulVec (M := reflectionMatrix b) (finiteRep_ne_zero t) (finiteRep_ne_zero (2*b-t))
  funext i
  fin_cases i
  · simp [reflectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [reflectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Infinity is fixed by the harmonic reflection. -/
theorem reflectionMatrix_infinity (b : ℝ) : transform (reflectionMatrix b) infinity = infinity := by
  have ht := transform_mk (reflectionMatrix b) infinityRep_ne_zero
  change transform (reflectionMatrix b) infinity = _ at ht
  rw [ht, mk_eq_infinity_iff]
  simp [reflectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The reflection fixes infinity and `b` and exchanges `c` with `2b-c`. -/
theorem reflectionMatrix_images (b c : ℝ) : transform (reflectionMatrix b) infinity = infinity ∧
    transform (reflectionMatrix b) (finite b) = finite b ∧
    transform (reflectionMatrix b) (finite c) = finite (2 * b - c) ∧
    transform (reflectionMatrix b) (finite (2 * b - c)) = finite c := by
  refine ⟨reflectionMatrix_infinity b, ?_, reflectionMatrix_finite b c, ?_⟩
  · rw [reflectionMatrix_finite, finite_eq_finite_iff]
    ring
  · rw [reflectionMatrix_finite, finite_eq_finite_iff]
    ring

end HarmonicExercise

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCorrespondenceExercises
