import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Gradient InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

private abbrev SquarePlane := EuclideanSpace ℝ (Fin 2)

/-- The height function of the exercise in true Euclidean coordinates. -/
def obliqueSquareHeight (p : SquarePlane) : ℝ := 2 * p 0 + p 1

/-- The horizontal coordinate bounds of the height section. -/
noncomputable def obliqueSectionLower (t : ℝ) : ℝ := max 0 ((t - 1) / 2)

noncomputable def obliqueSectionUpper (t : ℝ) : ℝ := min 1 (t / 2)

/-- The nonnegative width of the admissible interval of horizontal coordinates. -/
noncomputable def obliqueSquareDensity (t : ℝ) : ℝ := max (obliqueSectionUpper t - obliqueSectionLower t) 0

/-- The actual height fiber intersected with the Euclidean closed unit square. -/
def obliqueSquareSection (t : ℝ) : Set SquarePlane :=
  {p | obliqueSquareHeight p = t} ∩ euclideanUnitCube 2

/-- The height fiber parametrized by its actual horizontal coordinate. -/
def obliqueSectionChart (t x : ℝ) : SquarePlane := WithLp.toLp 2 ![x, t - 2 * x]

theorem continuous_obliqueSquareHeight : Continuous obliqueSquareHeight := by
  exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).add (EuclideanSpace.proj 1).continuous

theorem continuous_obliqueSquareDensity : Continuous obliqueSquareDensity := by
  unfold obliqueSquareDensity obliqueSectionLower obliqueSectionUpper
  fun_prop

theorem obliqueSquareDensity_nonneg (t : ℝ) : 0 ≤ obliqueSquareDensity t := le_max_right _ _

theorem mem_obliqueUnitSquare_iff (p : SquarePlane) :
    p ∈ euclideanUnitCube 2 ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 := by
  change ((∀ i : Fin 2, 0 ≤ p i) ∧ (∀ i : Fin 2, p i ≤ 1)) ↔ _
  simp only [Fin.forall_fin_two, mem_Icc]
  tauto

/-- The actual section is the image of the exact admissible interval of horizontal coordinates.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareSection_eq_image (t : ℝ) :
    obliqueSquareSection t = obliqueSectionChart t '' Icc (obliqueSectionLower t) (obliqueSectionUpper t) := by
  ext p
  constructor
  · rintro ⟨hHeight, hSquare⟩
    change 2 * p 0 + p 1 = t at hHeight
    obtain ⟨hx, hy⟩ := (mem_obliqueUnitSquare_iff p).mp hSquare
    refine ⟨p 0, ⟨max_le hx.1 (by linarith [hy.2]), le_min hx.2 (by linarith [hy.1])⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change t - 2 * p 0 = p 1
      linarith
  · rintro ⟨x, hx, rfl⟩
    have hLower : max 0 ((t - 1) / 2) ≤ x := hx.1
    have hUpper : x ≤ min 1 (t / 2) := hx.2
    obtain ⟨hX0, hY1⟩ := max_le_iff.mp hLower
    obtain ⟨hX1, hY0⟩ := le_min_iff.mp hUpper
    constructor
    · change 2 * x + (t - 2 * x) = t
      ring
    · apply (mem_obliqueUnitSquare_iff _).mpr
      change (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ t - 2 * x ∧ t - 2 * x ≤ 1)
      exact ⟨⟨hX0, hX1⟩, ⟨by linarith, by linarith⟩⟩

/-- If the lower endpoint exceeds the upper one, the section is exactly empty.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareSection_empty_iff (t : ℝ) :
    obliqueSquareSection t = ∅ ↔ obliqueSectionUpper t < obliqueSectionLower t := by
  rw [obliqueSquareSection_eq_image, image_eq_empty, Icc_eq_empty_iff, not_le]

/-- Exact gradient norm of the height, in the Euclidean metric.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem norm_gradient_obliqueSquareHeight (p : SquarePlane) : ‖∇ obliqueSquareHeight p‖ = Real.sqrt 5 := by
  let e : SquarePlane := WithLp.toLp 2 ![2, 1]
  let L : SquarePlane →L[ℝ] ℝ := (2 : ℝ) • EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have hDual : InnerProductSpace.toDual ℝ SquarePlane e = L := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    change w 0 * 2 + w 1 * 1 = 2 * w 0 + w 1
    ring
  have hGradient : HasGradientAt obliqueSquareHeight e p := by
    rw [hasGradientAt_iff_hasFDerivAt, hDual]
    exact L.hasFDerivAt
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
  rw [hGradient.gradient, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (2 : ℝ)^2 + 1^2 = 5
  norm_num

/-- The normalized Hausdorff length of each actual section is `√5` times its horizontal width.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareSection_length (t : ℝ) :
    normalizedHausdorffMeasure 1 (obliqueSquareSection t) = ENNReal.ofReal (Real.sqrt 5 * obliqueSquareDensity t) := by
  let v : SquarePlane := WithLp.toLp 2 ![1, -2]
  let z : SquarePlane := WithLp.toLp 2 ![0, t]
  have hNorm : ‖v‖ = Real.sqrt 5 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
    rw [Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ)^2 + (-2)^2 = 5
    norm_num
  have hChart : obliqueSectionChart t = (IsometryEquiv.vaddConst z) ∘ (fun x : ℝ => x • v) := by
    funext x
    apply PiLp.ext
    intro i
    fin_cases i
    · change x = x * 1 + 0
      ring
    · change t - 2 * x = x * (-2) + t
      ring
  have hc : hausdorffCubeConstant 1 = 1 := by
    obtain ⟨hLower, hUpper⟩ := hausdorffCubeConstant_bounds 1
    exact le_antisymm (by simpa only [Nat.cast_one, ENNReal.one_rpow] using hUpper) hLower
  have hImage : obliqueSectionChart t '' Icc (obliqueSectionLower t) (obliqueSectionUpper t) =
      (IsometryEquiv.vaddConst z) '' ((fun x : ℝ => x • v) '' Icc (obliqueSectionLower t) (obliqueSectionUpper t)) := by
    rw [hChart, image_image]
    rfl
  rw [obliqueSquareSection_eq_image, normalizedHausdorffMeasure, hc, inv_one, one_smul,
    hImage, Nat.cast_one, IsometryEquiv.hausdorffMeasure_image,
    hausdorffMeasure_smul_right_image, hausdorffMeasure_real, Real.volume_Icc]
  change (‖v‖₊ : ℝ≥0∞) * ENNReal.ofReal (obliqueSectionUpper t - obliqueSectionLower t) = _
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, hNorm, obliqueSquareDensity,
    ENNReal.ofReal_mul (Real.sqrt_nonneg 5), ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le _)]

/-- The exact rising branch, including both endpoints.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareDensity_on_first {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : obliqueSquareDensity t = t / 2 := by
  rw [obliqueSquareDensity, obliqueSectionLower, obliqueSectionUpper,
    max_eq_left (show (t - 1) / 2 ≤ 0 by linarith [ht.2]), min_eq_right (show t / 2 ≤ 1 by linarith [ht.2]),
    sub_zero, max_eq_left (by linarith [ht.1])]

/-- The exact constant branch, including both endpoints.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareDensity_on_middle {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) : obliqueSquareDensity t = 1 / 2 := by
  rw [obliqueSquareDensity, obliqueSectionLower, obliqueSectionUpper,
    max_eq_right (show 0 ≤ (t - 1) / 2 by linarith [ht.1]), min_eq_right (show t / 2 ≤ 1 by linarith [ht.2]),
    show t / 2 - (t - 1) / 2 = (1 : ℝ) / 2 by ring]
  norm_num

/-- The exact falling branch, including both endpoints.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareDensity_on_last {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) : obliqueSquareDensity t = (3 - t) / 2 := by
  rw [obliqueSquareDensity, obliqueSectionLower, obliqueSectionUpper,
    max_eq_right (show 0 ≤ (t - 1) / 2 by linarith [ht.1]), min_eq_left (show 1 ≤ t / 2 by linarith [ht.1]),
    show 1 - (t - 1) / 2 = (3 - t) / 2 by ring, max_eq_left (by linarith [ht.2])]

/-- The density is exactly zero at every height strictly outside the range.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareDensity_off_range {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 3) : obliqueSquareDensity t = 0 := by
  have hLowerZero : 0 ≤ obliqueSectionLower t := le_max_left _ _
  have hLower : (t - 1) / 2 ≤ obliqueSectionLower t := le_max_right _ _
  have hUpper : obliqueSectionUpper t ≤ t / 2 := min_le_right _ _
  have hUpperOne : obliqueSectionUpper t ≤ 1 := min_le_left _ _
  by_cases ht0 : t < 0
  · exact max_eq_right (by linarith)
  · have ht3 : 3 < t := lt_of_not_ge fun h => ht ⟨le_of_not_gt ht0, h⟩
    exact max_eq_right (by linarith)

/-- Dividing the intrinsic section length by the actual gradient norm yields the explicit width.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquareSection_length_div_grad (t : ℝ) (p : SquarePlane) :
    (normalizedHausdorffMeasure 1 (obliqueSquareSection t)).toReal / ‖∇ obliqueSquareHeight p‖ =
      obliqueSquareDensity t := by
  rw [norm_gradient_obliqueSquareHeight, obliqueSquareSection_length,
    ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg 5) (obliqueSquareDensity_nonneg t))]
  have h : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h]

end MathLibrary.GeometricMeasureTheory
