import MathLibrary.Analysis.CoareaFormula.ScalarChartSliceTransport
import MathLibrary.Analysis.SmoothSard.SardEuclideanCoordinateTransport
import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The genuine Euclidean cylinder over the Borel base; the selected last
coordinate ranges over the open interval in the exercise.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
def twoBranchCylinder {m : ℕ} (D : Set 𝔼[m]) (a b : ℝ) : Set 𝔼[m + 1] :=
  euclidean_pivot_prod (Fin.last m) ⁻¹' (Ioo (-a) b ×ˢ D)

/-- The source function squares the actual last Euclidean coordinate.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
def twoBranchSquareHeight {m : ℕ} (x : 𝔼[m + 1]) : ℝ := (x (Fin.last m)) ^ 2

/-- The horizontal sheet at a fixed height coordinate is the image of the
same base set under true Euclidean coordinate insertion.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
def twoBranchHorizontalSheet {m : ℕ} (D : Set 𝔼[m]) (s : ℝ) : Set 𝔼[m + 1] :=
  scalar_chart_parameter (Fin.last m) s '' D

private theorem mem_horizontalSheet_iff {m : ℕ} {D : Set 𝔼[m]} {s : ℝ} {x : 𝔼[m + 1]} :
    x ∈ twoBranchHorizontalSheet D s ↔
      x (Fin.last m) = s ∧ (euclidean_pivot_prod (Fin.last m) x).2 ∈ D := by
  let e := euclidean_pivot_prod (Fin.last m)
  constructor
  · rintro ⟨y, hy, rfl⟩
    have he : e (scalar_chart_parameter (Fin.last m) s y) = (s, y) := e.apply_symm_apply (s, y)
    exact ⟨scalar_chart_parameter_height _ _ _, by rw [he]; exact hy⟩
  · rintro ⟨hs, hy⟩
    refine ⟨(e x).2, hy, ?_⟩
    apply e.injective
    change e (e.symm (s, (e x).2)) = e x
    rw [e.apply_symm_apply]
    exact Prod.ext hs.symm rfl

/-- Each actual horizontal graph has normalized area equal to the Lebesgue
measure of the same base set.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchHorizontalSheet_area {m : ℕ} (D : Set 𝔼[m]) (s : ℝ) :
    normalizedHausdorffMeasure m (twoBranchHorizontalSheet D s) = volume D :=
  normalizedHausdorffMeasure_isometry_image (isometry_scalar_chart_parameter (Fin.last m) s) D

/-- Every positive level is the union of exactly the horizontal sheets whose
roots belong to the corresponding open branch intervals.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareFiber_positive {m : ℕ} (D : Set 𝔼[m]) {a b t : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    twoBranchCylinder D a b ∩ twoBranchSquareHeight ⁻¹' {t} =
      (if t ∈ Ioo (0 : ℝ) (a ^ 2) then twoBranchHorizontalSheet D (-Real.sqrt t) else ∅) ∪
        (if t ∈ Ioo (0 : ℝ) (b ^ 2) then twoBranchHorizontalSheet D (Real.sqrt t) else ∅) := by
  classical
  have hb : 0 < b := ha.trans hab
  have hSqrt := Real.sqrt_pos.2 ht
  have hsSquare := Real.sq_sqrt ht.le
  ext x
  let s := x (Fin.last m)
  have hMembership : x ∈ twoBranchCylinder D a b ∩ twoBranchSquareHeight ⁻¹' {t} ↔
      (s ∈ Ioo (-a) b ∧ (euclidean_pivot_prod (Fin.last m) x).2 ∈ D) ∧ s ^ 2 = t := Iff.rfl
  rw [hMembership]
  constructor
  · rintro ⟨⟨hInterval, hD⟩, hSq⟩
    have hAbs : Real.sqrt t = |s| := by rw [← hSq, Real.sqrt_sq_eq_abs]
    by_cases hSign : 0 ≤ s
    · have hEq : s = Real.sqrt t := by simpa only [abs_of_nonneg hSign] using hAbs.symm
      have hBranch : t ∈ Ioo (0 : ℝ) (b ^ 2) :=
        ⟨ht, (Real.sqrt_lt' hb).1 (hEq ▸ hInterval.2)⟩
      exact Or.inr (by rw [if_pos hBranch]; exact mem_horizontalSheet_iff.2 ⟨hEq, hD⟩)
    · have hEq : s = -Real.sqrt t := by rw [hAbs, abs_of_nonpos (le_of_not_ge hSign), neg_neg]
      have hBranch : t ∈ Ioo (0 : ℝ) (a ^ 2) :=
        ⟨ht, (Real.sqrt_lt' ha).1 (by linarith [hEq, hInterval.1])⟩
      exact Or.inl (by rw [if_pos hBranch]; exact mem_horizontalSheet_iff.2 ⟨hEq, hD⟩)
  · rintro (hNeg | hPos)
    · by_cases h : t ∈ Ioo (0 : ℝ) (a ^ 2)
      · rw [if_pos h] at hNeg
        obtain ⟨hEq, hD⟩ := mem_horizontalSheet_iff.1 hNeg
        have hSmall := (Real.sqrt_lt' ha).2 h.2
        change s = -Real.sqrt t at hEq
        exact ⟨⟨⟨by linarith, by linarith⟩, hD⟩, by rw [hEq, neg_sq, hsSquare]⟩
      · simp [h] at hNeg
    · by_cases h : t ∈ Ioo (0 : ℝ) (b ^ 2)
      · rw [if_pos h] at hPos
        obtain ⟨hEq, hD⟩ := mem_horizontalSheet_iff.1 hPos
        have hSmall := (Real.sqrt_lt' hb).2 h.2
        change s = Real.sqrt t at hEq
        exact ⟨⟨⟨by linarith, by linarith⟩, hD⟩, by rw [hEq, hsSquare]⟩
      · simp [h] at hPos

/-- At a positive level the two candidate horizontal sheets are disjoint.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchHorizontalSheets_disjoint {m : ℕ} (D : Set 𝔼[m]) {t : ℝ} (ht : 0 < t) :
    Disjoint (twoBranchHorizontalSheet D (-Real.sqrt t)) (twoBranchHorizontalSheet D (Real.sqrt t)) := by
  apply disjoint_left.2
  intro x hNeg hPos
  have hN := (mem_horizontalSheet_iff.1 hNeg).1
  have hP := (mem_horizontalSheet_iff.1 hPos).1
  linarith [Real.sqrt_pos.2 ht]

/-- The genuine gradient norm is twice the absolute value of the last
coordinate, so both sheets at height (t>0) have gradient length (2sqrt t).

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareHeight_gradient_norm {m : ℕ} (x : 𝔼[m + 1]) :
    ‖∇ twoBranchSquareHeight x‖ = 2 * Real.sqrt (twoBranchSquareHeight x) := by
  have hGrad : ∇ twoBranchSquareHeight x =
      PiLp.single 2 (Fin.last m) (2 * x (Fin.last m)) := by
    have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x (Fin.last m)) (x (Fin.last m)) := by
      simpa using (hasDerivAt_id (x (Fin.last m))).pow 2
    have hd := hs.comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (Fin.last m))
    apply HasGradientAt.gradient
    apply hasGradientAt_iff_hasFDerivAt.2
    convert hd using 1
    apply ContinuousLinearMap.ext
    intro w
    simpa [InnerProductSpace.toDual_apply_apply, smul_eq_mul] using
      EuclideanSpace.inner_single_left (Fin.last m) (2 * x (Fin.last m)) w
  rw [hGrad, PiLp.norm_single, Real.norm_eq_abs, twoBranchSquareHeight, Real.sqrt_sq_eq_abs, abs_mul]
  norm_num

/-- The zero-height fiber itself has zero ambient Euclidean volume.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareFiber_zero_volume {m : ℕ} (D : Set 𝔼[m]) (hD : MeasurableSet D)
    (a b : ℝ) : (volume : Measure 𝔼[m + 1]) (twoBranchCylinder D a b ∩ twoBranchSquareHeight ⁻¹' {0}) = 0 := by
  let e := euclidean_pivot_prod (Fin.last m)
  have hSub : twoBranchCylinder D a b ∩ twoBranchSquareHeight ⁻¹' {0} ⊆
      e ⁻¹' ({(0 : ℝ)} ×ˢ D) := by
    intro x hx
    have hx₀ : (x (Fin.last m)) ^ 2 = 0 := hx.2
    exact ⟨sq_eq_zero_iff.1 hx₀, hx.1.2⟩
  have hZero : (volume : Measure 𝔼[m + 1]) (e ⁻¹' ({(0 : ℝ)} ×ˢ D)) = 0 := by
    rw [(measurePreserving_euclidean_pivot_prod (Fin.last m)).measure_preimage
      ((measurableSet_singleton 0).prod hD).nullMeasurableSet, Measure.prod_prod, measure_singleton, zero_mul]
  exact nonpos_iff_eq_zero.1 ((measure_mono hSub).trans_eq hZero)

end MathLibrary.GeometricMeasureTheory
