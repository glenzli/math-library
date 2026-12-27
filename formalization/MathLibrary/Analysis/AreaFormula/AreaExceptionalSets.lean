import MathLibrary.Analysis.Area.HausdorffRankLoss
import MathLibrary.Analysis.Area.LinearHausdorffArea
import MathLibrary.Analysis.Area.NearLinearBorelPartition
import MathLibrary.Analysis.Area.RelativeLinearImageMeasure
import Mathlib.Analysis.Calculus.Rademacher

namespace MathLibrary.Analysis

open MeasureTheory Module Set
open scoped ENNReal NNReal

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {m n : ℕ} {f : Space[m] → Space[n]} {U s : Set Space[m]} {K : ℝ≥0}

/-- The image of the exceptional set outside the full-rank differentiability
set has zero normalized Hausdorff measure in the source dimension. -/
theorem euclideanHausdorffMeasure_image_diff_full_rank_eq_zero
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) (hs : s ⊆ U) :
    μHE[m] (f '' (s \ fullRankDifferentiabilitySet f U)) = 0 := by
  let N := {x ∈ s | ¬ DifferentiableAt ℝ f x}
  let C := {x ∈ s | DifferentiableAt ℝ f x ∧ ¬ Function.Injective (fderiv ℝ f x)}
  have hDiffAE : ∀ᵐ x ∂(volume : Measure Space[m]), x ∈ U → DifferentiableAt ℝ f x := by
    filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hxU
    exact (hx hxU).differentiableAt (hU.mem_nhds hxU)
  have hVolN : (volume : Measure Space[m]) N = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hDiffAE] with x hx hxN
    exact hxN.2 (hx (hs hxN.1))
  have hSourceN : (μHE[m] : Measure Space[m]) N = 0 := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hVolN]
  have hImageN : μHE[m] (f '' N) = 0 := by
    apply le_antisymm _ (zero_le _)
    have hBound := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
      (hf.mono (fun _ hx => hs hx.1) : LipschitzOnWith K f N) m
    simpa only [hSourceN, mul_zero] using hBound
  have hRawImageC : μH[(m : ℝ)] (f '' C) = 0 := by
    simpa only [finrank_euclideanSpace_fin] using
      hausdorffMeasure_image_eq_zero_of_rank_loss
        (s := C) (f' := fderiv ℝ f)
        (fun _ hx => hx.2.1.hasFDerivAt.hasFDerivWithinAt)
        (fun _ hx => hx.2.2)
  have hImageC : μHE[m] (f '' C) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hRawImageC, smul_zero]
  have hSubset : s \ fullRankDifferentiabilitySet f U ⊆ N ∪ C := by
    intro x hx
    by_cases hDiff : DifferentiableAt ℝ f x
    · exact Or.inr ⟨hx.1, hDiff, fun hInj => hx.2 ⟨hs hx.1, hDiff, hInj⟩⟩
    · exact Or.inl ⟨hx.1, hDiff⟩
  apply measure_mono_null (image_mono hSubset)
  rw [image_union]
  exact measure_union_null hImageN hImageC

/-- In positive source dimension the Gram Jacobian of the ordinary
derivative vanishes at every exceptional point of the domain. -/
theorem rectangular_gram_jacobian_fderiv_eq_zero_of_not_mem_full_rank
    (hm : 0 < m) {x : Space[m]} (hx : x ∈ U)
    (hBad : x ∉ fullRankDifferentiabilitySet f U) :
    rectangular_gram_jacobian (fderiv ℝ f x) = 0 := by
  apply rectangular_gram_jacobian_eq_zero_of_not_injective
  intro hInj
  by_cases hDiff : DifferentiableAt ℝ f x
  · exact hBad ⟨hx, hDiff, hInj⟩
  · rw [fderiv_zero_of_not_differentiableAt hDiff] at hInj
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨u, v, hNe⟩ := exists_pair_ne (Space[m])
    exact hNe (hInj (by simp))

/-- The actual fiber counts on a set and on its full-rank part agree
almost everywhere for normalized Hausdorff measure on the target. -/
theorem ae_encard_fiber_eq_inter_full_rank
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) (hs : s ⊆ U) :
    (fun y : Space[n] => ({x ∈ s | f x = y}).encard.toENNReal) =ᵐ[μHE[m]]
      (fun y : Space[n] =>
        ({x ∈ s ∩ fullRankDifferentiabilitySet f U | f x = y}).encard.toENNReal) := by
  have hNull := euclideanHausdorffMeasure_image_diff_full_rank_eq_zero hU hf hs
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with y hy
  have hFiber : {x ∈ s | f x = y} = {x ∈ s ∩ fullRankDifferentiabilitySet f U | f x = y} := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨hx.1, ?_⟩, hx.2⟩
      by_contra hBad
      exact hy ⟨x, ⟨hx.1, hBad⟩, hx.2⟩
    · intro hx
      exact ⟨hx.1.1, hx.2⟩
  change ({x ∈ s | f x = y}).encard.toENNReal =
    ({x ∈ s ∩ fullRankDifferentiabilitySet f U | f x = y}).encard.toENNReal
  rw [hFiber]

/-- The source Jacobian integral may be restricted to the full-rank
part, even after multiplication by a nonnegative extended weight. -/
theorem setLIntegral_mul_gram_jacobian_eq_inter_full_rank
    (hm : 0 < m) (hU : MeasurableSet U) (hs : s ⊆ U) (hsMeas : MeasurableSet s)
    (w : Space[m] → ℝ≥0∞) :
    (∫⁻ x in s, w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ x in s ∩ fullRankDifferentiabilitySet f U,
        w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x)) := by
  let R := fullRankDifferentiabilitySet f U
  obtain ⟨P, _, hP, _, hCover, _⟩ :=
    exists_near_linear_borel_partition (f := f) hU (ε := 1 / 2) (by norm_num) (by norm_num)
  have hR : MeasurableSet R := by
    change MeasurableSet (fullRankDifferentiabilitySet f U)
    rw [← hCover]
    exact MeasurableSet.iUnion hP
  let g (x : Space[m]) := w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))
  have hZero : (∫⁻ x in s \ R, g x) = 0 := by
    have hG : ∀ x ∈ s \ R, g x = 0 := by
      intro x hx
      have hJ := rectangular_gram_jacobian_fderiv_eq_zero_of_not_mem_full_rank hm (hs hx.1) hx.2
      simp only [g, hJ, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun (hsMeas.diff hR) hG, lintegral_zero]
  change (∫⁻ x in s, g x) = ∫⁻ x in s ∩ R, g x
  simpa only [hZero, add_zero] using (lintegral_inter_add_diff (μ := volume) g s hR).symm

end

end MathLibrary.Analysis
