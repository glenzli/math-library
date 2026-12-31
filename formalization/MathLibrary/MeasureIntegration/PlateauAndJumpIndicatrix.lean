import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue

/-! # A continuous plateau and the failure of the indicatrix identity for a jump -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- The nondecreasing profile with a plateau on the middle half of the unit interval. -/
def unit_interval_plateau (x : ℝ) : ℝ := min (4 * x - 1) 0 + max 0 (4 * x - 3)

/-- Math Workspace anchor: h-b2f70199224476e8
The three branches of the continuous plateau have the specified affine values. -/
theorem unit_interval_plateau_branches :
    (∀ x ∈ Icc (0 : ℝ) (1 / 4), unit_interval_plateau x = 4 * x - 1) ∧
    (∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), unit_interval_plateau x = 0) ∧
    (∀ x ∈ Icc (3 / 4 : ℝ) 1, unit_interval_plateau x = 4 * x - 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [unit_interval_plateau, min_eq_left (by linarith [hx.2]),
      max_eq_left (by linarith [hx.2]), add_zero]
  · intro x hx
    rw [unit_interval_plateau, min_eq_right (by linarith [hx.1]),
      max_eq_left (by linarith [hx.2]), add_zero]
  · intro x hx
    rw [unit_interval_plateau, min_eq_right (by linarith [hx.1]),
      max_eq_right (by linarith [hx.1]), zero_add]

/-- Math Workspace anchor: h-b2f70199224476e8
The plateau is continuous. -/
theorem unit_interval_plateau_continuous : Continuous unit_interval_plateau := by
  have hLinear : Continuous (fun x : ℝ ↦ 4 * x) := continuous_const.mul continuous_id
  exact ((hLinear.sub continuous_const).min continuous_const).add
    (continuous_const.max (hLinear.sub continuous_const))

/-- Math Workspace anchor: h-b2f70199224476e8
The plateau is nondecreasing. -/
theorem unit_interval_plateau_monotone : Monotone unit_interval_plateau := by
  intro a b hab
  unfold unit_interval_plateau
  exact add_le_add (min_le_min (by linarith) le_rfl) (max_le_max le_rfl (by linarith))

/-- The step is zero left of one half and one at and to the right of one half. -/
def unit_interval_jump (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

theorem unit_interval_jump_monotone : Monotone unit_interval_jump := by
  intro a b hab
  by_cases hb : b < (1 / 2 : ℝ)
  · have ha := lt_of_le_of_lt hab hb
    simpa only [unit_interval_jump, if_pos ha, if_pos hb] using (le_rfl : (0 : ℝ) ≤ 0)
  · by_cases ha : a < (1 / 2 : ℝ)
    · simpa only [unit_interval_jump, if_pos ha, if_neg hb] using (zero_le_one : (0 : ℝ) ≤ 1)
    · simpa only [unit_interval_jump, if_neg ha, if_neg hb] using (le_rfl : (1 : ℝ) ≤ 1)

private theorem unit_interval_variation_of_monotone {f : ℝ → ℝ} (hf : Monotone f) :
    eVariationOn f (Icc (0 : ℝ) 1) = ENNReal.ofReal (f 1 - f 0) := by
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hDist : edist (f 1) (f 0) = ENNReal.ofReal (f 1 - f 0) := by
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf zero_le_one))]
  apply le_antisymm
  · have hOn := hf.monotoneOn (Icc (0 : ℝ) 1)
    simpa only [inter_self] using hOn.eVariationOn_le h0 h1
  · rw [← hDist]
    exact eVariationOn.edist_le f h1 h0

/-- Math Workspace anchor: h-b2f70199224476e8
The continuous plateau has total variation two. -/
theorem unit_interval_plateau_variation : eVariationOn unit_interval_plateau (Icc (0 : ℝ) 1) = 2 := by
  rw [unit_interval_variation_of_monotone unit_interval_plateau_monotone]
  norm_num [unit_interval_plateau, min_def, max_def]

/-- Math Workspace anchor: h-b2f70199224476e8
The middle half of the interval is the exact zero fiber, so its multiplicity is infinite. -/
theorem unit_interval_plateau_zero_fiber :
    {x ∈ Icc (0 : ℝ) 1 | unit_interval_plateau x = 0} = Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨hLeft, hMiddle, hRight⟩ := unit_interval_plateau_branches
  ext x
  change (x ∈ Icc (0 : ℝ) 1 ∧ unit_interval_plateau x = 0) ↔
    x ∈ Icc (1 / 4 : ℝ) (3 / 4)
  constructor
  · rintro ⟨hx, hz⟩
    constructor
    · apply le_of_not_gt
      intro h
      rw [hLeft x ⟨hx.1, h.le⟩] at hz
      linarith
    · apply le_of_not_gt
      intro h
      rw [hRight x ⟨h.le, hx.2⟩] at hz
      linarith
  · intro hx
    exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hx.1,
      hx.2.trans (by norm_num)⟩, hMiddle x hx⟩

/-- Math Workspace anchor: h-b2f70199224476e8
The actual level multiplicity at zero is infinite. -/
theorem unit_interval_plateau_zero_multiplicity :
    ({x ∈ Icc (0 : ℝ) 1 | unit_interval_plateau x = 0} : Set ℝ).encard = ⊤ := by
  rw [unit_interval_plateau_zero_fiber]
  exact (Set.Icc_infinite (by norm_num : (1 / 4 : ℝ) < 3 / 4)).encard_eq

/-- Math Workspace anchor: h-b2f70199224476e8
The jump skips every intermediate height. -/
theorem unit_interval_jump_image :
    unit_interval_jump '' Icc (0 : ℝ) 1 = ({0, 1} : Set ℝ) := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    by_cases hx : x < (1 / 2 : ℝ)
    · rw [unit_interval_jump, if_pos hx]
      exact Or.inl rfl
    · rw [unit_interval_jump, if_neg hx]
      exact Or.inr rfl
  · intro hy
    change y = 0 ∨ y = 1 at hy
    rcases hy with rfl | rfl
    · exact ⟨0, by norm_num [mem_Icc], by norm_num [unit_interval_jump]⟩
    · exact ⟨1, by norm_num [mem_Icc], by norm_num [unit_interval_jump]⟩

/-- Math Workspace anchor: h-b2f70199224476e8
The jump is discontinuous on its closed domain. -/
theorem unit_interval_jump_not_continuousOn : ¬ ContinuousOn unit_interval_jump (Icc (0 : ℝ) 1) := by
  intro hContinuous
  have hMiddle : (1 / 2 : ℝ) ∈ Icc (unit_interval_jump 0) (unit_interval_jump 1) := by
    norm_num [unit_interval_jump, mem_Icc]
  have hImage := intermediate_value_Icc zero_le_one hContinuous hMiddle
  rw [unit_interval_jump_image] at hImage
  norm_num at hImage

/-- Math Workspace anchor: h-b2f70199224476e8
The step has total variation one. -/
theorem unit_interval_jump_variation : eVariationOn unit_interval_jump (Icc (0 : ℝ) 1) = 1 := by
  rw [unit_interval_variation_of_monotone unit_interval_jump_monotone]
  norm_num [unit_interval_jump]

/-- The actual level multiplicity of the step on its closed domain. -/
def unit_interval_jump_level_count (y : ℝ) :=
  ({x ∈ Icc (0 : ℝ) 1 | unit_interval_jump x = y} : Set ℝ).encard

theorem unit_interval_jump_multiplicity_zero {y : ℝ} (hy : y ∉ ({0, 1} : Set ℝ)) :
    unit_interval_jump_level_count y = 0 := by
  rw [← unit_interval_jump_image] at hy
  have hEmpty : {x ∈ Icc (0 : ℝ) 1 | unit_interval_jump x = y} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨hx, rfl⟩
    exact hy ⟨x, hx, rfl⟩
  rw [unit_interval_jump_level_count, hEmpty, Set.encard_empty]

/-- Math Workspace anchor: h-b2f70199224476e8
The step's multiplicity is supported on two Lebesgue-null heights. -/
theorem unit_interval_jump_level_integral :
    (∫⁻ y : ℝ, (unit_interval_jump_level_count y).toENNReal ∂volume) = 0 := by
  have hAvoid (z : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ z := by
    rw [ae_iff]
    simp
  have hCount : (fun y : ℝ ↦ (unit_interval_jump_level_count y).toENNReal) =ᵐ[volume]
      (fun _ : ℝ ↦ (0 : ℝ≥0∞)) := by
    filter_upwards [hAvoid 0, hAvoid 1] with y hy0 hy1
    have hy : y ∉ ({0, 1} : Set ℝ) := by simp [hy0, hy1]
    rw [unit_interval_jump_multiplicity_zero hy, ENat.toENNReal_zero]
  rw [lintegral_congr_ae hCount, lintegral_zero]

/-- Math Workspace anchor: h-b2f70199224476e8
The step gives a counterexample to the variation and multiplicity identity without continuity. -/
theorem unit_interval_jump_variation_ne_level_integral :
    eVariationOn unit_interval_jump (Icc (0 : ℝ) 1) ≠
      (∫⁻ y : ℝ, (unit_interval_jump_level_count y).toENNReal ∂volume) := by
  rw [unit_interval_jump_variation, unit_interval_jump_level_integral]
  exact one_ne_zero

end

end MathLibrary.MeasureIntegration
