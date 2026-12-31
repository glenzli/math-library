import MathLibrary.UncertaintyQuantification.EmpiricalMedianBracket
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped Topology

/-- The two strict events miss precisely the simultaneous equalities at the deadline. -/
theorem strict_deadline_union_boundary {Ω : Type*} (X Y : Ω → ℝ) (t s : ℝ) :
    {ω | X ω + Y ω ≤ t} \ ({ω | X ω < s} ∪ {ω | Y ω < t - s}) =
      {ω | X ω = s ∧ Y ω = t - s} := by
  ext ω
  change (X ω + Y ω ≤ t ∧ ¬ (X ω < s ∨ Y ω < t - s)) ↔ (X ω = s ∧ Y ω = t - s)
  constructor
  · rintro ⟨hSum, hMiss⟩
    have hX := le_of_not_gt (not_or.mp hMiss).1
    have hY := le_of_not_gt (not_or.mp hMiss).2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hX, hY⟩
    rw [hX, hY]
    exact ⟨by linarith, by simp⟩

theorem observationCDF_atBot (s : ℝ) : Tendsto (observationCDF s) atBot (𝓝 0) := by
  have hConst : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_lt_atBot s] with x hx
  simp [observationCDF, not_le.mpr hx]

theorem observationCDF_atTop (s : ℝ) : Tendsto (observationCDF s) atTop (𝓝 1) := by
  have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_ge_atTop s] with x hx
  simp [observationCDF, hx]

theorem observationCDF_leftLim_at_observation (s : ℝ) :
    Function.leftLim (observationCDF s) s = 0 := by
  apply leftLim_eq_of_tendsto (NeBot.ne inferInstance)
  have hConst : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] s) (𝓝 0) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [@self_mem_nhdsWithin ℝ _ s (Iio s)] with x hx
  simp [observationCDF, not_le.mpr (mem_Iio.mp hx)]

/-- Math Workspace anchor: h-c684b16b7b8ba531

Exercise 30.4. With both stages equal to the same unit atom at zero, the
original non-strict event has probability one and the proposed upper bound is zero. -/
theorem unit_atom_refutes_two_strict_deadline_terms :
    let F := observationCDF 0
    F.measure univ = 1 ∧ F.measure {0} = 1 ∧
    (∀ q, F.measure.real (Iic q) = F q) ∧
    F.measure.real {w : ℝ | w + w ≤ 0} = 1 ∧
    Function.leftLim F 0 + Function.leftLim F (0 - 0) = 0 ∧
    F.measure.real ({w : ℝ | w < 0} ∪ {w : ℝ | w < 0 - 0}) = 0 ∧
    0 ∈ {w : ℝ | w + w ≤ 0} \ ({w : ℝ | w < 0} ∪ {w : ℝ | w < 0 - 0}) := by
  have hBot := observationCDF_atBot 0
  have hTop := observationCDF_atTop 0
  have hLeft := observationCDF_leftLim_at_observation 0
  have hAtZero : observationCDF 0 0 = 1 := by simp [observationCDF]
  have hCDF (q : ℝ) : (observationCDF 0).measure.real (Iic q) = observationCDF 0 q := by
    have hNonneg : 0 ≤ observationCDF 0 q := by
      by_cases h : 0 ≤ q <;> simp [observationCDF, h]
    rw [measureReal_def, StieltjesFunction.measure_Iic _ hBot, sub_zero, ENNReal.toReal_ofReal hNonneg]
  have hTimely : {w : ℝ | w + w ≤ 0} = Iic (0 : ℝ) := by
    ext w
    change w + w ≤ 0 ↔ w ≤ 0
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, hCDF, ?_, ?_, ?_, ?_⟩
  · rw [StieltjesFunction.measure_univ _ hBot hTop, sub_zero, ENNReal.ofReal_one]
  · rw [StieltjesFunction.measure_singleton, hAtZero, hLeft, sub_zero, ENNReal.ofReal_one]
  · rw [hTimely, hCDF, hAtZero]
  · simp [hLeft]
  · rw [sub_self, union_self]
    change (observationCDF 0).measure.real (Iio 0) = 0
    rw [measureReal_def, StieltjesFunction.measure_Iio _ hBot, hLeft, sub_zero,
      ENNReal.ofReal_zero, ENNReal.toReal_zero]
  · rw [strict_deadline_union_boundary (fun w : ℝ => w) (fun w : ℝ => w) 0 0]
    simp

end MathLibrary.UncertaintyQuantification
