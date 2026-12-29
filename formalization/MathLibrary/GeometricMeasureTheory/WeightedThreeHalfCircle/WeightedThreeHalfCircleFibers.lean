import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleArcLengths
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis Filter MeasureTheory Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ" => unit_circle_parametrization

/-- The actual circle curve with the example's closed parameter domain,
used as the curve on the subtype in the weighted area formula.

Math Workspace anchor: h-c7e95dcae07fb473
-/
noncomputable def closedThreeHalfCircle : threeHalfCircleDomain → 𝔼[2] := fun t => γ t

/-- The initial turn has weight two. The point where the final half-turn
starts is assigned to that half-turn, with weight one.

Math Workspace anchor: h-c7e95dcae07fb473
-/
noncomputable def threeHalfCircleWeight (t : ℝ) : ℝ≥0∞ :=
  if t < 2 * Real.pi then 2 else 1

theorem threeHalfCircleWeight_measurable : Measurable threeHalfCircleWeight :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- The density literally sums the assigned weight over distinct actual
parameters of the closed curve's fiber.

Math Workspace anchor: h-c7e95dcae07fb473
-/
noncomputable def weightedThreeHalfCircleDensity (z : 𝔼[2]) : ℝ≥0∞ :=
  ∑' t : closedCurveFiber closedThreeHalfCircle threeHalfCircleDomain z, threeHalfCircleWeight t.val.val

/-- The closed-curve subtype and the real parameter fiber give the same
weighted sum.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircleDensity_eq_tsum_indicator (z : 𝔼[2]) :
    weightedThreeHalfCircleDensity z = ∑' t : ℝ, (threeHalfCircleFiber z).indicator threeHalfCircleWeight t := by
  let e : closedCurveFiber closedThreeHalfCircle threeHalfCircleDomain z ≃ threeHalfCircleFiber z :=
    { toFun := fun t => ⟨t.val.val, t.val.property, t.property.2⟩
      invFun := fun t => ⟨⟨t.val, t.property.1⟩, t.property.1, t.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' t : threeHalfCircleFiber z, threeHalfCircleWeight t.val :=
      e.tsum_eq (fun t => threeHalfCircleWeight t.val)
    _ = _ := tsum_subtype (threeHalfCircleFiber z) threeHalfCircleWeight

/-- A point represented in the first turn collects weight two from that
representative, and precisely one additional unit if visited again.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircleDensity_firstTurn {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) :
    weightedThreeHalfCircleDensity (γ t) = if t ≤ Real.pi then 3 else 2 := by
  classical
  have hFirst : threeHalfCircleWeight t = 2 := if_pos ht.2
  by_cases h : t ≤ Real.pi
  · have hFiber : threeHalfCircleFiber (γ t) = ({t, t + 2 * Real.pi} : Set ℝ) := by
      ext s
      simp [threeHalfCircleFiber_firstTurn ht s, h]
    have hSet : (↑({t, t + 2 * Real.pi} : Finset ℝ) : Set ℝ) = {t, t + 2 * Real.pi} := by simp
    have hSecond : threeHalfCircleWeight (t + 2 * Real.pi) = 1 :=
      if_neg (by linarith [ht.1])
    have hNe : t ≠ t + 2 * Real.pi := by linarith [Real.pi_pos]
    rw [weightedThreeHalfCircleDensity_eq_tsum_indicator, hFiber, ← hSet, ← sum_eq_tsum_indicator,
      Finset.sum_insert (by simp [hNe]), Finset.sum_singleton, hFirst, hSecond, if_pos h]
    norm_num
  · have hFiber : threeHalfCircleFiber (γ t) = ({t} : Set ℝ) := by
      ext s
      simp [threeHalfCircleFiber_firstTurn ht s, h]
    have hSet : (↑({t} : Finset ℝ) : Set ℝ) = {t} := by simp
    rw [weightedThreeHalfCircleDensity_eq_tsum_indicator, hFiber, ← hSet, ← sum_eq_tsum_indicator,
      Finset.sum_singleton, hFirst, if_neg h]

/-- Every point of the open upper semicircle collects weights two and one,
so its actual density is three.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircleDensity_upper {z : 𝔼[2]} (hz : z ∈ openUpperUnitSemicircle) :
    weightedThreeHalfCircleDensity z = 3 := by
  obtain ⟨t, ht, rfl⟩ := unitCircle_openUpper_image.symm ▸ hz
  rw [weightedThreeHalfCircleDensity_firstTurn ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩,
    if_pos ht.2.le]

/-- Every point of the open lower semicircle collects only the first-turn
weight two.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircleDensity_lower {z : 𝔼[2]} (hz : z ∈ openLowerUnitSemicircle) :
    weightedThreeHalfCircleDensity z = 2 := by
  obtain ⟨t, ht, rfl⟩ := unitCircle_openLower_image.symm ▸ hz
  rw [weightedThreeHalfCircleDensity_firstTurn ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩,
    if_neg ht.1.not_ge]

/-- The convention at the common parameter boundary gives density three
at each of the two geometric endpoints.

Math Workspace anchor: h-c7e95dcae07fb473
-/
theorem weightedThreeHalfCircleDensity_endpoints {z : 𝔼[2]} (hz : z ∈ unitSemicircleEndpoints) :
    weightedThreeHalfCircleDensity z = 3 := by
  simp only [unitSemicircleEndpoints, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · rw [weightedThreeHalfCircleDensity_firstTurn ⟨le_rfl, by positivity⟩, if_pos Real.pi_pos.le]
  · rw [weightedThreeHalfCircleDensity_firstTurn ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, if_pos le_rfl]

theorem weightedThreeHalfCircleDensity_offImage {z : 𝔼[2]} (hz : z ∉ γ '' threeHalfCircleDomain) :
    weightedThreeHalfCircleDensity z = 0 := by
  have hFiber : threeHalfCircleFiber z = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro t ⟨ht, he⟩
    exact hz ⟨t, ht, he⟩
  simp [weightedThreeHalfCircleDensity_eq_tsum_indicator, hFiber]

end MathLibrary.GeometricMeasureTheory
