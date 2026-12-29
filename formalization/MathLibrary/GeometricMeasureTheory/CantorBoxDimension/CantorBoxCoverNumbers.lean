import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCoverBounds
import MathLibrary.GeometricMeasureTheory.BoxCovers.DiameterCoveringNumber

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MathLibrary.Analysis.Whitney
open scoped ENNReal

private theorem cantor_retained_interval_eq_Icc_left (p : List Bool) :
    cantorRetainedInterval p = Icc (cantorPrefixValue 3 p 0)
      (cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length) := by
  rw [cantor_retained_interval_eq_Icc_digit_sum, cantor_prefix_three_eq_digit_sum p 0]
  simp only [mul_zero, add_zero]

private theorem cantor_left_endpoint_distance_of_le {p q : List Bool} (hlen : p.length = q.length)
    (hpq : p ≠ q) (hOrder : cantorPrefixValue 3 p 0 ≤ cantorPrefixValue 3 q 0) :
    2 * (3⁻¹ : ℝ)^p.length ≤ dist (cantorPrefixValue 3 p 0) (cantorPrefixValue 3 q 0) := by
  have hWidth : 0 < (3⁻¹ : ℝ)^p.length := by positivity
  have hRight : cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length ∈ cantorRetainedInterval p := by
    rw [cantor_retained_interval_eq_Icc_left]
    exact ⟨by linarith, le_rfl⟩
  have hLeft := (cantor_cylinder_endpoints_mem q).1.2
  have hBefore : cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length ≤ cantorPrefixValue 3 q 0 := by
    by_contra! hOverlap
    have hCommon : cantorPrefixValue 3 q 0 ∈ cantorRetainedInterval p := by
      rw [cantor_retained_interval_eq_Icc_left]
      exact ⟨hOrder, hOverlap.le⟩
    have hGap := cantor_retained_interval_separation hlen hpq hCommon hLeft
    rw [dist_self] at hGap
    exact hWidth.not_ge hGap
  have hGap := cantor_retained_interval_separation hlen hpq hRight hLeft
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hBefore)] at hGap
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hOrder)]
  linarith

/-- Two distinct left endpoints at one Cantor level are at least twice the
interval length apart.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_level_left_endpoints_separation {n : ℕ} {p q : Fin n → Bool} (hpq : p ≠ q) :
    2 * (3⁻¹ : ℝ)^n ≤
      dist (cantorPrefixValue 3 (List.ofFn p) 0) (cantorPrefixValue 3 (List.ofFn q) 0) := by
  have hne : List.ofFn p ≠ List.ofFn q := fun h => hpq (List.ofFn_injective h)
  have hlen : (List.ofFn p).length = (List.ofFn q).length := by simp
  rcases le_total (cantorPrefixValue 3 (List.ofFn p) 0) (cantorPrefixValue 3 (List.ofFn q) 0) with h | h
  · simpa only [List.length_ofFn] using cantor_left_endpoint_distance_of_le hlen hne h
  · rw [dist_comm]
    simpa only [List.length_ofFn] using cantor_left_endpoint_distance_of_le hlen.symm hne.symm h

/-- The original retained intervals themselves give a diameter cover with one
interval for every word of the given length.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem exists_cantor_level_interval_diameterCover (n : ℕ) :
    ∃ e : Fin (2^n) ≃ (Fin n → Bool),
      DiameterCover ((3⁻¹ : ℝ)^n) cantorSet (fun j => cantorRetainedInterval (List.ofFn (e j))) := by
  classical
  let e : Fin (2^n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    have hUnion : x ∈ ⋃ w : Fin n → Bool, cantorWordCylinder w := by
      rwa [cantor_level_cylinders_cover n]
    obtain ⟨w, hw⟩ := mem_iUnion.1 hUnion
    have hw' : x ∈ cantorRetainedInterval (List.ofFn w) := hw.2
    exact mem_iUnion.2 ⟨e.symm w, by simpa only [e.apply_symm_apply] using hw'⟩
  · intro j
    refine ⟨⟨_, (cantor_cylinder_endpoints_mem (List.ofFn (e j))).1.2⟩, ?_⟩
    change ediam (cantorRetainedInterval (List.ofFn (e j))) ≤ _
    rw [cantor_retained_interval_eq_Icc_left, Real.ediam_Icc, add_sub_cancel_left, List.length_ofFn]

/-- At each actual construction scale, the exact least number of diameter
cover pieces equals the number of Cantor intervals at that level.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_diameterCoveringNumber_level (n : ℕ) :
    diameterCoveringNumber ((3⁻¹ : ℝ)^n) cantorSet = 2^n := by
  classical
  obtain ⟨e, hIntervals⟩ := exists_cantor_level_interval_diameterCover n
  refine le_antisymm (diameterCoveringNumber_le_of_cover hIntervals) ?_
  have hScale : 0 < (3⁻¹ : ℝ)^n := by positivity
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hScale isCompact_cantorSet.totallyBounded
  let left (w : Fin n → Bool) := cantorPrefixValue 3 (List.ofFn w) 0
  have hLeft (w : Fin n → Bool) : left w ∈ cantorSet :=
    (cantor_cylinder_endpoints_mem (List.ofFn w)).1.1
  choose j hj using fun w => mem_iUnion.1 (hU.1 (hLeft w))
  have hInjective : Function.Injective j := by
    intro p q hpq
    by_contra hne
    have hGap := cantor_level_left_endpoints_separation hne
    have hq : left q ∈ U (j p) := hpq ▸ hj q
    have hDist := ((diameterCover_iff hScale.le).1 hU).2 (j p) |>.2 (left p) (hj p) (left q) hq
    change dist (left p) (left q) ≤ (3⁻¹ : ℝ)^n at hDist
    change 2 * (3⁻¹ : ℝ)^n ≤ dist (left p) (left q) at hGap
    linarith
  simpa using Fintype.card_le_of_injective j hInjective

/-- At scales at least one, the level-zero interval is a minimal cover.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_diameterCoveringNumber_eq_one_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    diameterCoveringNumber r cantorSet = 1 := by
  have hUpper := diameterCoveringNumber_antitone_scale zero_lt_one hr isCompact_cantorSet.totallyBounded
  have hLevel : diameterCoveringNumber 1 cantorSet = 1 := by
    simpa only [pow_zero] using cantor_diameterCoveringNumber_level 0
  exact le_antisymm (hUpper.trans hLevel.le)
    (diameterCoveringNumber_pos (zero_lt_one.trans_le hr) isCompact_cantorSet.totallyBounded
      ⟨0, zero_mem_cantorSet⟩)

end MathLibrary.GeometricMeasureTheory
