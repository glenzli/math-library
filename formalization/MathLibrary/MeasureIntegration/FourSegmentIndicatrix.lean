import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Exact level counts and variation of the four-segment polygonal function -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- The continuous polygonal function through the five specified vertices. -/
def four_segment_polygon (x : ℝ) : ℝ :=
  3 * x - 5 * max 0 (x - 1) + 3 * max 0 (x - 2) - 4 * max 0 (x - 3)

theorem four_segment_polygon_continuous : Continuous four_segment_polygon := by
  unfold four_segment_polygon
  fun_prop

/-- Math Workspace anchor: h-3b3ead50c4a736fd
The actual affine interpolants on the four closed segments. -/
theorem four_segment_polygon_branches :
    (∀ x ∈ Icc (0 : ℝ) 1, four_segment_polygon x = 3 * x + 0) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, four_segment_polygon x = -2 * x + 5) ∧
    (∀ x ∈ Icc (2 : ℝ) 3, four_segment_polygon x = 1 * x + (-1)) ∧
    (∀ x ∈ Icc (3 : ℝ) 4, four_segment_polygon x = -3 * x + 11) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [four_segment_polygon, max_eq_left (by linarith [hx.2]),
      max_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hx.2])]
    linarith
  · intro x hx
    rw [four_segment_polygon, max_eq_right (by linarith [hx.1]),
      max_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hx.2])]
    linarith
  · intro x hx
    rw [four_segment_polygon, max_eq_right (by linarith [hx.1]),
      max_eq_right (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
    linarith
  · intro x hx
    rw [four_segment_polygon, max_eq_right (by linarith [hx.1]),
      max_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.1])]
    linarith

theorem four_segment_polygon_vertices :
    four_segment_polygon 0 = 0 ∧ four_segment_polygon 1 = 3 ∧
    four_segment_polygon 2 = 1 ∧ four_segment_polygon 3 = 2 ∧ four_segment_polygon 4 = -1 := by
  norm_num [four_segment_polygon, max_def]

/-- Actual level fibers on the closed parameter interval. -/
def four_segment_level_fiber (y : ℝ) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 4 | four_segment_polygon x = y}

/-- Math Workspace anchor: h-3b3ead50c4a736fd
Each affine segment contributes its explicit inverse exactly on its height range. -/
theorem mem_four_segment_level_fiber {x y : ℝ} :
    x ∈ four_segment_level_fiber y ↔
      (y ∈ Icc (0 : ℝ) 3 ∧ x = y / 3) ∨
      (y ∈ Icc (1 : ℝ) 3 ∧ x = (5 - y) / 2) ∨
      (y ∈ Icc (1 : ℝ) 2 ∧ x = y + 1) ∨
      (y ∈ Icc (-1 : ℝ) 2 ∧ x = (11 - y) / 3) := by
  obtain ⟨hFirst, hSecond, hThird, hFourth⟩ := four_segment_polygon_branches
  constructor
  · rintro ⟨hx, hxy⟩
    by_cases hx1 : x ≤ 1
    · rw [hFirst x ⟨hx.1, hx1⟩] at hxy
      exact Or.inl ⟨⟨by linarith [hx.1], by linarith⟩, by linarith⟩
    have hx1' : 1 ≤ x := (lt_of_not_ge hx1).le
    by_cases hx2 : x ≤ 2
    · rw [hSecond x ⟨hx1', hx2⟩] at hxy
      exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩)
    have hx2' : 2 ≤ x := (lt_of_not_ge hx2).le
    by_cases hx3 : x ≤ 3
    · rw [hThird x ⟨hx2', hx3⟩] at hxy
      exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩))
    have hx3' : 3 ≤ x := (lt_of_not_ge hx3).le
    rw [hFourth x ⟨hx3', hx.2⟩] at hxy
    exact Or.inr (Or.inr (Or.inr ⟨⟨by linarith [hx.2], by linarith⟩, by linarith⟩))
  · rintro (⟨hy, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩)
    · refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [hFirst _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      linarith
    · refine ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      rw [hSecond _ ⟨by linarith [hy.2], by linarith [hy.1]⟩]
      linarith
    · refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [hThird _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      linarith
    · refine ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      rw [hFourth _ ⟨by linarith [hy.2], by linarith [hy.1]⟩]
      linarith

/-- The actual extended cardinality, rather than a count of nominal segments. -/
def four_segment_level_count (y : ℝ) := (four_segment_level_fiber y).encard

/-- Math Workspace anchor: h-3b3ead50c4a736fd
Only the fourth segment hits a height strictly between minus one and zero. -/
theorem four_segment_level_count_first {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 0) :
    four_segment_level_count y = 1 := by
  have ha : y ∉ Icc (0 : ℝ) 3 := fun h => (not_le_of_gt hy.2) h.1
  have hb : y ∉ Icc (1 : ℝ) 3 := fun h => by linarith [h.1, hy.2]
  have hc : y ∉ Icc (1 : ℝ) 2 := fun h => by linarith [h.1, hy.2]
  have hd : y ∈ Icc (-1 : ℝ) 2 := ⟨hy.1.le, by linarith [hy.2]⟩
  have hFiber : four_segment_level_fiber y = {(11 - y) / 3} := by
    ext x
    rw [mem_four_segment_level_fiber]
    simp [ha, hb, hc, hd]
  rw [four_segment_level_count, hFiber, encard_singleton]

/-- Math Workspace anchor: h-3b3ead50c4a736fd
The first and fourth segments give two distinct preimages between zero and one. -/
theorem four_segment_level_count_second {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    four_segment_level_count y = 2 := by
  have ha : y ∈ Icc (0 : ℝ) 3 := ⟨hy.1.le, by linarith [hy.2]⟩
  have hb : y ∉ Icc (1 : ℝ) 3 := fun h => (not_le_of_gt hy.2) h.1
  have hc : y ∉ Icc (1 : ℝ) 2 := fun h => (not_le_of_gt hy.2) h.1
  have hd : y ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hFiber : four_segment_level_fiber y = {y / 3, (11 - y) / 3} := by
    ext x
    rw [mem_four_segment_level_fiber]
    simp [ha, hb, hc, hd]
  rw [four_segment_level_count, hFiber]
  exact encard_pair (ne_of_lt (by linarith [hy.2]))

/-- Math Workspace anchor: h-3b3ead50c4a736fd
All four segment inverses give distinct preimages between one and two. -/
theorem four_segment_level_count_third {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 2) :
    four_segment_level_count y = 4 := by
  have ha : y ∈ Icc (0 : ℝ) 3 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hb : y ∈ Icc (1 : ℝ) 3 := ⟨hy.1.le, by linarith [hy.2]⟩
  have hc : y ∈ Icc (1 : ℝ) 2 := ⟨hy.1.le, hy.2.le⟩
  have hd : y ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hy.1], hy.2.le⟩
  have hFiber :
      four_segment_level_fiber y = {y / 3, (5 - y) / 2, y + 1, (11 - y) / 3} := by
    ext x
    rw [mem_four_segment_level_fiber]
    simp [ha, hb, hc, hd]
  have h12 : y / 3 < (5 - y) / 2 := by linarith [hy.2]
  have h23 : (5 - y) / 2 < y + 1 := by linarith [hy.1]
  have h34 : y + 1 < (11 - y) / 3 := by linarith [hy.2]
  have h1 : y / 3 ∉ ({(5 - y) / 2, y + 1, (11 - y) / 3} : Set ℝ) := by
    simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]
  have h2 : (5 - y) / 2 ∉ ({y + 1, (11 - y) / 3} : Set ℝ) := by
    simp [h23.ne, (h23.trans h34).ne]
  rw [four_segment_level_count, hFiber, encard_insert_of_notMem h1,
    encard_insert_of_notMem h2, encard_pair h34.ne]
  norm_num

/-- Math Workspace anchor: h-3b3ead50c4a736fd
The first and second segments give two distinct preimages between two and three. -/
theorem four_segment_level_count_fourth {y : ℝ} (hy : y ∈ Ioo (2 : ℝ) 3) :
    four_segment_level_count y = 2 := by
  have ha : y ∈ Icc (0 : ℝ) 3 := ⟨by linarith [hy.1], hy.2.le⟩
  have hb : y ∈ Icc (1 : ℝ) 3 := ⟨by linarith [hy.1], hy.2.le⟩
  have hc : y ∉ Icc (1 : ℝ) 2 := fun h => (not_le_of_gt hy.1) h.2
  have hd : y ∉ Icc (-1 : ℝ) 2 := fun h => (not_le_of_gt hy.1) h.2
  have hFiber : four_segment_level_fiber y = {y / 3, (5 - y) / 2} := by
    ext x
    rw [mem_four_segment_level_fiber]
    simp [ha, hb, hc, hd]
  rw [four_segment_level_count, hFiber]
  exact encard_pair (ne_of_lt (by linarith [hy.2]))

/-- Math Workspace anchor: h-3b3ead50c4a736fd
The fiber outside the full height range is empty. -/
theorem four_segment_level_count_outside {y : ℝ} (hy : y ∉ Icc (-1 : ℝ) 3) :
    four_segment_level_count y = 0 := by
  have hEmpty : four_segment_level_fiber y = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    rw [mem_four_segment_level_fiber] at hx
    rcases hx with h | h | h | h
    · exact hy ⟨by linarith [h.1.1], h.1.2⟩
    · exact hy ⟨by linarith [h.1.1], h.1.2⟩
    · exact hy ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
    · exact hy ⟨h.1.1, by linarith [h.1.2]⟩
  rw [four_segment_level_count, hEmpty, encard_empty]

private def height_band (a b : ℝ) (c : ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (Ioo a b).indicator (fun _ ↦ c)

private theorem measurable_height_band (a b : ℝ) (c : ℝ≥0∞) :
    Measurable (height_band a b c) :=
  measurable_const.indicator measurableSet_Ioo

private theorem four_segment_count_ae :
    (fun y ↦ (four_segment_level_count y).toENNReal) =ᵐ[volume]
      fun y ↦ height_band (-1) 0 1 y + height_band 0 1 2 y +
        height_band 1 2 4 y + height_band 2 3 2 y := by
  have hAvoid (c : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ c := by
    rw [ae_iff]
    simp
  filter_upwards [hAvoid (-1), hAvoid 0, hAvoid 1, hAvoid 2, hAvoid 3] with y hneg h0 h1 h2 h3
  by_cases ha : y ∈ Ioo (-1 : ℝ) 0
  · have hb : y ∉ Ioo (0 : ℝ) 1 := fun h => lt_asymm ha.2 h.1
    have hc : y ∉ Ioo (1 : ℝ) 2 := fun h => by linarith [ha.2, h.1]
    have hd : y ∉ Ioo (2 : ℝ) 3 := fun h => by linarith [ha.2, h.1]
    simp [height_band, ha, hb, hc, hd, four_segment_level_count_first ha]
  by_cases hb : y ∈ Ioo (0 : ℝ) 1
  · have hc : y ∉ Ioo (1 : ℝ) 2 := fun h => lt_asymm hb.2 h.1
    have hd : y ∉ Ioo (2 : ℝ) 3 := fun h => by linarith [hb.2, h.1]
    simp [height_band, ha, hb, hc, hd, four_segment_level_count_second hb]
  by_cases hc : y ∈ Ioo (1 : ℝ) 2
  · have hd : y ∉ Ioo (2 : ℝ) 3 := fun h => lt_asymm hc.2 h.1
    simp [height_band, ha, hb, hc, hd, four_segment_level_count_third hc]
  by_cases hd : y ∈ Ioo (2 : ℝ) 3
  · simp [height_band, ha, hb, hc, hd, four_segment_level_count_fourth hd]
  have hOutside : y ∉ Icc (-1 : ℝ) 3 := by
    intro hy
    have hl := lt_of_le_of_ne hy.1 hneg.symm
    have hr := lt_of_le_of_ne hy.2 h3
    by_cases ht0 : y < 0
    · exact ha ⟨hl, ht0⟩
    have hpos := lt_of_le_of_ne (le_of_not_gt ht0) h0.symm
    by_cases ht1 : y < 1
    · exact hb ⟨hpos, ht1⟩
    have hAboveOne := lt_of_le_of_ne (le_of_not_gt ht1) h1.symm
    by_cases ht2 : y < 2
    · exact hc ⟨hAboveOne, ht2⟩
    exact hd ⟨lt_of_le_of_ne (le_of_not_gt ht2) h2.symm, hr⟩
  simp [height_band, ha, hb, hc, hd, four_segment_level_count_outside hOutside]

/-- Math Workspace anchor: h-3b3ead50c4a736fd
Integration of the four actual level counts gives one plus two plus four plus two. -/
theorem four_segment_level_integral :
    (∫⁻ y : ℝ, (four_segment_level_count y).toENNReal ∂volume) = 9 := by
  have ha := measurable_height_band (-1) 0 1
  have hb := measurable_height_band 0 1 2
  have hc := measurable_height_band 1 2 4
  rw [lintegral_congr_ae four_segment_count_ae, lintegral_add_left ((ha.add hb).add hc),
    lintegral_add_left (ha.add hb), lintegral_add_left ha]
  simp only [height_band, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  norm_num

private theorem monotone_piece_variation {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) : eVariationOn f (Icc a b) = edist (f b) (f a) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hDist : edist (f b) (f a) = ENNReal.ofReal (f b - f a) := by
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf ha hb hab))]
  refine le_antisymm ?_ (eVariationOn.edist_le f hb ha)
  rw [hDist]
  simpa only [inter_self] using hf.eVariationOn_le ha hb

private theorem affine_piece_variation {f : ℝ → ℝ} {a b slope offset : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x = slope * x + offset) :
    eVariationOn f (Icc a b) = edist (f b) (f a) := by
  by_cases hs : 0 ≤ slope
  · apply monotone_piece_variation hab
    intro x hx y hy hxy
    rw [hf x hx, hf y hy]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy hs) le_rfl
  · have hneg : MonotoneOn (-f) (Icc a b) := by
      intro x hx y hy hxy
      change -(f x) ≤ -(f y)
      rw [hf x hx, hf y hy]
      exact neg_le_neg (add_le_add (mul_le_mul_of_nonpos_left hxy (le_of_not_ge hs)) le_rfl)
    have hVar : eVariationOn (-f) (Icc a b) = eVariationOn f (Icc a b) := by
      simp only [eVariationOn, Pi.neg_apply, edist_neg_neg]
    simpa only [hVar, Pi.neg_apply, edist_neg_neg] using monotone_piece_variation hab hneg

/-- Math Workspace anchor: h-3b3ead50c4a736fd
The actual variations of the four affine segments are the endpoint increments. -/
theorem four_segment_piece_variations :
    eVariationOn four_segment_polygon (Icc (0 : ℝ) 1) = 3 ∧
    eVariationOn four_segment_polygon (Icc (1 : ℝ) 2) = 2 ∧
    eVariationOn four_segment_polygon (Icc (2 : ℝ) 3) = 1 ∧
    eVariationOn four_segment_polygon (Icc (3 : ℝ) 4) = 3 := by
  obtain ⟨hFirst, hSecond, hThird, hFourth⟩ := four_segment_polygon_branches
  obtain ⟨h0, h1, h2, h3, h4⟩ := four_segment_polygon_vertices
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [affine_piece_variation (by norm_num : (0 : ℝ) ≤ 1) hFirst, h1, h0]
    norm_num [edist_dist, Real.dist_eq]
  · rw [affine_piece_variation (by norm_num : (1 : ℝ) ≤ 2) hSecond, h2, h1]
    norm_num [edist_dist, Real.dist_eq]
  · rw [affine_piece_variation (by norm_num : (2 : ℝ) ≤ 3) hThird, h3, h2]
    norm_num [edist_dist, Real.dist_eq]
  · rw [affine_piece_variation (by norm_num : (3 : ℝ) ≤ 4) hFourth, h4, h3]
    norm_num [edist_dist, Real.dist_eq]

/-- Math Workspace anchor: h-3b3ead50c4a736fd
Adding the four variations directly gives three plus two plus one plus three. -/
theorem four_segment_total_variation :
    eVariationOn four_segment_polygon (Icc (0 : ℝ) 4) = 9 := by
  have hAdd {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      eVariationOn four_segment_polygon (Icc a b) + eVariationOn four_segment_polygon (Icc b c) =
        eVariationOn four_segment_polygon (Icc a c) := by
    simpa only [univ_inter] using
      eVariationOn.Icc_add_Icc (s := univ) four_segment_polygon hab hbc (mem_univ b)
  obtain ⟨ha, hb, hc, hd⟩ := four_segment_piece_variations
  rw [← hAdd (a := 0) (b := 3) (c := 4) (by norm_num) (by norm_num),
    ← hAdd (a := 0) (b := 2) (c := 3) (by norm_num) (by norm_num),
    ← hAdd (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num), ha, hb, hc, hd]
  norm_num

theorem four_segment_variation_eq_level_integral :
    eVariationOn four_segment_polygon (Icc (0 : ℝ) 4) =
      ∫⁻ y : ℝ, (four_segment_level_count y).toENNReal ∂volume := by
  rw [four_segment_total_variation, four_segment_level_integral]

end

end MathLibrary.MeasureIntegration
