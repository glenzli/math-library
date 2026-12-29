import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

namespace MathLibrary.GeometricMeasureTheory

open Set MathLibrary.Analysis.Whitney MeasureTheory

private theorem cantor_middle_third_points :
    cantorSet ∩ Icc (1 / 3 : ℝ) (2 / 3) = {(1 / 3 : ℝ), 2 / 3} := by
  have hOne : (1 : ℝ) ∈ cantorSet := by
    simpa [cantorPrefixValue] using (cantor_cylinder_endpoints_mem []).2.1
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hl, hr⟩
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl (by linarith [(cantorSet_subset_unitInterval hz).2])
    · exact Or.inr (by linarith [(cantorSet_subset_unitInterval hz).1])
  · rintro (rfl | rfl)
    · refine ⟨?_, le_rfl, by norm_num⟩
      rw [cantorSet_eq_union_halves]
      exact Or.inl ⟨1, hOne, rfl⟩
    · refine ⟨?_, by norm_num, le_rfl⟩
      rw [cantorSet_eq_union_halves]
      exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩

/-- A closed middle gap of a retained interval has exactly the two shown
endpoints in the Cantor set, including at arbitrarily deep levels.

Math Workspace anchor: h-54213a7980edc7ea
-/
theorem cantor_cylinder_middle_gap (p : List Bool) :
    let l := (3⁻¹ : ℝ)^(p.length + 1)
    let a := cantorPrefixValue 3 p 0
    cantorSet ∩ Icc (a + l) (a + 2 * l) = {a + l, a + 2 * l} := by
  let l := (3⁻¹ : ℝ)^(p.length + 1)
  let a := cantorPrefixValue 3 p 0
  change cantorSet ∩ Icc (a + l) (a + 2 * l) = {a + l, a + 2 * l}
  have hL : 0 < l := by positivity
  have hScale : 0 < 3 * l := by positivity
  have hAffine (t : ℝ) : cantorPrefixValue 3 p t = a + (3 * l) * t := by
    dsimp only [a, l]
    rw [cantor_prefix_three_eq_digit_sum p t, cantor_prefix_three_eq_digit_sum p 0, pow_succ]
    ring
  have hParent : cantorRetainedInterval p = Icc a (a + 3 * l) := by
    rw [cantorRetainedInterval, hAffine 1, mul_one]
  have hSub : Icc (a + l) (a + 2 * l) ⊆ cantorRetainedInterval p := by
    intro x hx
    rw [hParent]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hMap (t : ℝ) (ht : t ∈ cantorSet) : a + (3 * l) * t ∈ cantorSet := by
    have h := mem_image_of_mem (cantorPrefixValue 3 p) ht
    rw [cantor_prefix_image, hAffine] at h
    exact h.2
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hC, hGap⟩
    have hImage : x ∈ cantorPrefixValue 3 p '' cantorSet := by
      rw [cantor_prefix_image]
      exact ⟨hSub hGap, hC⟩
    obtain ⟨t, ht, rfl⟩ := hImage
    rw [hAffine] at hGap ⊢
    have hUnitGap : t ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
      exact ⟨(mul_le_mul_iff_left₀ hScale).mp (by linarith [hGap.1]),
        (mul_le_mul_iff_left₀ hScale).mp (by linarith [hGap.2])⟩
    have h : t ∈ cantorSet ∩ Icc (1 / 3 : ℝ) (2 / 3) := ⟨ht, hUnitGap⟩
    rw [cantor_middle_third_points] at h
    rcases mem_insert_iff.mp h with rfl | hEq
    · exact Or.inl (by ring)
    · rw [mem_singleton_iff.mp hEq]
      exact Or.inr (by ring)
  · rintro (rfl | rfl)
    · have hl : (1 / 3 : ℝ) ∈ cantorSet ∩ Icc (1 / 3 : ℝ) (2 / 3) := by
        rw [cantor_middle_third_points]
        simp
      have h := hMap _ hl.1
      rw [show a + (3 * l) * (1 / 3 : ℝ) = a + l by ring] at h
      exact ⟨h, ⟨le_rfl, by linarith⟩⟩
    · have hr : (2 / 3 : ℝ) ∈ cantorSet ∩ Icc (1 / 3 : ℝ) (2 / 3) := by
        rw [cantor_middle_third_points]
        simp
      have h := hMap _ hr.1
      rw [show a + (3 * l) * (2 / 3 : ℝ) = a + 2 * l by ring] at h
      exact ⟨h, ⟨by linarith, le_rfl⟩⟩

/-- The closed gap reaches the two distinct child intervals at the next
level, and its own length is precisely one next-level interval length.

Math Workspace anchor: h-54213a7980edc7ea
-/
theorem cantor_cylinder_middle_gap_length_and_contacts (p : List Bool) :
    let l := (3⁻¹ : ℝ)^(p.length + 1)
    let a := cantorPrefixValue 3 p 0
    Metric.diam (Icc (a + l) (a + 2 * l)) = l ∧
      a + l ∈ cantorRetainedInterval (p ++ [false]) ∧
      a + 2 * l ∈ cantorRetainedInterval (p ++ [true]) ∧
      p ++ [false] ≠ p ++ [true] := by
  let l := (3⁻¹ : ℝ)^(p.length + 1)
  let a := cantorPrefixValue 3 p 0
  have hl : 0 < l := by positivity
  have hd : Metric.diam (Icc (a + l) (a + 2 * l)) = l := by
    rw [Real.diam_Icc (by linarith : a + l ≤ a + 2 * l)]
    ring
  have hleft : a + l ∈ cantorRetainedInterval (p ++ [false]) := by
    rw [cantor_retained_interval_child]
    simp only [Bool.cond_false, add_zero]
    change a + l ∈ Icc a (a + l)
    exact ⟨by linarith, le_rfl⟩
  have hright : a + 2 * l ∈ cantorRetainedInterval (p ++ [true]) := by
    rw [cantor_retained_interval_child]
    change a + 2 * l ∈ Icc (a + 2 * l) (a + 2 * l + l)
    exact ⟨le_rfl, by linarith⟩
  exact ⟨hd, hleft, hright, by simp⟩

/-- Since only its endpoints can lie in the Cantor set, the closed gap has
zero mass for any atomless measure after intersecting with the Cantor set. -/
theorem measure_cantor_cylinder_middle_gap (μ : Measure ℝ) [NoAtoms μ] (p : List Bool) :
    let l := (3⁻¹ : ℝ)^(p.length + 1)
    let a := cantorPrefixValue 3 p 0
    μ (cantorSet ∩ Icc (a + l) (a + 2 * l)) = 0 := by
  let l := (3⁻¹ : ℝ)^(p.length + 1)
  let a := cantorPrefixValue 3 p 0
  have hGap := cantor_cylinder_middle_gap p
  change cantorSet ∩ Icc (a + l) (a + 2 * l) = {a + l, a + 2 * l} at hGap
  change μ (cantorSet ∩ Icc (a + l) (a + 2 * l)) = 0
  rw [hGap, show ({a + l, a + 2 * l} : Set ℝ) = {a + l} ∪ {a + 2 * l} by ext x; simp [or_comm]]
  exact measure_union_null_iff.2 ⟨measure_singleton _, measure_singleton _⟩

/-- A Cantor-supported atomless measure gives zero mass to the whole closed gap.

Math Workspace anchor: h-54213a7980edc7ea
-/
theorem measure_cantor_middle_gap_of_supported (μ : Measure ℝ) [NoAtoms μ]
    (hC : μ cantorSetᶜ = 0) (p : List Bool) :
    let l := (3⁻¹ : ℝ)^(p.length + 1)
    let a := cantorPrefixValue 3 p 0
    μ (Icc (a + l) (a + 2 * l)) = 0 := by
  dsimp only
  rw [← measure_inter_conull hC, inter_comm]
  exact measure_cantor_cylinder_middle_gap μ p

end MathLibrary.GeometricMeasureTheory
