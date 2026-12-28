import MathLibrary.Analysis.PiecewiseIntervalComposition.PiecewiseMonotoneComposition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

private theorem absolutelyContinuousOnInterval_sqrt_abs_nonnegative :
    AbsolutelyContinuousOnInterval (fun x : ℝ => Real.sqrt |x|) 0 1 := by
  have hInt : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (1 / 2 : ℝ)
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment zero_le_one hInt ?_).1
  intro x hx
  rw [abs_of_nonneg hx.1, abs_zero, Real.sqrt_zero, sub_zero, Real.sqrt_eq_rpow,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]
  ring

private theorem absolutelyContinuousOnInterval_sqrt_abs :
    AbsolutelyContinuousOnInterval (fun x : ℝ => Real.sqrt |x|) (-1) 1 := by
  have hp := absolutelyContinuousOnInterval_sqrt_abs_nonnegative
  have hn := absolutelyContinuousOnInterval_comp_neg_arg zero_le_one hp
  exact absolutelyContinuousOnInterval_of_adjacent (by norm_num) zero_le_one
    (by simpa only [abs_neg, neg_zero] using hn) hp

private theorem monotoneOn_sin_first_quarter : MonotoneOn Real.sin (Icc 0 (Real.pi / 2)) :=
  Real.monotoneOn_sin.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))

private theorem antitoneOn_sin_middle_half :
    AntitoneOn Real.sin (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
  intro x hx y hy hxy
  have hx' : x - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs := Real.monotoneOn_sin hx' hy' (sub_le_sub_right hxy Real.pi)
  simpa only [Real.sin_sub_pi, neg_le_neg_iff] using hs

private theorem antitoneOn_sin_second_quarter :
    AntitoneOn Real.sin (Icc (Real.pi / 2) Real.pi) :=
  antitoneOn_sin_middle_half.mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))

private theorem antitoneOn_sin_third_quarter :
    AntitoneOn Real.sin (Icc Real.pi (3 * Real.pi / 2)) :=
  antitoneOn_sin_middle_half.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))

private theorem monotoneOn_sin_final_quarter :
    MonotoneOn Real.sin (Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
  intro x hx y hy hxy
  have hx' : x - 2 * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩
  have hy' : y - 2 * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  simpa only [Real.sin_sub_two_pi] using
    Real.monotoneOn_sin hx' hy' (sub_le_sub_right hxy (2 * Real.pi))

private noncomputable def sinVariationPartition (k : ℕ) : ℝ :=
  ((min k 4 : ℕ) : ℝ) * (Real.pi / 2)

private theorem monotone_sinVariationPartition : Monotone sinVariationPartition := by
  intro k l hkl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_min_right 4 hkl) (by positivity)

private theorem sinVariationPartition_values :
    sinVariationPartition 0 = 0 ∧ sinVariationPartition 1 = Real.pi / 2 ∧
    sinVariationPartition 2 = Real.pi ∧ sinVariationPartition 3 = 3 * Real.pi / 2 ∧
    sinVariationPartition 4 = 2 * Real.pi := by
  constructor
  · norm_num [sinVariationPartition]
  constructor
  · norm_num [sinVariationPartition]
  constructor
  · norm_num [sinVariationPartition]
    ring
  constructor
  · norm_num [sinVariationPartition]
    ring
  · norm_num [sinVariationPartition]
    ring

/-- The composition in Chapter 39.5 is absolutely continuous across all four pieces.

Math Workspace anchor: h-c2b207850dc03078
-/
theorem absolutelyContinuousOnInterval_sqrt_abs_sin :
    AbsolutelyContinuousOnInterval (fun x : ℝ => Real.sqrt |Real.sin x|) 0 (2 * Real.pi) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := sinVariationPartition_values
  have hRange : MapsTo Real.sin (Icc (sinVariationPartition 0) (sinVariationPartition 4)) (Icc (-1) 1) :=
    fun x _ => Real.sin_mem_Icc x
  have hLocal (k : ℕ) : AbsolutelyContinuousOnInterval Real.sin (sinVariationPartition k)
      (sinVariationPartition (k + 1)) :=
    Real.lipschitzWith_sin.lipschitzOnWith.absolutelyContinuousOnInterval
  have hOrient (k : ℕ) (hk : k < 4) :
      MonotoneOn Real.sin (Icc (sinVariationPartition k) (sinVariationPartition (k + 1))) ∨
      AntitoneOn Real.sin (Icc (sinVariationPartition k) (sinVariationPartition (k + 1))) := by
    interval_cases k
    · exact Or.inl (by simpa only [Nat.reduceAdd, h₀, h₁] using monotoneOn_sin_first_quarter)
    · exact Or.inr (by simpa only [Nat.reduceAdd, h₁, h₂] using antitoneOn_sin_second_quarter)
    · exact Or.inr (by simpa only [Nat.reduceAdd, h₂, h₃] using antitoneOn_sin_third_quarter)
    · exact Or.inl (by simpa only [Nat.reduceAdd, h₃, h₄] using monotoneOn_sin_final_quarter)
  have hComp := absolutelyContinuousOnInterval_comp_of_finite_monotone_pieces
    (n := 4) monotone_sinVariationPartition hRange absolutelyContinuousOnInterval_sqrt_abs
    (fun k hk => ⟨hLocal k, hOrient k hk⟩)
  simpa only [h₀, h₄, Function.comp_def] using hComp

private theorem eVariationOn_eq_sub_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f b - f a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hNonneg : 0 ≤ f b - f a := sub_nonneg_of_le (hf ha hb hab)
  refine le_antisymm ?_ ?_
  · simpa only [inter_self] using hf.eVariationOn_le ha hb
  · simpa only [edist_dist, Real.dist_eq, abs_of_nonneg hNonneg] using eVariationOn.edist_le f hb ha

private theorem eVariationOn_eq_sub_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : AntitoneOn f (Icc a b)) (hab : a ≤ b) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f a - f b) := by
  have hNeg : eVariationOn (-f) (Icc a b) = eVariationOn f (Icc a b) := by
    simp only [eVariationOn, Pi.neg_apply, edist_dist, dist_neg_neg]
  have hMono : MonotoneOn (-f) (Icc a b) := fun _ hx _ hy hxy => neg_le_neg (hf hx hy hxy)
  rw [← hNeg, eVariationOn_eq_sub_of_monotoneOn hMono hab]
  simp only [Pi.neg_apply, neg_sub_neg]

private theorem sin_nonpos_on_second_half {x : ℝ} (hx : x ∈ Icc Real.pi (2 * Real.pi)) :
    Real.sin x ≤ 0 := by
  have h := Real.sin_nonneg_of_mem_Icc (x := x - Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rwa [Real.sin_sub_pi, neg_nonneg] at h

/-- The ordinary interval variation of the given composition is exactly four.

Math Workspace anchor: h-c2b207850dc03078
-/
theorem eVariationOn_sqrt_abs_sin :
    eVariationOn (fun x : ℝ => Real.sqrt |Real.sin x|) (Icc 0 (2 * Real.pi)) = 4 := by
  let F : ℝ → ℝ := fun x => Real.sqrt |Real.sin x|
  have hMon₀ : MonotoneOn F (Icc 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have hsx := Real.sin_nonneg_of_mem_Icc (Icc_subset_Icc_right
      (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) hx)
    have hsy := Real.sin_nonneg_of_mem_Icc (Icc_subset_Icc_right
      (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) hy)
    simpa only [F, abs_of_nonneg hsx, abs_of_nonneg hsy] using
      Real.sqrt_le_sqrt (monotoneOn_sin_first_quarter hx hy hxy)
  have hAnti₁ : AntitoneOn F (Icc (Real.pi / 2) Real.pi) := by
    intro x hx y hy hxy
    have hsx := Real.sin_nonneg_of_mem_Icc (Icc_subset_Icc_left Real.pi_div_two_pos.le hx)
    have hsy := Real.sin_nonneg_of_mem_Icc (Icc_subset_Icc_left Real.pi_div_two_pos.le hy)
    simpa only [F, abs_of_nonneg hsx, abs_of_nonneg hsy] using
      Real.sqrt_le_sqrt (antitoneOn_sin_second_quarter hx hy hxy)
  have hMon₂ : MonotoneOn F (Icc Real.pi (3 * Real.pi / 2)) := by
    intro x hx y hy hxy
    have hsx := sin_nonpos_on_second_half (Icc_subset_Icc_right
      (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi) hx)
    have hsy := sin_nonpos_on_second_half (Icc_subset_Icc_right
      (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi) hy)
    simpa only [F, abs_of_nonpos hsx, abs_of_nonpos hsy] using
      Real.sqrt_le_sqrt (neg_le_neg (antitoneOn_sin_third_quarter hx hy hxy))
  have hAnti₃ : AntitoneOn F (Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
    intro x hx y hy hxy
    have hsx := sin_nonpos_on_second_half (Icc_subset_Icc_left
      (by linarith [Real.pi_pos] : Real.pi ≤ 3 * Real.pi / 2) hx)
    have hsy := sin_nonpos_on_second_half (Icc_subset_Icc_left
      (by linarith [Real.pi_pos] : Real.pi ≤ 3 * Real.pi / 2) hy)
    simpa only [F, abs_of_nonpos hsx, abs_of_nonpos hsy] using
      Real.sqrt_le_sqrt (neg_le_neg (monotoneOn_sin_final_quarter hx hy hxy))
  have hVal₀ : F 0 = 0 := by simp [F]
  have hVal₁ : F (Real.pi / 2) = 1 := by simp [F]
  have hVal₂ : F Real.pi = 0 := by simp [F]
  have hVal₃ : F (3 * Real.pi / 2) = 1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring]
    simp [F, Real.sin_add_pi]
  have hVal₄ : F (2 * Real.pi) = 0 := by simp [F]
  have hv₀ : eVariationOn F (Icc 0 (Real.pi / 2)) = 1 := by
    rw [eVariationOn_eq_sub_of_monotoneOn hMon₀ Real.pi_div_two_pos.le, hVal₁, hVal₀]
    norm_num
  have hv₁ : eVariationOn F (Icc (Real.pi / 2) Real.pi) = 1 := by
    rw [eVariationOn_eq_sub_of_antitoneOn hAnti₁ (by linarith [Real.pi_pos]), hVal₁, hVal₂]
    norm_num
  have hv₂ : eVariationOn F (Icc Real.pi (3 * Real.pi / 2)) = 1 := by
    rw [eVariationOn_eq_sub_of_monotoneOn hMon₂ (by linarith [Real.pi_pos]), hVal₃, hVal₂]
    norm_num
  have hv₃ : eVariationOn F (Icc (3 * Real.pi / 2) (2 * Real.pi)) = 1 := by
    rw [eVariationOn_eq_sub_of_antitoneOn hAnti₃ (by linarith [Real.pi_pos]), hVal₃, hVal₄]
    norm_num
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := sinVariationPartition_values
  have hsum := eVariationOn.sum' F monotone_sinVariationPartition (n := 4)
  change eVariationOn F (Icc 0 (2 * Real.pi)) = 4
  symm
  norm_num [Finset.sum_range_succ, h₀, h₁, h₂, h₃, h₄, hv₀, hv₁, hv₂, hv₃] at hsum
  exact hsum

end MathLibrary.Analysis
