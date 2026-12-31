import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Finset
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The fixed-level variance-cost scale in Theorem 10.2. -/
def multilevelAllocationScale (V C : ι → ℝ) : ℝ := ∑ i, Real.sqrt (V i * C i)

/-- The optimal real sample count, zero on a zero-variance level. -/
def multilevelContinuousCount (V C : ι → ℝ) (B : ℝ) (i : ι) : ℝ :=
  multilevelAllocationScale V C / B * Real.sqrt (V i / C i)

/-- The actual integer allocation keeps at least one draw on every level. -/
def multilevelRoundedCount (V C : ι → ℝ) (B : ℝ) (i : ι) : ℕ :=
  max 1 ⌈multilevelContinuousCount V C B i⌉₊

theorem multilevel_cost_sqrt_ratio {v c : ℝ} (hv : 0 ≤ v) (hc : 0 < c) :
    c * Real.sqrt (v / c) = Real.sqrt (v * c) := by
  rw [Real.sqrt_div hv, Real.sqrt_mul hv]
  have hs := Real.sqrt_pos.2 hc
  field_simp
  nlinarith [congrArg (fun t : ℝ => Real.sqrt v * t) (Real.sq_sqrt hc.le)]

theorem multilevel_variance_sqrt_ratio {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    v / Real.sqrt (v / c) = Real.sqrt (v * c) := by
  have hs : 0 < Real.sqrt (v / c) := Real.sqrt_pos.2 (div_pos hv hc)
  rw [← multilevel_cost_sqrt_ratio hv.le hc]
  apply (div_eq_iff hs.ne').2
  calc
    v = c * (v / c) := by field_simp
    _ = c * Real.sqrt (v / c) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hv.le hc.le)]
    _ = (c * Real.sqrt (v / c)) * Real.sqrt (v / c) := by ring

theorem multilevel_upward_round_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (max 1 ⌈x⌉₊ : ℕ) ∧ (↑(max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
  refine ⟨(Nat.le_ceil x).trans (Nat.cast_le.2 (le_max_right _ _)), ?_⟩
  by_cases h : 1 ≤ ⌈x⌉₊
  · rw [max_eq_right h]
    exact (Nat.ceil_lt_add_one hx).le
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h)), Nat.cast_one]
    linarith

/-- The lower bound applies to every feasible allocation on the positive-variance levels. -/
theorem multilevel_continuous_work_lower_bound (V C : ι → ℝ) (B : ℝ)
    (hC : ∀ i, 0 < C i) (hB : 0 < B) (hV : ∀ i, 0 ≤ V i)
    (N : ι → ℝ) (hN : ∀ i, 0 < V i → 0 < N i)
    (hBudget : ∑ i ∈ univ.filter (fun i => 0 < V i), V i / N i ≤ B) :
    multilevelAllocationScale V C ^ 2 / B ≤
      ∑ i ∈ univ.filter (fun i => 0 < V i), C i * N i := by
  classical
  let active := univ.filter (fun i => 0 < V i)
  have hScale : (∑ i ∈ active, Real.sqrt (V i * C i)) = multilevelAllocationScale V C := by
    unfold multilevelAllocationScale
    refine sum_subset (filter_subset _ _) ?_
    intro i _ hi
    have hzero : V i = 0 := (le_of_not_gt (fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩))).antisymm (hV i)
    simp [hzero]
  have hCS := sum_mul_sq_le_sq_mul_sq active
    (fun i => Real.sqrt (V i / N i)) (fun i => Real.sqrt (C i * N i))
  have hNN (i : ι) (hi : i ∈ active) : 0 < N i := hN i ((mem_filter.mp hi).2)
  have hNumerator :
      (∑ i ∈ active, Real.sqrt (V i / N i) * Real.sqrt (C i * N i)) =
        multilevelAllocationScale V C := by
    rw [← hScale]
    apply sum_congr rfl
    intro i hi
    rw [← Real.sqrt_mul (div_nonneg (hV i) (hNN i hi).le)]
    congr 1
    field_simp [(hNN i hi).ne']
  have hVariance : (∑ i ∈ active, Real.sqrt (V i / N i) ^ 2) =
      ∑ i ∈ active, V i / N i := by
    apply sum_congr rfl
    exact fun i hi => Real.sq_sqrt (div_nonneg (hV i) (hNN i hi).le)
  have hWork : (∑ i ∈ active, Real.sqrt (C i * N i) ^ 2) =
      ∑ i ∈ active, C i * N i := by
    apply sum_congr rfl
    exact fun i hi => Real.sq_sqrt (mul_nonneg (hC i).le (hNN i hi).le)
  rw [hNumerator, hVariance, hWork] at hCS
  apply (div_le_iff₀ hB).2
  have hWorkNonneg : 0 ≤ ∑ i ∈ active, C i * N i :=
    sum_nonneg (fun i hi => mul_nonneg (hC i).le (hNN i hi).le)
  exact hCS.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hBudget hWorkNonneg)

theorem multilevel_continuous_cost_eq (V C : ι → ℝ) (B : ℝ)
    (hV : ∀ i, 0 ≤ V i) (hC : ∀ i, 0 < C i) :
    (∑ i, C i * multilevelContinuousCount V C B i) = multilevelAllocationScale V C ^ 2 / B := by
  calc
    (∑ i, C i * multilevelContinuousCount V C B i) =
        (multilevelAllocationScale V C / B) * ∑ i, Real.sqrt (V i * C i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [multilevelContinuousCount, ← multilevel_cost_sqrt_ratio (hV i) (hC i)]
      ring
    _ = _ := by unfold multilevelAllocationScale; ring

theorem multilevel_continuous_variance_eq (V C : ι → ℝ) (B : ℝ)
    (hV : ∀ i, 0 ≤ V i) (hC : ∀ i, 0 < C i) (hB : 0 < B)
    (hS : 0 < multilevelAllocationScale V C) :
    (∑ i, V i / multilevelContinuousCount V C B i) = B := by
  let S := multilevelAllocationScale V C
  calc
    (∑ i, V i / multilevelContinuousCount V C B i) =
        (B / S) * ∑ i, Real.sqrt (V i * C i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hp : 0 < V i
      · have ht := Real.sqrt_pos.2 (div_pos hp (hC i))
        rw [← multilevel_variance_sqrt_ratio hp (hC i)]
        unfold multilevelContinuousCount
        change V i / (S / B * Real.sqrt (V i / C i)) = (B / S) * (V i / Real.sqrt (V i / C i))
        field_simp [hS.ne', hB.ne', ht.ne']
      · have hz : V i = 0 := (le_of_not_gt hp).antisymm (hV i)
        simp [hz]
    _ = _ := by
      change (B / S) * S = B
      exact div_mul_cancel₀ _ hS.ne'

/-- Math Workspace anchor: h-a8010000d9f788a9

Theorem 10.2. The real optimizer and the integer allocation with its rounding overhead. -/
theorem multilevel_fixed_depth_optimal_allocation (V C : ι → ℝ) (B : ℝ)
    (hV : ∀ i, 0 ≤ V i) (hC : ∀ i, 0 < C i) (hB : 0 < B) :
    let active := univ.filter (fun i => 0 < V i)
    let N := multilevelContinuousCount V C B
    let R := multilevelRoundedCount V C B
    let optimum := multilevelAllocationScale V C ^ 2 / B
    (∀ M : ι → ℝ, (∀ i, 0 < V i → 0 < M i) →
      (∑ i ∈ active, V i / M i) ≤ B → optimum ≤ ∑ i ∈ active, C i * M i) ∧
    (active.Nonempty →
      (∀ i ∈ active, 0 < N i) ∧ (∑ i ∈ active, V i / N i) = B ∧
        (∑ i ∈ active, C i * N i) = optimum) ∧
    (∀ i, 1 ≤ R i) ∧ (∀ i, V i = 0 → R i = 1) ∧
    (∑ i, V i / (R i : ℝ)) ≤ B ∧ (∑ i, C i * (R i : ℝ)) ≤ optimum + ∑ i, C i := by
  classical
  let active := univ.filter (fun i => 0 < V i)
  let S := multilevelAllocationScale V C
  let N := multilevelContinuousCount V C B
  let R := multilevelRoundedCount V C B
  change (∀ M : ι → ℝ, (∀ i, 0 < V i → 0 < M i) →
      (∑ i ∈ active, V i / M i) ≤ B → S ^ 2 / B ≤ ∑ i ∈ active, C i * M i) ∧
    (active.Nonempty → (∀ i ∈ active, 0 < N i) ∧
      (∑ i ∈ active, V i / N i) = B ∧ (∑ i ∈ active, C i * N i) = S ^ 2 / B) ∧
    (∀ i, 1 ≤ R i) ∧ (∀ i, V i = 0 → R i = 1) ∧
    (∑ i, V i / (R i : ℝ)) ≤ B ∧ (∑ i, C i * (R i : ℝ)) ≤ S ^ 2 / B + ∑ i, C i
  have hSNonneg : 0 ≤ S := sum_nonneg (fun i _ => Real.sqrt_nonneg (V i * C i))
  have hSPos (ha : active.Nonempty) : 0 < S := by
    obtain ⟨i, hi⟩ := ha
    have hTerm := Real.sqrt_pos.2 (mul_pos (mem_filter.mp hi).2 (hC i))
    exact hTerm.trans_le (single_le_sum (fun j _ => Real.sqrt_nonneg (V j * C j)) (mem_univ i))
  have hNNonneg (i : ι) : 0 ≤ N i :=
    mul_nonneg (div_nonneg hSNonneg hB.le) (Real.sqrt_nonneg _)
  have hNPos (ha : active.Nonempty) (i : ι) (hi : 0 < V i) : 0 < N i :=
    mul_pos (div_pos (hSPos ha) hB) (Real.sqrt_pos.2 (div_pos hi (hC i)))
  have hNZero (i : ι) (hi : V i = 0) : N i = 0 := by
    simp [N, multilevelContinuousCount, hi]
  have hRounded (i : ι) : 1 ≤ R i := le_max_left _ _
  refine ⟨multilevel_continuous_work_lower_bound V C B hC hB hV, ?_, hRounded, ?_, ?_, ?_⟩
  · intro ha
    have hVariances : ∑ i ∈ active, V i / N i = ∑ i, V i / N i := by
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      have hz : V i = 0 := (le_of_not_gt (fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩))).antisymm (hV i)
      simp [hz]
    have hCosts : ∑ i ∈ active, C i * N i = ∑ i, C i * N i := by
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      have hz : V i = 0 := (le_of_not_gt (fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩))).antisymm (hV i)
      simp [hNZero i hz]
    rw [hVariances, hCosts, multilevel_continuous_variance_eq V C B hV hC hB (hSPos ha),
      multilevel_continuous_cost_eq V C B hV hC]
    exact ⟨fun i hi => hNPos ha i (mem_filter.mp hi).2, rfl, rfl⟩
  · intro i hi
    simp [R, multilevelRoundedCount, hNZero i hi, N]
  · by_cases ha : active.Nonempty
    · calc
        (∑ i, V i / (R i : ℝ)) ≤ ∑ i, V i / N i := by
          apply sum_le_sum
          intro i _
          by_cases hp : 0 < V i
          · exact div_le_div_of_nonneg_left (hV i) (hNPos ha i hp) (multilevel_upward_round_bounds (hNNonneg i)).1
          · have hz : V i = 0 := (le_of_not_gt hp).antisymm (hV i)
            simp [hz]
        _ = B := multilevel_continuous_variance_eq V C B hV hC hB (hSPos ha)
    · have hz (i : ι) : V i = 0 :=
        (le_of_not_gt (fun hp => ha ⟨i, mem_filter.2 ⟨mem_univ i, hp⟩⟩)).antisymm (hV i)
      simpa only [hz, zero_div, sum_const_zero] using hB.le
  · calc
      (∑ i, C i * (R i : ℝ)) ≤ ∑ i, C i * (N i + 1) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (multilevel_upward_round_bounds (hNNonneg i)).2 (hC i).le
      _ = S ^ 2 / B + ∑ i, C i := by
        simp only [mul_add, mul_one, sum_add_distrib]
        rw [multilevel_continuous_cost_eq V C B hV hC]

end

end MathLibrary.UncertaintyQuantification
