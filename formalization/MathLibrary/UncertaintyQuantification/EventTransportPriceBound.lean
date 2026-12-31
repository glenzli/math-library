import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Finset
open scoped BigOperators

noncomputable section

variable {ι : Type*}

/-- The increment certificate of (29.2), summed over the safe source points. -/
def eventTransportPriceBound (s : Finset ι) (p d : ι → ℝ) (budget price : ℝ) : ℝ :=
  price * budget + ∑ i ∈ s, p i * max (1 - price * d i) 0

theorem eventTransport_mass_cost_decomposition (s : Finset ι) (d a : ι → ℝ) (price : ℝ) :
    (∑ i ∈ s, a i) = price * (∑ i ∈ s, d i * a i) + ∑ i ∈ s, a i * (1 - price * d i) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Math Workspace anchor: h-303231b40bbc1f15

Equation (29.2) for every feasible vector of transported source masses. -/
theorem eventTransport_price_upper_bound (s : Finset ι) (p d a : ι → ℝ) (budget price : ℝ)
    (hPrice : 0 ≤ price) (hMass : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ p i)
    (hBudget : (∑ i ∈ s, d i * a i) ≤ budget) :
    (∑ i ∈ s, a i) ≤ eventTransportPriceBound s p d budget price := by
  rw [eventTransport_mass_cost_decomposition s d a price]
  apply add_le_add (mul_le_mul_of_nonneg_left hBudget hPrice)
  apply sum_le_sum
  intro i hi
  by_cases h : 0 ≤ 1 - price * d i
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (hMass i hi).2 h
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h)), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hMass i hi).1 (le_of_lt (lt_of_not_ge h))

/-- If a distance group uses the remaining budget, all its internal divisions of mass
satisfying the hypotheses give the same exact price certificate. -/
theorem eventTransport_threshold_price_exact (s : Finset ι) (p d a : ι → ℝ) (budget threshold : ℝ)
    (hThreshold : 0 < threshold) (hBudget : (∑ i ∈ s, d i * a i) = budget)
    (hBelow : ∀ i ∈ s, d i < threshold → a i = p i)
    (hAbove : ∀ i ∈ s, threshold < d i → a i = 0) :
    (∑ i ∈ s, a i) = eventTransportPriceBound s p d budget (1 / threshold) := by
  rw [eventTransport_mass_cost_decomposition s d a (1 / threshold), hBudget]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hRatio : (1 / threshold) * d i = d i / threshold := by ring
  rcases lt_trichotomy (d i) threshold with h | h | h
  · have hFactor : 0 ≤ 1 - (1 / threshold) * d i := by
      rw [hRatio, sub_nonneg, div_le_one hThreshold]
      exact h.le
    rw [hBelow i hi h, max_eq_left hFactor]
  · have hFactor : 1 - (1 / threshold) * d i = 0 := by
      rw [hRatio, h, div_self hThreshold.ne', sub_self]
    rw [hFactor, max_self, mul_zero, mul_zero]
  · have hFactor : 1 - (1 / threshold) * d i ≤ 0 := by
      rw [hRatio, sub_nonpos, one_le_div hThreshold]
      exact h.le
    rw [hAbove i hi h, max_eq_right hFactor, mul_zero, zero_mul]

theorem eventTransport_threshold_allocation_optimal (s : Finset ι) (p d a a' : ι → ℝ)
    (budget threshold : ℝ) (hThreshold : 0 < threshold) (hBudget : (∑ i ∈ s, d i * a i) = budget)
    (hBelow : ∀ i ∈ s, d i < threshold → a i = p i)
    (hAbove : ∀ i ∈ s, threshold < d i → a i = 0)
    (hMass : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ p i)
    (hMass' : ∀ i ∈ s, 0 ≤ a' i ∧ a' i ≤ p i) (hBudget' : (∑ i ∈ s, d i * a' i) ≤ budget) :
    (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ p i) ∧ (∑ i ∈ s, d i * a i) ≤ budget ∧
      (∑ i ∈ s, a' i) ≤ ∑ i ∈ s, a i := by
  refine ⟨hMass, hBudget.le, ?_⟩
  rw [eventTransport_threshold_price_exact s p d a budget threshold hThreshold hBudget hBelow hAbove]
  exact eventTransport_price_upper_bound s p d a' budget (1 / threshold)
    (one_div_nonneg.mpr hThreshold.le) hMass' hBudget'

theorem eventTransport_full_price_zero (s : Finset ι) (p d : ι → ℝ) (budget : ℝ) :
    eventTransportPriceBound s p d budget 0 = ∑ i ∈ s, p i := by
  simp [eventTransportPriceBound]

theorem eventTransport_zero_budget_certificate (s : Finset ι) (p d : ι → ℝ) (price : ℝ)
    (hDistances : ∀ i ∈ s, 1 ≤ price * d i) : eventTransportPriceBound s p d 0 price = 0 := by
  unfold eventTransportPriceBound
  simp only [mul_zero, zero_add]
  apply sum_eq_zero
  intro i hi
  rw [max_eq_right (sub_nonpos.mpr (hDistances i hi)), mul_zero]

theorem eventTransport_zero_budget_min_distance (s : Finset ι) (p d : ι → ℝ)
    (hSafe : s.Nonempty) (hDistances : ∀ i ∈ s, 0 < d i) :
    ∃ i ∈ s, (∀ j ∈ s, d i ≤ d j) ∧
      ∀ price ≥ 1 / d i, eventTransportPriceBound s p d 0 price = 0 := by
  obtain ⟨i, hi, hMin⟩ := s.exists_min_image d hSafe
  refine ⟨i, hi, hMin, fun price hp => eventTransport_zero_budget_certificate s p d price ?_⟩
  intro j hj
  have hPositive := hDistances i hi
  calc
    (1 : ℝ) = (1 / d i) * d i := (div_mul_cancel₀ _ hPositive.ne').symm
    _ ≤ price * d j := mul_le_mul hp (hMin j hj) hPositive.le
      ((one_div_nonneg.mpr hPositive.le).trans hp)

end

end MathLibrary.UncertaintyQuantification
