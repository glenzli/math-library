import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Conservation of expected occupancy under a partition update

The theorem uses the actual recurrence (45.9) and zero-based indices:
`i` represents a block of size `i + 1`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

private def growthWeight (α : ℝ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1 - α) * μ i

private def incomingWeight (α θ K : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ + α * K
  | i + 1 => growthWeight α μ i

/-- One step of (45.9). A new block enters size one, while existing blocks
produce equal departure and arrival weights in adjacent size classes. -/
def expectedSizeCountStep (n : ℕ) (α θ K : ℝ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  μ i + (incomingWeight α θ K μ i - growthWeight α μ i) / ((n : ℝ) + θ)

/-- Exercise 45.4. Summing the recurrence with sample-size weights adds
exactly one, with separate contributions from new blocks and old-block growth.
Math Workspace anchor: h-e58ca1c40679fd82 -/
theorem expected_occupancy_conservation (n : ℕ) (α θ K : ℝ) (μ : ℕ → ℝ)
    (hdenom : (n : ℝ) + θ ≠ 0) (hbound : μ n = 0)
    (hcount : ∑ i ∈ Finset.range n, μ i = K)
    (hsamples : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * μ i = n) :
    let oldWeight := ∑ i ∈ Finset.range n, (((i : ℝ) + 1) - α) * μ i
    oldWeight = n - α * K ∧
    (θ + α * K + oldWeight) / ((n : ℝ) + θ) = 1 ∧
    (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * expectedSizeCountStep n α θ K μ i) =
      (n : ℝ) + (θ + α * K + oldWeight) / ((n : ℝ) + θ) ∧
    (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * expectedSizeCountStep n α θ K μ i) =
      (n : ℝ) + 1 := by
  let growth := growthWeight α μ
  let arrivals := incomingWeight α θ K μ
  let size := fun i : ℕ => ((i : ℝ) + 1)
  have hgrowth : ∑ i ∈ Finset.range n, growth i = n - α * K := by
    simp only [growth, growthWeight, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hcount, hsamples]
  have htotal : (θ + α * K + ∑ i ∈ Finset.range n, growth i) / ((n : ℝ) + θ) = 1 := by
    rw [hgrowth, div_eq_iff hdenom]
    ring
  have hincoming :
      ∑ i ∈ Finset.range (n + 1), size i * arrivals i =
        (∑ i ∈ Finset.range n, size i * growth i) +
          (θ + α * K + ∑ i ∈ Finset.range n, growth i) := by
    rw [Finset.sum_range_succ']
    have hsucc (i : ℕ) : size (i + 1) * arrivals (i + 1) =
        size i * growth i + growth i := by
      simp only [size, arrivals, growth, incomingWeight, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hsucc, Finset.sum_add_distrib]
    simp [size, arrivals, incomingWeight]
    ring
  have houtgoing :
      ∑ i ∈ Finset.range (n + 1), size i * growth i =
        ∑ i ∈ Finset.range n, size i * growth i := by
    rw [Finset.sum_range_succ]
    simp [growth, growthWeight, hbound]
  have hsum :
      ∑ i ∈ Finset.range (n + 1), size i * expectedSizeCountStep n α θ K μ i =
        (n : ℝ) + (θ + α * K + ∑ i ∈ Finset.range n, growth i) / ((n : ℝ) + θ) := by
    have hcurrent : ∑ i ∈ Finset.range (n + 1), size i * μ i = n := by
      rw [Finset.sum_range_succ]
      simp [size, hbound, hsamples]
    change ∑ i ∈ Finset.range (n + 1),
        size i * (μ i + (arrivals i - growth i) / ((n : ℝ) + θ)) = _
    simp_rw [mul_add, ← mul_div_assoc, mul_sub]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      hincoming, houtgoing, hcurrent]
    congr 2
    ring
  exact ⟨hgrowth, htotal, hsum, by rw [hsum, htotal]⟩

end

end MathLibrary.MathematicalHomogenization
