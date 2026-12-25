import MathLibrary.StochasticProcesses.StationaryReversal

/-!
# Reversibility on a triangle

The opposite cycle products agree exactly when the three positive edge pairs
admit a strictly positive probability row satisfying detailed balance. One vertex fixes the relative weights.
-/

open Finset MeasureTheory
open scoped BigOperators Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

/-- Equality of the products around the triangle in its two orientations. -/
def TriangleCycleBalance (P : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  P 0 1 * P 1 2 * P 2 0 = P 0 2 * P 2 1 * P 1 0

/-- Relative weights obtained by assigning weight one to vertex zero. -/
noncomputable def triangleWeights (P : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![1, P 0 1 / P 1 0, P 0 2 / P 2 0]

noncomputable def triangleBalancedRow (P : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => triangleWeights P i / ∑ j, triangleWeights P j

variable {P : Matrix (Fin 3) (Fin 3) ℝ}

theorem triangle_cycle_of_detailedBalance {p : Fin 3 → ℝ} (hpos : ∀ i, 0 < p i)
    (hbalance : DetailedBalance P p) : TriangleCycleBalance P := by
  refine mul_left_cancel₀ (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)).ne' ?_
  calc
    _ = (p 0 * P 0 1) * (p 1 * P 1 2) * (p 2 * P 2 0) := by ring
    _ = (p 1 * P 1 0) * (p 2 * P 2 1) * (p 0 * P 0 2) := by rw [hbalance 0 1, hbalance 1 2, hbalance 2 0]
    _ = _ := by ring

theorem triangleWeights_positive (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (i : Fin 3) :
    0 < triangleWeights P i := by
  fin_cases i
  · exact zero_lt_one
  · exact div_pos (hpos 0 1 (by decide)) (hpos 1 0 (by decide))
  · exact div_pos (hpos 0 2 (by decide)) (hpos 2 0 (by decide))

private theorem triangleWeights_sum_positive (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    0 < ∑ i, triangleWeights P i :=
  Finset.sum_pos (fun j _ => triangleWeights_positive hpos j) Finset.univ_nonempty

theorem triangleBalancedRow_probability (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    IsProbabilityRow (triangleBalancedRow P) := by
  have h := triangleWeights_sum_positive hpos
  refine ⟨fun i => (div_pos (triangleWeights_positive hpos i) h).le, ?_⟩
  simp only [triangleBalancedRow]
  rw [← Finset.sum_div, div_self h.ne']

theorem triangleBalancedRow_positive (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (i : Fin 3) :
    0 < triangleBalancedRow P i :=
  div_pos (triangleWeights_positive hpos i) (triangleWeights_sum_positive hpos)

private theorem triangleWeights_detailedBalance (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j)
    (hcycle : TriangleCycleBalance P) : DetailedBalance P (triangleWeights P) := by
  have h10 := (hpos 1 0 (by decide)).ne'
  have h20 := (hpos 2 0 (by decide)).ne'
  have he01 : triangleWeights P 0 * P 0 1 = triangleWeights P 1 * P 1 0 := by
    change 1 * P 0 1 = (P 0 1 / P 1 0) * P 1 0
    rw [one_mul, div_mul_cancel₀ _ h10]
  have he02 : triangleWeights P 0 * P 0 2 = triangleWeights P 2 * P 2 0 := by
    change 1 * P 0 2 = (P 0 2 / P 2 0) * P 2 0
    rw [one_mul, div_mul_cancel₀ _ h20]
  have he12 : triangleWeights P 1 * P 1 2 = triangleWeights P 2 * P 2 1 := by
    change (P 0 1 / P 1 0) * P 1 2 = (P 0 2 / P 2 0) * P 2 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact (div_eq_div_iff h10 h20).mpr hcycle
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact he01
  · exact he02
  · exact he01.symm
  · rfl
  · exact he12
  · exact he02.symm
  · exact he12.symm
  · rfl

theorem triangleBalancedRow_detailedBalance (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j)
    (hcycle : TriangleCycleBalance P) : DetailedBalance P (triangleBalancedRow P) := by
  intro i j
  simp only [triangleBalancedRow, div_mul_eq_mul_div, triangleWeights_detailedBalance hpos hcycle i j]

theorem triangleBalancedRow_stationary (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3))
    (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (hcycle : TriangleCycleBalance P) :
    IsStationaryRow P (triangleBalancedRow P) :=
  (triangleBalancedRow_detailedBalance hpos hcycle).stationary hP (triangleBalancedRow_probability hpos)

/-- The given normalized row makes every actual chain started in this row reversible. -/
theorem triangleBalancedRow_reversible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → Fin 3} (h : IsFiniteHomogeneousMarkov μ X P)
    (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) (hcycle : TriangleCycleBalance P)
    (hstart : marginal μ X 0 = triangleBalancedRow P) : HasReversibleRecords μ X :=
  (h.reversible_records_iff (triangleBalancedRow_stationary h.stochastic hpos hcycle) hstart).mpr
    (triangleBalancedRow_detailedBalance hpos hcycle)

/-- On the genuine path measure, the cycle criterion is equivalent to reversibility
for some strictly positive stationary initial row. -/
theorem triangle_reversible_path_iff (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3))
    (hpos : ∀ i j : Fin 3, i ≠ j → 0 < P i j) :
    (∃ (p : Fin 3 → ℝ) (hp : IsStationaryRow P p), (∀ i, 0 < p i) ∧
      HasReversibleRecords (chainMeasure P hP p hp.1) (fun t (w : ℕ → Fin 3) => w t)) ↔
      TriangleCycleBalance P := by
  constructor
  · rintro ⟨p,hp,hpPos,hrev⟩
    obtain ⟨h,hstart⟩ := chainMeasure_spec P hP p hp.1
    exact triangle_cycle_of_detailedBalance hpPos ((h.reversible_records_iff hp hstart).mp hrev)
  · intro hcycle
    let p := triangleBalancedRow P
    let hp := triangleBalancedRow_stationary hP hpos hcycle
    obtain ⟨h,hstart⟩ := chainMeasure_spec P hP p hp.1
    exact ⟨p,hp,triangleBalancedRow_positive hpos,
      triangleBalancedRow_reversible h hpos hcycle hstart⟩

end MathLibrary.StochasticProcesses
