import MathLibrary.StochasticProcesses.StationaryReversal
import MathLibrary.StochasticProcesses.UniformMixing

/-!
# Time sampling in a finite reversal example

A fixed stride samples an actual chain with the corresponding power kernel.
For the four-state directed ring with uniform mixing at each step, reversibility
depends on the sample stride.
-/

open Finset MeasureTheory
open scoped BigOperators Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

/-- Read the actual process at times `0, m, 2m, …`. -/
def sampleEvery {Ω S : Type*} (X : ℕ → Ω → S) (m t : ℕ) : Ω → S := X (t * m)

/-- Sampling commutes with reversing the actual window of matching length.
Both observations use the original time `(N - t) * m`. -/
theorem sampleEvery_reverse_window {Ω S : Type*} (X : ℕ → Ω → S) (N m : ℕ) :
    sampleEvery (reverseWindow X (N * m)) m = reverseWindow (sampleEvery X m) N := by
  funext t
  simp only [sampleEvery, reverseWindow, Nat.sub_mul]

section General

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem sampleEvery_marginal_zero (m : ℕ) : marginal μ (sampleEvery X m) 0 = marginal μ X 0 := by
  funext j
  simp [marginal, stateEvent, sampleEvery]

/-- Sampling an actual homogeneous chain at a fixed stride gives a homogeneous
chain. The joint law with any earlier sampled history uses the matrix power. -/
theorem IsFiniteHomogeneousMarkov.sample_every (h : IsFiniteHomogeneousMarkov μ X P) (m : ℕ) :
    IsFiniteHomogeneousMarkov μ (sampleEvery X m) (P ^ m) := by
  refine ⟨h.probability, fun t => h.measurable_state (t*m), pow_mem h.stochastic m, ?_⟩
  intro t u j hu
  let A := historyEvent (sampleEvery X m) u
  have hmeas : MeasurableSet A := by
    have hm : Measurable (history (sampleEvery X m) t) :=
      measurable_pi_lambda _ fun k => h.measurable_state (k*m)
    exact hm (measurableSet_singleton u)
  have hdet : ∀ ⦃ω ν⦄, history X (t*m) ω = history X (t*m) ν → ω ∈ A → ν ∈ A := by
    intro ω ν he hw
    change history (sampleEvery X m) t ν = u
    funext k
    have hkm : (k : ℕ) * m ≤ t * m := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ k.isLt)
    have hk := congrFun he ⟨(k : ℕ)*m, Nat.lt_succ_of_le hkm⟩
    exact hk.symm.trans (congrFun (show history (sampleEvery X m) t ω = u from hw) k)
  have hi : A ⊆ stateEvent X (t*m) (u (Fin.last t)) := by
    intro ω hw
    exact congrFun (show history (sampleEvery X m) t ω = u from hw) (Fin.last t)
  have hstep := h.past_event_future_state hmeas hdet hi m j
  apply (div_eq_iff hu.ne').mpr
  rw [mul_comm]
  simpa only [stateEvent, sampleEvery, Nat.succ_mul] using hstep

/-- The actual earlier-frame conditional law in stationarity, at any time gap.
This formula only divides by the positive mass of the conditioning state. -/
theorem IsFiniteHomogeneousMarkov.stationary_backward_gap
    (h : IsFiniteHomogeneousMarkov μ X P) {p : S → ℝ} (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (t m : ℕ) (i j : S) (hi : 0 < p i) :
    μ.real (stateEvent X (t + m) i ∩ stateEvent X t j) / marginal μ X (t + m) i =
      (reverseKernel P p ^ m) i j := by
  have hdet : ∀ ⦃ω ν⦄, history X t ω = history X t ν → ω ∈ stateEvent X t j →
      ν ∈ stateEvent X t j := by
    intro ω ν he hw
    exact (congrFun he (Fin.last t)).symm.trans hw
  have hmeas : MeasurableSet (stateEvent X t j) :=
    h.measurable_state t (measurableSet_singleton j)
  rw [Set.inter_comm, h.past_event_future_state hmeas hdet Set.Subset.rfl m i]
  change marginal μ X t j * (P ^ m) j i / marginal μ X (t + m) i = _
  rw [h.stationary_marginal hp hstart t, h.stationary_marginal hp hstart (t + m)]
  exact (div_eq_iff hi.ne').mpr (by
    simpa only [mul_comm ((reverseKernel P p ^ m) i j) (p i)] using
      (reverse_flow_pow (reverseKernel_flow h.stochastic hp) m i j).symm)

end General

/-- Deterministic advance on the four-point cycle. -/
noncomputable def fourCycleShift : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,1,0,0;0,0,1,0;0,0,0,1;1,0,0,0]

/-- The matrix with identical uniform rows. -/
noncomputable def fourCycleReset : Matrix (Fin 4) (Fin 4) ℝ := fun _ _ => 1/4

noncomputable def fourCycleMix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1/2 : ℝ) • (fourCycleShift + fourCycleReset)

noncomputable def fourCycleUniform : Fin 4 → ℝ := fun _ => 1/4

theorem fourCycleMix_stochastic : fourCycleMix ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fourCycleMix,fourCycleShift,fourCycleReset,
      Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  · intro i
    fin_cases i <;> norm_num [fourCycleMix,fourCycleShift,fourCycleReset,
      Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem fourCycle_column_sums (j : Fin 4) :
    (∑ i, fourCycleShift i j) = 1 ∧ (∑ i, fourCycleReset i j) = 1 := by
  constructor
  · fin_cases j <;> norm_num [fourCycleShift,Fin.sum_univ_succ,Matrix.cons_val_two,
      Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  · norm_num [fourCycleReset,Fin.sum_univ_succ]

theorem fourCycleMix_stationary : IsStationaryRow fourCycleMix fourCycleUniform := by
  refine ⟨⟨fun _ => by norm_num [fourCycleUniform], by norm_num [fourCycleUniform,Fin.sum_univ_succ]⟩,?_⟩
  funext j
  fin_cases j <;> norm_num [Matrix.vecMul,dotProduct,fourCycleMix,fourCycleUniform,
    fourCycleShift,fourCycleReset,Fin.sum_univ_succ,Matrix.cons_val_two,
    Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem fourCycleShift_reset : fourCycleShift * fourCycleReset = fourCycleReset := by
  ext i j
  fin_cases i <;> norm_num [Matrix.mul_apply,fourCycleShift,fourCycleReset,
    Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem fourCycleReset_shift : fourCycleReset * fourCycleShift = fourCycleReset := by
  ext i j
  fin_cases j <;> norm_num [Matrix.mul_apply,fourCycleShift,fourCycleReset,
    Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem fourCycleReset_square : fourCycleReset ^ 2 = fourCycleReset := by
  ext i j
  norm_num [pow_two,Matrix.mul_apply,fourCycleReset,Fin.sum_univ_succ]

theorem fourCycleMix_square :
    fourCycleMix ^ 2 = (1/4 : ℝ) • fourCycleShift ^ 2 + (3/4 : ℝ) • fourCycleReset := by
  have hr : fourCycleReset * fourCycleReset = fourCycleReset := by
    simpa only [pow_two] using fourCycleReset_square
  ext i j
  simp only [fourCycleMix, pow_two, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    fourCycleShift_reset, fourCycleReset_shift, hr, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Two deterministic steps swap the opposite vertices. -/
theorem fourCycleShift_square :
    fourCycleShift ^ 2 = !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply,
    fourCycleShift, Fin.sum_univ_succ,Matrix.cons_val_two,
    Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem fourCycleShift_square_symmetric :
    (fourCycleShift ^ 2).transpose = fourCycleShift ^ 2 := by
  rw [fourCycleShift_square]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_succ,
    Matrix.vecHead,Matrix.vecTail]

theorem fourCycleMix_square_symmetric : (fourCycleMix ^ 2).transpose = fourCycleMix ^ 2 := by
  rw [fourCycleMix_square, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    fourCycleShift_square_symmetric]
  rfl

/-- The opposite directions of the edge between zero and one have different weights. -/
theorem fourCycleMix_adjacent_entries :
    fourCycleMix 0 1 = 5/8 ∧ fourCycleMix 1 0 = 1/8 := by
  norm_num [fourCycleMix,fourCycleShift,fourCycleReset]

section Actual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 4}

theorem fourCycleMix_one_step_reversed_distinct (h : IsFiniteHomogeneousMarkov μ X fourCycleMix)
    (hstart : marginal μ X 0 = fourCycleUniform) : ¬ HasReversibleRecords μ X := by
  rw [h.reversible_records_iff fourCycleMix_stationary hstart]
  intro hb
  have he := hb 0 1
  rw [fourCycleMix_adjacent_entries.1, fourCycleMix_adjacent_entries.2] at he
  norm_num [fourCycleUniform] at he

theorem fourCycleMix_two_step_reversible (h : IsFiniteHomogeneousMarkov μ X fourCycleMix)
    (hstart : marginal μ X 0 = fourCycleUniform) :
    HasReversibleRecords μ (sampleEvery X 2) := by
  have hp : IsStationaryRow (fourCycleMix ^ 2) fourCycleUniform :=
    ⟨fourCycleMix_stationary.1,stationary_vecMul_pow fourCycleMix_stationary 2⟩
  have h₀ : marginal μ (sampleEvery X 2) 0 = fourCycleUniform :=
    (sampleEvery_marginal_zero 2).trans hstart
  exact ((h.sample_every 2).reversible_records_iff hp h₀).mpr
    ((detailedBalance_const_iff (1/4 : ℝ) (by norm_num)).mpr fourCycleMix_square_symmetric)

end Actual

end MathLibrary.StochasticProcesses
