import MathLibrary.StochasticControl.MultichainHittingTime
import Mathlib.Data.Fin.VecNotation

/-! The three-state chain with a transient hold and two absorbing states in Chapter 9. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace MathLibrary.StochasticControl.AverageCost.MultichainExamples

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

/-- Math Workspace anchor: h-0b6bbae0436d62a8

The original transient row, in the order t, a, b. -/
def transientRow : Distribution (Fin 3) where
  weight := ![1 / 2, 1 / 3, 1 / 6]
  nonneg x := by fin_cases x <;> norm_num
  sum_eq_one := by norm_num [Fin.sum_univ_three]

/-- State zero is transient and the other two states are absorbing. -/
def splitKernel : Kernel (Fin 3) := fun x =>
  if x = 0 then transientRow else Distribution.dirac x

def splitCost : Fin 3 → ℝ := ![2, 3, -1]

def splitGain : Fin 3 → ℝ := ![5 / 3, 3, -1]

def splitBias : Fin 3 → ℝ := ![2 / 3, 0, 0]

private theorem expect_transient (f : Fin 3 → ℝ) :
    splitKernel.expect f 0 = (1 / 2) * f 0 + (1 / 3) * f 1 + (1 / 6) * f 2 := by
  change transientRow.mean f = _
  simp [Distribution.mean, transientRow, Fin.sum_univ_three]

private theorem expect_absorbing (f : Fin 3 → ℝ) {x : Fin 3} (hx : x ≠ 0) :
    splitKernel.expect f x = f x := by
  rw [Kernel.expect, splitKernel, if_neg hx, Distribution.mean_dirac]

private def absorbingClass {x : Fin 3} (hx : x ≠ 0) : splitKernel.ClosedClass :=
  ⟨{x}, by
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · intro y hy z hz
      have hyx : y = x := Finset.mem_singleton.mp hy
      subst y
      unfold splitKernel Distribution.dirac at hz
      rw [if_neg hx] at hz
      by_cases h : z = x
      · simp [h]
      · simp [h] at hz
    · intro y hy z hz
      rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz]
      exact splitKernel.reaches_refl x⟩

private theorem projection_absorbing (f : Fin 3 → ℝ) {x : Fin 3} (hx : x ≠ 0) :
    splitKernel.recurrentProjection f x = f x := by
  have hm : x ∈ (absorbingClass hx).val := Finset.mem_singleton_self _
  rw [Kernel.recurrentProjection_on_class (absorbingClass hx) f hm]
  unfold Kernel.ClosedClass.classMean
  have he : (fun z : ↥(absorbingClass hx).val => f z) = fun _ => f x :=
    funext fun z => congrArg f (Finset.mem_singleton.mp z.property)
  rw [he, Distribution.mean_const]

private theorem harmonic_transient_value {f : Fin 3 → ℝ} (h : splitKernel.expect f = f) :
    f 0 = (2 / 3) * f 1 + (1 / 3) * f 2 := by
  have h0 := congrFun h 0
  rw [expect_transient] at h0
  linarith only [h0]

private theorem split_projection (f : Fin 3 → ℝ) :
    splitKernel.recurrentProjection f = ![(2 / 3) * f 1 + (1 / 3) * f 2, f 1, f 2] := by
  funext x
  fin_cases x
  · have h := harmonic_transient_value (splitKernel.expect_recurrentProjection f)
    rw [projection_absorbing f (x := 1) (by decide), projection_absorbing f (x := 2) (by decide)] at h
    exact h
  · exact projection_absorbing f (x := 1) (by decide)
  · exact projection_absorbing f (x := 2) (by decide)

/-- Math Workspace anchor: h-0b6bbae0436d62a8

The two singleton classes are entered with probabilities two thirds and one third. -/
theorem split_entry_probabilities :
    splitKernel.entryProbability {1} 0 = 2 / 3 ∧ splitKernel.entryProbability {2} 0 = 1 / 3 := by
  let C := absorbingClass (x := 1) (by decide)
  let D := absorbingClass (x := 2) (by decide)
  have hCD : C ≠ D := by
    intro h
    have hm : (1 : Fin 3) ∈ D.val := h ▸ (Finset.mem_singleton_self (1 : Fin 3))
    exact (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))) hm
  have h1C : (1 : Fin 3) ∈ C.val := Finset.mem_singleton_self _
  have h2D : (2 : Fin 3) ∈ D.val := Finset.mem_singleton_self _
  have hp := harmonic_transient_value C.property.2.1.entryProbability_harmonic
  have hq := harmonic_transient_value D.property.2.1.entryProbability_harmonic
  rw [Kernel.class_entryProbability_boundary C C h1C, Kernel.class_entryProbability_boundary C D h2D,
    if_pos rfl, if_neg hCD] at hp
  rw [Kernel.class_entryProbability_boundary D C h1C, Kernel.class_entryProbability_boundary D D h2D,
    if_neg hCD.symm, if_pos rfl] at hq
  exact ⟨hp.trans (by ring), hq.trans (by ring)⟩

/-- Math Workspace anchor: h-0b6bbae0436d62a8

The true gain and normalized bias have the three stated values. -/
theorem split_gain_and_bias :
    splitKernel.recurrentProjection splitCost = splitGain ∧
      splitBias - splitKernel.expect splitBias = splitCost - splitGain ∧
      splitKernel.recurrentProjection splitBias = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [split_projection]
    funext x
    fin_cases x <;> norm_num [splitCost, splitGain]
  · funext x
    fin_cases x
    · change splitBias 0 - splitKernel.expect splitBias 0 = splitCost 0 - splitGain 0
      rw [expect_transient]
      norm_num [splitBias, splitCost, splitGain]
    · change splitBias 1 - splitKernel.expect splitBias 1 = splitCost 1 - splitGain 1
      rw [expect_absorbing _ (by decide)]
      norm_num [splitBias, splitCost, splitGain]
    · change splitBias 2 - splitKernel.expect splitBias 2 = splitCost 2 - splitGain 2
      rw [expect_absorbing _ (by decide)]
      norm_num [splitBias, splitCost, splitGain]
  · rw [split_projection]
    funext x
    fin_cases x <;> norm_num [splitBias]

private theorem power_expect_absorbing (f : Fin 3 → ℝ) {x : Fin 3} (hx : x ≠ 0) (n : ℕ) :
    (splitKernel.power n).expect f x = f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Kernel.power_succ_expect, expect_absorbing _ hx, ih]

theorem split_power_expect_transient (f : Fin 3 → ℝ) (n : ℕ) :
    (splitKernel.power n).expect f 0 =
      (1 / 2 : ℝ) ^ n * f 0 + (1 - (1 / 2 : ℝ) ^ n) * ((2 / 3) * f 1 + (1 / 3) * f 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Kernel.power_succ_expect, expect_transient, ih, power_expect_absorbing f (x := 1) (by decide),
      power_expect_absorbing f (x := 2) (by decide), pow_succ]
    ring

/-- Math Workspace anchor: h-2cbed5befaa2ec98

The transient probability is a power of one half. -/
theorem split_stay_probability (n : ℕ) :
    (splitKernel.power n 0).weight 0 = (1 / 2 : ℝ) ^ n := by
  rw [← mean_atom]
  change (splitKernel.power n).expect (atom 0) 0 = _
  rw [split_power_expect_transient]
  norm_num [atom, Fin.ext_iff]

/-- Math Workspace anchor: h-2cbed5befaa2ec98

At every finite time the absorbed mass is distributed in the stated two-to-one ratio. -/
theorem split_finite_absorption_masses (n : ℕ) :
    (splitKernel.power n 0).weight 1 = (2 / 3) * (1 - (1 / 2 : ℝ) ^ n) ∧
      (splitKernel.power n 0).weight 2 = (1 / 3) * (1 - (1 / 2 : ℝ) ^ n) := by
  rw [← mean_atom (splitKernel.power n 0) 1, ← mean_atom (splitKernel.power n 0) 2]
  change (splitKernel.power n).expect (atom 1) 0 = _ ∧ (splitKernel.power n).expect (atom 2) 0 = _
  rw [split_power_expect_transient, split_power_expect_transient]
  norm_num [atom, Fin.ext_iff]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

private theorem splitGain_harmonic : splitKernel.expect splitGain = splitGain := by
  rw [← split_gain_and_bias.1]
  exact splitKernel.expect_recurrentProjection splitCost

/-- Math Workspace anchor: h-2cbed5befaa2ec98

The expected step cost has the exact constant and geometric terms. -/
theorem split_step_cost (n : ℕ) :
    (splitKernel.power n).expect splitCost 0 = 5 / 3 + (1 / 3) * (1 / 2 : ℝ) ^ n := by
  rw [split_power_expect_transient]
  norm_num [splitCost]
  ring

theorem split_bias_endpoint (n : ℕ) :
    (splitKernel.power n).expect splitBias 0 = (2 / 3) * (1 / 2 : ℝ) ^ n := by
  rw [split_power_expect_transient]
  norm_num [splitBias]
  ring

/-- Math Workspace anchor: h-2cbed5befaa2ec98

Directly summing the expected step costs gives the stated ledger. -/
theorem split_direct_ledger (N : ℕ) :
    splitKernel.ledger splitCost N 0 = (N : ℝ) * (5 / 3) + (2 / 3) * (1 - (1 / 2 : ℝ) ^ N) := by
  unfold Kernel.ledger
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, split_step_cost, ih, Nat.cast_succ, pow_succ]
    ring

/-- Math Workspace anchor: h-2cbed5befaa2ec98

The direct ledger equals the Poisson endpoint formula at every horizon. -/
theorem split_poisson_ledger_agrees (N : ℕ) :
    splitKernel.ledger splitCost N 0 =
      (N : ℝ) * splitGain 0 + splitBias 0 - (splitKernel.power N).expect splitBias 0 := by
  rw [split_direct_ledger, split_bias_endpoint]
  simp [splitBias, splitGain]
  ring

/-- Math Workspace anchor: h-109687ec9fe60dcf

A normalized Poisson bias vanishes exactly for harmonic running costs. -/
theorem normalized_bias_eq_zero_iff_harmonic {S : Type*} [Fintype S] [Nonempty S]
    (P : Kernel S) {r h : S → ℝ}
    (hh : h - P.expect h = r - P.recurrentProjection r) (hproj : P.recurrentProjection h = 0) :
    h = 0 ↔ P.expect r = r := by
  have hzero : P.expect (0 : S → ℝ) = 0 := P.expect_const 0
  constructor
  · intro he
    rw [he, hzero, sub_self] at hh
    have hr := sub_eq_zero.mp hh.symm
    rw [hr, P.expect_recurrentProjection]
  · intro hr
    obtain ⟨h₀, _, huniq⟩ := P.multichain_poisson r
    have hr' := Kernel.recurrentProjection_eq_of_harmonic hr
    have h0 : (0 : S → ℝ) - P.expect 0 = r - P.recurrentProjection r ∧
        P.recurrentProjection 0 = 0 := by simp [hzero, hr']
    exact (huniq h ⟨hh, hproj⟩).trans (huniq 0 h0).symm

/-- Math Workspace anchor: h-109687ec9fe60dcf

The nonconstant harmonic costs have time-independent trajectory expectations. -/
theorem split_nonconstant_harmonic_cost [MeasurableSpace (Fin 3)] [MeasurableSingletonClass (Fin 3)] :
    splitKernel.expect splitGain = splitGain ∧ splitGain 1 ≠ splitGain 2 ∧
      ∀ (x : Fin 3) (n : ℕ),
        ∫ ω, splitGain (ω n) ∂MarkovPath.path_law splitKernel x = splitGain x := by
  refine ⟨splitGain_harmonic, by norm_num [splitGain], fun x n => ?_⟩
  rw [MarkovPath.integral_coordinate_eq_power, Kernel.harmonic_power splitGain_harmonic]

theorem split_recurrentStates : splitKernel.recurrentStates = {1, 2} := by
  classical
  ext x
  constructor
  · intro hx
    have hne : x ≠ 0 := by
      rintro rfl
      obtain ⟨C, hC⟩ := Kernel.mem_recurrentStates.mp hx
      let D := absorbingClass (x := 1) (by decide)
      have h1 : (1 : Fin 3) ∈ C.val := C.property.2.1 hC (by norm_num [splitKernel, transientRow])
      have he : C = D := Kernel.ClosedClass.eq_of_mem h1 (Finset.mem_singleton_self _)
      have hD : (0 : Fin 3) ∈ D.val := he ▸ hC
      exact (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))) hD
    fin_cases x <;> simp_all
  · intro hx
    have hne : x ≠ 0 := by rintro rfl; norm_num [Fin.ext_iff] at hx
    exact Kernel.mem_recurrentStates.mpr ⟨absorbingClass hne, Finset.mem_singleton_self _⟩

/-- Math Workspace anchor: h-95d8e238149d01fc

The exact waiting tail is the geometric sequence with ratio one half. -/
theorem split_waiting_tail [MeasurableSpace (Fin 3)] [MeasurableSingletonClass (Fin 3)] (n : ℕ) :
    (MarkovPath.path_law splitKernel 0).real {ω | (n : WithTop ℕ) <
      MarkovPath.firstRecurrentTime splitKernel ω} = (1 / 2 : ℝ) ^ n := by
  classical
  unfold MarkovPath.firstRecurrentTime
  rw [MarkovPath.hitting_tail_eq_survivalMass splitKernel.isClosed_recurrentStates]
  rw [Kernel.survivalMass, Kernel.entryMass, split_recurrentStates, split_power_expect_transient]
  norm_num [Kernel.stateIndicator, Fin.ext_iff]

/-- Math Workspace anchor: h-95d8e238149d01fc

The expected waiting time from the transient state is exactly two. -/
theorem split_exact_waiting_time [MeasurableSpace (Fin 3)] [MeasurableSingletonClass (Fin 3)] :
    ∫⁻ ω, ENat.toENNReal (MarkovPath.firstRecurrentTime splitKernel ω)
      ∂MarkovPath.path_law splitKernel 0 = 2 := by
  unfold MarkovPath.firstRecurrentTime
  rw [MarkovPath.hitting_time_mean_eq_tail]
  change (∑' n : ℕ, MarkovPath.path_law splitKernel 0
    {ω | (n : WithTop ℕ) < MarkovPath.firstRecurrentTime splitKernel ω}) = 2
  have he (n : ℕ) : MarkovPath.path_law splitKernel 0
      {ω | (n : WithTop ℕ) < MarkovPath.firstRecurrentTime splitKernel ω} =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [← split_waiting_tail n, ofReal_measureReal (measure_ne_top _ _)]
  simp only [he]
  have h₀ : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg h₀ n)
    (summable_geometric_of_lt_one h₀ h₁), tsum_geometric_of_lt_one h₀ h₁]
  norm_num

end

end MathLibrary.StochasticControl.AverageCost.MultichainExamples
