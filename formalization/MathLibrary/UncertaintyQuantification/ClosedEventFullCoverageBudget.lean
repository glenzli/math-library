import MathLibrary.UncertaintyQuantification.EventTransportPriceBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Set
open scoped BigOperators

noncomputable section

def exampleEventSafeSources : Fin 2 → ℝ := ![0, 2]
def exampleEventSafeMasses : Fin 2 → ℝ := ![1 / 4, 1 / 2]
def exampleEventSafeDistances (i : Fin 2) : ℝ := 3 - exampleEventSafeSources i

/-- The event starts at three. Both safe atoms are to its left and can move to the boundary. -/
theorem exampleEventSafeDistances_exact (i : Fin 2) :
    IsLeast {r | ∃ y ∈ Icc (3 : ℝ) 4, |y - exampleEventSafeSources i| = r}
      (exampleEventSafeDistances i) := by
  have hSource : exampleEventSafeSources i ≤ 2 := by
    fin_cases i <;> norm_num [exampleEventSafeSources]
  refine ⟨⟨3, ⟨le_rfl, by norm_num⟩, ?_⟩, ?_⟩
  · exact abs_of_nonneg (by change 0 ≤ 3 - exampleEventSafeSources i; linarith)
  · rintro _ ⟨y, hy, rfl⟩
    exact (show exampleEventSafeDistances i ≤ y - exampleEventSafeSources i from
      sub_le_sub_right hy.1 _).trans (le_abs_self _)

/-- The finite allocation in (29.1) with the actual two safe atoms of Example 29.2. -/
def exampleEventFeasible (r : ℝ) (a : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ a i ∧ a i ≤ exampleEventSafeMasses i) ∧
    (∑ i, exampleEventSafeDistances i * a i) ≤ r

def exampleEventWorstProbability (r : ℝ) : ℝ :=
  sSup {v | ∃ a, exampleEventFeasible r a ∧ (1 / 4 : ℝ) + (∑ i, a i) = v}

theorem exampleEventPrice (r : ℝ) :
    eventTransportPriceBound Finset.univ exampleEventSafeMasses exampleEventSafeDistances r (1 / 3) =
      r / 3 + 1 / 3 := by
  norm_num [eventTransportPriceBound, Fin.sum_univ_two, exampleEventSafeMasses,
    exampleEventSafeDistances, exampleEventSafeSources, max_def]
  ring

theorem exampleEventPrice_upper {r : ℝ} {a : Fin 2 → ℝ} (ha : exampleEventFeasible r a) :
    (1 / 4 : ℝ) + (∑ i, a i) ≤ 1 / 4 + (r / 3 + 1 / 3) := by
  have hPrice := eventTransport_price_upper_bound Finset.univ exampleEventSafeMasses
    exampleEventSafeDistances a r (1 / 3) (by norm_num) (fun i _ => ha.1 i) ha.2
  rw [exampleEventPrice] at hPrice
  exact add_le_add le_rfl hPrice

theorem exampleEventFullMass_iff {a : Fin 2 → ℝ}
    (hBound : ∀ i, a i ≤ exampleEventSafeMasses i) :
    (1 / 4 : ℝ) + (∑ i, a i) = 1 ↔ a = exampleEventSafeMasses := by
  have h0 := hBound 0
  have h1 := hBound 1
  simp only [exampleEventSafeMasses, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  constructor
  · intro h
    rw [Fin.sum_univ_two] at h
    funext i
    fin_cases i <;> norm_num [exampleEventSafeMasses] <;> linarith
  · rintro rfl
    norm_num [Fin.sum_univ_two, exampleEventSafeMasses]

/-- Math Workspace anchor: h-0d2caf29e1b3a4d9

Exercise 29.1. The given price is exact and the first full-coverage budget is `5/4`. -/
theorem example_event_price_and_full_budget :
    eventTransportPriceBound Finset.univ exampleEventSafeMasses exampleEventSafeDistances (3 / 4) (1 / 3) = 7 / 12 ∧
    exampleEventFeasible (3 / 4) ![1 / 12, 1 / 2] ∧ exampleEventWorstProbability (3 / 4) = 5 / 6 ∧
    (∀ r : ℝ, 0 ≤ r → (exampleEventWorstProbability r = 1 ↔ 5 / 4 ≤ r)) := by
  have hFeasible : exampleEventFeasible (3 / 4) ![1 / 12, 1 / 2] := by
    constructor
    · intro i
      fin_cases i <;> norm_num [exampleEventSafeMasses]
    · norm_num [Fin.sum_univ_two, exampleEventSafeDistances, exampleEventSafeSources]
  refine ⟨by rw [exampleEventPrice]; norm_num, hFeasible, ?_, ?_⟩
  · have hExact : (5 / 6 : ℝ) ∈ {v | ∃ a, exampleEventFeasible (3 / 4) a ∧ 1 / 4 + (∑ i, a i) = v} :=
      ⟨_, hFeasible, by norm_num [Fin.sum_univ_two]⟩
    have hUpper : ∀ v ∈ {v | ∃ a, exampleEventFeasible (3 / 4) a ∧ 1 / 4 + (∑ i, a i) = v},
        v ≤ (5 / 6 : ℝ) := by
      rintro _ ⟨a, ha, rfl⟩
      linarith [exampleEventPrice_upper ha]
    exact (csSup_le ⟨_, hExact⟩ hUpper).antisymm (le_csSup ⟨_, hUpper⟩ hExact)
  · intro r hr
    constructor
    · intro hWorst
      have hZero : exampleEventFeasible r (fun _ => 0) := by
        constructor
        · intro i
          fin_cases i <;> norm_num [exampleEventSafeMasses]
        · simpa using hr
      have hNonempty : {v | ∃ a, exampleEventFeasible r a ∧ 1 / 4 + (∑ i, a i) = v}.Nonempty :=
        ⟨1 / 4, _, hZero, by simp⟩
      have hBound : exampleEventWorstProbability r ≤ 1 / 4 + (r / 3 + 1 / 3) := by
        apply csSup_le hNonempty
        rintro _ ⟨a, ha, rfl⟩
        exact exampleEventPrice_upper ha
      rw [hWorst] at hBound
      linarith
    · intro hr'
      have hFull : exampleEventFeasible r exampleEventSafeMasses := by
        constructor
        · intro i
          refine ⟨?_, le_rfl⟩
          fin_cases i <;> norm_num [exampleEventSafeMasses]
        · exact (show (∑ i, exampleEventSafeDistances i * exampleEventSafeMasses i) = 5 / 4 by
            norm_num [Fin.sum_univ_two, exampleEventSafeSources, exampleEventSafeMasses,
              exampleEventSafeDistances]).le.trans hr'
      have hAt : (1 : ℝ) ∈ {v | ∃ a, exampleEventFeasible r a ∧ 1 / 4 + (∑ i, a i) = v} :=
        ⟨_, hFull, (exampleEventFullMass_iff (fun _ => le_rfl)).2 rfl⟩
      have hUpper : ∀ v ∈ {v | ∃ a, exampleEventFeasible r a ∧ 1 / 4 + (∑ i, a i) = v}, v ≤ (1 : ℝ) := by
        rintro _ ⟨a, ha, rfl⟩
        have h0 := (ha.1 0).2
        have h1 := (ha.1 1).2
        simp [exampleEventSafeMasses] at h0 h1
        rw [Fin.sum_univ_two]
        linarith
      exact (csSup_le ⟨_, hAt⟩ hUpper).antisymm (le_csSup ⟨_, hUpper⟩ hAt)

end

end MathLibrary.UncertaintyQuantification
