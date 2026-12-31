import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Set
open scoped BigOperators

noncomputable section

/-- The two source masses, in support order zero, one. -/
def twoPointTransportSource : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Finite couplings of the given nominal law with the target mass `q` on one. -/
def twoPointPlanAdmissible (q : ℝ) (π : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, (∑ j, π i j) = twoPointTransportSource i) ∧ (∑ i, π i 1) = q

/-- Distinct support points are exactly one unit apart. -/
def twoPointPlanCost (π : Fin 2 → Fin 2 → ℝ) : ℝ := π 0 1 + π 1 0

def twoPointWasserstein (q : ℝ) : ℝ :=
  sInf {c | ∃ π, twoPointPlanAdmissible q π ∧ twoPointPlanCost π = c}

/-- Move only the mass needed to change the target marginal. -/
def twoPointCheapestPlan (q : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![3 / 4 - max (q - 1 / 4) 0, max (q - 1 / 4) 0],
    ![max (1 / 4 - q) 0, 1 / 4 - max (1 / 4 - q) 0]]

theorem twoPointCheapestPlan_admissible {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    twoPointPlanAdmissible q (twoPointCheapestPlan q) := by
  rcases hq with ⟨hLow, hHigh⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoPointCheapestPlan, max_def] <;>
      split_ifs <;> linarith
  · intro i
    fin_cases i <;> norm_num [twoPointCheapestPlan, twoPointTransportSource, Fin.sum_univ_two]
  · norm_num [twoPointCheapestPlan, Fin.sum_univ_two, max_def]
    split_ifs <;> linarith

theorem twoPointCheapestPlan_cost (q : ℝ) :
    twoPointPlanCost (twoPointCheapestPlan q) = |q - 1 / 4| := by
  norm_num [twoPointPlanCost, twoPointCheapestPlan]
  by_cases h : 1 / 4 ≤ q
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]
  · have h' : q ≤ 1 / 4 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h'), zero_add,
      abs_of_nonpos (sub_nonpos.mpr h')]
    linarith

theorem twoPointPlan_cost_lower {q : ℝ} {π : Fin 2 → Fin 2 → ℝ}
    (hπ : twoPointPlanAdmissible q π) : |q - 1 / 4| ≤ twoPointPlanCost π := by
  rcases hπ with ⟨hNonneg, hRows, hTarget⟩
  have hRow := hRows 1
  simp [Fin.sum_univ_two, twoPointTransportSource] at hRow
  simp only [Fin.sum_univ_two] at hTarget
  rw [abs_le, twoPointPlanCost]
  exact ⟨by linarith [hNonneg 0 1], by linarith [hNonneg 1 0]⟩

theorem twoPointWasserstein_eq {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    twoPointWasserstein q = |q - 1 / 4| := by
  let costs : Set ℝ := {c | ∃ π, twoPointPlanAdmissible q π ∧ twoPointPlanCost π = c}
  have hAttains : |q - 1 / 4| ∈ costs :=
    ⟨twoPointCheapestPlan q, twoPointCheapestPlan_admissible hq, twoPointCheapestPlan_cost q⟩
  have hLower : ∀ c ∈ costs, |q - 1 / 4| ≤ c := by
    rintro _ ⟨π, hπ, rfl⟩
    exact twoPointPlan_cost_lower hπ
  exact (csInf_le ⟨_, hLower⟩ hAttains).antisymm (le_csInf ⟨_, hAttains⟩ hLower)

/-- In the given loss function, the target contributes `2q` when its mass on one is `q`. -/
def twoPointWorstLoss (r : ℝ) : ℝ :=
  sSup {v | ∃ q ∈ Icc (0 : ℝ) 1, twoPointWasserstein q ≤ r ∧ 2 * q = v}

def twoPointTransportRow (price : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then max 0 (2 - price) else max (-price) 2

def twoPointTransportDual (r price : ℝ) : ℝ :=
  price * r + (3 / 4) * twoPointTransportRow price 0 + (1 / 4) * twoPointTransportRow price 1

/-- Math Workspace anchor: h-65b18d62cdaadb4c

Exercise 28.4. The exact worst mean loss, pair of row maxima, and matching price. -/
theorem two_point_transport_one_third :
    twoPointCheapestPlan (7 / 12) = ![![5 / 12, 1 / 3], ![0, 1 / 4]] ∧
    twoPointPlanAdmissible (7 / 12) (twoPointCheapestPlan (7 / 12)) ∧
    twoPointPlanCost (twoPointCheapestPlan (7 / 12)) = 1 / 3 ∧
    twoPointWasserstein (7 / 12) = 1 / 3 ∧ twoPointWorstLoss (1 / 3) = 7 / 6 ∧
    twoPointTransportRow 2 0 = 0 ∧ twoPointTransportRow 2 1 = 2 ∧
    twoPointTransportDual (1 / 3) 2 = 7 / 6 := by
  have hQ : (7 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hCost : twoPointWasserstein (7 / 12) = 1 / 3 := by
    rw [twoPointWasserstein_eq hQ]
    norm_num
  refine ⟨?_, twoPointCheapestPlan_admissible hQ, ?_, hCost, ?_, ?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoPointCheapestPlan, max_def]
  · rw [twoPointCheapestPlan_cost, ← twoPointWasserstein_eq hQ, hCost]
  · have hAttains : (7 / 6 : ℝ) ∈ {v | ∃ q ∈ Icc (0 : ℝ) 1,
        twoPointWasserstein q ≤ 1 / 3 ∧ 2 * q = v} := ⟨7 / 12, hQ, hCost.le, by norm_num⟩
    have hUpper : ∀ v ∈ {v | ∃ q ∈ Icc (0 : ℝ) 1,
        twoPointWasserstein q ≤ 1 / 3 ∧ 2 * q = v}, v ≤ (7 / 6 : ℝ) := by
      rintro _ ⟨q, hq, hBudget, rfl⟩
      rw [twoPointWasserstein_eq hq] at hBudget
      linarith [(le_abs_self (q - 1 / 4)).trans hBudget]
    exact (csSup_le ⟨_, hAttains⟩ hUpper).antisymm (le_csSup ⟨_, hUpper⟩ hAttains)
  · norm_num [twoPointTransportRow, max_def]
  · norm_num [twoPointTransportRow, max_def]
  · norm_num [twoPointTransportDual, twoPointTransportRow, max_def]

/-- A positive tight price forces an optimal plan to exhaust the budget in (28.1). -/
theorem positive_transport_price_uses_budget {loss cost budget rowValue price : ℝ}
    (hPositive : 0 < price) (hFeasible : cost ≤ budget)
    (hCertificate : loss ≤ rowValue + price * cost)
    (hOptimal : loss = rowValue + price * budget) : cost = budget := by
  apply hFeasible.antisymm
  have hScaled : price * budget ≤ price * cost := by linarith
  by_contra! h
  exact (mul_lt_mul_of_pos_left h hPositive).not_ge hScaled

/-- Math Workspace anchor: h-31742d93fa46b32c

Exercise 28.5. At budget one the same problem has an optimal plan with unused budget. -/
theorem two_point_transport_slack_budget :
    twoPointCheapestPlan 1 = ![![0, 3 / 4], ![0, 1 / 4]] ∧
    twoPointPlanAdmissible 1 (twoPointCheapestPlan 1) ∧
    twoPointPlanCost (twoPointCheapestPlan 1) = 3 / 4 ∧
    twoPointWasserstein 1 = 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    twoPointWorstLoss 1 = 2 ∧ twoPointTransportDual 1 0 = 2 := by
  have hQ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hCost : twoPointWasserstein 1 = 3 / 4 := by
    rw [twoPointWasserstein_eq hQ]
    norm_num
  refine ⟨?_, twoPointCheapestPlan_admissible hQ, ?_, hCost, by norm_num, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoPointCheapestPlan, max_def]
  · rw [twoPointCheapestPlan_cost, ← twoPointWasserstein_eq hQ, hCost]
  · have hAttains : (2 : ℝ) ∈ {v | ∃ q ∈ Icc (0 : ℝ) 1,
        twoPointWasserstein q ≤ 1 ∧ 2 * q = v} := ⟨1, hQ, by rw [hCost]; norm_num, by norm_num⟩
    have hUpper : ∀ v ∈ {v | ∃ q ∈ Icc (0 : ℝ) 1,
        twoPointWasserstein q ≤ 1 ∧ 2 * q = v}, v ≤ (2 : ℝ) := by
      rintro _ ⟨q, hq, _, rfl⟩
      linarith [hq.2]
    exact (csSup_le ⟨_, hAttains⟩ hUpper).antisymm (le_csSup ⟨_, hUpper⟩ hAttains)
  · norm_num [twoPointTransportDual, twoPointTransportRow, max_def]

end

end MathLibrary.UncertaintyQuantification
