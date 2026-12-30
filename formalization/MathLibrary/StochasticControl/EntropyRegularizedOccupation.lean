import MathLibrary.StochasticControl.EntropyRegularizedControl
import MathLibrary.StochasticControl.DiscountedOccupationSupport

/-! The stationary regularized cost and its occupation-weighted relative-entropy gap. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost (mix mean_mix)
open MathLibrary.StochasticControl.AverageCost.Kernel (induced_strategy)
open MathLibrary.StochasticControl.Discounted.Occupation

namespace MathLibrary.StochasticControl.Discounted.EntropyRegularized

universe u v

noncomputable section

variable {S : Type u} [Fintype S] {m : Stage.{u, v} S}

abbrev stationaryOccupation (β : ℝ) (ν : Distribution S)
    (μ : (x : S) → Distribution (m.Action x)) : Table m :=
  occupation β ν (fun _ => induced_strategy μ)

/-- Math Workspace anchor: h-e211ef2ce342663c

The normalized stationary cost includes the entropy fee weighted by the state occupation. -/
def regularizedOccupationCost (q : Baseline m) (β τ : ℝ) (ν : Distribution S)
    (μ : (x : S) → Distribution (m.Action x)) : ℝ :=
  let d := stationaryOccupation β ν μ
  tableCost m d + τ * ∑ x, rowMass d x * relativeEntropy (μ x) (q x)

private def stationaryRate (q : Baseline m) (τ : ℝ)
    (μ : (x : S) → Distribution (m.Action x)) (i : Cell m) : ℝ :=
  m.cost i.1 i.2 + τ * relativeEntropy (μ i.1) (q i.1)

private theorem normalized_cost_eq_cell_sum (q : Baseline m) (β τ : ℝ) (ν : Distribution S)
    (μ : (x : S) → Distribution (m.Action x)) :
    regularizedOccupationCost q β τ ν μ =
      ∑ i, stationaryOccupation β ν μ i * stationaryRate q τ μ i := by
  simp only [regularizedOccupationCost, tableCost, stationaryRate, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  simp only [rowMass, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

private theorem stationary_history_mean_eq_joint (q : Baseline m) (τ : ℝ)
    (μ : (x : S) → Distribution (m.Action x)) {start : S} (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) :
    historyMean (induced_strategy μ) (regularizedHistoryCost q τ (induced_strategy μ)) n h =
      (jointAfter (induced_strategy μ) n h).mean (stationaryRate q τ μ) := by
  induction n generalizing t x with
  | zero =>
      change regularizedMean (μ x) (q x) τ (m.cost x) =
        (mix (μ x) (fun a => Distribution.dirac (⟨x, a⟩ : Cell m))).mean (stationaryRate q τ μ)
      simp only [regularizedMean, mean_mix, Distribution.mean_dirac, stationaryRate]
      exact (mean_add_const (μ x) (τ * relativeEntropy (μ x) (q x)) (m.cost x)).symm
  | succ n ih =>
      change (μ x).mean (fun a => (m.transition x a).mean fun y =>
        historyMean (induced_strategy μ) (regularizedHistoryCost q τ (induced_strategy μ)) n
          (h.step a y)) =
        (mix (μ x) (fun a => mix (m.transition x a) fun y =>
          jointAfter (induced_strategy μ) n (h.step a y))).mean (stationaryRate q τ μ)
      simp only [mean_mix, ih]

theorem regularizedOccupationCost_eq_normalized [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 ≤ τ) (ν : Distribution S)
    (μ : (x : S) → Distribution (m.Action x)) :
    regularizedOccupationCost q β τ ν μ =
      (1 - β) * ν.mean (fun x => regularizedCost q β τ (induced_strategy μ : Strategy m x)) := by
  rw [normalized_cost_eq_cell_sum]
  change (∑ i, discountedTable β (jointLaw ν (fun _ => induced_strategy μ)) i *
    stationaryRate q τ μ i) = _
  rw [discountedTable_integrate _ _ hβ hβ']
  congr 1
  have hjoint (x : S) (n : ℕ) :
      (jointAfter (induced_strategy μ) n (History.start : History m x 0 x)).mean
        (stationaryRate q τ μ) =
      regularizedStageExpectation q τ (induced_strategy μ : Strategy m x) n :=
    (stationary_history_mean_eq_joint q τ μ n History.start).symm
  simp only [jointLaw, mean_mix, hjoint, regularizedCost]
  change (∑' n : ℕ, β ^ n * ∑ x, ν.weight x *
    regularizedStageExpectation q τ (induced_strategy μ : Strategy m x) n) =
    ∑ x, ν.weight x * ∑' n : ℕ, β ^ n *
      regularizedStageExpectation q τ (induced_strategy μ : Strategy m x) n
  simp only [Finset.mul_sum, mul_left_comm (β ^ _) _, ← tsum_mul_left]
  exact Summable.tsum_finsetSum fun x _ =>
    (regularizedCost_summable q hβ hβ' hτ (induced_strategy μ : Strategy m x)).mul_left (ν.weight x)

private theorem stationarySlack_eq_rowSum {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) (μ : (x : S) → Distribution (m.Action x)) (v : S → ℝ) :
    ∑ i, stationaryOccupation β ν μ i * slack m β v i =
      ∑ x, rowMass (stationaryOccupation β ν μ) x *
        ((μ x).mean (action_value m β v x) - v x) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [occupation_stationary_factor hβ hβ' ν μ x, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  change (μ x).mean (fun a => action_value m β v x a - v x) = _
  rw [(μ x).mean_sub _ (fun _ => v x), Distribution.mean_const]

private theorem stationary_row_nonneg {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) (μ : (x : S) → Distribution (m.Action x)) (x : S) :
    0 ≤ rowMass (stationaryOccupation β ν μ) x :=
  Finset.sum_nonneg fun a _ => (occupation_feasible hβ hβ' ν (fun _ => induced_strategy μ)).1 ⟨x, a⟩

/-- Math Workspace anchor: h-49456eedbf28ed4d

The performance gap uses the tested policy's own state occupation masses. -/
theorem regularized_gap_identity (q : Baseline m) {β τ : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hτ : 0 < τ) (ν : Distribution S) (μ : (x : S) → Distribution (m.Action x))
    {v : S → ℝ} (hv : softBellman m q β τ v = v) :
    regularizedOccupationCost q β τ ν μ - dualValue β ν v =
      τ * ∑ x, rowMass (stationaryOccupation β ν μ) x *
        relativeEntropy (μ x) (gibbs (q x) τ (action_value m β v x)) := by
  let d := stationaryOccupation β ν μ
  have hd : Feasible β ν d := occupation_feasible hβ hβ' ν (fun _ => induced_strategy μ)
  calc
    regularizedOccupationCost q β τ ν μ - dualValue β ν v =
        (tableCost m d - dualValue β ν v) + τ * ∑ x, rowMass d x * relativeEntropy (μ x) (q x) := by
      unfold regularizedOccupationCost
      change tableCost m d + τ * (∑ x, rowMass d x * relativeEntropy (μ x) (q x)) -
        dualValue β ν v = _
      ring
    _ = ∑ x, rowMass d x * (regularizedMean (μ x) (q x) τ (action_value m β v x) - v x) := by
      rw [gap_identity hd, stationarySlack_eq_rowSum hβ hβ' ν μ v, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      unfold regularizedMean
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have he : softValue (q x) τ (action_value m β v x) = v x := congrFun hv x
      rw [regularizedMean_eq_softValue_add _ _ hτ, he]
      change rowMass d x * (v x + τ * relativeEntropy (μ x)
        (gibbs (q x) τ (action_value m β v x)) - v x) = _
      ring

theorem regularized_gap_nonneg (q : Baseline m) {β τ : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hτ : 0 < τ) (ν : Distribution S) (μ : (x : S) → Distribution (m.Action x))
    {v : S → ℝ} (hv : softBellman m q β τ v = v) :
    dualValue β ν v ≤ regularizedOccupationCost q β τ ν μ := by
  rw [← sub_nonneg, regularized_gap_identity q hβ hβ' hτ ν μ hv]
  exact mul_nonneg hτ.le (Finset.sum_nonneg fun x _ =>
    mul_nonneg (stationary_row_nonneg hβ hβ' ν μ x) (relativeEntropy_nonneg _ _))

theorem regularized_gap_eq_zero_iff (q : Baseline m) {β τ : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hτ : 0 < τ) (ν : Distribution S) (μ : (x : S) → Distribution (m.Action x))
    {v : S → ℝ} (hv : softBellman m q β τ v = v) :
    regularizedOccupationCost q β τ ν μ = dualValue β ν v ↔
      ∀ x, 0 < rowMass (stationaryOccupation β ν μ) x → μ x = softRule m q β τ v x := by
  classical
  rw [← sub_eq_zero, regularized_gap_identity q hβ hβ' hτ ν μ hv,
    mul_eq_zero, or_iff_right hτ.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (stationary_row_nonneg hβ hβ' ν μ x) (relativeEntropy_nonneg _ _)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, relativeEntropy_eq_zero_iff, softRule]
  constructor
  · intro h x hx
    exact (h x).resolve_left hx.ne'
  · intro h x
    rcases (stationary_row_nonneg hβ hβ' ν μ x).eq_or_lt with hx | hx
    · exact Or.inl hx.symm
    · exact Or.inr (h x hx)

theorem regularized_gap_eq_zero_iff_full_support (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) (ν : Distribution S)
    (hν : ∀ x, 0 < ν.weight x) (μ : (x : S) → Distribution (m.Action x))
    {v : S → ℝ} (hv : softBellman m q β τ v = v) :
    regularizedOccupationCost q β τ ν μ = dualValue β ν v ↔ μ = softRule m q β τ v := by
  rw [regularized_gap_eq_zero_iff q hβ hβ' hτ ν μ hv]
  constructor
  · intro h
    funext x
    exact h x (rowMass_pos_of_initial_pos hβ hβ'
      (occupation_feasible hβ hβ' ν (fun _ => induced_strategy μ)) (hν x))
  · rintro rfl x _
    rfl

theorem softRule_regularizedOccupationCost (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) (ν : Distribution S)
    {v : S → ℝ} (hv : softBellman m q β τ v = v) :
    regularizedOccupationCost q β τ ν (softRule m q β τ v) = dualValue β ν v :=
  (regularized_gap_eq_zero_iff q hβ hβ' hτ ν _ hv).2 fun _ _ => rfl

end

end MathLibrary.StochasticControl.Discounted.EntropyRegularized
