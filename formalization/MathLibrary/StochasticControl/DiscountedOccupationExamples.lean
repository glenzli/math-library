import MathLibrary.StochasticControl.DiscountedOccupationDual

/-! The two-state discounted occupation and tie examples. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost.Kernel (induced_strategy)

namespace MathLibrary.StochasticControl.Discounted.Occupation.TwoState

noncomputable section

abbrev Action : Bool → Type
  | false => Bool
  | true => PUnit

/-- From the first state, action `false` stays and `true` moves to the absorbing state. -/
def model (b : ℝ) : Stage Bool where
  Action := Action
  actionFintype x := by cases x <;> infer_instance
  actionNonempty x := by cases x <;> infer_instance
  transition
    | false, a => Distribution.dirac a
    | true, _ => Distribution.dirac true
  cost
    | false, a => if a then 0 else 1
    | true, _ => b

def start : Distribution Bool := Distribution.dirac false

def value (b : ℝ) : Bool → ℝ
  | false => 2
  | true => 2 * b

def table (b stays moves absorbed : ℝ) : Table (model b)
  | ⟨false, false⟩ => stays
  | ⟨false, true⟩ => moves
  | ⟨true, _⟩ => absorbed

def rule (b : ℝ) (a : Bool) : (x : Bool) → (model b).Action x
  | false => a
  | true => PUnit.unit

private theorem row_start (b : ℝ) (d : Table (model b)) :
    rowMass d false = d ⟨false, false⟩ + d ⟨false, true⟩ := by
  change (∑ a : Bool, d ⟨false, a⟩) = _
  rw [Fintype.sum_bool, add_comm]

private theorem row_absorbing (b : ℝ) (d : Table (model b)) :
    rowMass d true = d ⟨true, PUnit.unit⟩ := by
  change (∑ a : PUnit, d ⟨true, a⟩) = _
  simp

private theorem incoming_eq (b : ℝ) (d : Table (model b)) (x : Bool) :
    incoming d x = if x then d ⟨false, true⟩ + d ⟨true, PUnit.unit⟩ else d ⟨false, false⟩ := by
  classical
  unfold incoming
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  change ((∑ a : PUnit, d ⟨true, a⟩ * (Distribution.dirac true).weight x) +
    ∑ a : Bool, d ⟨false, a⟩ * (Distribution.dirac a).weight x) = _
  cases x <;> simp [Distribution.dirac, add_comm]

theorem table_cost (b stays moves absorbed : ℝ) :
    tableCost (model b) (table b stays moves absorbed) = stays + absorbed * b := by
  unfold tableCost
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  change ((∑ _ : PUnit, absorbed * b) + ∑ a : Bool,
    table b stays moves absorbed ⟨false, a⟩ * (if a then 0 else 1)) = _
  simp [table, add_comm]

theorem slack_stay (b : ℝ) : slack (model b) (1 / 2) (value b) ⟨false, false⟩ = 0 := by
  rw [slack, action_value_eq]
  change 1 + (1 / 2) * (Distribution.dirac false).mean (value b) - 2 = 0
  norm_num [value]

theorem slack_move (b : ℝ) : slack (model b) (1 / 2) (value b) ⟨false, true⟩ = b - 2 := by
  rw [slack, action_value_eq]
  change 0 + (1 / 2) * (Distribution.dirac true).mean (value b) - 2 = _
  simp only [Distribution.mean_dirac, value]
  ring

theorem slack_absorbing (b : ℝ) (a : PUnit) :
    slack (model b) (1 / 2) (value b) ⟨true, a⟩ = 0 := by
  rw [slack, action_value_eq]
  change b + (1 / 2) * (Distribution.dirac true).mean (value b) - 2 * b = 0
  simp only [Distribution.mean_dirac, value]
  ring

private theorem table_feasible (b stays moves absorbed : ℝ)
    (hs : 0 ≤ stays) (hm : 0 ≤ moves) (ha : 0 ≤ absorbed)
    (hstart : stays + moves = 1 / 2 + (1 / 2) * stays)
    (hend : absorbed = (1 / 2) * (moves + absorbed)) :
    Feasible (1 / 2) start (table b stays moves absorbed) := by
  classical
  constructor
  · rintro ⟨x, a⟩
    cases x
    · change Bool at a
      cases a <;> assumption
    · exact ha
  · intro x
    cases x
    · simp [row_start, incoming_eq, start, Distribution.dirac, table]
      linarith only [hstart]
    · simpa [row_absorbing, incoming_eq, start, Distribution.dirac, table] using hend

private theorem rule_factor (b : ℝ) (choose : Bool) (stays moves absorbed : ℝ)
    (hstay : choose = true → stays = 0) (hmove : choose = false → moves = 0)
    (x : Bool) (a : (model b).Action x) :
    table b stays moves absorbed ⟨x, a⟩ = rowMass (table b stays moves absorbed) x *
      (Distribution.dirac (rule b choose x)).weight a := by
  classical
  cases x
  · change Bool at a
    cases choose <;> cases a <;>
      simp [table, row_start, rule, Distribution.dirac, hstay, hmove]
  · cases a
    simp [table, row_absorbing, rule, Distribution.dirac]

theorem always_stay_occupation (b : ℝ) :
    occupation (1 / 2) start (fun _ => Strategy.stationary (rule b false)) = table b 1 0 0 :=
  occupation_eq_of_rows (by norm_num) (by norm_num) start
    (table_feasible b 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun x => Distribution.dirac (rule b false x))
    (rule_factor b false 1 0 0 (by simp) (by simp))

theorem move_immediately_occupation (b : ℝ) :
    occupation (1 / 2) start (fun _ => Strategy.stationary (rule b true)) = table b 0 (1 / 2) (1 / 2) :=
  occupation_eq_of_rows (by norm_num) (by norm_num) start
    (table_feasible b 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun x => Distribution.dirac (rule b true x))
    (rule_factor b true 0 (1 / 2) (1 / 2) (by simp) (by simp))

/-- Math Workspace anchor: h-98579a5600bba4f1

The two actual occupations have the stated costs, and their gaps are zero and one half. -/
theorem stay_and_move_certificates :
    let stay := occupation (1 / 2) start (fun _ => Strategy.stationary (rule 3 false))
    let move := occupation (1 / 2) start (fun _ => Strategy.stationary (rule 3 true))
    DualFeasible (model 3) (1 / 2) (value 3) ∧
      dualValue (1 / 2) start (value 3) = 1 ∧
      tableCost (model 3) stay = 1 ∧ tableCost (model 3) move = 3 / 2 ∧
      tableCost (model 3) move - dualValue (1 / 2) start (value 3) =
        move ⟨false, true⟩ * slack (model 3) (1 / 2) (value 3) ⟨false, true⟩ := by
  have hfeas : DualFeasible (model 3) (1 / 2) (value 3) := by
    rintro ⟨x, a⟩
    cases x
    · change Bool at a
      cases a <;> norm_num [slack_stay, slack_move]
    · exact (slack_absorbing 3 a).ge
  refine ⟨hfeas, ?_, ?_, ?_, ?_⟩
  · norm_num [dualValue, start, value]
  · rw [always_stay_occupation, table_cost]
    norm_num
  · rw [move_immediately_occupation, table_cost]
    norm_num
  · rw [move_immediately_occupation, table_cost, slack_move]
    norm_num [dualValue, start, value, table]

theorem tie_all_slacks (i : Cell (model 2)) : slack (model 2) (1 / 2) (value 2) i = 0 := by
  obtain ⟨x, a⟩ := i
  cases x
  · change Bool at a
    cases a <;> norm_num [slack_stay, slack_move]
  · exact slack_absorbing 2 a

/-- Math Workspace anchor: h-56d5bfa9d5ecd6c5

Every stationary mixture in the changed model attains the common feasible dual bound. -/
theorem tie_all_stationary_optimal (μ : (x : Bool) → Distribution ((model 2).Action x)) :
    let d := occupation (1 / 2) start (fun _ => induced_strategy μ)
    tableCost (model 2) d = 1 ∧
      IsLeast (tableCost (model 2) '' {d | Feasible (1 / 2) start d}) 1 := by
  dsimp only
  have hd := occupation_feasible (β := 1 / 2) (by norm_num) (by norm_num) start
    (fun _ => induced_strategy μ)
  have hv : DualFeasible (model 2) (1 / 2) (value 2) := fun i => (tie_all_slacks i).ge
  have hz := (gap_eq_zero_iff hd hv).2 fun i _ => tie_all_slacks i
  have he : dualValue (1 / 2) start (value 2) = 1 := by norm_num [dualValue, start, value]
  rw [he] at hz
  refine ⟨hz, ?_⟩
  simpa only [hz] using (zero_gap_optimal hd hv (hz.trans he.symm)).1

end

end MathLibrary.StochasticControl.Discounted.Occupation.TwoState
