import MathLibrary.StochasticControl.DiscountedOccupationDual

/-! The two-state discounted occupation and tie examples. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost (mix distribution_eq_of_weights)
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

private theorem dirac_mix {A B : Type*} [Fintype A] [Fintype B]
    (a : A) (p : A → Distribution B) : mix (Distribution.dirac a) p = p a := by
  apply distribution_eq_of_weights
  intro b
  exact Distribution.mean_dirac a (fun x => (p x).weight b)

private theorem jointAfter_zero_deterministic {s : Bool} {t : ℕ} {x : Bool}
    (π : Strategy (model 3) s) (h : History (model 3) s t x) (a : (model 3).Action x)
    (ha : π h = Distribution.dirac a) : jointAfter π 0 h = Distribution.dirac ⟨x, a⟩ := by
  change mix (π h) (fun b => Distribution.dirac (⟨x, b⟩ : Cell (model 3))) = _
  rw [ha, dirac_mix]

private theorem jointAfter_succ_deterministic {s : Bool} {t : ℕ} {x : Bool}
    (π : Strategy (model 3) s) (h : History (model 3) s t x) (a : (model 3).Action x)
    (y : Bool) (ha : π h = Distribution.dirac a)
    (hy : (model 3).transition x a = Distribution.dirac y) (n : ℕ) :
    jointAfter π (n + 1) h = jointAfter π n (h.step a y) := by
  simp only [jointAfter, ha, dirac_mix, hy]

/-- Stay in the first state at time zero and move on the next visit. -/
def delayMove (s : Bool) : Strategy (model 3) s := fun {t x} _ =>
  match x with
  | false => Distribution.dirac (match t with | 0 => false | _ + 1 => true)
  | true => Distribution.dirac PUnit.unit

private theorem delayMove_absorbed {s : Bool} {t : ℕ} (h : History (model 3) s t true) (n : ℕ) :
    jointAfter (delayMove s) n h = Distribution.dirac ⟨true, PUnit.unit⟩ := by
  induction n generalizing t with
  | zero => exact jointAfter_zero_deterministic (delayMove s) h PUnit.unit rfl
  | succ n ih =>
      rw [jointAfter_succ_deterministic (delayMove s) h PUnit.unit true rfl rfl]
      exact ih _

private theorem delayMove_start (n : ℕ) :
    jointLaw start delayMove n = jointAfter (delayMove false) n History.start := by
  simp only [jointLaw, start, dirac_mix]

theorem delayMove_time_zero :
    jointLaw start delayMove 0 = Distribution.dirac ⟨false, false⟩ := by
  rw [delayMove_start]
  exact jointAfter_zero_deterministic (delayMove false) History.start false rfl

theorem delayMove_time_one :
    jointLaw start delayMove 1 = Distribution.dirac ⟨false, true⟩ := by
  rw [delayMove_start,
    jointAfter_succ_deterministic (delayMove false) History.start false false rfl rfl]
  exact jointAfter_zero_deterministic (delayMove false) (History.start.step false false) true rfl

theorem delayMove_time_later (n : ℕ) :
    jointLaw start delayMove (n + 2) = Distribution.dirac ⟨true, PUnit.unit⟩ := by
  rw [delayMove_start,
    jointAfter_succ_deterministic (delayMove false) History.start false false rfl rfl,
    jointAfter_succ_deterministic (delayMove false) (History.start.step false false) true true rfl rfl]
  exact delayMove_absorbed _ n

theorem delayMove_occupation :
    occupation (1 / 2) start delayMove = table 3 (1 / 2) (1 / 4) (1 / 4) := by
  classical
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have htail : (fun n : ℕ => jointLaw start delayMove (n + 1 + 1)) =
      fun _ => Distribution.dirac ⟨true, PUnit.unit⟩ := funext delayMove_time_later
  funext i
  rw [occupation, discountedTable_step _ h0 h1, delayMove_time_zero,
    discountedTable_step _ h0 h1, delayMove_time_one, htail, discountedTable_const _ h0 h1]
  obtain ⟨x, a⟩ := i
  cases x
  · change Bool at a
    cases a <;> norm_num [Distribution.dirac, table] <;> simp
  · cases a
    norm_num [Distribution.dirac, table]

/-- At each visit to the first state, draw the same Bernoulli action independently. -/
def repeatCoin (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (x : Bool) → Distribution ((model 3).Action x)
  | false => Distribution.bernoulli q hq hq'
  | true => Distribution.dirac PUnit.unit

theorem repeatCoin_at_start (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (repeatCoin q hq hq' false).weight false = 1 - q ∧
      (repeatCoin q hq hq' false).weight true = q := ⟨rfl, rfl⟩

private theorem repeatCoin_occupation (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (stays moves absorbed : ℝ) (hd : Feasible (1 / 2) start (table 3 stays moves absorbed))
    (hs : stays = (stays + moves) * (1 - q)) (hm : moves = (stays + moves) * q) :
    occupation (1 / 2) start (fun _ => induced_strategy (repeatCoin q hq hq')) =
      table 3 stays moves absorbed := by
  classical
  apply occupation_eq_of_rows (by norm_num) (by norm_num) start hd (repeatCoin q hq hq')
  intro x a
  cases x
  · change Bool at a
    cases a
    · simpa only [table, row_start, (repeatCoin_at_start q hq hq').1] using hs
    · simpa only [table, row_start, (repeatCoin_at_start q hq hq').2] using hm
  · cases a
    simp [table, row_absorbing, repeatCoin, Distribution.dirac]

theorem delayMove_stationary_occupation :
    occupation (1 / 2) start (fun _ => induced_strategy (repeatCoin (1 / 3) (by norm_num)
      (by norm_num))) = table 3 (1 / 2) (1 / 4) (1 / 4) :=
  repeatCoin_occupation _ _ _ _ _ _
    (table_feasible 3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)

theorem delayMove_stationary_flow :
    let d := occupation (1 / 2) start (fun _ => induced_strategy (repeatCoin (1 / 3) (by norm_num)
      (by norm_num)))
    rowMass d false = 1 / 2 + (1 / 2) * (2 / 3) * rowMass d false ∧ rowMass d false = 3 / 4 := by
  classical
  let μ := repeatCoin (1 / 3) (by norm_num) (by norm_num)
  let d := occupation (1 / 2) start (fun _ => induced_strategy μ)
  have hf := (occupation_feasible (β := 1 / 2) (by norm_num) (by norm_num)
    start (fun _ => induced_strategy μ)).2 false
  change rowMass d false = (1 - 1 / 2) * start.weight false +
    (1 / 2) * incoming d false at hf
  have hi : incoming d false = d ⟨false, false⟩ := by rw [incoming_eq]; rfl
  have h0 : start.weight false = 1 := by simp [start, Distribution.dirac]
  have hμ : (μ false).weight false = 2 / 3 := by norm_num [μ, repeatCoin, Distribution.bernoulli]
  have hs : d ⟨false, false⟩ = rowMass d false * (2 / 3) := by
    rw [← hμ]
    exact occupation_stationary_factor (by norm_num) (by norm_num) start μ false false
  rw [hi, h0, hs] at hf
  change rowMass d false = 1 / 2 + (1 / 2) * (2 / 3) * rowMass d false ∧ rowMass d false = 3 / 4
  exact ⟨by linarith only [hf], by linarith only [hf]⟩

/-- Math Workspace anchor: h-abd4615146b50546

Staying once and then moving has the same occupation and normalized cost as its stationary rule. -/
theorem delayMove_costs :
    tableCost (model 3) (occupation (1 / 2) start delayMove) = 5 / 4 ∧
    tableCost (model 3) (occupation (1 / 2) start
      (fun _ => induced_strategy (repeatCoin (1 / 3) (by norm_num) (by norm_num)))) = 5 / 4 := by
  rw [delayMove_occupation, delayMove_stationary_occupation, table_cost]
  norm_num

/-- This coin is sampled once for the entire episode, with `true` selecting the moving rule. -/
def episodeCoin : Distribution Bool := Distribution.bernoulli (2 / 3) (by norm_num) (by norm_num)

def episodePolicy (b : Bool) (x : Bool) : Strategy (model 3) x := Strategy.stationary (rule 3 b)

/-- The joint law is mixed over the episode selector, using the same branch at every time. -/
def episodeJoint (n : ℕ) : Distribution (Cell (model 3)) :=
  mix episodeCoin fun b => jointLaw start (episodePolicy b) n

def episodeOccupation : Table (model 3) := discountedTable (1 / 2) episodeJoint

theorem episode_branch_occupations :
    occupation (1 / 2) start (episodePolicy false) = table 3 1 0 0 ∧
      occupation (1 / 2) start (episodePolicy true) = table 3 0 (1 / 2) (1 / 2) :=
  ⟨always_stay_occupation 3, move_immediately_occupation 3⟩

theorem episode_occupation :
    episodeOccupation = table 3 (1 / 3) (1 / 3) (1 / 3) := by
  funext i
  change discountedTable (1 / 2) (fun n =>
    mix episodeCoin (fun b => jointLaw start (episodePolicy b) n)) i = _
  rw [discountedTable_mix _ _ (by norm_num) (by norm_num)]
  change episodeCoin.mean (fun b => occupation (1 / 2) start (episodePolicy b) i) = _
  rw [episodeCoin, Distribution.mean_bernoulli, episode_branch_occupations.1,
    episode_branch_occupations.2]
  obtain ⟨x, a⟩ := i
  cases x
  · change Bool at a
    cases a <;> norm_num [table]
  · norm_num [table]

theorem episode_stationary_reproduction :
    occupation (1 / 2) start (fun _ => induced_strategy (repeatCoin (1 / 2) (by norm_num)
      (by norm_num))) = episodeOccupation := by
  rw [episode_occupation]
  exact repeatCoin_occupation _ _ _ _ _ _
    (table_feasible 3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)

/-- Joint mass of the selected rule and the state observed at the geometric time. -/
def episodeBranchStateMass (b x : Bool) : ℝ :=
  episodeCoin.weight b * rowMass (occupation (1 / 2) start (episodePolicy b)) x

theorem episodeBranchStateMass_at_observation (b x : Bool) :
    episodeBranchStateMass b x = ∑' n : ℕ, observationTime (1 / 2) n *
      (episodeCoin.weight b * rowMass (jointLaw start (episodePolicy b) n).weight x) := by
  rw [episodeBranchStateMass, occupation, discountedTable_rowMass _ (by norm_num) (by norm_num)]
  simp only [observationTime, ← tsum_mul_left]
  exact tsum_congr fun n => by ring

/-- Math Workspace anchor: h-f4511318e16689f9

The regime weights conditional on observing the first state at the geometric time are both one half. -/
theorem episode_branch_given_start :
    rowMass episodeOccupation false = 2 / 3 ∧
      episodeBranchStateMass false false = 1 / 3 ∧ episodeBranchStateMass true false = 1 / 3 ∧
      ∀ b, episodeBranchStateMass b false / rowMass episodeOccupation false = 1 / 2 := by
  have hr : rowMass episodeOccupation false = 2 / 3 := by
    rw [episode_occupation, row_start]
    norm_num [table]
  have hs : episodeBranchStateMass false false = 1 / 3 := by
    rw [episodeBranchStateMass, episode_branch_occupations.1, row_start]
    norm_num [table, episodeCoin, Distribution.bernoulli]
  have hm : episodeBranchStateMass true false = 1 / 3 := by
    rw [episodeBranchStateMass, episode_branch_occupations.2, row_start]
    norm_num [table, episodeCoin, Distribution.bernoulli]
  exact ⟨hr, hs, hm, fun b => by cases b <;> norm_num [hr, hs, hm]⟩

theorem episode_differs_from_repeated_selector :
    occupation (1 / 2) start (fun _ => induced_strategy (repeatCoin (2 / 3) (by norm_num)
      (by norm_num))) ≠ episodeOccupation := by
  let μ := repeatCoin (2 / 3) (by norm_num) (by norm_num)
  change occupation (1 / 2) start (fun _ => induced_strategy μ) ≠ episodeOccupation
  intro h
  have hf := occupation_stationary_factor (β := 1 / 2) (by norm_num) (by norm_num)
    start μ false true
  rw [h, episode_occupation, row_start] at hf
  norm_num [table, μ, repeatCoin, Distribution.bernoulli] at hf

end

end MathLibrary.StochasticControl.Discounted.Occupation.TwoState
