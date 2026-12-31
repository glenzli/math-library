import MathLibrary.StochasticControl.BlackwellAverage
import MathLibrary.StochasticControl.MultichainDiscount
import Mathlib.Tactic.DeriveFintype

/-! A single initial decision, followed by deterministic transitions, from Chapter 10. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.Discounted.BlackwellExamples

open AverageCost

noncomputable section

inductive OpeningState where
  | start
  | follow
  | terminal
  deriving DecidableEq, Fintype, Inhabited

open OpeningState

private def openingAction : OpeningState → Type
  | start => Bool
  | follow => PUnit
  | terminal => PUnit

/-- Math Workspace anchor: h-756eedd16df9355c

Only the opening state offers a choice; the later states have one action. -/
def openingModel (immediate later : ℝ) (recurring : Bool) : Stage OpeningState where
  Action := openingAction
  actionFintype x := by cases x <;> unfold openingAction <;> infer_instance
  actionNonempty x := by cases x <;> unfold openingAction <;> infer_instance
  transition
    | start, d => Distribution.dirac (if (show Bool from d) then follow else terminal)
    | follow, _ => Distribution.dirac (if recurring then follow else terminal)
    | terminal, _ => Distribution.dirac terminal
  cost
    | start, d => if (show Bool from d) then 0 else immediate
    | follow, _ => later
    | terminal, _ => 0

def openingTable (immediate later : ℝ) (recurring : Bool) (d : Bool) :
    (x : OpeningState) → (openingModel immediate later recurring).Action x
  | start => d
  | follow => PUnit.unit
  | terminal => PUnit.unit

private theorem opening_stationary_table_eq {immediate later : ℝ} {recurring : Bool}
    (d : (x : OpeningState) → (openingModel immediate later recurring).Action x) :
    d = openingTable immediate later recurring (d start) := by
  funext x
  cases x
  · rfl
  · exact Subsingleton.elim (α := PUnit) _ _
  · exact Subsingleton.elim (α := PUnit) _ _

def openingKernel (immediate later : ℝ) (recurring d : Bool) : Kernel OpeningState :=
  fun x => (openingModel immediate later recurring).transition x (openingTable immediate later recurring d x)

def openingCost (immediate later : ℝ) (recurring d : Bool) : OpeningState → ℝ :=
  fun x => (openingModel immediate later recurring).cost x (openingTable immediate later recurring d x)

private theorem opening_expect_start (immediate later : ℝ) (recurring d : Bool) (f : OpeningState → ℝ) :
    (openingKernel immediate later recurring d).expect f start = f (if d then follow else terminal) :=
  Distribution.mean_dirac _ _

private theorem opening_expect_follow (immediate later : ℝ) (recurring d : Bool) (f : OpeningState → ℝ) :
    (openingKernel immediate later recurring d).expect f follow = f (if recurring then follow else terminal) :=
  Distribution.mean_dirac _ _

private theorem opening_expect_terminal (immediate later : ℝ) (recurring d : Bool) (f : OpeningState → ℝ) :
    (openingKernel immediate later recurring d).expect f terminal = f terminal :=
  Distribution.mean_dirac _ _

private theorem opening_table_discounted_cost (immediate later : ℝ) (recurring d : Bool)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : OpeningState) :
    infinite_cost β (Strategy.stationary (openingTable immediate later recurring d) :
      Strategy (openingModel immediate later recurring) s) =
      discounted_cost (openingKernel immediate later recurring d)
        (openingCost immediate later recurring d) β s := by
  let w (x : OpeningState) := infinite_cost β (Strategy.stationary (openingTable immediate later recurring d) :
    Strategy (openingModel immediate later recurring) x)
  have hw := stationary_cost_fixed (openingModel immediate later recurring) hβ₀ hβ₁
    (openingTable immediate later recurring d)
  apply congrFun (eq_discounted_cost_of_equation _ _ hβ₀ hβ₁ (w := w) ?_) s
  intro x
  simpa only [stationary_operator, action_value_eq, openingKernel, openingCost, Kernel.expect] using congrFun hw x

private theorem opening_discounted_values (immediate later : ℝ) (recurring d : Bool)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    (fun s => infinite_cost β (Strategy.stationary (openingTable immediate later recurring d) :
      Strategy (openingModel immediate later recurring) s)) = fun s => match s with
        | start => if d then β * (if recurring then later / (1 - β) else later) else immediate
        | follow => if recurring then later / (1 - β) else later
        | terminal => 0 := by
  let w : OpeningState → ℝ
    | start => if d then β * (if recurring then later / (1 - β) else later) else immediate
    | follow => if recurring then later / (1 - β) else later
    | terminal => 0
  have hcost := funext (opening_table_discounted_cost immediate later recurring d hβ₀ hβ₁)
  rw [hcost]
  have hδ : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  change discounted_cost _ _ β = w
  symm
  apply eq_discounted_cost_of_equation _ _ hβ₀ hβ₁ (w := w)
  intro x
  cases x
  · rw [opening_expect_start]
    cases d <;> simp [openingCost, openingModel, openingTable, w]
  · rw [opening_expect_follow]
    cases recurring <;> simp [openingCost, openingModel, openingTable, w]
    field_simp [hδ]
    ring
  · rw [opening_expect_terminal]
    simp [openingCost, openingModel, openingTable, w]

theorem opening_discounted_value (immediate later : ℝ) (recurring d : Bool)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    infinite_cost β (Strategy.stationary (openingTable immediate later recurring d) :
      Strategy (openingModel immediate later recurring) start) =
      if d then β * (if recurring then later / (1 - β) else later) else immediate :=
  congrFun (opening_discounted_values immediate later recurring d hβ₀ hβ₁) start

private def openingGain (later : ℝ) (recurring d : Bool) : OpeningState → ℝ
  | start => if recurring && d then later else 0
  | follow => if recurring then later else 0
  | terminal => 0

private def openingBias (immediate later : ℝ) (recurring d : Bool) : OpeningState → ℝ
  | start => if d then (if recurring then -later else later) else immediate
  | follow => if recurring then 0 else later
  | terminal => 0

private theorem projection_of_absorbing {S : Type*} [Fintype S] [Nonempty S]
    {P : Kernel S} {x : S} (hx : P x = Distribution.dirac x) (f : S → ℝ) :
    P.recurrentProjection f x = f x := by
  have he (g : S → ℝ) : P.expect g x = g x := by
    rw [Kernel.expect, hx, Distribution.mean_dirac]
  have hp (n : ℕ) : (P.power n).expect f x = f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [P.power_succ_expect, he, ih]
  have hsum (N : ℕ) : P.ledger f N x = N * f x := by
    simp [Kernel.ledger, hp, nsmul_eq_mul]
  have h : (fun N : ℕ => P.ledger f N x / N) =ᶠ[atTop] fun _ => f x := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [hsum, mul_comm]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))
  exact tendsto_nhds_unique (P.multichain_expected_average f x)
    (tendsto_const_nhds.congr' h.symm)

private theorem opening_projection (immediate later : ℝ) (recurring d : Bool) (f : OpeningState → ℝ) :
    (openingKernel immediate later recurring d).recurrentProjection f =
      fun x => match x with
        | start => if recurring && d then f follow else f terminal
        | follow => if recurring then f follow else f terminal
        | terminal => f terminal := by
  let P := openingKernel immediate later recurring d
  have hT : P.recurrentProjection f terminal = f terminal :=
    projection_of_absorbing (P := P) (x := terminal) rfl f
  have hF : P.recurrentProjection f follow = if recurring then f follow else f terminal := by
    cases recurring
    · exact (congrFun (P.expect_recurrentProjection f) follow).symm.trans
        ((opening_expect_follow immediate later false d _).trans hT)
    · exact projection_of_absorbing (P := openingKernel immediate later true d) (x := follow) rfl f
  have hS := (congrFun (P.expect_recurrentProjection f) start).symm.trans
    (opening_expect_start immediate later recurring d _)
  funext s
  cases s
  · change P.recurrentProjection f start = _
    cases d <;> cases recurring <;> simp_all
  · exact hF
  · exact hT

private theorem opening_gain_poisson (immediate later : ℝ) (recurring d : Bool) :
    let P := openingKernel immediate later recurring d
    let c := openingCost immediate later recurring d
    let h := openingBias immediate later recurring d
    P.recurrentProjection c = openingGain later recurring d ∧
      h - P.expect h = c - P.recurrentProjection c ∧ P.recurrentProjection h = 0 := by
  dsimp only
  have hg : (openingKernel immediate later recurring d).recurrentProjection
      (openingCost immediate later recurring d) = openingGain later recurring d := by
    rw [opening_projection]
    funext x
    cases x <;> cases recurring <;> cases d <;> rfl
  refine ⟨hg, ?_, ?_⟩
  · rw [hg]
    funext x
    simp only [Pi.sub_apply]
    cases x
    · rw [opening_expect_start]
      cases recurring <;> cases d <;> simp [openingBias, openingCost, openingGain, openingModel, openingTable]
    · rw [opening_expect_follow]
      cases recurring <;> simp [openingBias, openingCost, openingGain, openingModel, openingTable]
    · rw [opening_expect_terminal]
      simp [openingBias, openingCost, openingGain, openingModel, openingTable]
  · rw [opening_projection]
    funext x
    cases x <;> cases recurring <;> cases d <;> rfl

/-- Math Workspace anchor: h-756eedd16df9355c

Both policies have the same gain and bias and the prescribed distinct discounted values. -/
theorem delayed_payment_values (d : Bool) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    let P := openingKernel 1 1 false d
    let c := openingCost 1 1 false d
    ∃! h : OpeningState → ℝ, h - P.expect h = c - P.recurrentProjection c ∧
      P.recurrentProjection h = 0 ∧ h start = 1 ∧ P.recurrentProjection c start = 0 ∧
      infinite_cost β (Strategy.stationary (openingTable 1 1 false d) :
        Strategy (openingModel 1 1 false) start) = if d then β else 1 := by
  let P := openingKernel 1 1 false d
  let c := openingCost 1 1 false d
  let h := openingBias 1 1 false d
  obtain ⟨hg, hh, hproj⟩ := opening_gain_poisson 1 1 false d
  have hb : h start = 1 := by cases d <;> rfl
  have hval := opening_discounted_value 1 1 false d hβ₀ hβ₁
  refine ⟨h, ⟨hh, hproj, hb, ?_, ?_⟩, ?_⟩
  · exact congrFun hg start
  · simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using hval
  · intro f hf
    obtain ⟨w, _, huniq⟩ := P.multichain_poisson c
    exact (huniq f ⟨hf.1, hf.2.1⟩).trans (huniq h ⟨hh, hproj⟩).symm

private theorem opening_best_of_table_comparison
    (immediate later : ℝ) (recurring d : Bool) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (s : OpeningState)
    (hle : ∀ e : Bool,
      infinite_cost β (Strategy.stationary (openingTable immediate later recurring d) :
        Strategy (openingModel immediate later recurring) s) ≤
      infinite_cost β (Strategy.stationary (openingTable immediate later recurring e) :
        Strategy (openingModel immediate later recurring) s))
    (π : Strategy (openingModel immediate later recurring) s) :
    infinite_cost β (Strategy.stationary (openingTable immediate later recurring d) :
      Strategy (openingModel immediate later recurring) s) ≤ infinite_cost β π := by
  let m := openingModel immediate later recurring
  obtain ⟨v, hv, _⟩ := bellman_fixed_point m hβ₀ hβ₁
  obtain ⟨⟨e, he⟩, hbest, heq⟩ := stationary_optimality m hβ₀ hβ₁ hv
  have h := hle (e start)
  rw [← opening_stationary_table_eq e, heq e he s] at h
  exact h.trans ((hbest s).2 ⟨π, rfl⟩)

/-- Math Workspace anchor: h-756eedd16df9355c

Delayed payment minimizes the actual discounted value among all strategies. -/
theorem delayed_payment_optimal {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : Strategy (openingModel 1 1 false) start) :
    infinite_cost β (Strategy.stationary (openingTable 1 1 false true) :
      Strategy (openingModel 1 1 false) start) ≤ infinite_cost β π := by
  apply opening_best_of_table_comparison 1 1 false true hβ₀ hβ₁ start _ π
  intro e
  rw [opening_discounted_value 1 1 false true hβ₀ hβ₁, opening_discounted_value 1 1 false e hβ₀ hβ₁]
  cases e <;> simp [hβ₁.le]

/-- Math Workspace anchor: h-147016f8ae56f04b

Delaying the same payment strictly lowers its discounted cost. -/
theorem delayed_payment_strictly_cheaper {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    infinite_cost β (Strategy.stationary (openingTable 1 1 false true) :
      Strategy (openingModel 1 1 false) start) <
    infinite_cost β (Strategy.stationary (openingTable 1 1 false false) :
      Strategy (openingModel 1 1 false) start) := by
  rw [opening_discounted_value 1 1 false true hβ₀ hβ₁,
    opening_discounted_value 1 1 false false hβ₀ hβ₁]
  simpa using hβ₁

/-- Math Workspace anchor: h-659b3be3f3f25323

The gain and normalized bias are zero and five, or one and minus one. -/
theorem perpetual_payment_gain_bias (d : Bool) :
    let P := openingKernel 5 1 true d
    let c := openingCost 5 1 true d
    ∃! h : OpeningState → ℝ, h - P.expect h = c - P.recurrentProjection c ∧
      P.recurrentProjection h = 0 ∧ h start = (if d then -1 else 5) ∧
      P.recurrentProjection c start = if d then 1 else 0 := by
  let P := openingKernel 5 1 true d
  let c := openingCost 5 1 true d
  let h := openingBias 5 1 true d
  obtain ⟨hg, hh, hproj⟩ := opening_gain_poisson 5 1 true d
  refine ⟨h, ⟨hh, hproj, ?_, ?_⟩, ?_⟩
  · cases d <;> rfl
  · simpa [openingGain] using congrFun hg start
  · intro f hf
    obtain ⟨w, _, huniq⟩ := P.multichain_poisson c
    exact (huniq f ⟨hf.1, hf.2.1⟩).trans (huniq h ⟨hh, hproj⟩).symm

/-- Math Workspace anchor: h-659b3be3f3f25323

The immediate charge is no more expensive exactly at or above five sixths. -/
theorem perpetual_payment_cutoff {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    infinite_cost β (Strategy.stationary (openingTable 5 1 true false) :
      Strategy (openingModel 5 1 true) start) ≤
        infinite_cost β (Strategy.stationary (openingTable 5 1 true true) :
          Strategy (openingModel 5 1 true) start) ↔ (5 / 6 : ℝ) ≤ β := by
  rw [opening_discounted_value 5 1 true false hβ₀ hβ₁, opening_discounted_value 5 1 true true hβ₀ hβ₁]
  change (5 : ℝ) ≤ β * (1 / (1 - β)) ↔ (5 / 6 : ℝ) ≤ β
  rw [mul_one_div, le_div_iff₀ (sub_pos.mpr hβ₁)]
  constructor <;> intro h <;> linarith only [h]

/-- Math Workspace anchor: h-659b3be3f3f25323

The two policies have actual costs five and beta divided by one minus beta. -/
theorem perpetual_payment_values {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    (infinite_cost β (Strategy.stationary (openingTable 5 1 true false) :
      Strategy (openingModel 5 1 true) start) = 5) ∧
    (infinite_cost β (Strategy.stationary (openingTable 5 1 true true) :
      Strategy (openingModel 5 1 true) start) = β / (1 - β)) := by
  rw [opening_discounted_value 5 1 true false hβ₀ hβ₁, opening_discounted_value 5 1 true true hβ₀ hβ₁]
  exact ⟨rfl, mul_one_div _ _⟩

/-- Math Workspace anchor: h-659b3be3f3f25323

At or above the cutoff the immediate charge is optimal from every state. -/
theorem perpetual_payment_immediate_optimal {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hcut : (5 / 6 : ℝ) ≤ β) (s : OpeningState) (π : Strategy (openingModel 5 1 true) s) :
    infinite_cost β (Strategy.stationary (openingTable 5 1 true false) :
      Strategy (openingModel 5 1 true) s) ≤ infinite_cost β π := by
  apply opening_best_of_table_comparison 5 1 true false hβ₀ hβ₁ s _ π
  intro e
  cases s
  · cases e
    · exact le_rfl
    · exact (perpetual_payment_cutoff hβ₀ hβ₁).2 hcut
  · rw [congrFun (opening_discounted_values 5 1 true false hβ₀ hβ₁) follow,
      congrFun (opening_discounted_values 5 1 true e hβ₀ hβ₁) follow]
  · rw [congrFun (opening_discounted_values 5 1 true false hβ₀ hβ₁) terminal,
      congrFun (opening_discounted_values 5 1 true e hβ₀ hβ₁) terminal]

/-- Math Workspace anchor: h-659b3be3f3f25323

At or below the cutoff the delayed stream is optimal from the opening state. -/
theorem perpetual_payment_deferred_optimal {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hcut : β ≤ (5 / 6 : ℝ)) (π : Strategy (openingModel 5 1 true) start) :
    infinite_cost β (Strategy.stationary (openingTable 5 1 true true) :
      Strategy (openingModel 5 1 true) start) ≤ infinite_cost β π := by
  apply opening_best_of_table_comparison 5 1 true true hβ₀ hβ₁ start _ π
  intro e
  cases e
  · rw [opening_discounted_value 5 1 true true hβ₀ hβ₁, opening_discounted_value 5 1 true false hβ₀ hβ₁]
    change β * (1 / (1 - β)) ≤ 5
    rw [mul_one_div, div_le_iff₀ (sub_pos.mpr hβ₁)]
    linarith
  · exact le_rfl

/-- Math Workspace anchor: h-94eb92c5829e62b2

Two average-optimal policies are strictly ordered under every positive discount. -/
theorem average_optimal_need_not_be_blackwell :
    let m := openingModel 1 0 false
    let pay : Strategy m start := Strategy.stationary (openingTable 1 0 false false)
    let zero : Strategy m start := Strategy.stationary (openingTable 1 0 false true)
    IsLeast (Set.range fun π : Strategy m start => limsup (cesaroMean (expectedStepCost π)) atTop) 0 ∧
      Tendsto (cesaroMean (expectedStepCost pay)) atTop (𝓝 0) ∧
      Tendsto (cesaroMean (expectedStepCost zero)) atTop (𝓝 0) ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, infinite_cost β zero < infinite_cost β pay := by
  let m := openingModel 1 0 false
  have hmean (d : Bool) :
      Tendsto (cesaroMean (expectedStepCost (Strategy.stationary (openingTable 1 0 false d) :
        Strategy m start))) atTop (𝓝 0) := by
    have h := stationary_expected_average_tendsto (openingTable 1 0 false d) start
    change Tendsto _ atTop (𝓝 ((openingKernel 1 0 false d).recurrentProjection
      (openingCost 1 0 false d) start)) at h
    rw [opening_projection] at h
    exact h
  refine ⟨⟨⟨(Strategy.stationary (openingTable 1 0 false false) : Strategy m start),
    (hmean false).limsup_eq⟩, ?_⟩, hmean false, hmean true, ?_⟩
  · rintro _ ⟨π, rfl⟩
    have hp (n : ℕ) : 0 ≤ expectedStepCost π n := by
      apply Distribution.mean_nonneg
      rintro ⟨s, a⟩
      cases s with
      | start =>
        change 0 ≤ if (show Bool from a) then (0 : ℝ) else 1
        split <;> norm_num
      | follow => exact le_rfl
      | terminal => exact le_rfl
    have hm (n : ℕ) : 0 ≤ cesaroMean (expectedStepCost π) n :=
      div_nonneg (Finset.sum_nonneg fun i _ => hp i) (by positivity)
    exact le_limsup_of_frequently_le (Eventually.of_forall hm).frequently
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
        (abs_le.mp (cesaroMean_abs_le (expectedStepCost_abs_le π) n)).2))
  · intro β hβ
    rw [opening_discounted_value 1 0 false true hβ.1.le hβ.2,
      opening_discounted_value 1 0 false false hβ.1.le hβ.2]
    norm_num

end

end MathLibrary.StochasticControl.Discounted.BlackwellExamples
