import MathLibrary.StochasticControl.FiniteChain
import Mathlib.Analysis.SpecificLimits.Basic

/-! Normalized discounted state-action occupations of finite history-dependent strategies. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost (atom mean_atom mix mean_mix mean_scale mean_finite_sum mean_add)
open MathLibrary.StochasticControl.AverageCost.Kernel (induced induced_strategy)

namespace MathLibrary.StochasticControl.Discounted.Occupation

universe u v

noncomputable section

variable {S : Type u} [Fintype S]

/-- A cell of a table uses an action available at its state. -/
abbrev Cell (m : Stage.{u, v} S) := Sigma m.Action

abbrev Table (m : Stage.{u, v} S) := Cell m → ℝ

variable {m : Stage.{u, v} S}

def rowMass (d : Table m) (x : S) : ℝ := ∑ a : m.Action x, d ⟨x, a⟩

def incoming (d : Table m) (x : S) : ℝ :=
  ∑ i : Cell m, d i * (m.transition i.1 i.2).weight x

private def taggedAction (x : S) (p : Distribution (m.Action x)) : Distribution (Cell m) :=
  mix p fun a => Distribution.dirac ⟨x, a⟩

/-- Sample the state and action after `n` further transitions from the given history. -/
def jointAfter {x : S} (π : Strategy m x) :
    (n : ℕ) → {t : ℕ} → {y : S} → History m x t y → Distribution (Cell m)
  | 0, _, y, h => taggedAction y (π h)
  | n + 1, _, y, h => mix (π h) fun a => mix (m.transition y a) fun z =>
      jointAfter π n (h.step a z)

private def terminalActionMean {x : S} (π : Strategy m x) (f : Cell m → ℝ) :
    (n : ℕ) → {t : ℕ} → {y : S} → History m x t y →
    Trajectory (List.replicate n m) y → ℝ
  | 0, _, y, h, _ => (π h).mean fun a => f ⟨y, a⟩
  | n + 1, _, _, h, path =>
      terminalActionMean π f n (h.step path.1 path.2.1) path.2.2

theorem jointAfter_mean_eq_history_expect {x : S} (π : Strategy m x) (n : ℕ)
    {t : ℕ} {y : S} (h : History m x t y) (f : Cell m → ℝ) :
    (jointAfter π n h).mean f = (π.tree n h).expect (terminalActionMean π f n h) := by
  induction n generalizing t y with
  | zero => simp [jointAfter, taggedAction, mean_mix, Strategy.tree, terminalActionMean]
  | succ n ih =>
      simp only [jointAfter, mean_mix, Strategy.tree]
      congr 1
      funext a
      congr 1
      funext z
      exact ih (h.step a z)

def jointLaw (ν : Distribution S) (π : (x : S) → Strategy m x) (n : ℕ) :
    Distribution (Cell m) := mix ν fun x => jointAfter (π x) n History.start

private theorem sum_state (d : Table m) (x : S) :
    ∑ i, d i * atom x i.1 = rowMass d x := by
  classical
  simp only [Fintype.sum_sigma, atom, mul_ite, mul_one, mul_zero, rowMass]
  calc
    (∑ y, ∑ a : m.Action y, if y = x then d ⟨y, a⟩ else 0) =
        ∑ y, if y = x then ∑ a : m.Action y, d ⟨y, a⟩ else 0 :=
      Finset.sum_congr rfl fun y _ => by by_cases h : y = x <;> simp [h]
    _ = ∑ a : m.Action x, d ⟨x, a⟩ := by simp

private theorem mean_state (p : Distribution (Cell m)) (x : S) :
    p.mean (fun i => atom x i.1) = rowMass p.weight x := sum_state p.weight x

private theorem jointAfter_state_succ {x : S} (π : Strategy m x) (n : ℕ)
    {t : ℕ} {y : S} (h : History m x t y) (f : S → ℝ) :
    (jointAfter π (n + 1) h).mean (fun i => f i.1) =
      (jointAfter π n h).mean (fun i => (m.transition i.1 i.2).mean f) := by
  induction n generalizing t y with
  | zero =>
      simp [jointAfter, taggedAction, mean_mix]
  | succ n ih =>
      change (mix (π h) (fun a => mix (m.transition y a) fun z =>
          jointAfter π (n + 1) (h.step a z))).mean (fun i => f i.1) =
        (mix (π h) (fun a => mix (m.transition y a) fun z =>
          jointAfter π n (h.step a z))).mean (fun i => (m.transition i.1 i.2).mean f)
      simp only [mean_mix, ih]

theorem jointLaw_initial (ν : Distribution S) (π : (x : S) → Strategy m x) (x : S) :
    rowMass (jointLaw ν π 0).weight x = ν.weight x := by
  rw [← mean_state]
  simp [jointLaw, jointAfter, taggedAction, mean_mix]

theorem jointLaw_flow (ν : Distribution S) (π : (x : S) → Strategy m x) (n : ℕ) (x : S) :
    rowMass (jointLaw ν π (n + 1)).weight x = incoming (jointLaw ν π n).weight x := by
  rw [← mean_state]
  change (jointLaw ν π (n + 1)).mean (fun i => atom x i.1) =
    (jointLaw ν π n).mean (fun i => (m.transition i.1 i.2).weight x)
  simp [jointLaw, mean_mix, jointAfter_state_succ]

private theorem weight_le_one {A : Type*} [Fintype A] (p : Distribution A) (a : A) :
    p.weight a ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun b _ => p.nonneg b) (Finset.mem_univ a)

private theorem summable_weight {A : Type*} [Fintype A] (p : ℕ → Distribution A) (a : A)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    Summable (fun n => β ^ n * (p n).weight a) :=
  (summable_geometric_of_lt_one hβ hβ').of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hβ n) ((p n).nonneg a))
    (fun n => mul_le_of_le_one_right (pow_nonneg hβ n) (weight_le_one (p n) a))

/-- The joint probability table at a randomly selected geometric observation time. -/
def discountedTable {A : Type*} [Fintype A] (β : ℝ) (p : ℕ → Distribution A) (a : A) : ℝ :=
  (1 - β) * ∑' n : ℕ, β ^ n * (p n).weight a

theorem discountedTable_step {A : Type*} [Fintype A] (p : ℕ → Distribution A)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (a : A) :
    discountedTable β p a = (1 - β) * (p 0).weight a +
      β * discountedTable β (fun n => p (n + 1)) a := by
  simp only [discountedTable]
  rw [(summable_weight p a hβ hβ').tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc, tsum_mul_left]
  ring

theorem discountedTable_const {A : Type*} [Fintype A] (p : Distribution A)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (a : A) :
    discountedTable β (fun _ => p) a = p.weight a := by
  simp only [discountedTable, tsum_mul_right, tsum_geometric_of_lt_one hβ hβ', ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr hβ'.ne'), one_mul]

/-- A probability mixture drawn before the process may be integrated after discounting. -/
theorem discountedTable_mix {A B : Type*} [Fintype A] [Fintype B]
    (p : Distribution B) (laws : B → ℕ → Distribution A) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (a : A) :
    discountedTable β (fun n => mix p (fun b => laws b n)) a =
      p.mean (fun b => discountedTable β (laws b) a) := by
  simp only [discountedTable, mean_scale]
  congr 1
  change (∑' n : ℕ, β ^ n * ∑ b, p.weight b * (laws b n).weight a) =
    ∑ b, p.weight b * ∑' n : ℕ, β ^ n * (laws b n).weight a
  simp only [Finset.mul_sum, mul_left_comm (β ^ _) _, ← tsum_mul_left]
  exact Summable.tsum_finsetSum fun b _ => (summable_weight (laws b) a hβ hβ').mul_left (p.weight b)

private theorem weighted_sum_summable {A : Type*} [Fintype A] (p : ℕ → Distribution A)
    (f : A → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    Summable (fun n => β ^ n * (p n).mean f) := by
  simp only [Distribution.mean, Finset.mul_sum, ← mul_assoc]
  exact ⟨_, hasSum_sum fun a _ => ((summable_weight p a hβ hβ').mul_right (f a)).hasSum⟩

theorem discountedTable_integrate {A : Type*} [Fintype A] (p : ℕ → Distribution A)
    (f : A → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    ∑ a, discountedTable β p a * f a = (1 - β) * ∑' n : ℕ, β ^ n * (p n).mean f := by
  simp only [discountedTable, mul_assoc, ← tsum_mul_right]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Distribution.mean, Finset.mul_sum, ← mul_assoc]
  symm
  exact Summable.tsum_finsetSum fun a _ => (summable_weight p a hβ hβ').mul_right (f a)

/-- Math Workspace anchor: h-3054d9a04b8dc575

The normalized discounted state-action occupation of a full-history strategy. -/
def occupation (β : ℝ) (ν : Distribution S) (π : (x : S) → Strategy m x) : Table m :=
  discountedTable β (jointLaw ν π)

theorem discountedTable_nonneg {A : Type*} [Fintype A] (p : ℕ → Distribution A) (a : A)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : 0 ≤ discountedTable β p a :=
  mul_nonneg (sub_nonneg.mpr hβ'.le)
    (tsum_nonneg fun n => mul_nonneg (pow_nonneg hβ n) ((p n).nonneg a))

theorem discountedTable_sum {A : Type*} [Fintype A] (p : ℕ → Distribution A)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : ∑ a, discountedTable β p a = 1 := by
  have h := discountedTable_integrate p (fun _ => 1) hβ hβ'
  simpa only [mul_one, Distribution.mean_const, tsum_geometric_of_lt_one hβ hβ',
    mul_inv_cancel₀ (sub_ne_zero.mpr hβ'.ne')] using h

/-- The probability of the independently selected observation time. -/
def observationTime (β : ℝ) (n : ℕ) : ℝ := (1 - β) * β ^ n

theorem observationTime_nonneg {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (n : ℕ) :
    0 ≤ observationTime β n := mul_nonneg (sub_nonneg.mpr hβ'.le) (pow_nonneg hβ n)

theorem observationTime_sum {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    ∑' n, observationTime β n = 1 := by
  simp only [observationTime, tsum_mul_left, tsum_geometric_of_lt_one hβ hβ',
    mul_inv_cancel₀ (sub_ne_zero.mpr hβ'.ne')]

theorem occupation_sum {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) (π : (x : S) → Strategy m x) :
    ∑ i, occupation β ν π i = 1 := discountedTable_sum (jointLaw ν π) hβ hβ'

theorem discountedTable_eq_observation {A : Type*} [Fintype A]
    (p : ℕ → Distribution A) (β : ℝ) (a : A) :
    discountedTable β p a = ∑' n, observationTime β n * (p n).weight a := by
  simp only [discountedTable, observationTime, mul_assoc, tsum_mul_left]

/-- Math Workspace anchor: h-5923fb151e8184d4

The nonnegative flow-balanced tables. -/
def Feasible (β : ℝ) (ν : Distribution S) (d : Table m) : Prop :=
  (∀ i, 0 ≤ d i) ∧ ∀ x, rowMass d x = (1 - β) * ν.weight x + β * incoming d x

theorem discountedTable_rowMass (p : ℕ → Distribution (Cell m))
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (x : S) :
    rowMass (discountedTable β p) x =
      (1 - β) * ∑' n : ℕ, β ^ n * rowMass (p n).weight x := by
  classical
  have h := discountedTable_integrate p (fun i => atom x i.1) hβ hβ'
  simpa only [sum_state, mean_state] using h

theorem occupation_feasible {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (ν : Distribution S)
    (π : (x : S) → Strategy m x) : Feasible β ν (occupation β ν π) := by
  refine ⟨fun i => discountedTable_nonneg (jointLaw ν π) i hβ hβ', fun x => ?_⟩
  rw [occupation, discountedTable_rowMass _ hβ hβ']
  have hs : Summable (fun n : ℕ => β ^ n * rowMass (jointLaw ν π n).weight x) := by
    simpa only [mean_state] using
      weighted_sum_summable (jointLaw ν π) (fun i => atom x i.1) hβ hβ'
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, jointLaw_initial, pow_succ, jointLaw_flow]
  have hin := discountedTable_integrate (jointLaw ν π)
    (fun i => (m.transition i.1 i.2).weight x) hβ hβ'
  rw [incoming, hin]
  simp only [incoming, Distribution.mean]
  rw [show (fun n : ℕ => β ^ n * β * ∑ i : Cell m,
      (jointLaw ν π n).weight i * (m.transition i.1 i.2).weight x) =
      (fun n => β * (β ^ n * ∑ i : Cell m,
        (jointLaw ν π n).weight i * (m.transition i.1 i.2).weight x)) by
    funext n; ring, tsum_mul_left]
  ring


variable (m) in
/-- The normalized cost of an occupation table. -/
def tableCost (d : Table m) : ℝ := ∑ i, d i * m.cost i.1 i.2


private theorem prefix_cost_eq_joint_sum {β : ℝ} {x : S} (π : Strategy m x) (N : ℕ)
    {t : ℕ} {y : S} (h : History m x t y) :
    prefix_value β π (fun _ => 0) N h =
      ∑ n ∈ Finset.range N, β ^ n * (jointAfter π n h).mean (fun i => m.cost i.1 i.2) := by
  induction N generalizing t y with
  | zero => simp [prefix_value]
  | succ N ih =>
      rw [prefix_value, Finset.sum_range_succ']
      simp only [ih, jointAfter, taggedAction, mean_mix, Distribution.mean_dirac,
        pow_zero, one_mul, pow_succ']
      simp only [Finset.mul_sum, mean_add, mean_finite_sum, mean_scale, mul_assoc, add_comm]

theorem infinite_cost_eq_joint_series [Nonempty S] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    {x : S} (π : Strategy m x) :
    infinite_cost β π =
      ∑' n : ℕ, β ^ n * (jointAfter π n History.start).mean (fun i => m.cost i.1 i.2) := by
  have hlim : Filter.Tendsto (truncated_cost β π) Filter.atTop (nhds (infinite_cost β π)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := truncated_cost_converges hβ hβ' π hε
    exact ⟨N, fun n hn => by simpa only [Real.dist_eq, abs_sub_comm] using hN n hn⟩
  have hs := (weighted_sum_summable (fun n => jointAfter π n History.start)
    (fun i => m.cost i.1 i.2) hβ hβ').hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique hlim
  have hprefix : truncated_cost β π = fun N =>
      ∑ n ∈ Finset.range N, β ^ n *
        (jointAfter π n History.start).mean (fun i => m.cost i.1 i.2) :=
    funext fun N => prefix_cost_eq_joint_sum π N History.start
  rw [hprefix]
  exact hs

/-- Normalization multiplies the actual expected infinite cost by the positive factor `1 - β`. -/
theorem tableCost_eq_normalized_cost [Nonempty S] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) (π : (x : S) → Strategy m x) :
    tableCost m (occupation β ν π) = (1 - β) * ν.mean (fun x => infinite_cost β (π x)) := by
  rw [tableCost, occupation, discountedTable_integrate _ _ hβ hβ']
  congr 1
  simp only [jointLaw, mean_mix, infinite_cost_eq_joint_series hβ hβ']
  change (∑' n : ℕ, β ^ n * ∑ x, ν.weight x *
    (jointAfter (π x) n History.start).mean (fun i => m.cost i.1 i.2)) =
    ∑ x, ν.weight x * ∑' n : ℕ, β ^ n *
      (jointAfter (π x) n History.start).mean (fun i => m.cost i.1 i.2)
  simp only [Finset.mul_sum, mul_left_comm (β ^ _) _, ← tsum_mul_left]
  exact Summable.tsum_finsetSum fun x _ =>
    (weighted_sum_summable (fun n => jointAfter (π x) n History.start)
      (fun i => m.cost i.1 i.2) hβ hβ').mul_left (ν.weight x)

theorem normalized_cost_order [Nonempty S] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) (π π' : (x : S) → Strategy m x) :
    tableCost m (occupation β ν π) ≤ tableCost m (occupation β ν π') ↔
      ν.mean (fun x => infinite_cost β (π x)) ≤ ν.mean (fun x => infinite_cost β (π' x)) := by
  simp only [tableCost_eq_normalized_cost hβ hβ']
  constructor
  · intro h
    by_contra! hlt
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt (sub_pos.mpr hβ'))
  · intro h
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hβ'.le)

/-- Row-normalization, allowing an arbitrary probability law at every zero row. -/
def normalizeRows (d : Table m) (hd : ∀ i, 0 ≤ d i)
    (fallback : (x : S) → Distribution (m.Action x)) (x : S) :
    Distribution (m.Action x) :=
  if h : 0 < rowMass d x then
    { weight := fun a => d ⟨x, a⟩ / rowMass d x
      nonneg := fun a => div_nonneg (hd ⟨x, a⟩) h.le
      sum_eq_one := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ h.ne' }
  else fallback x

theorem normalizeRows_of_pos {d : Table m} (hd : ∀ i, 0 ≤ d i)
    (fallback : (x : S) → Distribution (m.Action x)) {x : S} (hx : 0 < rowMass d x)
    (a : m.Action x) :
    (normalizeRows d hd fallback x).weight a = d ⟨x, a⟩ / rowMass d x := by
  simp [normalizeRows, hx]

theorem normalizeRows_of_zero {d : Table m} (hd : ∀ i, 0 ≤ d i)
    (fallback : (x : S) → Distribution (m.Action x)) {x : S} (hx : rowMass d x = 0) :
    normalizeRows d hd fallback x = fallback x := by
  simp [normalizeRows, hx]

theorem normalizeRows_factor {d : Table m} (hd : ∀ i, 0 ≤ d i)
    (fallback : (x : S) → Distribution (m.Action x)) (x : S) (a : m.Action x) :
    d ⟨x, a⟩ = rowMass d x * (normalizeRows d hd fallback x).weight a := by
  classical
  by_cases hx : 0 < rowMass d x
  · rw [normalizeRows_of_pos hd fallback hx]
    field_simp
  · have ha : d ⟨x, a⟩ ≤ rowMass d x :=
      Finset.single_le_sum (fun b _ => hd ⟨x, b⟩) (Finset.mem_univ a)
    have hz : rowMass d x = 0 := le_antisymm (le_of_not_gt hx) ((hd ⟨x, a⟩).trans ha)
    rw [hz, zero_mul]
    exact le_antisymm (ha.trans_eq hz) (hd ⟨x, a⟩)

private theorem mix_weight {A B : Type*} [Fintype A] [Fintype B]
    (p : Distribution A) (rows : A → Distribution B) (b : B) :
    (mix p rows).weight b = p.mean (fun a => (rows a).weight b) := rfl

private theorem mean_mul_const {A : Type*} [Fintype A] (p : Distribution A) (f : A → ℝ)
    (c : ℝ) : p.mean (fun a => f a * c) = p.mean f * c := by
  simp_rw [mul_comm _ c]
  exact mean_scale p c f

private theorem tagged_stationary_weight (μ : (y : S) → Distribution (m.Action y))
    (y x : S) (a : m.Action x) :
    (taggedAction y (μ y)).weight ⟨x, a⟩ = atom x y * (μ x).weight a := by
  classical
  by_cases h : y = x
  · subst y
    simp [taggedAction, mix_weight, Distribution.mean, Distribution.dirac, atom, mul_ite]
  · have hne (b : m.Action y) : (⟨x, a⟩ : Cell m) ≠ ⟨y, b⟩ :=
      fun eq => h (congrArg Sigma.fst eq).symm
    simp [taggedAction, mix_weight, Distribution.mean, Distribution.dirac, atom, h, hne]

private theorem jointAfter_stationary_factor (μ : (y : S) → Distribution (m.Action y))
    {start : S} (n : ℕ) {t : ℕ} {y : S} (h : History m start t y) (x : S) (a : m.Action x) :
    (jointAfter (induced_strategy μ) n h).weight ⟨x, a⟩ =
      (jointAfter (induced_strategy μ) n h).mean (fun i => atom x i.1) * (μ x).weight a := by
  induction n generalizing t y with
  | zero =>
      change (taggedAction y (μ y)).weight ⟨x, a⟩ =
        (taggedAction y (μ y)).mean (fun i => atom x i.1) * (μ x).weight a
      rw [tagged_stationary_weight]
      simp only [taggedAction, mean_mix, Distribution.mean_dirac, Distribution.mean_const]
  | succ n ih =>
      simp only [jointAfter, mix_weight, mean_mix, ih, mean_mul_const]

theorem jointLaw_stationary_factor (ν : Distribution S)
    (μ : (y : S) → Distribution (m.Action y)) (n : ℕ) (x : S) (a : m.Action x) :
    (jointLaw ν (fun _ => induced_strategy μ) n).weight ⟨x, a⟩ =
      rowMass (jointLaw ν (fun _ => induced_strategy μ) n).weight x * (μ x).weight a := by
  rw [← mean_state]
  simp only [jointLaw, mix_weight, mean_mix, jointAfter_stationary_factor, mean_mul_const]

theorem occupation_stationary_factor {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (ν : Distribution S)
    (μ : (y : S) → Distribution (m.Action y)) (x : S) (a : m.Action x) :
    occupation β ν (fun _ => induced_strategy μ) ⟨x, a⟩ =
      rowMass (occupation β ν (fun _ => induced_strategy μ)) x * (μ x).weight a := by
  simp only [occupation, discountedTable_rowMass _ hβ hβ', discountedTable,
    jointLaw_stationary_factor, ← mul_assoc]
  rw [mul_assoc, ← tsum_mul_right]

/-- Apply the transpose of a stochastic kernel to a signed mass vector. -/
def propagate (P : S → Distribution S) (w : S → ℝ) (x : S) : ℝ :=
  ∑ y, w y * (P y).weight x

theorem propagate_l1 (P : S → Distribution S) (w : S → ℝ) :
    ∑ x, |propagate P w x| ≤ ∑ y, |w y| := by
  classical
  calc
    (∑ x, |propagate P w x|) ≤ ∑ x, ∑ y, |w y * (P y).weight x| :=
      Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, |w y| := by
      rw [Finset.sum_comm]
      simp only [abs_mul, abs_of_nonneg ((P _).nonneg _), ← Finset.mul_sum,
        Distribution.sum_eq_one, mul_one]

private theorem flow_solution_unique (P : S → Distribution S) {β : ℝ} (hβ : 0 ≤ β)
    (hβ' : β < 1) (ν : Distribution S) {w w' : S → ℝ}
    (hw : ∀ x, w x = (1 - β) * ν.weight x + β * propagate P w x)
    (hw' : ∀ x, w' x = (1 - β) * ν.weight x + β * propagate P w' x) : w = w' := by
  classical
  have hdiff (x : S) : w x - w' x = β * propagate P (fun y => w y - w' y) x := by
    calc
      w x - w' x = β * (propagate P w x - propagate P w' x) := by
        nth_rw 1 [hw x, hw' x]
        ring
      _ = _ := by simp [propagate, sub_mul, Finset.sum_sub_distrib]
  have h : (∑ x, |w x - w' x|) ≤ β * ∑ x, |w x - w' x| := by
    calc
      (∑ x, |w x - w' x|) = β * ∑ x, |propagate P (fun y => w y - w' y) x| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ =>
          (congrArg abs (hdiff x)).trans (by rw [abs_mul, abs_of_nonneg hβ])
      _ ≤ _ := mul_le_mul_of_nonneg_left (propagate_l1 P _) hβ
  have hz : (∑ x, |w x - w' x|) = 0 := by
    by_contra! hn
    have hp : 0 < ∑ x, |w x - w' x| := lt_of_le_of_ne
      (Finset.sum_nonneg fun x _ => abs_nonneg (w x - w' x)) (Ne.symm hn)
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_left hp hβ')
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => abs_nonneg (w y - w' y))).mp hz x (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

private theorem incoming_eq_propagate (μ : (x : S) → Distribution (m.Action x))
    (d : Table m) (hd : ∀ x a, d ⟨x, a⟩ = rowMass d x * (μ x).weight a) (x : S) :
    incoming d x = propagate (induced m μ) (rowMass d) x := by
  simp only [incoming, Fintype.sum_sigma, hd, propagate, induced, mix_weight, Distribution.mean,
    Finset.mul_sum, mul_assoc]

/-- A feasible table with the action proportions of a stationary rule is its occupation. -/
theorem occupation_eq_of_rows {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (ν : Distribution S)
    {d : Table m} (hd : Feasible β ν d) (μ : (x : S) → Distribution (m.Action x))
    (hf : ∀ x a, d ⟨x, a⟩ = rowMass d x * (μ x).weight a) :
    occupation β ν (fun _ => induced_strategy μ) = d := by
  let d' := occupation β ν (fun _ => induced_strategy μ)
  have hf' (x : S) (a : m.Action x) := occupation_stationary_factor hβ hβ' ν μ x a
  have hd' := occupation_feasible hβ hβ' ν (fun _ => induced_strategy μ)
  have hrow : rowMass d' = rowMass d := by
    apply flow_solution_unique (induced m μ) hβ hβ' ν
    · intro x
      rw [← incoming_eq_propagate μ d' hf']
      exact hd'.2 x
    · intro x
      rw [← incoming_eq_propagate μ d hf]
      exact hd.2 x
  funext i
  rcases i with ⟨x, a⟩
  change d' ⟨x, a⟩ = d ⟨x, a⟩
  exact (hf' x a).trans
    ((congrArg (fun f : S → ℝ => f x * (μ x).weight a) hrow).trans (hf x a).symm)

/-- Math Workspace anchor: h-c446ca1e938dd9df

Every feasible table is realized by row-normalization and an arbitrary rule at zero rows. -/
theorem occupation_normalizeRows {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (ν : Distribution S)
    {d : Table m} (hd : Feasible β ν d) (fallback : (x : S) → Distribution (m.Action x)) :
    occupation β ν (fun _ => induced_strategy (normalizeRows d hd.1 fallback)) = d :=
  occupation_eq_of_rows hβ hβ' ν hd _ (normalizeRows_factor hd.1 fallback)

theorem feasible_iff_occupation {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (ν : Distribution S)
    (d : Table m) :
    Feasible β ν d ↔ ∃ π : (x : S) → Strategy m x, occupation β ν π = d := by
  classical
  constructor
  · intro hd
    let fallback (x : S) := Distribution.dirac (Classical.choice (m.actionNonempty x))
    exact ⟨fun _ => induced_strategy (normalizeRows d hd.1 fallback),
      occupation_normalizeRows hβ hβ' ν hd fallback⟩
  · rintro ⟨π, rfl⟩
    exact occupation_feasible hβ hβ' ν π

theorem stationary_reproduces {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (ν : Distribution S)
    (π : (x : S) → Strategy m x) (fallback : (x : S) → Distribution (m.Action x)) :
    ∃ μ : (x : S) → Distribution (m.Action x),
      occupation β ν (fun _ => induced_strategy μ) = occupation β ν π ∧
      tableCost m (occupation β ν (fun _ => induced_strategy μ)) =
        tableCost m (occupation β ν π) := by
  let hd := occupation_feasible hβ hβ' ν π
  let μ := normalizeRows (occupation β ν π) hd.1 fallback
  have he := occupation_normalizeRows hβ hβ' ν hd fallback
  exact ⟨μ, he, congrArg (tableCost m) he⟩

end

end MathLibrary.StochasticControl.Discounted.Occupation
