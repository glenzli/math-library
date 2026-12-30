import MathLibrary.StochasticControl.DiscountedBellman
import Mathlib.Data.Fintype.Sigma

/-! Discounted costs for all randomized history-dependent policies. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.Discounted

universe u v

noncomputable section

variable {State : Type u} [Fintype State]

/-- Histories record the actions and states that have already occurred. -/
inductive History (m : Stage.{u, v} State) (x : State) : ℕ → State → Type (max u v)
  | start : History m x 0 x
  | step {t : ℕ} {y : State} : History m x t y → m.Action y → (z : State) → History m x (t + 1) z

/-- A policy can use the entire finite history at any time. -/
abbrev Strategy (m : Stage.{u, v} State) (x : State) :=
  ∀ {t y}, History m x t y → Distribution (m.Action y)

abbrev HistoryValue (m : Stage.{u, v} State) (x : State) := ∀ {t y}, History m x t y → ℝ

variable {m : Stage.{u, v} State} {x : State}

def Strategy.stationary (μ : (y : State) → m.Action y) : Strategy m x :=
  fun {_ y} _ => Distribution.dirac (μ y)

def Strategy.tree (π : Strategy m x) :
    (N : ℕ) → {t : ℕ} → {y : State} → History m x t y → PolicyTree (List.replicate N m) y
  | 0, _, _, _ => PUnit.unit
  | N + 1, _, _, h => ⟨π h, fun a z => tree π N (h.step a z)⟩

def discounted_path_cost (β : ℝ) (g : HistoryValue m x) :
    (N : ℕ) → {t : ℕ} → {y : State} → History m x t y → Trajectory (List.replicate N m) y → ℝ
  | 0, _, _, h, _ => g h
  | N + 1, _, y, h, path => m.cost y path.1 + β *
      discounted_path_cost β g N (h.step path.1 path.2.1) path.2.2

/-- The prefix cost including the discounted value assigned to its final history. -/
def prefix_value (β : ℝ) (π : Strategy m x) (g : HistoryValue m x) :
    (N : ℕ) → {t : ℕ} → {y : State} → History m x t y → ℝ
  | 0, _, _, h => g h
  | N + 1, _, y, h => (π h).mean fun a => m.cost y a + β *
      (m.transition y a).mean fun z => prefix_value β π g N (h.step a z)

private theorem mean_scale {α : Type*} [Fintype α] (p : Distribution α) (r : ℝ) (f : α → ℝ) :
    p.mean (fun a => r * f a) = r * p.mean f := by
  rw [Distribution.mean, Distribution.mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem mean_add_const {α : Type*} [Fintype α] (p : Distribution α) (r : ℝ) (f : α → ℝ) :
    p.mean (fun a => f a + r) = p.mean f + r := by
  simp_rw [add_comm _ r]
  exact p.mean_const_add r f

private theorem expect_scale {steps : List (Stage.{u, v} State)} {y : State}
    (p : PolicyTree steps y) (r : ℝ) (f : Trajectory steps y → ℝ) :
    p.expect (fun path => r * f path) = r * p.expect f := by
  induction steps generalizing y with
  | nil => rfl
  | cons s steps ih => simp only [PolicyTree.expect, ih, mean_scale]

/-- The recursive prefix cost is the expectation under the finite history product law. -/
theorem prefix_eq_trajectory_expect (β : ℝ) (π : Strategy m x) (g : HistoryValue m x)
    (N : ℕ) {t : ℕ} {y : State} (h : History m x t y) :
    prefix_value β π g N h = (π.tree N h).expect (discounted_path_cost β g N h) := by
  induction N generalizing t y with
  | zero => rfl
  | succ N ih =>
      change (π h).mean (fun a => m.cost y a + β *
        (m.transition y a).mean (fun z => prefix_value β π g N (h.step a z))) =
        (π h).mean (fun a => (m.transition y a).mean fun z =>
          (π.tree N (h.step a z)).expect (fun path =>
            m.cost y a + β * discounted_path_cost β g N (h.step a z) path))
      simp only [ih, PolicyTree.expect_const_add, expect_scale, Distribution.mean_const_add,
        mean_scale]

/-- Keep the first `N` decisions of a record with `N + K` decisions. -/
def take_record (m : Stage.{u, v} State) : (N K : ℕ) → {y : State} →
    Trajectory (List.replicate (K + N) m) y → Trajectory (List.replicate N m) y
  | 0, _, _, _ => PUnit.unit
  | N + 1, K, _, path => ⟨path.1, path.2.1, take_record m N K path.2.2⟩

/-- Math Workspace anchor: h-ba06d2c046b386e0

The longer history law has the shorter law as its marginal. This holds for every test
function of the retained record. -/
theorem prefix_marginal (π : Strategy m x) (N K : ℕ) {t : ℕ} {y : State}
    (h : History m x t y) (f : Trajectory (List.replicate N m) y → ℝ) :
    (π.tree (K + N) h).expect (fun path => f (take_record m N K path)) = (π.tree N h).expect f := by
  induction N generalizing t y with
  | zero =>
      change (π.tree K h).expect (fun _ => f PUnit.unit) = f PUnit.unit
      exact (π.tree K h).expect_const _
  | succ N ih =>
      change (π h).mean (fun a => (m.transition y a).mean fun z =>
        (π.tree (K + N) (h.step a z)).expect (fun path => f ⟨a, z, take_record m N K path⟩)) =
        (π h).mean (fun a => (m.transition y a).mean fun z =>
          (π.tree N (h.step a z)).expect (fun path => f ⟨a, z, path⟩))
      apply congrArg (π h).mean
      funext a
      apply congrArg ((m.transition y a).mean)
      funext z
      exact ih (h.step a z) (fun path => f ⟨a, z, path⟩)

theorem prefix_compose (β : ℝ) (π : Strategy m x) (g : HistoryValue m x) (N K : ℕ)
    {t : ℕ} {y : State} (h : History m x t y) :
    prefix_value β π g (N + K) h =
      prefix_value β π (fun {_ _} h' => prefix_value β π g K h') N h := by
  induction N generalizing t y with
  | zero => simp [prefix_value]
  | succ N ih => simp only [Nat.succ_add, prefix_value, ih]

theorem prefix_mono {β : ℝ} (hβ : 0 ≤ β) (π : Strategy m x) {f g : HistoryValue m x}
    (hfg : ∀ {t y} (h : History m x t y), f h ≤ g h)
    (N : ℕ) {t : ℕ} {y : State} (h : History m x t y) :
    prefix_value β π f N h ≤ prefix_value β π g N h := by
  induction N generalizing t y with
  | zero => exact hfg h
  | succ N ih =>
      rw [prefix_value, prefix_value]
      exact mean_mono _ fun a => add_le_add_right
        (mul_le_mul_of_nonneg_left (mean_mono _ fun z => ih (h.step a z)) hβ) _

theorem prefix_add_const (β : ℝ) (π : Strategy m x) (g : HistoryValue m x) (r : ℝ)
    (N : ℕ) {t : ℕ} {y : State} (h : History m x t y) :
    prefix_value β π (fun {_ _} h' => g h' + r) N h = prefix_value β π g N h + β ^ N * r := by
  induction N generalizing t y with
  | zero => simp [prefix_value]
  | succ N ih =>
      simp only [prefix_value, ih, mean_add_const]
      rw [← mean_add_const]
      congr 1
      funext a
      rw [pow_succ]
      ring

theorem prefix_terminal_distance {β : ℝ} (hβ : 0 ≤ β) (π : Strategy m x) {f g : HistoryValue m x}
    {r : ℝ} (hfg : ∀ {t y} (h : History m x t y), |f h - g h| ≤ r)
    (N : ℕ) {t : ℕ} {y : State} (h : History m x t y) :
    |prefix_value β π f N h - prefix_value β π g N h| ≤ β ^ N * r := by
  have hlo (t : ℕ) (y : State) (q : History m x t y) : g q + -r ≤ f q := by
    linarith only [(abs_le.mp (hfg q)).1]
  have hhi (t : ℕ) (y : State) (q : History m x t y) : f q ≤ g q + r := by
    linarith only [(abs_le.mp (hfg q)).2]
  have hl := prefix_mono hβ π (fun q => hlo _ _ q) N h
  have hr := prefix_mono hβ π (fun q => hhi _ _ q) N h
  rw [prefix_add_const, mul_neg] at hl
  rw [prefix_add_const] at hr
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩

private theorem mean_abs_le {α : Type*} [Fintype α] (p : Distribution α) {f : α → ℝ}
    {r : ℝ} (hf : ∀ a, |f a| ≤ r) : |p.mean f| ≤ r := by
  apply abs_le.mpr
  exact ⟨by simpa only [Distribution.mean_const] using
      mean_mono p (f := fun _ => -r) (g := f) (fun a => (abs_le.mp (hf a)).1),
    by simpa only [Distribution.mean_const] using
      mean_mono p (f := f) (g := fun _ => r) (fun a => (abs_le.mp (hf a)).2)⟩

variable [Nonempty State]

/-- The maximum absolute running cost over all feasible state-action pairs. -/
def max_cost (m : Stage.{u, v} State) : ℝ :=
  let y := Classical.arbitrary State
  let a := Classical.arbitrary (m.Action y)
  Finset.univ.sup' ⟨⟨y, a⟩, Finset.mem_univ _⟩ (fun a : Σ y, m.Action y => |m.cost a.1 a.2|)

theorem abs_cost_le_max (m : Stage.{u, v} State) (y : State) (a : m.Action y) :
    |m.cost y a| ≤ max_cost m := by
  unfold max_cost
  exact Finset.le_sup' (fun p : Σ z, m.Action z => |m.cost p.1 p.2|) (Finset.mem_univ ⟨y, a⟩)

theorem max_cost_nonneg (m : Stage.{u, v} State) : 0 ≤ max_cost m := by
  let y := Classical.arbitrary State
  let a := Classical.arbitrary (m.Action y)
  exact (abs_nonneg _).trans (abs_cost_le_max m y a)

def tail_radius (m : Stage.{u, v} State) (β : ℝ) : ℝ := max_cost m / (1 - β)

private theorem tail_radius_nonneg {β : ℝ} (hβ' : β < 1) : 0 ≤ tail_radius m β :=
  div_nonneg (max_cost_nonneg m) (sub_nonneg.mpr hβ'.le)

private theorem prefix_bounded {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (π : Strategy m x)
    (N : ℕ) {t : ℕ} {y : State} (h : History m x t y) :
    |prefix_value β π (fun _ => 0) N h| ≤ tail_radius m β := by
  have hr := tail_radius_nonneg (m := m) hβ'
  have hR : tail_radius m β * (1 - β) = max_cost m :=
    div_mul_cancel₀ _ (sub_pos.mpr hβ').ne'
  induction N generalizing t y with
  | zero => simpa [prefix_value] using hr
  | succ N ih =>
      rw [prefix_value]
      apply mean_abs_le
      intro a
      have hcontinuation :
          |β * (m.transition y a).mean
            (fun z => prefix_value β π (fun _ => 0) N (h.step a z))| ≤ β * tail_radius m β := by
        rw [abs_mul, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (mean_abs_le _ fun z => ih (h.step a z)) hβ
      refine (abs_add_le _ _).trans ((add_le_add (abs_cost_le_max m y a) hcontinuation).trans ?_)
      nlinarith only [hR]

/-- The expected discounted running costs over the first `N` stages. -/
def truncated_cost (β : ℝ) (π : Strategy m x) (N : ℕ) : ℝ :=
  prefix_value β π (fun _ => 0) N History.start

/-- Math Workspace anchor: h-ba06d2c046b386e0

The finite-prefix tail bound applies to any two truncation lengths. -/
theorem truncated_cost_tail {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (π : Strategy m x)
    (N K : ℕ) : |truncated_cost β π (N + K) - truncated_cost β π N| ≤ β ^ N * tail_radius m β := by
  unfold truncated_cost
  rw [prefix_compose]
  exact prefix_terminal_distance hβ π (fun h => by
    simpa only [sub_zero] using prefix_bounded hβ hβ' π K h) N History.start

/-- The infinite cost is the supremum of lower endpoints of the truncation intervals. -/
def infinite_cost (β : ℝ) (π : Strategy m x) : ℝ :=
  sSup (Set.range fun N => truncated_cost β π N - β ^ N * tail_radius m β)

/-- Math Workspace anchor: h-ba06d2c046b386e0

The infinite expected cost has the same uniform bound against every finite truncation. -/
theorem infinite_cost_tail {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (π : Strategy m x)
    (N : ℕ) : |infinite_cost β π - truncated_cost β π N| ≤ β ^ N * tail_radius m β := by
  let endpoints := Set.range fun k => truncated_cost β π k - β ^ k * tail_radius m β
  have hnonneg (k : ℕ) : 0 ≤ β ^ k * tail_radius m β :=
    mul_nonneg (pow_nonneg hβ k) (tail_radius_nonneg hβ')
  have hupper (k : ℕ) :
      truncated_cost β π k - β ^ k * tail_radius m β ≤
        truncated_cost β π N + β ^ N * tail_radius m β := by
    rcases le_total N k with h | h
    · have hk := truncated_cost_tail hβ hβ' π N (k - N)
      rw [Nat.add_sub_of_le h] at hk
      linarith only [(abs_le.mp hk).2, hnonneg k]
    · have hk := truncated_cost_tail hβ hβ' π k (N - k)
      rw [Nat.add_sub_of_le h] at hk
      linarith only [(abs_le.mp hk).1, hnonneg N]
  have hub : truncated_cost β π N + β ^ N * tail_radius m β ∈ upperBounds endpoints := by
    rintro _ ⟨k, rfl⟩
    exact hupper k
  have hlo : truncated_cost β π N - β ^ N * tail_radius m β ≤ infinite_cost β π :=
    le_csSup ⟨_, hub⟩ (Set.mem_range_self N)
  have hhi : infinite_cost β π ≤ truncated_cost β π N + β ^ N * tail_radius m β :=
    csSup_le (Set.range_nonempty _) hub
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem geometric_small {β r ε : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hr : 0 ≤ r)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, β ^ n * r < ε := by
  rcases hr.eq_or_lt with h | h
  · exact ⟨0, fun n _ => by simpa [← h] using hε⟩
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε h) hβ'
    exact ⟨N, fun n hn => (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hβ hβ'.le hn) hr).trans_lt ((lt_div_iff₀ h).mp hN)⟩

theorem truncated_cost_converges {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (π : Strategy m x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |infinite_cost β π - truncated_cost β π n| < ε := by
  obtain ⟨N, hN⟩ := geometric_small hβ hβ' (tail_radius_nonneg (m := m) hβ') hε
  exact ⟨N, fun n hn => (infinite_cost_tail hβ hβ' π n).trans_lt (hN n hn)⟩

theorem le_of_geometric_error {a b β r : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, a ≤ b + β ^ n * r) : a ≤ b := by
  by_contra! hb
  obtain ⟨N, hN⟩ := geometric_small hβ hβ' hr (sub_pos.mpr hb)
  linarith only [h N, hN N le_rfl]

private theorem terminal_test_bound {β : ℝ} (hβ : 0 ≤ β) (π : Strategy m x)
    (w : State → ℝ) (N : ℕ) :
    |prefix_value β π (fun {_ y} _ => w y) N History.start - truncated_cost β π N| ≤
      β ^ N * sup_norm w := by
  exact prefix_terminal_distance hβ π (fun {_ y} _ => by
    simpa only [sub_zero] using abs_le_sup_norm w y) N History.start

omit [Nonempty State] in
private theorem fixed_lower_prefix {β : ℝ} (hβ : 0 ≤ β) {w : State → ℝ}
    (hw : bellman m β w = w) (π : Strategy m x) (N : ℕ) {t : ℕ} {y : State}
    (h : History m x t y) : w y ≤ prefix_value β π (fun {_ z} _ => w z) N h := by
  induction N generalizing t y with
  | zero => rfl
  | succ N ih =>
      rw [prefix_value]
      calc
        w y = (π h).mean (fun _ => w y) := ((π h).mean_const _).symm
        _ ≤ _ := by
          apply mean_mono
          intro a
          have ha := bellman_le m β w y a
          rw [hw, action_value_eq] at ha
          exact ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left
            (mean_mono _ fun z => ih (h.step a z)) hβ) _)

/-- Every randomized history-dependent strategy costs at least the Bellman fixed point. -/
theorem fixed_le_cost {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) {w : State → ℝ}
    (hw : bellman m β w = w) (π : Strategy m x) : w x ≤ infinite_cost β π := by
  apply le_of_geometric_error hβ hβ'
    (add_nonneg (sup_norm_nonneg w) (tail_radius_nonneg (m := m) hβ'))
  intro N
  have hp := fixed_lower_prefix hβ hw π N History.start
  have ht := (abs_le.mp (terminal_test_bound hβ π w N)).2
  have hc := (abs_le.mp (infinite_cost_tail hβ hβ' π N)).1
  rw [mul_add]
  linarith only [hp, ht, hc]

omit [Nonempty State] in
private theorem stationary_prefix_eq {β : ℝ} {w : State → ℝ} {μ : (y : State) → m.Action y}
    (hw : stationary_operator m β μ w = w) (N : ℕ) {t : ℕ} {y : State}
    (h : History m x t y) :
    prefix_value β (Strategy.stationary μ) (fun {_ z} _ => w z) N h = w y := by
  induction N generalizing t y with
  | zero => rfl
  | succ N ih =>
      simp only [prefix_value, Strategy.stationary, Distribution.mean_dirac, ih]
      rw [← action_value_eq]
      exact congrFun hw y

theorem stationary_fixed_cost {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) {w : State → ℝ}
    {μ : (y : State) → m.Action y} (hw : stationary_operator m β μ w = w) :
    infinite_cost β (Strategy.stationary μ : Strategy m x) = w x := by
  have he (N : ℕ) := stationary_prefix_eq hw N (History.start : History m x 0 x)
  have ht (N : ℕ) := abs_le.mp (terminal_test_bound hβ (Strategy.stationary μ : Strategy m x) w N)
  have hc (N : ℕ) := abs_le.mp (infinite_cost_tail hβ hβ' (Strategy.stationary μ : Strategy m x) N)
  have hr := add_nonneg (sup_norm_nonneg w) (tail_radius_nonneg (m := m) hβ')
  apply le_antisymm (le_of_geometric_error hβ hβ' hr ?_) (le_of_geometric_error hβ hβ' hr ?_)
  · intro N
    rw [mul_add]
    linarith only [he N, (ht N).1, (hc N).2]
  · intro N
    rw [mul_add]
    linarith only [he N, (ht N).2, (hc N).1]

/-- Math Workspace anchor: h-c224cc65024b5710

Every fixed point of the Bellman operator gives the minimum cost over all admissible
policies. Any stationary minimizing table attains this value from every initial state. -/
theorem stationary_optimality (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    {w : State → ℝ} (hw : bellman m β w = w) :
    (∃ μ, stationary_operator m β μ w = bellman m β w) ∧
    (∀ x, IsLeast (Set.range fun π : Strategy m x => infinite_cost β π) (w x)) ∧
    ∀ (μ : (x : State) → m.Action x), stationary_operator m β μ w = bellman m β w → ∀ x,
      infinite_cost β (Strategy.stationary μ : Strategy m x) = w x := by
  let μ (x : State) := (exists_minimizing_action m β w x).choose
  have hμ : stationary_operator m β μ w = bellman m β w :=
    funext fun x => (exists_minimizing_action m β w x).choose_spec
  refine ⟨⟨μ, hμ⟩, ?_, fun ν hν _ => stationary_fixed_cost hβ hβ' (hν.trans hw)⟩
  intro x
  refine ⟨⟨Strategy.stationary μ, stationary_fixed_cost hβ hβ' (hμ.trans hw)⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact fixed_le_cost hβ hβ' hw π

theorem stationary_cost_fixed (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (μ : (x : State) → m.Action x) :
    stationary_operator m β μ (fun x => infinite_cost β (Strategy.stationary μ : Strategy m x)) =
      fun x => infinite_cost β (Strategy.stationary μ : Strategy m x) := by
  have hmono : Monotone (stationary_operator m β μ) := by
    intro f g h x
    simp only [stationary_operator, action_value_eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (mean_mono _ h) hβ) _
  obtain ⟨w, hw, _⟩ := contracting_fixed_point (stationary_operator m β μ) hβ hβ' hmono
    (stationary_contraction m hβ μ)
  have hcost : (fun x => infinite_cost β (Strategy.stationary μ : Strategy m x)) = w :=
    funext fun _ => stationary_fixed_cost hβ hβ' hw
  rw [hcost]
  exact hw

/-- Math Workspace anchor: h-ed50ee8ac82190f3

An action table greedy for a value within `ε` of the Bellman solution has the asserted
discounted performance loss at every state. -/
theorem greedy_cost_bound (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    {p w : State → ℝ} (hp : bellman m β p = p) {ε : ℝ} (hε : sup_norm (w - p) ≤ ε)
    (μ : (x : State) → m.Action x) (hμ : stationary_operator m β μ w = bellman m β w) (x : State) :
    let J := infinite_cost β (Strategy.stationary μ : Strategy m x)
    0 ≤ J - p x ∧ J - p x ≤ 2 * β * ε / (1 - β) := by
  let J (x : State) := infinite_cost β (Strategy.stationary μ : Strategy m x)
  have hJ : stationary_operator m β μ J = J := stationary_cost_fixed m hβ hβ' μ
  have hleft : sup_norm (stationary_operator m β μ p - stationary_operator m β μ w) ≤ β * ε :=
    (stationary_contraction m hβ μ p w).trans
      (mul_le_mul_of_nonneg_left (by simpa only [sup_norm_sub_symm p w] using hε) hβ)
  have hright : sup_norm (bellman m β w - bellman m β p) ≤ β * ε :=
    (bellman_contraction m hβ w p).trans (mul_le_mul_of_nonneg_left hε hβ)
  have herr := sup_norm_sub_triangle (stationary_operator m β μ p)
    (stationary_operator m β μ w) (bellman m β p)
  rw [hμ] at herr hleft
  rw [hp] at herr hright
  have hstep := stationary_contraction m hβ μ J p
  rw [hJ] at hstep
  have htri := sup_norm_sub_triangle J (stationary_operator m β μ p) p
  have hbound : sup_norm (J - p) ≤ 2 * β * ε / (1 - β) := by
    apply (le_div_iff₀ (sub_pos.mpr hβ')).2
    nlinarith only [hstep, htri, herr, hleft, hright]
  refine ⟨sub_nonneg.mpr (fixed_le_cost hβ hβ' hp _), ?_⟩
  exact (le_abs_self (J x - p x)).trans ((abs_le_sup_norm (J - p) x).trans hbound)

end

end MathLibrary.StochasticControl.Discounted
