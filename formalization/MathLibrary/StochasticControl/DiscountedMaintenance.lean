import MathLibrary.StochasticControl.DiscountedPolicies

/-! The infinite-horizon maintenance model and its exact repair threshold. -/

namespace MathLibrary.StochasticControl.Discounted.Maintenance

noncomputable section

/-- `false` is the good state. The broken state admits waiting (`false`) and repair (`true`). -/
abbrev Action : Bool → Type
  | false => PUnit
  | true => Bool

/-- A working device runs for free with failure probability `p`. At a broken device, waiting
costs one and preserves failure, while immediate repair costs `k` and restores the good state. -/
def model (p k : ℝ) (hp : p ∈ Set.Icc 0 1) : Stage Bool where
  Action := Action
  actionFintype x := by cases x <;> infer_instance
  actionNonempty x := by cases x <;> infer_instance
  transition
    | false, _ => Distribution.bernoulli p hp.1 hp.2
    | true, a => Distribution.dirac (!a)
  cost
    | false, _ => 0
    | true, a => if a then k else 1

theorem operating_action (p k β : ℝ) (hp : p ∈ Set.Icc 0 1) (w : Bool → ℝ) (a : PUnit) :
    action_value (model p k hp) β w false a = β * ((1 - p) * w false + p * w true) := by
  rw [action_value_eq]
  change 0 + β * (Distribution.bernoulli p hp.1 hp.2).mean w = _
  rw [Distribution.mean_bernoulli, zero_add]

theorem broken_action (p k β : ℝ) (hp : p ∈ Set.Icc 0 1) (w : Bool → ℝ) (a : Bool) :
    action_value (model p k hp) β w true a = (if a then k else 1) + β * w (!a) := by
  rw [action_value_eq]
  change (if a then k else 1) + β * (Distribution.dirac (!a)).mean w = _
  rw [Distribution.mean_dirac]

theorem bellman_good (p k β : ℝ) (hp : p ∈ Set.Icc 0 1) (w : Bool → ℝ) :
    bellman (model p k hp) β w false = β * ((1 - p) * w false + p * w true) := by
  obtain ⟨a, ha⟩ := exists_minimizing_action (model p k hp) β w false
  exact ha.symm.trans (operating_action p k β hp w a)

theorem bellman_broken (p k β : ℝ) (hp : p ∈ Set.Icc 0 1) (w : Bool → ℝ) :
    bellman (model p k hp) β w true = min (1 + β * w true) (k + β * w false) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (bellman_le _ _ _ _ false).trans_eq (broken_action p k β hp w false)
  · exact (bellman_le _ _ _ _ true).trans_eq (broken_action p k β hp w true)
  · obtain ⟨a, ha⟩ := exists_minimizing_action (model p k hp) β w true
    change Bool at a
    rw [← ha, broken_action]
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- The factor relating a working device's value to a broken device's value. -/
def good_ratio (β p : ℝ) : ℝ := β * p / (1 - β * (1 - p))

private theorem good_den_positive {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : 0 ≤ p) :
    0 < 1 - β * (1 - p) := by
  nlinarith only [mul_nonneg hβ hp, hβ']

theorem good_ratio_bounds {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : 0 ≤ p) :
    0 ≤ good_ratio β p ∧ good_ratio β p < 1 := by
  have hd := good_den_positive hβ hβ' hp
  refine ⟨div_nonneg (mul_nonneg hβ hp) hd.le, (div_lt_iff₀ hd).mpr ?_⟩
  nlinarith only [hβ']

theorem good_equation_iff {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : 0 ≤ p) (g b : ℝ) :
    β * ((1 - p) * g + p * b) = g ↔ g = good_ratio β p * b := by
  have hd := good_den_positive hβ hβ' hp
  have hratio : good_ratio β p * (1 - β * (1 - p)) = β * p := div_mul_cancel₀ _ hd.ne'
  have hb := congrArg (fun r : ℝ => r * b) hratio
  constructor
  · intro h
    have hh : (g - good_ratio β p * b) * (1 - β * (1 - p)) = 0 := by
      nlinarith only [h, hb]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd.ne')
  · intro h
    rw [h]
    nlinarith only [hb]

def repair_bad (β p k : ℝ) : ℝ := k / (1 - β * good_ratio β p)

def wait_bad (β : ℝ) : ℝ := 1 / (1 - β)

/-- Math Workspace anchor: h-242a8007acaba0b9

The critical repair charge for the general maintenance parameters. -/
def threshold (β p : ℝ) : ℝ := (1 - β * good_ratio β p) / (1 - β)

def profile (β p b : ℝ) (x : Bool) : ℝ := if x then b else good_ratio β p * b

private theorem repair_den_positive {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : 0 ≤ p) :
    0 < 1 - β * good_ratio β p := by
  have h := mul_le_mul_of_nonneg_left (good_ratio_bounds hβ hβ' hp).2.le hβ
  have h' : β * good_ratio β p ≤ β := by simpa only [mul_one] using h
  exact sub_pos.mpr (h'.trans_lt hβ')

private theorem repair_equation {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : 0 ≤ p)
    (k : ℝ) : k + β * (good_ratio β p * repair_bad β p k) = repair_bad β p k := by
  have h : repair_bad β p k * (1 - β * good_ratio β p) = k :=
    div_mul_cancel₀ _ (repair_den_positive hβ hβ' hp).ne'
  nlinarith only [h]

private theorem wait_equation {β : ℝ} (hβ' : β < 1) : 1 + β * wait_bad β = wait_bad β := by
  have h : wait_bad β * (1 - β) = 1 := div_mul_cancel₀ _ (sub_pos.mpr hβ').ne'
  nlinarith only [h]

private theorem threshold_product (β p : ℝ) :
    wait_bad β * (1 - β * good_ratio β p) = threshold β p := by
  simp only [wait_bad, threshold, div_eq_mul_inv]
  ring

theorem repair_comparison {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : 0 ≤ p) (k : ℝ) :
    repair_bad β p k ≤ 1 + β * repair_bad β p k ↔ k ≤ threshold β p := by
  have hd := sub_pos.mpr hβ'
  calc
    _ ↔ repair_bad β p k ≤ wait_bad β := by
      rw [wait_bad, le_div_iff₀ hd]
      constructor <;> (intro h; nlinarith only [h])
    _ ↔ _ := by rw [repair_bad, div_le_iff₀ (repair_den_positive hβ hβ' hp), threshold_product]

theorem wait_comparison (β p k : ℝ) :
    wait_bad β ≤ k + β * (good_ratio β p * wait_bad β) ↔ threshold β p ≤ k := by
  rw [← threshold_product]
  constructor <;> (intro h; nlinarith only [h])

private theorem repair_profile_fixed {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hp : p ∈ Set.Icc 0 1) {k : ℝ} (hk : k ≤ threshold β p) :
    bellman (model p k hp) β (profile β p (repair_bad β p k)) = profile β p (repair_bad β p k) := by
  funext x
  cases x
  · rw [bellman_good]
    exact (good_equation_iff hβ hβ' hp.1 _ _).mpr rfl
  · rw [bellman_broken]
    change min (1 + β * repair_bad β p k) (k + β * (good_ratio β p * repair_bad β p k)) = _
    rw [repair_equation hβ hβ' hp.1]
    exact min_eq_right ((repair_comparison hβ hβ' hp.1 k).mpr hk)

private theorem wait_profile_fixed {β p : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hp : p ∈ Set.Icc 0 1) {k : ℝ} (hk : threshold β p ≤ k) :
    bellman (model p k hp) β (profile β p (wait_bad β)) = profile β p (wait_bad β) := by
  funext x
  cases x
  · rw [bellman_good]
    exact (good_equation_iff hβ hβ' hp.1 _ _).mpr rfl
  · rw [bellman_broken]
    change min (1 + β * wait_bad β) (k + β * (good_ratio β p * wait_bad β)) = _
    rw [wait_equation hβ']
    exact min_eq_left ((wait_comparison β p k).mpr hk)

/-- Math Workspace anchor: h-242a8007acaba0b9

The two threshold regimes have the stated values, with coincident values at equality. -/
theorem fixed_values {β p k : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : p ∈ Set.Icc 0 1)
    {w : Bool → ℝ} (hw : bellman (model p k hp) β w = w) :
    w false = good_ratio β p * w true ∧
    (k ≤ threshold β p → w = profile β p (repair_bad β p k)) ∧
    (threshold β p ≤ k → w = profile β p (wait_bad β)) := by
  have hg := congrFun hw false
  rw [bellman_good] at hg
  obtain ⟨q, _, hunique⟩ := bellman_fixed_point (model p k hp) hβ hβ'
  exact ⟨(good_equation_iff hβ hβ' hp.1 _ _).mp hg,
    fun hk => (hunique w hw).trans (hunique _ (repair_profile_fixed hβ hβ' hp hk)).symm,
    fun hk => (hunique w hw).trans (hunique _ (wait_profile_fixed hβ hβ' hp hk)).symm⟩

/-- Math Workspace anchor: h-242a8007acaba0b9

Repair attains the minimum exactly when its charge is at most the threshold. -/
theorem repair_minimizes {β p k : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : p ∈ Set.Icc 0 1)
    {w : Bool → ℝ} (hw : bellman (model p k hp) β w = w) :
    action_value (model p k hp) β w true true = w true ↔ k ≤ threshold β p := by
  obtain ⟨hg, hrepair, _⟩ := fixed_values hβ hβ' hp hw
  constructor
  · intro ha
    rw [broken_action] at ha
    change k + β * w false = w true at ha
    rw [hg] at ha
    have hb : w true = repair_bad β p k := (eq_div_iff (repair_den_positive hβ hβ' hp.1).ne').mpr
      (by nlinarith only [ha])
    have hwait := bellman_le (model p k hp) β w true false
    rw [hw, broken_action] at hwait
    change w true ≤ 1 + β * w true at hwait
    exact (repair_comparison hβ hβ' hp.1 k).mp (hb ▸ hwait)
  · intro hk
    rw [hrepair hk, broken_action]
    exact repair_equation hβ hβ' hp.1 k

/-- Math Workspace anchor: h-242a8007acaba0b9

Waiting attains the minimum exactly when the charge is at least the threshold. -/
theorem wait_minimizes {β p k : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hp : p ∈ Set.Icc 0 1)
    {w : Bool → ℝ} (hw : bellman (model p k hp) β w = w) :
    action_value (model p k hp) β w true false = w true ↔ threshold β p ≤ k := by
  obtain ⟨hg, _, hwait⟩ := fixed_values hβ hβ' hp hw
  constructor
  · intro ha
    rw [broken_action] at ha
    change 1 + β * w true = w true at ha
    have hb : w true = wait_bad β := (eq_div_iff (sub_pos.mpr hβ').ne').mpr
      (by nlinarith only [ha])
    have hrepair := bellman_le (model p k hp) β w true true
    rw [hw, broken_action] at hrepair
    change w true ≤ k + β * w false at hrepair
    rw [hg, hb] at hrepair
    exact (wait_comparison β p k).mp hrepair
  · intro hk
    rw [hwait hk, broken_action]
    exact wait_equation hβ'

theorem zero_failure (β : ℝ) : good_ratio β 0 = 0 ∧ threshold β 0 = 1 / (1 - β) := by
  simp [threshold, good_ratio]

theorem zero_discount (p : ℝ) : good_ratio 0 p = 0 ∧ threshold 0 p = 1 := by
  simp [threshold, good_ratio]

def chapter_example (k : ℝ) : Stage Bool := model (1 / 4) k (by constructor <;> norm_num)

private theorem quarter_probability : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

private theorem example_ratio : good_ratio (4 / 5) (1 / 4) = 1 / 2 := by norm_num [good_ratio]

private theorem example_threshold : threshold (4 / 5) (1 / 4) = 3 := by
  norm_num [threshold, example_ratio]

/-- Math Workspace anchor: h-2c31ef0205ac609a

With the chapter's numerical data, the bad-state thresholds and both values are exact. -/
theorem chapter_example_values {k : ℝ} {w : Bool → ℝ}
    (hw : bellman (chapter_example k) (4 / 5) w = w) :
    w false = w true / 2 ∧ (k ≤ 3 → w true = 5 * k / 3) ∧ (3 ≤ k → w true = 5) ∧
    (action_value (chapter_example k) (4 / 5) w true true = w true ↔ k ≤ 3) ∧
    (action_value (chapter_example k) (4 / 5) w true false = w true ↔ 3 ≤ k) := by
  have hβ : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hβ' : (4 / 5 : ℝ) < 1 := by norm_num
  have hw' : bellman (model (1 / 4) k quarter_probability) (4 / 5) w = w := hw
  obtain ⟨hg, hr, hs⟩ := fixed_values hβ hβ' quarter_probability hw'
  rw [example_threshold] at hr hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [example_ratio] at hg
    linarith only [hg]
  · intro hk
    rw [hr hk]
    change repair_bad (4 / 5) (1 / 4) k = 5 * k / 3
    norm_num [repair_bad, example_ratio]
    ring
  · intro hk
    rw [hs hk]
    change wait_bad (4 / 5) = 5
    norm_num [wait_bad]
  · have h := repair_minimizes hβ hβ' quarter_probability hw'
    rw [example_threshold] at h
    exact h
  · have h := wait_minimizes hβ hβ' quarter_probability hw'
    rw [example_threshold] at h
    exact h

/-- Math Workspace anchor: h-2c31ef0205ac609a

The numerical example's fixed-point values minimize all randomized history policies. -/
theorem chapter_example_optimal {k : ℝ} {w : Bool → ℝ}
    (hw : bellman (chapter_example k) (4 / 5) w = w) (x : Bool) :
    IsLeast (Set.range fun π : Strategy (chapter_example k) x => infinite_cost (4 / 5) π) (w x) :=
  (stationary_optimality (chapter_example k) (by norm_num) (by norm_num) hw).2.1 x

end

end MathLibrary.StochasticControl.Discounted.Maintenance
