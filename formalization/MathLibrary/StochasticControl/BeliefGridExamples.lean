import MathLibrary.StochasticControl.BeliefGrid
import Mathlib.Algebra.Order.Round

/-! Sharp two-state variation bounds and the six-point grid of Exercise 6.5. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation.GridExamples

open AverageCost (distribution_eq_of_weights)
open StochasticProcesses (tvDistance tvDistance_eq_zero_iff tvDistance_nonneg tvDistance_self)

noncomputable section

variable {S A : Type*} [Fintype S]

def staticKernel (S A : Type*) [Fintype S] : Kernel S A PUnit.{1} :=
  deterministicObservation fun _ => PUnit.unit

theorem static_nextMass (b : Distribution S) (a : A) (y : S) :
    nextMass (staticKernel S A) b a y PUnit.unit = b.weight y := by
  rw [staticKernel, nextMass_deterministic, if_pos rfl]

theorem static_observationMass (b : Distribution S) (a : A) :
    observationMass (staticKernel S A) b a PUnit.unit = 1 := by
  simp only [observationMass, static_nextMass, b.sum_eq_one]

theorem static_posterior (d b : Distribution S) (a : A) :
    posterior (staticKernel S A) d b a PUnit.unit = b := by
  have h : 0 < observationMass (staticKernel S A) b a PUnit.unit := by rw [static_observationMass]; norm_num
  apply distribution_eq_of_weights
  intro x
  rw [posterior_weight_of_pos _ _ _ _ _ h, static_observationMass, static_nextMass, div_one]

theorem static_actionCost (c : S → A → ℝ) (γ : ℝ) (d b : Distribution S) (V : Distribution S → ℝ) (a : A) :
    actionCost (staticKernel S A) c γ d V b a = b.mean (fun x => c x a) + γ * V b := by
  simp [actionCost, weightedContinuation, static_observationMass, static_posterior]

variable [Fintype A]

def repeatAction (a : A) : (n : ℕ) → Policy A PUnit.{1} n
  | 0 => .stop
  | n + 1 => .step (Distribution.dirac a) fun _ _ => repeatAction a n

theorem static_repeat_stateCost (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) (a : A) (n : ℕ) (x : S) :
    stateCost (staticKernel S A) c terminal γ (repeatAction a n) x =
      c x a * discountWeight γ n + γ ^ n * terminal x := by
  induction n with
  | zero => simp [repeatAction, stateCost, discountWeight]
  | succ n ih =>
      simp only [repeatAction, stateCost, Distribution.mean_dirac, staticKernel, deterministicObservation]
      change c x a + γ * stateCost (staticKernel S A) c terminal γ (repeatAction a n) x = _
      rw [ih, discountWeight_succ, pow_succ]
      ring

variable [Nonempty A]

omit [Fintype S] in
theorem finiteMin_add_constant (f : A → ℝ) (r : ℝ) : finiteMin (fun a => f a + r) = finiteMin f + r := by
  obtain ⟨a, ha⟩ := finiteMin_attained f
  refine le_antisymm ?_ (le_finiteMin _ fun a => add_le_add_left (finiteMin_le f a) r)
  rw [← ha]
  exact finiteMin_le _ a

theorem static_beliefValue (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ) (d b : Distribution S) (n : ℕ) :
    beliefValue (staticKernel S A) c terminal γ d n b =
      finiteMin (fun a => b.mean (fun x => c x a)) * discountWeight γ n + γ ^ n * b.mean terminal := by
  induction n with
  | zero => simp [beliefValue_zero, discountWeight]
  | succ n ih =>
      have he : actionCost (staticKernel S A) c γ d (beliefValue (staticKernel S A) c terminal γ d n) b =
          fun a => b.mean (fun x => c x a) + γ * beliefValue (staticKernel S A) c terminal γ d n b :=
        funext (static_actionCost c γ d b _)
      rw [beliefValue_succ_eq_bellman, beliefBellman, he, finiteMin_add_constant, ih, discountWeight_succ, pow_succ]
      ring

theorem bool_false_weight (b : Distribution Bool) : b.weight false = 1 - b.weight true := by
  have h := b.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith only [h]

theorem bool_true_weight_le_one (b : Distribution Bool) : b.weight true ≤ 1 := by
  have hb := b.nonneg false
  rw [bool_false_weight] at hb
  linarith only [hb]

theorem bool_tvDistance (b b' : Distribution Bool) : tvDistance b.weight b'.weight = |b.weight true - b'.weight true| := by
  rw [tvDistance, Fintype.sum_bool, bool_false_weight b, bool_false_weight b']
  rw [show (1 - b.weight true) - (1 - b'.weight true) = -(b.weight true - b'.weight true) by ring, abs_neg]
  ring

def twoValues (l u : ℝ) (x : Bool) : ℝ := if x then u else l

theorem mean_twoValues (b : Distribution Bool) (l u : ℝ) :
    b.mean (twoValues l u) = l + (u - l) * b.weight true := by
  simp only [Distribution.mean, Fintype.sum_bool, twoValues, if_true, Bool.false_eq_true, if_false, bool_false_weight]
  ring

namespace Sharpness

def stage (l u : ℝ) (x : Bool) (_ : PUnit.{1}) : ℝ := twoValues l u x

def bounds {cl cu tl tu : ℝ} (hc : cl ≤ cu) (ht : tl ≤ tu) :
    CostBounds (stage cl cu) (twoValues tl tu) where
  stageLower := cl
  stageUpper := cu
  terminalLower := tl
  terminalUpper := tu
  stage_order := hc
  terminal_order := ht
  stage_mem x _ := by cases x <;> simp [stage, twoValues, hc]
  terminal_mem x := by cases x <;> simp [twoValues, ht]

theorem one_action_value (cl cu tl tu γ : ℝ) (d b : Distribution Bool) (n : ℕ) :
    beliefValue (staticKernel Bool PUnit.{1}) (stage cl cu) (twoValues tl tu) γ d n b =
      (cl + (cu - cl) * b.weight true) * discountWeight γ n + γ ^ n * (tl + (tu - tl) * b.weight true) := by
  rw [static_beliefValue]
  have he : finiteMin (fun a : PUnit.{1} => b.mean (fun x => stage cl cu x a)) = b.mean (twoValues cl cu) := by
    exact le_antisymm (finiteMin_le _ PUnit.unit) (le_finiteMin _ fun a => by cases a; exact le_rfl)
  rw [he, mean_twoValues, mean_twoValues]

/-- Math Workspace anchor: h-37a4e6e9bbef9e14

With a single action and constant hidden state the total-variation bound is attained at every pair of beliefs. -/
theorem equality_at_all_beliefs {cl cu tl tu γ : ℝ} (hc : cl ≤ cu) (ht : tl ≤ tu) (hγ : 0 ≤ γ)
    (d b b' : Distribution Bool) (n : ℕ) :
    |beliefValue (staticKernel Bool PUnit.{1}) (stage cl cu) (twoValues tl tu) γ d n b -
      beliefValue (staticKernel Bool PUnit.{1}) (stage cl cu) (twoValues tl tu) γ d n b'| =
      (bounds hc ht).width γ n * tvDistance b.weight b'.weight := by
  rw [one_action_value, one_action_value, bool_tvDistance]
  have h : (cl + (cu - cl) * b.weight true) * discountWeight γ n + γ ^ n * (tl + (tu - tl) * b.weight true) -
      ((cl + (cu - cl) * b'.weight true) * discountWeight γ n + γ ^ n * (tl + (tu - tl) * b'.weight true)) =
        (bounds hc ht).width γ n * (b.weight true - b'.weight true) := by
    simp only [CostBounds.width, bounds]
    ring
  rw [h, abs_mul, abs_of_nonneg ((bounds hc ht).width_nonneg hγ n)]

theorem terminal_equality {tl tu : ℝ} (ht : tl ≤ tu) (b b' : Distribution Bool) :
    |b.mean (twoValues tl tu) - b'.mean (twoValues tl tu)| = (tu - tl) * tvDistance b.weight b'.weight := by
  simpa only [beliefValue_zero, CostBounds.width, bounds, discountWeight, Finset.range_zero, Finset.sum_empty,
    mul_zero, pow_zero, one_mul, zero_add] using
    equality_at_all_beliefs (cl := 0) (cu := 0) le_rfl ht (γ := 1) zero_le_one b b b' 0

theorem any_smaller_constant_fails {cl cu tl tu γ : ℝ} (hc : cl ≤ cu) (ht : tl ≤ tu) (hγ : 0 ≤ γ)
    (d b b' : Distribution Bool) (hne : b ≠ b') (n : ℕ) {D : ℝ} (hD : D < (bounds hc ht).width γ n) :
    D * tvDistance b.weight b'.weight <
      |beliefValue (staticKernel Bool PUnit.{1}) (stage cl cu) (twoValues tl tu) γ d n b -
        beliefValue (staticKernel Bool PUnit.{1}) (stage cl cu) (twoValues tl tu) γ d n b'| := by
  rw [equality_at_all_beliefs hc ht hγ]
  have hp : 0 < tvDistance b.weight b'.weight := by
    refine lt_of_le_of_ne (tvDistance_nonneg _ _) ?_
    intro hz
    exact hne (distribution_eq_of_weights (congrFun ((tvDistance_eq_zero_iff b.weight b'.weight).mp hz.symm)))
  exact mul_lt_mul_of_pos_right hD hp

end Sharpness

namespace SixPoint

def gridBelief (i : Fin 6) : Distribution Bool :=
  Distribution.bernoulli ((i.val : ℝ) / 5) (by positivity) (by
    have h : i.val ≤ 5 := by have := i.isLt; omega
    have h' : (i.val : ℝ) ≤ 5 := by exact_mod_cast h
    linarith)

private theorem round_nonneg (b : Distribution Bool) : 0 ≤ round (5 * b.weight true) := by
  rw [round_eq, Int.floor_nonneg]
  linarith only [b.nonneg true]

private theorem round_lt_six (b : Distribution Bool) : round (5 * b.weight true) < 6 := by
  rw [round_eq, Int.floor_lt]
  norm_num
  linarith only [bool_true_weight_le_one b]

def nearestIndex (b : Distribution Bool) : Fin 6 :=
  ⟨(round (5 * b.weight true)).toNat, by
    have h : ((round (5 * b.weight true)).toNat : ℤ) < 6 := by
      rw [Int.toNat_of_nonneg (round_nonneg b)]
      exact round_lt_six b
    exact_mod_cast h⟩

theorem nearestIndex_cast (b : Distribution Bool) : ((nearestIndex b).val : ℝ) = (round (5 * b.weight true) : ℤ) := by
  change (((round (5 * b.weight true)).toNat : ℕ) : ℝ) = _
  exact_mod_cast Int.toNat_of_nonneg (round_nonneg b)

def nearest (b : Distribution Bool) : Distribution Bool := gridBelief (nearestIndex b)

private theorem scaled_distance (p k : ℝ) : |p - k / 5| = |5 * p - k| / 5 := by
  rw [← show (5 * p - k) / 5 = p - k / 5 by ring, abs_div, abs_of_pos (show (0 : ℝ) < 5 by norm_num)]

theorem nearest_error (b : Distribution Bool) : tvDistance b.weight (nearest b).weight ≤ 1 / 10 := by
  rw [bool_tvDistance]
  change |b.weight true - (nearestIndex b).val / 5| ≤ 1 / 10
  rw [nearestIndex_cast, scaled_distance]
  linarith only [abs_sub_round (5 * b.weight true)]

theorem nearest_is_nearest (b : Distribution Bool) (i : Fin 6) :
    tvDistance b.weight (nearest b).weight ≤ tvDistance b.weight (gridBelief i).weight := by
  rw [bool_tvDistance, bool_tvDistance]
  change |b.weight true - (nearestIndex b).val / 5| ≤ |b.weight true - i.val / 5|
  rw [nearestIndex_cast, scaled_distance, scaled_distance]
  have h := round_le (5 * b.weight true) (i.val : ℤ)
  exact div_le_div_of_nonneg_right (by simpa only [Int.cast_natCast] using h) (by norm_num)

def points : Finset (Distribution Bool) := by
  classical
  exact Finset.univ.image gridBelief

theorem points_card : points.card = 6 := by
  classical
  have hinj : Function.Injective gridBelief := by
    intro i j h
    apply Fin.ext
    have hw := congrArg (fun b : Distribution Bool => b.weight true) h
    change (i.val : ℝ) / 5 = (j.val : ℝ) / 5 at hw
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith only [hw])
  rw [points, Finset.card_image_of_injective _ hinj]
  simp

def grid : BeliefGrid Bool where
  points := points
  project := nearest
  project_mem b := by
    classical
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (nearestIndex b))
  fixed b hb := by
    classical
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    have h := nearest_is_nearest (gridBelief i) i
    rw [tvDistance_self] at h
    have he := le_antisymm h (tvDistance_nonneg _ _)
    exact distribution_eq_of_weights (congrFun ((tvDistance_eq_zero_iff _ _).mp he).symm)

def stepBounds (c : Bool → A → ℝ) (terminal : Bool → ℝ)
    (hc : ∀ x a, c x a ∈ Set.Icc 0 3) (ht : ∀ x, terminal x ∈ Set.Icc 0 2) : CostBounds c terminal where
  stageLower := 0
  stageUpper := 3
  terminalLower := 0
  terminalUpper := 2
  stage_order := by norm_num
  terminal_order := by norm_num
  stage_mem := hc
  terminal_mem := ht

omit [Fintype A] [Nonempty A] in
theorem first_two_widths (c : Bool → A → ℝ) (terminal : Bool → ℝ) (hc : ∀ x a, c x a ∈ Set.Icc 0 3)
    (ht : ∀ x, terminal x ∈ Set.Icc 0 2) :
    (stepBounds c terminal hc ht).width (1 / 2) 1 = 4 ∧ (stepBounds c terminal hc ht).width (1 / 2) 2 = 5 := by
  norm_num [stepBounds, CostBounds.width, discountWeight, Finset.sum_range_succ]

/-- Math Workspace anchor: h-292360dc88fd8911

The two guaranteed errors are errors of the approximate optimal value tables on the whole simplex. -/
theorem two_step_error {O : Type*} [Fintype O] (K : Kernel Bool A O) (c : Bool → A → ℝ) (terminal : Bool → ℝ)
    (hc : ∀ x a, c x a ∈ Set.Icc 0 3) (ht : ∀ x, terminal x ∈ Set.Icc 0 2) (d : Distribution Bool) :
    uniformError (beliefValue K c terminal (1 / 2) d 1) (gridValue grid K c terminal (1 / 2) d 1) ≤ 2 / 5 ∧
      uniformError (beliefValue K c terminal (1 / 2) d 2) (gridValue grid K c terminal (1 / 2) d 2) ≤ 7 / 10 := by
  let B := stepBounds c terminal hc ht
  have h (n : ℕ) := uniformError_le (grid_pointwise_error grid K c terminal B (γ := 1 / 2) (δ := 1 / 10)
    (by norm_num) d nearest_error n)
  have h₁ : B.width (1 / 2) 1 = 4 := (first_two_widths c terminal hc ht).1
  have h₂ : B.width (1 / 2) 2 = 5 := (first_two_widths c terminal hc ht).2
  constructor
  · have hb := h 1
    norm_num [gridErrorBound, h₁] at hb
    exact hb
  · have hb := h 2
    norm_num [gridErrorBound, h₁, h₂] at hb
    exact hb

def rankingCost (x a : Bool) : ℝ :=
  if a then (if x then 0 else 201 / 100) else (if x then 3 else 0)

theorem rankingCost_mem (x a : Bool) : rankingCost x a ∈ Set.Icc (0 : ℝ) 3 := by
  cases x <;> cases a <;> norm_num [rankingCost]

def criticalBelief : Distribution Bool := Distribution.bernoulli (499 / 1000) (by norm_num) (by norm_num)

theorem critical_projection : grid.project criticalBelief = gridBelief ⟨2, by decide⟩ := by
  have h : round (5 * criticalBelief.weight true) = 2 := by
    apply round_eq_iff.mpr
    norm_num [criticalBelief, Distribution.bernoulli, Set.mem_Ico]
  change gridBelief (nearestIndex criticalBelief) = _
  congr 1
  apply Fin.ext
  change (round (5 * criticalBelief.weight true)).toNat = 2
  rw [h]
  rfl

theorem ranking_reverses (d : Distribution Bool) (U W : Distribution Bool → ℝ) :
    actionCost (staticKernel Bool Bool) rankingCost (1 / 2) d U criticalBelief true <
      actionCost (staticKernel Bool Bool) rankingCost (1 / 2) d U criticalBelief false ∧
    actionCost (staticKernel Bool Bool) rankingCost (1 / 2) d W (grid.project criticalBelief) false <
      actionCost (staticKernel Bool Bool) rankingCost (1 / 2) d W (grid.project criticalBelief) true := by
  simp only [static_actionCost, critical_projection]
  constructor
  · have h : (criticalBelief.mean fun x => rankingCost x true) < criticalBelief.mean (fun x => rankingCost x false) := by
      norm_num [criticalBelief, rankingCost, Distribution.mean, Distribution.bernoulli]
    linarith only [h]
  · have h : ((gridBelief ⟨2, by decide⟩).mean fun x => rankingCost x false) <
        (gridBelief ⟨2, by decide⟩).mean (fun x => rankingCost x true) := by
      norm_num [gridBelief, rankingCost, Distribution.mean, Distribution.bernoulli]
    linarith only [h]

def projectedAction (d : Distribution Bool) (n : ℕ) (b : Distribution Bool) : Bool :=
  firstMinAction (actionCost (staticKernel Bool Bool) rankingCost (1 / 2) d
    (gridValue grid (staticKernel Bool Bool) rankingCost 0 (1 / 2) d n) (grid.project b))

theorem projectedAction_at_critical (d : Distribution Bool) (n : ℕ) : projectedAction d n criticalBelief = false := by
  let U := gridValue grid (staticKernel Bool Bool) rankingCost 0 (1 / 2) d n
  let f := actionCost (staticKernel Bool Bool) rankingCost (1 / 2) d U (grid.project criticalBelief)
  have hr : f false < f true := (ranking_reverses d U U).2
  change firstMinAction f = false
  have hm := firstMinAction_minimizes f
  cases he : firstMinAction f
  · rfl
  · rw [he] at hm
    exact False.elim ((not_le_of_gt hr) (hm.le.trans (finiteMin_le f false)))

def projectedPolicy (d : Distribution Bool) (n : ℕ) (b : Distribution Bool) : Policy Bool PUnit.{1} n :=
  policyFromBelief (staticKernel Bool Bool) d (projectedAction d) n b

theorem projectedPolicy_at_critical (d : Distribution Bool) (n : ℕ) :
    projectedPolicy d n criticalBelief = repeatAction false n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [projectedPolicy, policyFromBelief, projectedAction_at_critical, repeatAction]
      apply congrArg (Policy.step (Distribution.dirac false))
      funext a o
      cases o
      rw [static_posterior]
      exact ih

/-- The executed projected policy can lose more than the certified table error. -/
theorem projected_policy_loss_gt_table_bound (d : Distribution Bool) :
    7 / 10 < expectedCost (staticKernel Bool Bool) rankingCost 0 (1 / 2) criticalBelief
        (projectedPolicy d 2 criticalBelief) -
      beliefValue (staticKernel Bool Bool) rankingCost 0 (1 / 2) d 2 criticalBelief := by
  rw [projectedPolicy_at_critical, static_beliefValue]
  have hmin : finiteMin (fun a => criticalBelief.mean (fun x => rankingCost x a)) =
      criticalBelief.mean (fun x => rankingCost x true) := by
    refine le_antisymm (finiteMin_le _ true) (le_finiteMin _ fun a => ?_)
    cases a <;> norm_num [criticalBelief, rankingCost, Distribution.mean, Distribution.bernoulli]
  rw [hmin]
  have he : stateCost (staticKernel Bool Bool) rankingCost 0 (1 / 2) (repeatAction false 2) =
      fun x => rankingCost x false * discountWeight (1 / 2) 2 := by
    funext x
    rw [static_repeat_stateCost]
    norm_num
  simp only [expectedCost, he]
  norm_num [criticalBelief, rankingCost, Distribution.mean, Distribution.bernoulli, discountWeight, Finset.sum_range_succ]

end SixPoint

end

end MathLibrary.StochasticControl.PartialObservation.GridExamples
