import MathLibrary.NetworkFlow.CapacityScalingExecutionSpec
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

/-! # Why integral scaling stops correctly and how rationals reduce to it -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.CapacityScalingRational

open Network CapacityScaling

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Both the capacity inequalities and all internal balances are homogeneous.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem scale_feasible_iff (G : Network V E) {s t : V} {cap f : E → ℝ}
    {c : ℝ} (positive : 0 < c) :
    G.FeasibleFlow s t (c • cap) (c • f) ↔ G.FeasibleFlow s t cap f := by
  constructor
  · intro feasible
    refine ⟨fun e => ?_, fun v hs ht => ?_⟩
    have bounds := feasible.1 e
    change 0 ≤ c * f e ∧ c * f e ≤ c * cap e at bounds
    exact ⟨(mul_le_mul_iff_right₀ positive).mp (by simpa using bounds.1),
      (mul_le_mul_iff_right₀ positive).mp bounds.2⟩
    have balance := feasible.2 v hs ht
    rw [G.divergence_smul] at balance
    exact (mul_eq_zero.mp balance).resolve_left (ne_of_gt positive)
  · intro feasible
    refine ⟨fun e => ?_, fun v hs ht => ?_⟩
    change 0 ≤ c * f e ∧ c * f e ≤ c * cap e
    exact ⟨mul_nonneg positive.le (feasible.1 e).1,
      (mul_le_mul_iff_right₀ positive).mpr (feasible.1 e).2⟩
    rw [G.divergence_smul, feasible.2 v hs ht, mul_zero]

/-- Descaling preserves maximum flow against every real feasible competitor.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem descale_maximum (G : Network V E) {s t : V} {cap scaled : E → ℝ}
    {c : ℝ} (positive : 0 < c) (maximum : G.IsMaximumFlow s t (c • cap) scaled) :
    G.IsMaximumFlow s t cap (c⁻¹ • scaled) := by
  have rescale : c • (c⁻¹ • scaled) = scaled := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt positive), one_smul]
  refine ⟨(scale_feasible_iff G positive).mp ?_, fun other feasible => ?_⟩
  · rw [rescale]
    exact maximum.1
  · have comparison := maximum.2 (c • other) ((scale_feasible_iff G positive).mpr feasible)
    rw [← rescale] at comparison
    simp only [flow_value, G.divergence_smul] at comparison ⊢
    exact (mul_le_mul_iff_right₀ positive).mp comparison

/-- The least common multiple of all reduced denominators, including the empty
family where the least common multiple is one.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
def commonDenominator (q : E → ℚ) : ℕ :=
  Finset.univ.lcm fun e => (q e).den

/-- Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem denominator_dvd (q : E → ℚ) (e : E) : (q e).den ∣ commonDenominator q :=
  Finset.dvd_lcm (Finset.mem_univ e)

private theorem commonDenominator_dvd_product (q : E → ℚ) :
    commonDenominator q ∣ ∏ e, (q e).den :=
  Finset.lcm_dvd fun _ he => Finset.dvd_prod_of_mem (fun e => (q e).den) he

/-- Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem commonDenominator_positive (q : E → ℚ) : 0 < commonDenominator q := by
  have positive : 0 < ∏ e, (q e).den :=
    Finset.prod_pos fun e _ => (q e).den_pos
  have divides := commonDenominator_dvd_product q
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at divides
  exact (ne_of_gt positive) (Nat.eq_zero_of_zero_dvd divides)

/-- Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem commonDenominator_empty (q : E → ℚ) [IsEmpty E] :
    commonDenominator q = 1 := by
  simp [commonDenominator]

/-- For a nonempty family, binary width of the least common multiple is bounded
by the sum of the actual denominator widths.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem denominator_bit_bound (q : E → ℚ) [Nonempty E] :
    Nat.log 2 (commonDenominator q) + 1 ≤ ∑ e, (Nat.log 2 (q e).den + 1) := by
  have pointwise : ∀ e, (q e).den < 2 ^ (Nat.log 2 (q e).den + 1) :=
    fun e => Nat.lt_pow_succ_log_self (by decide) (q e).den
  have product : (∏ e, (q e).den) < 2 ^ (∑ e, (Nat.log 2 (q e).den + 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_lt_prod_of_nonempty (fun e _ => (q e).den_pos)
      (fun e _ => pointwise e) Finset.univ_nonempty
  have positive : 0 < ∏ e, (q e).den :=
    Finset.prod_pos fun e _ => (q e).den_pos
  have small := (Nat.le_of_dvd positive (commonDenominator_dvd_product q)).trans_lt product
  exact Nat.log_lt_of_lt_pow (ne_of_gt (commonDenominator_positive q)) small

/-- The rescaled input can be calculated entirely in naturals.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
def clearedCapacity (q : ℚ) (multiplier : ℕ) : ℕ :=
  q.num.toNat * (multiplier / q.den)

/-- Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem clearedCapacity_exact (q : ℚ) (nonnegative : 0 ≤ q) {multiplier : ℕ}
    (divides : q.den ∣ multiplier) :
    (clearedCapacity q multiplier : ℝ) = (multiplier : ℝ) * (q : ℝ) := by
  obtain ⟨k, rfl⟩ := divides
  have numerator : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonnegative)
  have nonzero : (q.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt q.den_pos)
  rw [clearedCapacity, Nat.mul_div_cancel_left _ q.den_pos,
    Nat.cast_mul, Nat.cast_mul, numerator, Rat.cast_def]
  field_simp

/-- Exercise 7.4: run the actual integer program on the exactly rescaled inputs,
then divide the returned arc flows by the common denominator.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem rational_solver_correct {n m : ℕ} (G : IndexedNetwork n m)
    (q : Fin m → ℚ) (nonnegative : ∀ e, 0 ≤ q e) (source target : Fin n)
    (distinct : source ≠ target) :
    let scale := commonDenominator q
    let input := Vector.ofFn (fun e => clearedCapacity (q e) scale)
    let out := solve G input source target
    out.done = true ∧
      G.network.IsMaximumFlow source target (fun e => (q e : ℝ)) ((scale : ℝ)⁻¹ • asReal out.state.flow) ∧
      out.stages = (if upperCapacity input = 0 then 0 else Nat.log 2 (upperCapacity input) + 1) := by
  let scale := commonDenominator q
  let input := Vector.ofFn (fun e => clearedCapacity (q e) scale)
  have positive : 0 < (scale : ℝ) := by exact_mod_cast commonDenominator_positive q
  have capacities : asReal (integralCapacity input) = (scale : ℝ) • (fun e => (q e : ℝ)) := by
    funext e
    change ((integralCapacity input).get e : ℝ) = (scale : ℝ) * (q e : ℝ)
    simpa [integralCapacity, input, Vector.get] using
      clearedCapacity_exact (q e) (nonnegative e) (denominator_dvd q e)
  obtain ⟨done, maximum, stages, _⟩ :=
    solveBase_correct G input source target distinct 2 (by decide)
  rw [capacities] at maximum
  exact ⟨done, descale_maximum G.network positive maximum, stages⟩

/-- Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
def singleArc : Network (Fin 2) (Fin 1) where
  tail _ := 0
  head _ := 1

private theorem singleArc_value (f : Fin 1 → ℝ) : singleArc.flow_value 0 f = f 0 := by
  simp [singleArc, flow_value, divergence, outflow, inflow]

/-- The one-arc 3/4 example stops at threshold one, even though it admits a
strictly better flow of value 3/4.

Math Workspace anchor: h-8e2bbd2a1684dbe0 -/
theorem fractional_counterexample :
    let capacity : Fin 1 → ℝ := fun _ => 3 / 4
    singleArc.FeasibleFlow 0 1 capacity 0 ∧
      ¬ singleArc.ThresholdReachable capacity 0 1 0 1 ∧
      ¬ singleArc.IsMaximumFlow 0 1 capacity 0 ∧
      singleArc.IsMaximumFlow 0 1 capacity capacity ∧
      singleArc.flow_value 0 capacity = 3 / 4 := by
  let capacity : Fin 1 → ℝ := fun _ => 3 / 4
  have capacityPositive : 0 ≤ (3 / 4 : ℝ) := by norm_num
  have zeroGood : singleArc.FeasibleFlow 0 1 capacity 0 := by
    simp [FeasibleFlow, divergence, outflow, inflow, capacity, capacityPositive]
  have fullGood : singleArc.FeasibleFlow 0 1 capacity capacity := by
    refine ⟨fun _ => ⟨capacityPositive, le_rfl⟩, fun v hs ht => ?_⟩
    fin_cases v
    · exact (hs rfl).elim
    · exact (ht rfl).elim
  have noStep (a b : Fin 2) : ¬ singleArc.ThresholdStep capacity 0 1 a b := by
    rintro ⟨label, _, _, enough⟩
    cases label <;> norm_num [capacity, cost_residual_capacity] at enough
  have noRoute : ¬ singleArc.ThresholdReachable capacity 0 1 0 1 := by
    have every (v : Fin 2) (route : singleArc.ThresholdReachable capacity 0 1 0 v) :
        (0 : Fin 2) = v := by
      induction route with
      | refl => rfl
      | tail _ step _ => exact (noStep _ _ step).elim
    exact fun route => (by decide : (0 : Fin 2) ≠ 1) (every 1 route)
  refine ⟨zeroGood, noRoute, ?_, ⟨fullGood, fun f feasible => ?_⟩, singleArc_value _⟩
  · intro impossible
    have bound := impossible.2 capacity fullGood
    rw [singleArc_value, singleArc_value] at bound
    norm_num [capacity] at bound
  · rw [singleArc_value, singleArc_value]
    exact (feasible.1 0).2

end MathLibrary.NetworkFlow.CapacityScalingRational
