import MathLibrary.StochasticControl.FiniteHorizon
import Mathlib.Data.Real.Archimedean

/-! A one-stage, one-state model with countably many feasible actions. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.CountableActions

noncomputable section

/-- The index `n` denotes the action `1 / (n + 1)`, which is also its cost. -/
def action_cost (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem action_cost_injective : Function.Injective action_cost := by
  intro n m h
  apply Nat.cast_injective (R := ℝ)
  simpa [action_cost, one_div] using congrArg (fun x : ℝ => x⁻¹) h

theorem action_cost_pos (n : ℕ) : 0 < action_cost n := by
  exact one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem action_cost_le_one (n : ℕ) : action_cost n ≤ 1 := by
  simpa [action_cost] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The set of partial sums of a series indexed starting at zero. -/
def prefix_sums (f : ℕ → ℝ) : Set ℝ := Set.range fun N => ∑ n ∈ Finset.range N, f n

/-- Math Workspace anchor: h-fe4280c47ce30622

An arbitrary law on the countable action set. The sum of its nonnegative masses is the
least upper bound of the finite prefix masses. -/
structure RandomizedAction where
  mass : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ mass n
  total : IsLUB (prefix_sums mass) 1

namespace RandomizedAction

/-- The one-stage expected cost is the sum of the nonnegative weighted costs. Since the
unique state never changes and the terminal cost is zero, this is also the total cost. -/
def expected_cost (p : RandomizedAction) : ℝ :=
  sSup (prefix_sums fun n => p.mass n * action_cost n)

private theorem cost_prefixes_bdd (p : RandomizedAction) :
    BddAbove (prefix_sums fun n => p.mass n * action_cost n) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨N, rfl⟩
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (p.total.1 ⟨N, rfl⟩)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (action_cost_le_one n) (p.nonneg n)

theorem atom_le_expected_cost (p : RandomizedAction) (n : ℕ) :
    p.mass n * action_cost n ≤ p.expected_cost := by
  apply le_csSup_of_le p.cost_prefixes_bdd (show _ ∈ prefix_sums _ from ⟨n + 1, rfl⟩)
  exact Finset.single_le_sum (fun k _ => mul_nonneg (p.nonneg k) (action_cost_pos k).le)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem exists_positive_mass (p : RandomizedAction) : ∃ n, 0 < p.mass n := by
  by_contra h
  have hzero (n : ℕ) : p.mass n = 0 :=
    le_antisymm (le_of_not_gt (fun hn => h ⟨n, hn⟩)) (p.nonneg n)
  have hupper : 0 ∈ upperBounds (prefix_sums p.mass) := by
    rintro _ ⟨N, rfl⟩
    simp [hzero]
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (p.total.2 hupper)

/-- Math Workspace anchor: h-fe4280c47ce30622

Any randomized choice has positive expected cost, bounded below by a positive atom's cost. -/
theorem expected_cost_pos (p : RandomizedAction) : 0 < p.expected_cost := by
  obtain ⟨n, hn⟩ := p.exists_positive_mass
  exact lt_of_lt_of_le (mul_pos hn (action_cost_pos n)) (p.atom_le_expected_cost n)

/-- Selecting one feasible action with probability one. -/
def pure (n : ℕ) : RandomizedAction where
  mass k := if k = n then 1 else 0
  nonneg k := by split <;> norm_num
  total := by
    constructor
    · rintro _ ⟨N, rfl⟩
      by_cases h : n ∈ Finset.range N <;> simp [h]
    · intro b hb
      have h := hb (show (∑ k ∈ Finset.range (n + 1), if k = n then (1 : ℝ) else 0) ∈
        prefix_sums (fun k => if k = n then 1 else 0) from ⟨n + 1, rfl⟩)
      simpa using h

theorem pure_expected_cost (n : ℕ) : (pure n).expected_cost = action_cost n := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨N, rfl⟩
    by_cases h : n ∈ Finset.range N <;> simp [pure, ite_mul, h, (action_cost_pos n).le]
  · simpa [pure] using (pure n).atom_le_expected_cost n

end RandomizedAction

/-- Math Workspace anchor: h-fe4280c47ce30622

Every index whose positive denominator exceeds `1 / ε` gives a cost within `ε` of zero. -/
theorem action_cost_lt_of_lt_index {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 / ε < (n : ℝ) + 1) : action_cost n < ε := by
  exact (one_div_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]) hε).2 hn

theorem exists_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / ε < (n : ℝ) + 1 ∧ action_cost n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 / ε < (n : ℝ) + 1 := by linarith
  exact ⟨n, hn', action_cost_lt_of_lt_index hε hn'⟩

/-- Math Workspace anchor: h-fe4280c47ce30622

The infimum of all randomized costs is zero and is attained by no policy. -/
theorem expected_cost_infimum :
    IsGLB (Set.range RandomizedAction.expected_cost) 0 ∧
    0 ∉ Set.range RandomizedAction.expected_cost := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact p.expected_cost_pos.le
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨n, _, hn⟩ := exists_approximation h
    have hle := hb (Set.mem_range_self (RandomizedAction.pure n))
    rw [RandomizedAction.pure_expected_cost] at hle
    exact (not_lt_of_ge hle) hn
  · rintro ⟨p, hp⟩
    exact p.expected_cost_pos.ne' hp

end

end MathLibrary.StochasticControl.CountableActions
