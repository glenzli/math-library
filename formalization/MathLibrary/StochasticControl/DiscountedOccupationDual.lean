import MathLibrary.StochasticControl.DiscountedOccupation

/-! Primal and dual certificates for normalized discounted occupation tables. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost.Kernel (induced_strategy)

namespace MathLibrary.StochasticControl.Discounted.Occupation

universe u v

noncomputable section

variable {S : Type u} [Fintype S] {m : Stage.{u, v} S}

variable (m) in
def slack (β : ℝ) (v : S → ℝ) (i : Cell m) : ℝ :=
  action_value m β v i.1 i.2 - v i.1

variable (m) in
/-- Math Workspace anchor: h-5923fb151e8184d4

The action-wise Bellman inequalities. -/
def DualFeasible (β : ℝ) (v : S → ℝ) : Prop := ∀ i, 0 ≤ slack m β v i

def dualValue (β : ℝ) (ν : Distribution S) (v : S → ℝ) : ℝ := (1 - β) * ν.mean v

theorem dualFeasible_iff_le_bellman (β : ℝ) (v : S → ℝ) :
    DualFeasible m β v ↔ v ≤ bellman m β v := by
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := exists_minimizing_action m β v x
    rw [← ha]
    exact sub_nonneg.mp (h ⟨x, a⟩)
  · intro h i
    exact sub_nonneg.mpr ((h i.1).trans (bellman_le m β v i.1 i.2))

private theorem sum_row (d : Table m) (v : S → ℝ) :
    ∑ i, d i * v i.1 = ∑ x, rowMass d x * v x := by
  simp only [Fintype.sum_sigma, rowMass, Finset.sum_mul]

private theorem sum_incoming (d : Table m) (v : S → ℝ) :
    ∑ i, d i * (m.transition i.1 i.2).mean v = ∑ x, incoming d x * v x := by
  simp only [Distribution.mean, incoming, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem flow_test {β : ℝ} {ν : Distribution S} {d : Table m}
    (hd : Feasible β ν d) (v : S → ℝ) :
    ∑ x, rowMass d x * v x = dualValue β ν v + β * ∑ x, incoming d x * v x := by
  simp only [hd.2, dualValue, Distribution.mean, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Math Workspace anchor: h-a187d9218549c4f8

The gap equals the occupation-weighted Bellman slack. -/
theorem gap_identity {β : ℝ} {ν : Distribution S} {d : Table m}
    (hd : Feasible β ν d) (v : S → ℝ) :
    tableCost m d - dualValue β ν v = ∑ i, d i * slack m β v i := by
  have hscale : ∑ i, d i * (β * (m.transition i.1 i.2).mean v) =
      β * ∑ i, d i * (m.transition i.1 i.2).mean v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [tableCost, slack, action_value_eq, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hscale, sum_incoming, sum_row, flow_test hd]
  ring

theorem weak_duality {β : ℝ} {ν : Distribution S} {d : Table m} {v : S → ℝ}
    (hd : Feasible β ν d) (hv : DualFeasible m β v) :
    dualValue β ν v ≤ tableCost m d := by
  rw [← sub_nonneg, gap_identity hd]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hd.1 i) (hv i)

theorem gap_eq_zero_iff {β : ℝ} {ν : Distribution S} {d : Table m} {v : S → ℝ}
    (hd : Feasible β ν d) (hv : DualFeasible m β v) :
    tableCost m d = dualValue β ν v ↔ ∀ i, 0 < d i → slack m β v i = 0 := by
  classical
  rw [← sub_eq_zero, gap_identity hd,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hd.1 i) (hv i))]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero]
  constructor
  · intro h i hi
    exact (h i).resolve_left hi.ne'
  · intro h i
    obtain hi | hi := (hd.1 i).eq_or_lt
    · exact Or.inl hi.symm
    · exact Or.inr (h i hi)

theorem zero_gap_optimal {β : ℝ} {ν : Distribution S} {d : Table m} {v : S → ℝ}
    (hd : Feasible β ν d) (hv : DualFeasible m β v) (he : tableCost m d = dualValue β ν v) :
    IsLeast (tableCost m '' {d | Feasible β ν d}) (tableCost m d) ∧
      IsGreatest (dualValue β ν '' {v | DualFeasible m β v}) (dualValue β ν v) := by
  constructor
  · refine ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨d', hd', rfl⟩
    exact he.le.trans (weak_duality hd' hv)
  · refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨v', hv', rfl⟩
    exact (weak_duality hd hv').trans he.le

theorem optimal_cost_sub_le_gap {β : ℝ} {ν : Distribution S} {d d' : Table m} {v : S → ℝ}
    (hd' : Feasible β ν d') (hv : DualFeasible m β v) :
    tableCost m d - tableCost m d' ≤ tableCost m d - dualValue β ν v :=
  sub_le_sub_left (weak_duality hd' hv) _

/-- The Bellman fixed point and an actual deterministic greedy strategy attain both extrema. -/
theorem greedy_optimal_certificate [Nonempty S] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) {v : S → ℝ} (hv : bellman m β v = v) :
    ∃ μ : (x : S) → m.Action x,
      let d := occupation β ν (fun _ => Strategy.stationary μ)
      Feasible β ν d ∧ DualFeasible m β v ∧
        tableCost m d = dualValue β ν v ∧
        IsLeast (tableCost m '' {d | Feasible β ν d}) (dualValue β ν v) ∧
        IsGreatest (dualValue β ν '' {v | DualFeasible m β v}) (dualValue β ν v) := by
  classical
  choose μ hm using fun x => exists_minimizing_action m β v x
  use μ
  dsimp only
  let d := occupation β ν (fun _ => Strategy.stationary μ)
  have hd : Feasible β ν d := occupation_feasible hβ hβ' ν _
  have hdv : DualFeasible m β v := (dualFeasible_iff_le_bellman β v).mpr hv.ge
  have hz : tableCost m d = dualValue β ν v := (gap_eq_zero_iff hd hdv).2 fun ⟨x, a⟩ hi => by
    have ha : a = μ x := by
      by_contra hne
      have hfa : d ⟨x, a⟩ = rowMass d x * (Distribution.dirac (μ x)).weight a :=
        occupation_stationary_factor hβ hβ' ν (fun x => Distribution.dirac (μ x)) x a
      exact hi.ne' (by simpa [Distribution.dirac, hne] using hfa)
    subst a
    exact sub_eq_zero.mpr ((hm x).trans (congrFun hv x))
  obtain ⟨hl, hh⟩ := zero_gap_optimal hd hdv hz
  exact ⟨hd, hdv, hz, hz ▸ hl, hh⟩

theorem discounted_occupation_optima [Nonempty S] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ν : Distribution S) :
    ∃ v : S → ℝ, bellman m β v = v ∧
      IsLeast (tableCost m '' {d | Feasible β ν d}) (dualValue β ν v) ∧
      IsGreatest (dualValue β ν '' {v | DualFeasible m β v}) (dualValue β ν v) := by
  obtain ⟨v, hv, _⟩ := bellman_fixed_point m hβ hβ'
  obtain ⟨_, _, _, _, hl, hh⟩ := greedy_optimal_certificate hβ hβ' ν hv
  exact ⟨v, hv, hl, hh⟩

theorem bellman_sub_const (β : ℝ) (v : S → ℝ) (k : ℝ) (x : S) :
    bellman m β (fun y => v y - k) x = bellman m β v x - β * k := by
  have haction (a : m.Action x) :
      action_value m β (fun y => v y - k) x a = action_value m β v x a - β * k := by
    rw [action_value_eq, action_value_eq, (m.transition x a).mean_sub v (fun _ => k),
      Distribution.mean_const]
    ring
  obtain ⟨a, ha⟩ := exists_minimizing_action m β v x
  obtain ⟨b, hb⟩ := exists_minimizing_action m β (fun y => v y - k) x
  apply le_antisymm
  · calc
      bellman m β (fun y => v y - k) x ≤ action_value m β (fun y => v y - k) x a :=
        bellman_le m β (fun y => v y - k) x a
      _ = bellman m β v x - β * k := by rw [haction, ha]
  · calc
      bellman m β v x - β * k ≤ action_value m β v x b - β * k :=
        sub_le_sub_right (bellman_le m β v x b) _
      _ = bellman m β (fun y => v y - k) x := (haction b).symm.trans hb

/-- Math Workspace anchor: h-2dc9e1d9cc42a792

The shift by the residual radius yields a feasible lower-cost certificate with exact objective. -/
theorem residual_dual_certificate [Nonempty S] {β ε : ℝ} (hβ' : β < 1) (ν : Distribution S)
    (v : S → ℝ) (hr : sup_norm (bellman m β v - v) ≤ ε) :
    let lower := fun x => v x - ε / (1 - β)
    DualFeasible m β lower ∧ dualValue β ν lower = dualValue β ν v - ε ∧
      ∀ d : Table m, Feasible β ν d → dualValue β ν v - ε ≤ tableCost m d := by
  let k := ε / (1 - β)
  have hk : (1 - β) * k = ε := by
    have hn : 1 - β ≠ 0 := sub_ne_zero.mpr hβ'.ne'
    dsimp [k]
    field_simp
  have hf : DualFeasible m β (fun x => v x - k) := by
    apply (dualFeasible_iff_le_bellman β _).2
    intro x
    rw [bellman_sub_const]
    have hx : |bellman m β v x - v x| ≤ ε := (abs_le_sup_norm _ x).trans hr
    linarith only [(abs_le.mp hx).1, hk]
  have he : dualValue β ν (fun x => v x - k) = dualValue β ν v - ε := by
    rw [dualValue, dualValue, ν.mean_sub v (fun _ => k), Distribution.mean_const, mul_sub, hk]
  exact ⟨hf, he, fun d hd => he ▸ weak_duality hd hf⟩

end

end MathLibrary.StochasticControl.Discounted.Occupation
