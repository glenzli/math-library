import MathLibrary.StochasticControl.AbelCesaro
import MathLibrary.StochasticControl.BlackwellOptimality
import MathLibrary.StochasticControl.DiscountedOccupation
import MathLibrary.StochasticControl.MultichainPoisson

/-! Blackwell optimality implies expected upper-average optimality for history strategies. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.Discounted

open AverageCost Occupation

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S] {m : Stage S} {x : S}

/-- The true running-cost expectation of a history strategy at a fixed round. -/
def expectedStepCost (π : Strategy m x) (n : ℕ) : ℝ :=
  (jointAfter π n History.start).mean (fun i => m.cost i.1 i.2)

theorem expectedStepCost_abs_le (π : Strategy m x) (n : ℕ) :
    |expectedStepCost π n| ≤ max_cost m := by
  let p := jointAfter π n History.start
  rw [abs_le]
  constructor
  · simpa only [expectedStepCost, Distribution.mean_const] using
      mean_mono p (f := fun _ => -max_cost m) (g := fun i => m.cost i.1 i.2)
        (fun i => (abs_le.mp (abs_cost_le_max m i.1 i.2)).1)
  · simpa only [expectedStepCost, Distribution.mean_const] using
      mean_mono p (f := fun i => m.cost i.1 i.2) (g := fun _ => max_cost m)
        (fun i => (abs_le.mp (abs_cost_le_max m i.1 i.2)).2)

/-- Math Workspace anchor: h-2b5c0a41178a1721

The Abel sum of history-law stage means is the normalized actual discounted value. -/
theorem normalizedDiscountedSum_expectedStepCost (π : Strategy m x) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    normalizedDiscountedSum β (expectedStepCost π) = (1 - β) * infinite_cost β π := by
  rw [normalizedDiscountedSum, infinite_cost_eq_joint_series hβ₀ hβ₁ π]
  rfl

omit [Nonempty S] in
private theorem stationary_stepCost_from_history (d : (y : S) → m.Action y) (n : ℕ)
    {t : ℕ} {y : S} (h : History m x t y) :
    (jointAfter (Strategy.stationary d) n h).mean (fun i => m.cost i.1 i.2) =
      (Kernel.power (fun z => m.transition z (d z)) n).expect (fun z => m.cost z (d z)) y := by
  induction n generalizing t y with
  | zero =>
    rw [Kernel.power_zero_expect]
    change (mix (Distribution.dirac (d y)) (fun a => Distribution.dirac (⟨y, a⟩ : Cell m))).mean _ = _
    rw [mean_mix, Distribution.mean_dirac, Distribution.mean_dirac]
  | succ n ih =>
    simp only [jointAfter, Strategy.stationary, mean_mix, Distribution.mean_dirac, ih, Kernel.power_succ_expect]
    rfl

/-- Math Workspace anchor: h-b016e8b7365e84bb

The actual stationary running averages converge to the induced chain gain. -/
theorem stationary_expected_average_tendsto (d : (y : S) → m.Action y) (x : S) :
    Tendsto (cesaroMean (expectedStepCost (Strategy.stationary d : Strategy m x))) atTop
      (𝓝 (Kernel.recurrentProjection (fun z => m.transition z (d z))
        (fun z => m.cost z (d z)) x)) := by
  have h := (Kernel.multichain_expected_average (fun z => m.transition z (d z))
    (fun z => m.cost z (d z)) x).comp (tendsto_add_atTop_nat 1)
  have he (n : ℕ) :
      cesaroMean (expectedStepCost (Strategy.stationary d : Strategy m x)) n =
        Kernel.ledger (fun z => m.transition z (d z)) (fun z => m.cost z (d z)) (n + 1) x / (n + 1 : ℝ) := by
    rw [cesaroMean, Kernel.ledger]
    simp only [expectedStepCost, stationary_stepCost_from_history]
  convert h using 1
  funext n
  simpa only [Function.comp_apply, Nat.cast_succ] using he n

/-- Math Workspace anchor: h-b016e8b7365e84bb

Any Blackwell-optimal table attains the least upper expected average. -/
theorem average_optimality_of_blackwell (d : (y : S) → m.Action y) {a : ℝ}
    (ha₁ : a < 1)
    (hopt : ∀ β ∈ Set.Ioo a 1, ∀ (s : S) (π : Strategy m s),
      infinite_cost β (Strategy.stationary d : Strategy m s) ≤ infinite_cost β π)
    (s : S) :
    IsLeast (Set.range fun π : Strategy m s => limsup (cesaroMean (expectedStepCost π)) atTop)
      (Kernel.recurrentProjection (fun z => m.transition z (d z)) (fun z => m.cost z (d z)) s) := by
  let g := Kernel.recurrentProjection (fun z => m.transition z (d z)) (fun z => m.cost z (d z)) s
  let q : Strategy m s := Strategy.stationary d
  have hstat : Tendsto (cesaroMean (expectedStepCost q)) atTop (𝓝 g) :=
    stationary_expected_average_tendsto d s
  refine ⟨⟨q, hstat.limsup_eq⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  have hAbel := abel_tendsto_of_cesaro_tendsto (expectedStepCost_abs_le q) hstat
  let F := 𝓝[Set.Ioo (0 : ℝ) 1] 1
  letI : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have htail : ∀ᶠ β in F, β ∈ Set.Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hcut : ∀ᶠ β in F, a < β := (eventually_gt_nhds ha₁).filter_mono nhdsWithin_le_nhds
  have hle : ∀ᶠ β in F, normalizedDiscountedSum β (expectedStepCost q) ≤
      normalizedDiscountedSum β (expectedStepCost π) := by
    filter_upwards [htail, hcut] with β hβ hβa
    rw [normalizedDiscountedSum_expectedStepCost q hβ.1.le hβ.2,
      normalizedDiscountedSum_expectedStepCost π hβ.1.le hβ.2]
    exact mul_le_mul_of_nonneg_left (hopt β ⟨hβa, hβ.2⟩ s π) (sub_nonneg.mpr hβ.2.le)
  have hb : F.IsBoundedUnder (· ≤ ·) (fun β => normalizedDiscountedSum β (expectedStepCost π)) :=
    isBoundedUnder_of_eventually_le (htail.mono fun _ hβ =>
      (abs_le.mp (discountedSum_abs_le (expectedStepCost_abs_le π) hβ.1.le hβ.2)).2)
  have hlim := limsup_le_limsup hle hAbel.isCoboundedUnder_le hb
  rw [hAbel.limsup_eq] at hlim
  exact hlim.trans (abel_cesaro_liminf_limsup (expectedStepCost_abs_le π)).2

/-- Math Workspace anchor: h-b016e8b7365e84bb

A deterministic stationary table attains this optimum at every initial state. -/
theorem blackwell_average_optimality (m : Stage S) :
    ∃ d : (x : S) → m.Action x, ∀ s : S,
      IsLeast (Set.range fun π : Strategy m s => limsup (cesaroMean (expectedStepCost π)) atTop)
        (Kernel.recurrentProjection (fun z => m.transition z (d z)) (fun z => m.cost z (d z)) s) := by
  obtain ⟨d, a, _, ha₁, hopt⟩ := blackwell_optimality m
  exact ⟨d, average_optimality_of_blackwell d ha₁ hopt⟩

end

end MathLibrary.StochasticControl.Discounted
