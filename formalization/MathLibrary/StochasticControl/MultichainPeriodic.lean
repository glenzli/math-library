import MathLibrary.StochasticControl.MultichainPoisson
import MathLibrary.StochasticControl.PoissonExamples

/-! The alternating chain with running costs one and three from Chapter 9. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.AverageCost.MultichainExamples

noncomputable section

private theorem projection_eq_stationary_mean {S : Type*} [Fintype S] [Nonempty S]
    {P : Kernel S} (hI : P.Irreducible) {ρ : Distribution S} (hρ : P.Stationary ρ)
    (f : S → ℝ) : P.recurrentProjection f = fun _ => ρ.mean f := by
  obtain ⟨g, hg⟩ := Kernel.harmonic_constant hI (P.expect_recurrentProjection f)
  obtain ⟨h, ⟨hh, _⟩, _⟩ := P.multichain_poisson f
  rw [hg] at hh
  have hp : Poisson P f g h := fun x => congrFun hh x
  rw [stationary_mean_poisson hρ hp]
  exact hg

def alternatingCost (x : Bool) : ℝ := if x then 3 else 1

def alternatingBias (x : Bool) : ℝ := if x then 1 / 2 else -1 / 2

/-- Math Workspace anchor: h-851ad6a6c2b4f546

The alternating chain has the unique uniform stationary distribution. -/
theorem alternating_stationary_weights :
    ∃! ρ : Distribution Bool,
      swap_kernel.Stationary ρ ∧ ρ.weight false = 1 / 2 ∧ ρ.weight true = 1 / 2 := by
  obtain ⟨ρ, _, huniq⟩ := stationary_exists_unique swap_kernel swap_irreducible
  exact ⟨uniform_bool, ⟨swap_stationary, uniform_bool_weights⟩, fun p hp =>
    (huniq p hp.1).trans (huniq uniform_bool swap_stationary).symm⟩

/-- Math Workspace anchor: h-851ad6a6c2b4f546

The given costs have gain two and centered bias minus one half and one half. -/
theorem alternating_gain_and_bias :
    swap_kernel.recurrentProjection alternatingCost = (fun _ => (2 : ℝ)) ∧
      alternatingBias - swap_kernel.expect alternatingBias = alternatingCost - (fun _ => 2) ∧
      swap_kernel.recurrentProjection alternatingBias = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [projection_eq_stationary_mean swap_irreducible swap_stationary, uniform_bool,
      Distribution.mean_bernoulli]
    norm_num [alternatingCost]
  · funext x
    have he : swap_kernel.expect alternatingBias x = alternatingBias (!x) :=
      Distribution.mean_dirac _ _
    rcases x with _ | _ <;> simp [Pi.sub_apply, he, alternatingBias, alternatingCost] <;> norm_num
  · rw [projection_eq_stationary_mean swap_irreducible swap_stationary, uniform_bool,
      Distribution.mean_bernoulli]
    norm_num [alternatingBias]
    rfl

/-- Math Workspace anchor: h-851ad6a6c2b4f546

The centered ledger is zero at even horizons and minus one at odd horizons. -/
theorem alternating_centered_ledger (N : ℕ) :
    swap_kernel.ledger alternatingCost N false - (N : ℝ) * 2 =
      if N % 2 = 0 then 0 else -1 := by
  have hh : alternatingBias - swap_kernel.expect alternatingBias =
      alternatingCost - swap_kernel.recurrentProjection alternatingCost := by
    rw [alternating_gain_and_bias.1]
    exact alternating_gain_and_bias.2.1
  rw [swap_kernel.multichain_poisson_ledger hh, alternating_gain_and_bias.1, swap_power_expect]
  by_cases h : N % 2 = 0
  · simp [h, alternatingBias]
  · simp [h, alternatingBias]
    ring

/-- Math Workspace anchor: h-cf6125eeade89800

The centered alternating ledger has no limit, while the average tends to two. -/
theorem alternating_centered_ledger_no_limit :
    (¬ ∃ l : ℝ, Tendsto (fun N : ℕ => swap_kernel.ledger alternatingCost N false - (N : ℝ) * 2)
      atTop (𝓝 l)) ∧
      Tendsto (fun N : ℕ => swap_kernel.ledger alternatingCost N false / N) atTop (𝓝 2) := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl) (1 / 3) (by norm_num)
    have h₀ := hN (2 * N) (by omega)
    have h₁ := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, alternating_centered_ledger, if_pos (by omega)] at h₀
    rw [Real.dist_eq, alternating_centered_ledger, if_neg (by omega)] at h₁
    linarith only [(abs_lt.mp h₀).2, (abs_lt.mp h₁).1]
  · simpa only [alternating_gain_and_bias.1] using
      swap_kernel.multichain_expected_average alternatingCost false

end

end MathLibrary.StochasticControl.AverageCost.MultichainExamples
