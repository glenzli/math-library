import MathLibrary.StochasticControl.ContinuousTimeUniformization
import MathLibrary.StochasticControl.RelativeValueIteration
import Mathlib.Data.Fintype.Sigma

/-! Optimal common mass and the normalized average generator equation after uniformization. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ContinuousTime.RateControl

open AverageCost

noncomputable section

universe u v
variable {S : Type u} [Fintype S] [Nonempty S]
variable (m : RateControl.{u, v} S)

private instance actionIndexNonempty : Nonempty (Σ i, m.Action i) :=
  ⟨⟨Classical.arbitrary S, Classical.arbitrary _⟩⟩

variable {Λ : ℝ} (hΛ : 0 < Λ) (bound : ∀ i a, m.exitRate i a ≤ Λ)

/-- Math Workspace anchor: h-12d08d999bf70974

Takes the actual minimum in each column across all feasible state-action rows. -/
def uniformizedColumnMinimum (j : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun r : Σ i, m.Action i => (m.uniformizedRow hΛ r.1 r.2 (bound r.1 r.2)).weight j)

/-- Math Workspace anchor: h-12d08d999bf70974

Each actual row dominates its column minimum. -/
theorem uniformizedColumnMinimum_le (i : S) (a : m.Action i) (j : S) :
    m.uniformizedColumnMinimum hΛ bound j ≤ (m.uniformizedRow hΛ i a (bound i a)).weight j :=
  Finset.inf'_le
    (fun r : Σ i, m.Action i => (m.uniformizedRow hΛ r.1 r.2 (bound r.1 r.2)).weight j)
    (Finset.mem_univ (⟨i, a⟩ : Σ i, m.Action i))

private theorem uniformizedColumnMinimum_nonneg (j : S) :
    0 ≤ m.uniformizedColumnMinimum hΛ bound j := by
  exact Finset.le_inf' _ _ fun r _ => (m.uniformizedRow hΛ r.1 r.2 (bound r.1 r.2)).nonneg j

/-- Math Workspace anchor: h-12d08d999bf70974

Sums the actual column minima to obtain the common mass. -/
def uniformizedCommonMass : ℝ :=
  ∑ j, m.uniformizedColumnMinimum hΛ bound j

/-- Math Workspace anchor: h-12d08d999bf70974

The common mass is an upper bound on every feasible proportion and is attained when positive. -/
theorem uniformizedCommonMass_maximal :
    0 ≤ m.uniformizedCommonMass hΛ bound ∧ m.uniformizedCommonMass hΛ bound ≤ 1 ∧
      (∀ (ν : Distribution S) (ε : ℝ), CommonMinorization (m.uniformizedStage 0 hΛ bound) ν ε →
        ε ≤ m.uniformizedCommonMass hΛ bound) ∧
      (0 < m.uniformizedCommonMass hΛ bound →
        ∃ ν : Distribution S, CommonMinorization (m.uniformizedStage 0 hΛ bound) ν (m.uniformizedCommonMass hΛ bound)) := by
  let i := Classical.arbitrary S
  let a := Classical.arbitrary (m.Action i)
  have hmass₀ : 0 ≤ m.uniformizedCommonMass hΛ bound :=
    Finset.sum_nonneg (fun j _ => m.uniformizedColumnMinimum_nonneg hΛ bound j)
  have hmass₁ : m.uniformizedCommonMass hΛ bound ≤ 1 :=
    (Finset.sum_le_sum fun j _ => m.uniformizedColumnMinimum_le hΛ bound i a j).trans_eq
      (m.uniformizedRow hΛ i a (bound i a)).sum_eq_one
  refine ⟨hmass₀, hmass₁, ?_, ?_⟩
  · intro ν ε h
    calc
      ε = ∑ j, ε * ν.weight j := by rw [← Finset.mul_sum, ν.sum_eq_one, mul_one]
      _ ≤ m.uniformizedCommonMass hΛ bound :=
        Finset.sum_le_sum fun j _ => Finset.le_inf' _ _ fun r _ => h.weight_le r.1 r.2 j
  · intro hmass
    let ν : Distribution S :=
      { weight := fun j => m.uniformizedColumnMinimum hΛ bound j / m.uniformizedCommonMass hΛ bound
        nonneg := fun j => div_nonneg (m.uniformizedColumnMinimum_nonneg hΛ bound j) hmass.le
        sum_eq_one := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hmass.ne' }
    refine ⟨ν, ⟨hmass, hmass₁, fun i a j => ?_⟩⟩
    change m.uniformizedCommonMass hΛ bound *
      (m.uniformizedColumnMinimum hΛ bound j / m.uniformizedCommonMass hΛ bound) ≤
        (m.uniformizedRow hΛ i a (bound i a)).weight j
    rw [mul_div_cancel₀ _ hmass.ne']
    exact m.uniformizedColumnMinimum_le hΛ bound i a j

/-- Math Workspace anchor: h-40c3d5347ccfa5fe

The exact established contraction applies to the original uniformized action rows. -/
theorem uniformized_average_span_contraction {ν : Distribution S} {ε : ℝ}
    (hν : CommonMinorization (m.uniformizedStage 0 hΛ bound) ν ε) (f g : S → ℝ) :
    let M := m.uniformizedStage 0 hΛ bound
    span (average_bellman M f - average_bellman M g) ≤ (1 - ε) * span (f - g) :=
  bellman_span_contraction hν f g

/-- Math Workspace anchor: h-40c3d5347ccfa5fe

The maximal actual common probability gives the stated contraction bound. -/
theorem uniformized_average_span_contraction_maximal (hmass : 0 < m.uniformizedCommonMass hΛ bound)
    (f g : S → ℝ) :
    let M := m.uniformizedStage 0 hΛ bound
    span (average_bellman M f - average_bellman M g) ≤ (1 - m.uniformizedCommonMass hΛ bound) * span (f - g) := by
  obtain ⟨ν, hν⟩ := (m.uniformizedCommonMass_maximal hΛ bound).2.2.2 hmass
  exact m.uniformized_average_span_contraction hΛ bound hν f g

omit [Nonempty S] in
/-- Math Workspace anchor: h-c994b3199dfd6a0f

A per-ring average solution is exactly the original unit-time generator solution. -/
theorem average_generator_equation_iff (g : ℝ) (h : S → ℝ) :
    AverageSolution (m.uniformizedStage 0 hΛ bound) (g / Λ) h ↔
      ∀ i, g = m.generatorMinimum h i := by
  let M := m.uniformizedStage 0 hΛ bound
  have he (i : S) : Λ * average_bellman M h i - Λ * h i = m.generatorMinimum h i := by
    have hh := m.uniformized_bellman_identity_of_pos_sum (ρ := 0) (by simpa only [zero_add] using hΛ) hΛ bound h i
    simpa only [zero_add, uniformizedDiscount, div_self hΛ.ne', bellman_discount_one] using hh
  have hg := mul_div_cancel₀ g hΛ.ne'
  constructor
  · intro hh i
    have hi := hh i
    change g / Λ + h i = average_bellman M h i at hi
    nlinarith only [he i, hg, congrArg (fun v : ℝ => Λ * v) hi]
  · intro hh i
    change g / Λ + h i = average_bellman M h i
    have hprod : Λ * (g / Λ + h i - average_bellman M h i) = 0 := by
      nlinarith only [he i, hg, hh i]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hΛ.ne')

/-- Math Workspace anchor: h-c994b3199dfd6a0f

There is a unique normalized bias and unit-time gain under the original minorization. -/
theorem normalized_average_generator_solution {ν : Distribution S} {ε : ℝ}
    (hν : CommonMinorization (m.uniformizedStage 0 hΛ bound) ν ε) (z : S) :
    ∃! gh : ℝ × (S → ℝ), gh.2 z = 0 ∧ ∀ i, gh.1 = m.generatorMinimum gh.2 i := by
  let M := m.uniformizedStage 0 hΛ bound
  obtain ⟨h, ⟨hz, havg⟩, huniq⟩ := normalized_average_solution hν z
  let g := Λ * average_bellman M h z
  have hg : g / Λ = average_bellman M h z := by
    dsimp only [g]
    exact mul_div_cancel_left₀ _ hΛ.ne'
  have he : AverageSolution M (g / Λ) h := hg.symm ▸ havg
  refine ⟨(g, h), ⟨hz, (m.average_generator_equation_iff hΛ bound g h).mp he⟩, ?_⟩
  rintro ⟨c, v⟩ ⟨hvz, hv⟩
  have hvc := (m.average_generator_equation_iff hΛ bound c v).mpr hv
  have hc := (normalized_solution_is_fixed hvz hvc).2
  have hvavg : AverageSolution M (average_bellman M v z) v := hc ▸ hvc
  have hvh := huniq v ⟨hvz, hvavg⟩
  refine Prod.ext ?_ hvh
  rw [hvh, ← hg] at hc
  exact (div_left_inj' hΛ.ne').mp hc

/-- Math Workspace anchor: h-c994b3199dfd6a0f

Changing the reference subtracts one common bias constant and leaves the gain unchanged. -/
theorem average_generator_change_reference {ν : Distribution S} {ε : ℝ}
    (hν : CommonMinorization (m.uniformizedStage 0 hΛ bound) ν ε) (z : S)
    (g : ℝ) (h : S → ℝ) (hh : ∀ i, g = m.generatorMinimum h i) :
    let hz := normalize z h
    (hz z = 0 ∧ ∀ i, g = m.generatorMinimum hz i) ∧
      ∀ (g' : ℝ) (h' : S → ℝ), h' z = 0 → (∀ i, g' = m.generatorMinimum h' i) →
        g' = g ∧ h' = hz := by
  let hz := normalize z h
  have hnorm : ∀ i, g = m.generatorMinimum hz i := by
    intro i
    rw [hh i]
    simp only [generatorMinimum, generatorAction, hz, AverageCost.normalize, sub_sub_sub_cancel_right]
  refine ⟨⟨normalize_at z h, hnorm⟩, fun g' h' h'z hgen => ?_⟩
  obtain ⟨gh, -, huniq⟩ := m.normalized_average_generator_solution hΛ bound hν z
  have he := (huniq (g', h') ⟨h'z, hgen⟩).trans (huniq (g, hz) ⟨normalize_at z h, hnorm⟩).symm
  exact Prod.mk.inj he

end

end MathLibrary.StochasticControl.ContinuousTime.RateControl
