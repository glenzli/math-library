import MathLibrary.Analysis.GevreyFourier.PeriodicFourierTruncation

namespace MathLibrary.Analysis

open Set
open scoped ContDiff ENat

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

/-- The explicit constant in Exercise 33.4 is the half-decay moment times
the coefficient prefactor, and works at every truncation index.

Math Workspace anchor: h-655ed671d66ea3a8
-/
theorem periodic_fourier_truncation_explicit_constant {f : ℝ → ℂ} {C c s : ℝ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hc : 0 < c) (hs : 1 ≤ s)
    (hCoeff : ∀ k : ℤ, ‖C₂π f k‖ ≤ C * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) (j : ℕ) :
    let w (k : ℤ) := |(k : ℝ)| ^ j * Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))
    let Cj := C * ∑' k : ℤ, w k
    w 0 = (if j = 0 then 1 else 0) ∧ Summable w ∧ 0 ≤ Cj ∧ (0 < C → 0 < Cj) ∧
      ∀ N : ℕ,
        (∀ t : ℝ, ‖iteratedDeriv j (f - twoPiFourierPartialSum f N) t‖ ≤
          Cj * Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s))) ∧
        sSup (range (fun t : ℝ => ‖iteratedDeriv j (f - twoPiFourierPartialSum f N) t‖)) ≤
          Cj * Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s)) := by
  dsimp only
  let w (k : ℤ) := |(k : ℝ)| ^ j * Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))
  let M := ∑' k : ℤ, w k
  have hsPositive : 0 < s := zero_lt_one.trans_le hs
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hCoeff 0)) (Real.exp_pos _)
  have hMoment : Summable w := ((int_stretched_exp_moment_bound (half_pos hc) hsPositive).2 j).1
  have hZeroFrequency : w 0 = (if j = 0 then 1 else 0) := by
    by_cases hj : j = 0
    · subst j
      simp only [w, Int.cast_zero, abs_zero, pow_zero,
        Real.zero_rpow (one_div_ne_zero hsPositive.ne'), mul_zero, Real.exp_zero, one_mul, if_true]
    · simp [w, hj, zero_pow hj]
  have hOne : 0 < w 1 := by
    simp only [w, Int.cast_one, abs_one, one_pow, Real.one_rpow, mul_one, one_mul]
    exact Real.exp_pos _
  have hM : 0 < M := hOne.trans_le (hMoment.le_tsum 1 (fun k _ => by positivity))
  have hPointwise (N : ℕ) (t : ℝ) :
      ‖iteratedDeriv j (f - twoPiFourierPartialSum f N) t‖ ≤
        C * M * Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s)) := by
    let E := Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s))
    have hME : 0 < M * E := mul_pos hM (Real.exp_pos _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (M * E)
    have hδ : 0 < δ := div_pos hε hME
    have hCoeff' (k : ℤ) :
        ‖C₂π f k‖ ≤ (C + δ) * Real.exp (-c * |(k : ℝ)| ^ (1 / s)) :=
      (hCoeff k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le)
        (Real.exp_pos _).le)
    calc
      _ ≤ (C + δ) * M * E :=
        norm_iteratedDeriv_sub_twoPiFourierPartialSum_le hContinuous hPeriodic
          (add_pos_of_nonneg_of_pos hC hδ) hc hsPositive hCoeff' j N t
      _ = C * M * E + ε := by
        rw [add_mul, add_mul, mul_assoc δ M E]
        dsimp only [δ]
        rw [div_mul_cancel₀ _ hME.ne']
  refine ⟨hZeroFrequency, hMoment, mul_nonneg hC hM.le, fun h => mul_pos h hM, fun N => ?_⟩
  refine ⟨hPointwise N, csSup_le (range_nonempty _) ?_⟩
  rintro - ⟨t, rfl⟩
  exact hPointwise N t

end MathLibrary.Analysis
