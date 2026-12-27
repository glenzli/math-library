import MathLibrary.Analysis.GevreyFourier.TwoPiFourierPartialSum
import MathLibrary.Analysis.GevreyFourier.IntegerStretchedExponentialMoments
import MathLibrary.Analysis.GevreyFourier.PeriodicFourierReconstruction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Filter MeasureTheory Set

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

private theorem integral_exp_neg_sqrt_Ioi :
    (∫ t in Ioi (0 : ℝ), Real.exp (-Real.sqrt t)) = 2 := by
  have hGamma : Real.Gamma (3 : ℝ) = 2 := by norm_num
  have hIntegral := integral_exp_neg_mul_rpow (p := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  rw [Real.one_rpow, one_mul, show (1 : ℝ) / (1 / 2) + 1 = 3 by norm_num, hGamma] at hIntegral
  simpa only [Real.sqrt_eq_rpow, neg_one_mul] using hIntegral

/-- The positive integer half-decay sum is bounded by its exact positive-half-line integral. -/
theorem tsum_exp_neg_sqrt_positive_le_two :
    (∑' n : ℕ, Real.exp (-Real.sqrt ((n : ℝ) + 1))) ≤ 2 := by
  let weight : ℝ → ℝ := fun t => Real.exp (-Real.sqrt t)
  have hIntegral : (∫ t in Ioi (0 : ℝ), weight t) = 2 := integral_exp_neg_sqrt_Ioi
  have hInt : IntegrableOn weight (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hIntegral]; norm_num)
  apply Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le)
  intro N
  have hAnti : AntitoneOn weight (Icc (0 : ℝ) (0 + (N : ℝ))) := by
    intro x _ y _ hxy
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt hxy))
  calc
    _ ≤ ∫ t in (0 : ℝ)..(N : ℝ), weight t := by
      simpa only [weight, zero_add, Nat.cast_add, Nat.cast_one] using
        hAnti.sum_le_integral (a := N)
    _ ≤ ∫ t in Ioi 0, weight t := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      exact setIntegral_mono_set hInt (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        Ioc_subset_Ioi_self.eventuallyLE
    _ = _ := hIntegral

private theorem tsum_exp_neg_sqrt_nonzero_le_four :
    (∑' k : {k : ℤ // k ≠ 0}, Real.exp (-Real.sqrt |(k.1 : ℝ)|)) ≤ 4 := by
  let weight : ℤ → ℝ := fun k => Real.exp (-Real.sqrt |(k : ℝ)|)
  let withoutZero : ℤ → ℝ := fun k => if k = 0 then 0 else weight k
  have hWeight : Summable weight := by
    simpa only [weight, neg_one_mul, Real.sqrt_eq_rpow] using
      (summable_int_stretched_exp (b := 1) (p := 1 / 2) (by norm_num) (by norm_num))
  have hWithoutZero : Summable withoutZero := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hWeight
    · change 0 ≤ (if k = 0 then 0 else weight k)
      split
      · exact le_rfl
      · exact (Real.exp_pos _).le
    · change (if k = 0 then 0 else weight k) ≤ weight k
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
  have hEven : withoutZero.Even := by
    intro k
    simp [withoutZero, weight]
  have hNat : (∑' n : ℕ, withoutZero ((n + 1 : ℕ) : ℤ)) =
      ∑' n : ℕ, Real.exp (-Real.sqrt ((n : ℝ) + 1)) := by
    apply tsum_congr
    intro n
    have hNonzero : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    change (if ((n + 1 : ℕ) : ℤ) = 0 then 0 else weight ((n + 1 : ℕ) : ℤ)) = _
    rw [if_neg hNonzero]
    change Real.exp (-Real.sqrt |(((n + 1 : ℕ) : ℤ) : ℝ)|) = _
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
  calc
    _ = ∑' k : ℤ, withoutZero k := by
      change (∑' k : ({k : ℤ | k ≠ 0} : Set ℤ), weight k) = _
      rw [tsum_subtype]
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [withoutZero, hk]
    _ = withoutZero 0 + 2 * ∑' n : ℕ+, withoutZero (n : ℤ) := by
      simpa only [nsmul_eq_mul, Nat.cast_two] using
        tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hWithoutZero
    _ = 2 * ∑' n : ℕ, Real.exp (-Real.sqrt ((n : ℝ) + 1)) := by
      rw [show withoutZero 0 = 0 by simp [withoutZero], zero_add,
        tsum_pnat_eq_tsum_succ (f := fun n : ℕ => withoutZero (n : ℤ)), hNat]
    _ ≤ _ := by
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
        mul_le_mul_of_nonneg_left tsum_exp_neg_sqrt_positive_le_two (by norm_num : (0 : ℝ) ≤ 2)

/-- A continuous `2π`-periodic function with the stated coefficient decay has the
uniform pointwise zeroth-order error bound for its actual Fourier partial sums. -/
theorem norm_sub_two_pi_fourierPartialSum_le_sqrt {f : ℝ → ℂ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hCoeff : ∀ k : ℤ, ‖C₂π f k‖ ≤ 3 * Real.exp (-2 * Real.sqrt |(k : ℝ)|))
    (N : ℕ) (t : ℝ) :
    ‖f t - twoPiFourierPartialSum f N t‖ ≤ 12 * Real.exp (-Real.sqrt ((N : ℝ) + 1)) := by
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let tail : Set ℤ := {k | k ∉ K}
  let weight : ℤ → ℝ := fun k => Real.exp (-Real.sqrt |(k : ℝ)|)
  let factor := Real.exp (-Real.sqrt ((N : ℝ) + 1))
  let term : ℤ → ℂ := fun k =>
    C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hTermNorm (k : ℤ) : ‖term k‖ = ‖C₂π f k‖ := by
    have hPhase : ‖Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
      rw [mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    change ‖C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = _
    rw [norm_mul, hPhase, mul_one]
  have hFullWeight : Summable (fun k : ℤ => Real.exp (-2 * Real.sqrt |(k : ℝ)|)) := by
    simpa only [Real.sqrt_eq_rpow] using
      (summable_int_stretched_exp (b := 2) (p := 1 / 2) (by norm_num) (by norm_num))
  have hCoeffAbs := Summable.of_nonneg_of_le (fun k => norm_nonneg (C₂π f k)) hCoeff
    (hFullWeight.mul_left 3)
  have hSeries : HasSum term (f t) := hasSum_two_pi_fourier_series hContinuous hPeriodic hCoeffAbs t
  have hNormTerms : Summable (fun k : ℤ => ‖term k‖) := by simpa only [hTermNorm] using hCoeffAbs
  have hError : f t - twoPiFourierPartialSum f N t = ∑' k : tail, term k := by
    have hSplit := hSeries.summable.sum_add_tsum_subtype_compl K
    rw [hSeries.tsum_eq] at hSplit
    change f t - (∑ k ∈ K, term k) = _
    rw [← hSplit, add_sub_cancel_left]
    rfl
  have hWeight : Summable weight := by
    simpa only [weight, neg_one_mul, Real.sqrt_eq_rpow] using
      (summable_int_stretched_exp (b := 1) (p := 1 / 2) (by norm_num) (by norm_num))
  have hBound (k : tail) : ‖term k‖ ≤ (3 * factor) * weight k := by
    have hOutside : (N : ℤ) < |k.1| := by
      by_contra! h
      exact k.2 (Finset.mem_Icc.mpr (abs_le.mp h))
    have hIndex : N < k.1.natAbs := by
      exact_mod_cast (show (N : ℤ) < (k.1.natAbs : ℤ) by
        simpa only [Int.natCast_natAbs] using hOutside)
    have hReal : (N : ℝ) + 1 ≤ |(k.1 : ℝ)| := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] using
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hIndex) :
          ((N + 1 : ℕ) : ℝ) ≤ (k.1.natAbs : ℝ))
    have hPart : weight k ≤ factor :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt hReal))
    have hSplit : Real.exp (-2 * Real.sqrt |(k.1 : ℝ)|) = weight k * weight k := by
      dsimp [weight]
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ 3 * Real.exp (-2 * Real.sqrt |(k.1 : ℝ)|) := (hTermNorm _).trans_le (hCoeff k)
      _ = 3 * (weight k * weight k) := by rw [hSplit]
      _ ≤ 3 * (factor * weight k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPart (Real.exp_pos _).le)
          (by norm_num)
      _ = _ := by ring
  let nonzero : Set ℤ := {k | k ≠ 0}
  let tailToNonzero : tail → nonzero := fun k => ⟨k.1, by
    intro hk
    exact k.2 (by simp [K, hk])⟩
  have hInjection : Function.Injective tailToNonzero := by
    intro _ _ h
    exact Subtype.ext (congrArg (fun x : nonzero => (x : ℤ)) h)
  have hTailSum : (∑' k : tail, weight k) ≤ 4 :=
    (tsum_comp_le_tsum_of_inj (hWeight.subtype nonzero) (fun _ => (Real.exp_pos _).le)
      hInjection).trans tsum_exp_neg_sqrt_nonzero_le_four
  rw [hError]
  calc
    _ ≤ ∑' k : tail, ‖term k‖ := norm_tsum_le_tsum_norm (hNormTerms.subtype tail)
    _ ≤ ∑' k : tail, (3 * factor) * weight k :=
      Summable.tsum_mono (hNormTerms.subtype tail) ((hWeight.subtype tail).mul_left _) hBound
    _ = (3 * factor) * ∑' k : tail, weight k := tsum_mul_left
    _ ≤ (3 * factor) * 4 := mul_le_mul_of_nonneg_left hTailSum (by positivity)
    _ = _ := by dsimp only [factor]; ring

/-- The same numerical estimate holds for the supremum of the truncation error.

Math Workspace anchor: h-80de1e1d3e90f635
-/
theorem sSup_norm_sub_two_pi_fourierPartialSum_le_sqrt {f : ℝ → ℂ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hCoeff : ∀ k : ℤ, ‖C₂π f k‖ ≤ 3 * Real.exp (-2 * Real.sqrt |(k : ℝ)|))
    (N : ℕ) :
    sSup (range (fun t : ℝ => ‖f t - twoPiFourierPartialSum f N t‖)) ≤
      12 * Real.exp (-Real.sqrt ((N : ℝ) + 1)) := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  exact norm_sub_two_pi_fourierPartialSum_le_sqrt hContinuous hPeriodic hCoeff N t

end MathLibrary.Analysis
