import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-! # Finite Fourier modes in the shifted periodic trapezoidal rule -/

open Finset intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

/-- The shifted physical node on the period of length `2π`. -/
def sampleAngle (N : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  θ + 2 * Real.pi * (j : ℝ) / N

/-- The sampled mean `Q_N` from the textbook. -/
def sampleMean (N : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (∑ j ∈ range N, f (sampleAngle N θ j)) / N

/-- The actual normalized integral of one full period. -/
def periodMean (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), f t) / (2 * Real.pi)

/-- Math Workspace anchor: h-59d8252c9e8570b6
The unit-root cancellation on the actual shifted grid. -/
theorem sampled_exponential_sum {N : ℕ} (positive : 0 < N) (k : ℕ) (θ : ℝ) :
    (∑ j ∈ range N, Complex.exp ((↑((k : ℝ) * sampleAngle N θ j) : ℂ) * Complex.I)) =
      if N ∣ k then (N : ℂ) * Complex.exp ((↑((k : ℝ) * θ) : ℂ) * Complex.I) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / N)
  let phase := Complex.exp ((↑((k : ℝ) * θ) : ℂ) * Complex.I)
  have primitive : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N positive.ne'
  have each (j : ℕ) :
      Complex.exp ((↑((k : ℝ) * sampleAngle N θ j) : ℂ) * Complex.I) = phase * (z ^ k) ^ j := by
    rw [show z = Complex.exp (2 * Real.pi * Complex.I / N) from rfl, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, show phase = Complex.exp ((↑((k : ℝ) * θ) : ℂ) * Complex.I) from rfl,
      ← Complex.exp_add]
    congr 1
    push_cast [sampleAngle]
    ring
  simp_rw [each, ← mul_sum]
  split_ifs with divides
  · rw [(primitive.pow_eq_one_iff_dvd k).mpr divides]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    change phase * (N : ℂ) = (N : ℂ) * phase
    exact mul_comm _ _
  · have root : (z ^ k) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm k N, pow_mul, primitive.pow_eq_one, one_pow]
    have different : z ^ k ≠ 1 := (primitive.pow_eq_one_iff_dvd k).not.mpr divides
    have zero : ∑ j ∈ range N, (z ^ k) ^ j = 0 := by
      have product := geom_sum_mul (z ^ k) N
      rw [root, sub_self] at product
      exact (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr different)
    rw [zero, mul_zero]

/-- Math Workspace anchor: h-8457d0bb32c27847
A sampled sine either survives with the actual phase or vanishes. -/
theorem sampled_sine {N : ℕ} (positive : 0 < N) (k : ℕ) (θ φ : ℝ) :
    sampleMean N (fun t => Real.sin ((k : ℝ) * t + φ)) θ =
      if N ∣ k then Real.sin ((k : ℝ) * θ + φ) else 0 := by
  let φC := Complex.exp ((φ : ℂ) * Complex.I)
  have phased :
      (∑ j ∈ range N, Complex.exp ((↑((k : ℝ) * sampleAngle N θ j + φ) : ℂ) * Complex.I)) =
        if N ∣ k then (N : ℂ) * Complex.exp ((↑((k : ℝ) * θ + φ) : ℂ) * Complex.I)
        else 0 := by
    have add_phase (t : ℝ) : Complex.exp ((↑((k : ℝ) * t + φ) : ℂ) * Complex.I) =
        φC * Complex.exp ((↑((k : ℝ) * t) : ℂ) * Complex.I) := by
      rw [show φC = Complex.exp ((φ : ℂ) * Complex.I) from rfl, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [add_phase, ← mul_sum, sampled_exponential_sum positive]
    split_ifs <;> ring
  have imaginary := congrArg Complex.im phased
  simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im] at imaginary
  unfold sampleMean
  rw [imaginary]
  split_ifs with divides
  · have cast : (N : ℂ) = ((N : ℝ) : ℂ) := by norm_cast
    rw [cast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, mul_comm,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr positive.ne')]
  · simp

/-- Math Workspace anchor: h-59d8252c9e8570b6
The true average of the nonzero sine mode vanishes over the whole period. -/
theorem sine_period_mean {k : ℕ} (positive : 0 < k) (φ : ℝ) :
    periodMean (fun t => Real.sin ((k : ℝ) * t + φ)) = 0 := by
  rw [periodMean, intervalIntegral.integral_comp_mul_add Real.sin
    (Nat.cast_ne_zero.mpr positive.ne') φ, integral_sin]
  have endpoint : Real.cos ((k : ℝ) * (2 * Real.pi) + φ) = Real.cos φ := by
    rw [add_comm, Real.cos_add_nat_mul_two_pi]
  rw [mul_zero, zero_add, endpoint, sub_self, smul_zero, zero_div]

/-- Math Workspace anchor: h-8457d0bb32c27847
For a retained sine, exactness is precisely an integer-multiple phase of π. -/
theorem sine_exact_iff {N k : ℕ} (positive : 0 < N) (frequency : 0 < k) (θ φ : ℝ) :
    sampleMean N (fun t => Real.sin ((k : ℝ) * t + φ)) θ =
      periodMean (fun t => Real.sin ((k : ℝ) * t + φ)) ↔
    ¬ N ∣ k ∨ ∃ m : ℤ, (m : ℝ) * Real.pi = (k : ℝ) * θ + φ := by
  rw [sampled_sine positive, sine_period_mean frequency]
  by_cases h : N ∣ k
  · simp [h, Real.sin_eq_zero_iff]
  · simp [h]

/-- A real finite trigonometric polynomial through the specified frequency. -/
def realFourierPolynomial (degree : ℕ) (c : ℝ) (A B : ℕ → ℝ) (t : ℝ) : ℝ :=
  c + ∑ i ∈ range degree,
    (A i * Real.cos (((i + 1 : ℕ) : ℝ) * t) + B i * Real.sin (((i + 1 : ℕ) : ℝ) * t))

private theorem exact_add (N : ℕ) (θ : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (ef : sampleMean N f θ = periodMean f) (eg : sampleMean N g θ = periodMean g) :
    sampleMean N (fun t => f t + g t) θ = periodMean (fun t => f t + g t) := by
  simpa only [sampleMean, sum_add_distrib, add_div, periodMean,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] using
    congrArg₂ (· + ·) ef eg

private theorem exact_mul_const (N : ℕ) (θ c : ℝ) {f : ℝ → ℝ}
    (ef : sampleMean N f θ = periodMean f) :
    sampleMean N (fun t => c * f t) θ = periodMean (fun t => c * f t) := by
  simpa only [sampleMean, ← mul_sum, mul_div_assoc, periodMean,
    intervalIntegral.integral_const_mul] using congrArg (c * ·) ef

/-- Math Workspace anchor: h-59d8252c9e8570b6
Every real finite trigonometric polynomial of order strictly below `N` is integrated exactly. -/
theorem fourierPolynomial_exact {N degree : ℕ} (positive : 0 < N) (order : degree < N)
    (θ c : ℝ) (A B : ℕ → ℝ) :
    sampleMean N (realFourierPolynomial degree c A B) θ = periodMean (realFourierPolynomial degree c A B) := by
  induction degree with
  | zero =>
    have constant : realFourierPolynomial 0 c A B = fun _ => c := by funext t; simp [realFourierPolynomial]
    rw [constant]
    have N_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    simp only [sampleMean, periodMean, sum_const, card_range, nsmul_eq_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [N_ne, Real.pi_ne_zero]
  | succ k ih =>
    let f := realFourierPolynomial k c A B
    let u := fun t : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * t)
    let v := fun t : ℝ => Real.sin (((k + 1 : ℕ) : ℝ) * t)
    have excluded : ¬ N ∣ k + 1 := fun dvd => (Nat.not_le_of_lt order) (Nat.le_of_dvd (by omega) dvd)
    have sine (phase : ℝ) :
        sampleMean N (fun t => Real.sin (((k + 1 : ℕ) : ℝ) * t + phase)) θ =
          periodMean (fun t => Real.sin (((k + 1 : ℕ) : ℝ) * t + phase)) := by
      rw [sampled_sine positive, if_neg excluded, sine_period_mean (Nat.succ_pos _)]
    have ev : sampleMean N v θ = periodMean v := by simpa only [v, add_zero] using sine 0
    have eu : sampleMean N u θ = periodMean u := by simpa only [u, Real.sin_add_pi_div_two] using sine (Real.pi / 2)
    have hf : Continuous f := by
      change Continuous (fun t : ℝ => c + ∑ i ∈ range k,
        (A i * Real.cos (((i + 1 : ℕ) : ℝ) * t) + B i * Real.sin (((i + 1 : ℕ) : ℝ) * t)))
      exact continuous_const.add (continuous_finset_sum _ fun i _ => by fun_prop)
    have hu : Continuous u := by dsimp [u]; fun_prop
    have hv : Continuous v := by dsimp [v]; fun_prop
    have equality : realFourierPolynomial (k + 1) c A B = fun t => f t + (A k * u t + B k * v t) := by
      funext t
      simp only [realFourierPolynomial, f, u, v, sum_range_succ]
      ring
    rw [equality]
    exact exact_add N θ hf ((continuous_const.mul hu).add (continuous_const.mul hv))
      (ih (by omega)) (exact_add N θ (continuous_const.mul hu) (continuous_const.mul hv)
        (exact_mul_const N θ (A k) eu) (exact_mul_const N θ (B k) ev))

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
