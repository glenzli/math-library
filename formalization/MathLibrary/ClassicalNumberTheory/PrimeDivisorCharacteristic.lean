import MathLibrary.ClassicalNumberTheory.PrimeDivisorGaussianMoments
import MathLibrary.ClassicalNumberTheory.PrimeDivisorDistribution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # From the truncated moments to the Gaussian law -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Nat ENNReal

noncomputable section

private def charMomentPolynomial (μ : Measure ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), (k ! : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ k *
    Complex.ofReal (∫ x : ℝ, x ^ k ∂μ)

private theorem evenMoment_charFun_error {μ : Measure ℝ} [IsFiniteMeasure μ] (k : ℕ)
    (hint : MemLp id ((2 * k + 2 : ℕ) : ℝ≥0∞) μ) {t : ℝ} (ht : 0 < t) :
    ‖charFun μ t - charMomentPolynomial μ t (2 * k + 1)‖ ≤
      (∫ x : ℝ, x ^ (2 * k + 2) ∂μ) * t ^ (2 * k + 2) / ((2 * k + 1)! : ℝ) := by
  let n := 2 * k + 1
  have hn : Even (n + 1) := ⟨k + 1, by dsimp only [n]; omega⟩
  have hf : ContDiff ℝ (n + 1) (charFun μ) := contDiff_charFun hint
  have hI : Integrable (fun x : ℝ => x ^ (n + 1)) μ := by
    have hp : Integrable (fun x : ℝ => ‖id x‖ ^ (n + 1)) μ := hint.integrable_norm_pow'
    simpa only [id_eq, Real.norm_eq_abs, hn.pow_abs] using hp
  have hC (y : ℝ) : ‖iteratedDeriv (n + 1) (charFun μ) y‖ ≤ ∫ x : ℝ, x ^ (n + 1) ∂μ := by
    rw [iteratedDeriv_charFun hint, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine norm_integral_le_of_norm_le hI (Eventually.of_forall fun x => ?_)
    have hnorm : ‖(x : ℂ) ^ (2 * k + 2) * Complex.exp (y * x * Complex.I)‖ =
        |x| ^ (n + 1) := by
      simp [norm_pow, Complex.norm_exp, Complex.mul_im, Real.norm_eq_abs, n]
    rw [hnorm, hn.pow_abs]
  have hbound := taylor_mean_remainder_bound (n := n) ht.le hf.contDiffOn
    (Set.right_mem_Icc.mpr ht.le) (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) hf.contDiffAt hy]
      exact hC y)
  have hpoly : taylorWithinEval (charFun μ) n (Set.Icc 0 t) 0 t =
      charMomentPolynomial μ t n := by
    have hmemn : MemLp id (n : ℝ≥0∞) μ := hint.mono_exponent (by
      exact_mod_cast (Nat.le_succ n))
    rw [charMomentPolynomial, ← taylorWithinEval_charFun_zero hmemn]
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine sum_congr rfl fun j hj => ?_
    have hj' : (j : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
      exact_mod_cast (mem_range.mp hj).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      (hf.of_le hj').contDiffAt (Set.left_mem_Icc.mpr ht.le)]
  simpa only [hpoly, sub_zero, n] using hbound

private theorem standardNormal_taylor_error_tendsto (t : ℝ) :
    Tendsto (fun k : ℕ => standardNormalMoment (2 * k + 2) *
      t ^ (2 * k + 2) / ((2 * k + 1)! : ℝ)) atTop (𝓝 0) := by
  have ht := (Real.summable_pow_div_factorial (t ^ 2 / 2)).tendsto_atTop_zero.const_mul (t ^ 2)
  refine (by simpa only [mul_zero] using ht :
    Tendsto (fun k : ℕ => t ^ 2 * ((t ^ 2 / 2) ^ k / (k ! : ℝ))) atTop (𝓝 0)).congr
      fun k => ?_
  have hM : standardNormalMoment (2 * k + 2) = ((2 * k + 1)‼ : ℝ) := by
    convert standardNormalMoment_even (k + 1) using 1
  have hD : ((2 * k + 1)! : ℝ) = ((2 * k + 1)‼ : ℝ) * (2 : ℝ) ^ k * (k ! : ℝ) := by
    exact_mod_cast (show (2 * k + 1)! = (2 * k + 1)‼ * 2 ^ k * k ! from by
      rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, mul_assoc])
  have hdf : ((2 * k + 1)‼ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.doubleFactorial_pos _))
  rw [hM, hD, pow_add, pow_mul, div_pow]
  field_simp

private theorem charFun_tendsto_at_positive_of_moments {ν : ℕ → ProbabilityMeasure ℝ}
    (hi : ∀ (N m : ℕ), MemLp id (m : ℝ≥0∞) (ν N : Measure ℝ))
    (hm : ∀ m : ℕ, Tendsto (fun N => ∫ x : ℝ, x ^ m ∂(ν N : Measure ℝ))
      atTop (𝓝 (standardNormalMoment m))) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => charFun (ν N : Measure ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  let G := gaussianReal 0 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := ((standardNormal_taylor_error_tendsto t).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  let n := 2 * k + 1
  have hp : Tendsto (fun N => charMomentPolynomial (ν N : Measure ℝ) t n) atTop
      (𝓝 (charMomentPolynomial G t n)) := by
    unfold charMomentPolynomial
    apply tendsto_finset_sum
    intro j _
    exact ((Complex.continuous_ofReal.tendsto (standardNormalMoment j)).comp
      (hm j)).const_mul ((j ! : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ j)
  have he := (hm (2 * k + 2)).mul_const (t ^ (2 * k + 2)) |>.div_const ((2 * k + 1)! : ℝ)
  filter_upwards [Metric.tendsto_nhds.mp hp (ε / 4) (by positivity),
    he.eventually (gt_mem_nhds hk)] with N hN hE
  have h₁ := evenMoment_charFun_error k (hi N (2 * k + 2)) ht
  have hg : MemLp id ((2 * k + 2 : ℕ) : ℝ≥0∞) G :=
    memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
  have h₂ := evenMoment_charFun_error k hg ht
  simp only [Complex.dist_eq] at hN ⊢
  have norm_chain (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
  have htri := norm_chain (charFun (ν N : Measure ℝ) t) (charMomentPolynomial (ν N : Measure ℝ) t n)
    (charFun G t)
  have htri' := norm_chain (charMomentPolynomial (ν N : Measure ℝ) t n)
    (charMomentPolynomial G t n) (charFun G t)
  have hsym : ‖charMomentPolynomial G t n - charFun G t‖ =
      ‖charFun G t - charMomentPolynomial G t n‖ := norm_sub_rev _ _
  change ‖charFun (ν N : Measure ℝ) t - charFun G t‖ < ε
  change (∫ x : ℝ, x ^ (2 * k + 2) ∂(ν N : Measure ℝ)) * t ^ (2 * k + 2) /
    ((2 * k + 1)! : ℝ) < ε / 4 at hE
  dsimp only [n, G] at htri htri' hN hsym ⊢
  change standardNormalMoment (2 * k + 2) * t ^ (2 * k + 2) / ((2 * k + 1)! : ℝ) < ε / 4 at hk
  change ‖charFun G t - charMomentPolynomial G t (2 * k + 1)‖ ≤
    standardNormalMoment (2 * k + 2) * t ^ (2 * k + 2) / ((2 * k + 1)! : ℝ) at h₂
  dsimp only [G] at h₂
  linarith

/-- Convergence of the finite moments to the standard normal moments implies weak convergence.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem normalLaw_tendsto_of_moments {ν : ℕ → ProbabilityMeasure ℝ}
    (hi : ∀ (N m : ℕ), MemLp id (m : ℝ≥0∞) (ν N : Measure ℝ))
    (hm : ∀ m : ℕ, Tendsto (fun N => ∫ x : ℝ, x ^ m ∂(ν N : Measure ℝ))
      atTop (𝓝 (standardNormalMoment m))) :
    Tendsto ν atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  change Tendsto (fun N => charFun (ν N : Measure ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact charFun_tendsto_at_positive_of_moments hi hm ht
  · simp
  · have h := charFun_tendsto_at_positive_of_moments hi hm (show 0 < -t by linarith)
    have hconj := (Complex.continuous_conj.tendsto _).comp h
    change Tendsto (fun N => starRingEnd ℂ (charFun (ν N : Measure ℝ) (-t))) atTop
      (𝓝 (starRingEnd ℂ (charFun (gaussianReal 0 1) (-t)))) at hconj
    simpa only [← charFun_neg, neg_neg] using hconj

/-- The standardized truncated prime-divisor count converges weakly to the standard normal law.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem standardizedTruncatedPrimeDivisor_law_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => uniformNatLaw N (standardizedTruncatedPrimeDivisorCount β N))
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine normalLaw_tendsto_of_moments (fun N m => uniformNatLaw_memLp N _ m) fun m => ?_
  refine (standardizedTruncatedPrimeDivisor_moment_tendsto hβ m).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (uniformNatLaw_integral hN (standardizedTruncatedPrimeDivisorCount β N)
    (fun x => x ^ m) (by fun_prop)).symm

/-- The CDF of the standardized truncated count converges at every threshold.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem standardizedTruncatedPrimeDivisor_cdf_tendsto {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N
      (fun n => standardizedTruncatedPrimeDivisorCount β N n ≤ x))
      atTop (𝓝 (standardNormalCDF x)) :=
  uniformNatProportion_tendsto_of_normalLaw _ (standardizedTruncatedPrimeDivisor_law_tendsto hβ) x

end

end MathLibrary.ClassicalNumberTheory
