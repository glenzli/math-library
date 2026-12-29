import MathLibrary.NumericalAnalysis.Quadrature.Endpoint.PowerSubstitution.ChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Separate power substitutions on the two halves of the interval -/

open MeasureTheory Set intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Endpoint

noncomputable section

/-- The original integrand with independent power singularities at the two endpoints. -/
def twoEndpointIntegrand (v : ℝ → ℝ) (α β : ℝ) (x : ℝ) : ℝ := x ^ α * (1 - x) ^ β * v x

/-- The smooth factor accompanying the left endpoint after affine normalization. -/
def leftFactor (v : ℝ → ℝ) (α β : ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (α + 1) * (1 - s / 2) ^ β * v (s / 2)

/-- The smooth factor accompanying the right endpoint after reversal and normalization. -/
def rightFactor (v : ℝ → ℝ) (α β : ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (β + 1) * (1 - s / 2) ^ α * v (1 - s / 2)

private theorem half_maps : MapsTo (fun t : ℝ => t / 2) unitInterval unitInterval := by
  intro t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem reverse_half_maps : MapsTo (fun t : ℝ => 1 - t / 2) unitInterval unitInterval := by
  intro t ht
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Math Workspace anchor: h-a1c80d571ea3ae30
The unused singular factor stays smooth on each affine half. -/
theorem halfFactors_contDiffOn {n : ℕ} {v : ℝ → ℝ} (smooth : ContDiffOn ℝ n v unitInterval)
    (α β : ℝ) : ContDiffOn ℝ n (leftFactor v α β) unitInterval ∧
      ContDiffOn ℝ n (rightFactor v α β) unitInterval := by
  have half : ContDiffOn ℝ n (fun t : ℝ => t / 2) unitInterval := by fun_prop
  have reverse : ContDiffOn ℝ n (fun t : ℝ => 1 - t / 2) unitInterval := by fun_prop
  have nonzero (t : ℝ) (ht : t ∈ unitInterval) : 1 - t / 2 ≠ 0 := by
    linarith [(mem_Icc.mp ht).2]
  exact ⟨(contDiffOn_const.mul (reverse.rpow_const_of_ne nonzero)).mul (smooth.comp half half_maps),
    (contDiffOn_const.mul (reverse.rpow_const_of_ne nonzero)).mul (smooth.comp reverse reverse_half_maps)⟩

private theorem leftFactor_continuous {v : ℝ → ℝ} (continuous : ContinuousOn v unitInterval) (α β : ℝ) :
    ContinuousOn (leftFactor v α β) unitInterval :=
  ((halfFactors_contDiffOn (contDiffOn_zero.mpr continuous) α β).1).continuousOn

private theorem rightFactor_continuous {v : ℝ → ℝ} (continuous : ContinuousOn v unitInterval) (α β : ℝ) :
    ContinuousOn (rightFactor v α β) unitInterval :=
  ((halfFactors_contDiffOn (contDiffOn_zero.mpr continuous) α β).2).continuousOn

private theorem left_pointwise (v : ℝ → ℝ) (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * twoEndpointIntegrand v α β (t / 2) = t ^ α * leftFactor v α β t := by
  rw [twoEndpointIntegrand, leftFactor, show t / 2 = (1 / 2 : ℝ) * t by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) ht,
    Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private theorem right_pointwise (v : ℝ → ℝ) (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * twoEndpointIntegrand v α β (1 - t / 2) = t ^ β * rightFactor v α β t := by
  rw [twoEndpointIntegrand, rightFactor, show (1 : ℝ) - (1 - t / 2) = (1 / 2 : ℝ) * t by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) ht,
    Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private theorem affine_left (f : ℝ → ℝ) : (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * f (t / 2)) =
    ∫ x in (0 : ℝ)..(1 / 2), f x := by
  have same : (fun t : ℝ => f (t / 2)) = fun t => f (1 / 2 * t) := by
    funext t
    congr 1
    ring
  rw [intervalIntegral.integral_const_mul, same]
  simpa only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one] using
    smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f (1 / 2) 0

private theorem affine_right (f : ℝ → ℝ) : (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * f (1 - t / 2)) =
    ∫ x in (1 / 2 : ℝ)..1, f x := by
  have formula := smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f (-1 / 2) 1
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at formula
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
    intervalIntegral.integral_symm (a := (1 / 2 : ℝ)) (b := 1) (f := f)] at formula
  rw [intervalIntegral.integral_const_mul]
  have same : (fun t : ℝ => f (1 - t / 2)) = fun t => f (-1 / 2 * t + 1) := by
    funext t
    congr 1
    ring
  rw [same]
  linear_combination -formula

/-- Math Workspace anchor: h-a1c80d571ea3ae30
The actual integrals over the halves use their own powers and their own smooth factors. -/
theorem twoEndpoint_half_integrals {v : ℝ → ℝ} {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (continuous : ContinuousOn v unitInterval) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (∫ x in (0 : ℝ)..(1 / 2), twoEndpointIntegrand v α β x) =
      (∫ t in (0 : ℝ)..1, substitutedIntegrand (leftFactor v α β) α p t) ∧
    (∫ x in (1 / 2 : ℝ)..1, twoEndpointIntegrand v α β x) =
      ∫ t in (0 : ℝ)..1, substitutedIntegrand (rightFactor v α β) β q t := by
  constructor
  · rw [← affine_left]
    refine (intervalIntegral.integral_congr_ae ?_).trans
      (endpoint_power_substitution hα hp (leftFactor_continuous continuous α β)).2.2
    filter_upwards [] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact left_pointwise v α β ht.1.le
  · rw [← affine_right]
    refine (intervalIntegral.integral_congr_ae ?_).trans
      (endpoint_power_substitution hβ hq (rightFactor_continuous continuous α β)).2.2
    filter_upwards [] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact right_pointwise v α β ht.1.le

/-- Math Workspace anchor: h-a1c80d571ea3ae30
The two-endpoint singularity is integrable whenever both exponents exceed minus one. -/
theorem twoEndpoint_intervalIntegrable {v : ℝ → ℝ} {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (continuous : ContinuousOn v unitInterval) : IntervalIntegrable (twoEndpointIntegrand v α β) volume 0 1 := by
  let f := twoEndpointIntegrand v α β
  let left := fun t : ℝ => t / 2
  let right := fun t : ℝ => 1 - t / 2
  have left_int := (endpoint_power_substitution (p := 1) hα (by decide) (leftFactor_continuous continuous α β)).1
  have right_int := (endpoint_power_substitution (p := 1) hβ (by decide) (rightFactor_continuous continuous α β)).1
  have left_pullback : IntervalIntegrable (fun t => (f ∘ left) t * (1 / 2 : ℝ)) volume 0 1 := by
    apply left_int.congr_ae
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [left, f, Function.comp_apply, mul_comm] using (left_pointwise v α β (mem_Ioc.mp ht).1.le).symm
  have right_pullback : IntervalIntegrable (fun t => (f ∘ right) t * (-1 / 2 : ℝ)) volume 0 1 := by
    apply right_int.neg.congr_ae
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change -(t ^ β * rightFactor v α β t) = f (right t) * (-1 / 2)
    rw [← right_pointwise v α β (mem_Ioc.mp ht).1.le]
    dsimp [right, f]
    ring
  have left_cont : ContinuousOn left (uIcc (0 : ℝ) 1) := by fun_prop
  have right_cont : ContinuousOn right (uIcc (0 : ℝ) 1) := by fun_prop
  have left_derivative (t : ℝ) : HasDerivAt left (1 / 2) t := by
    simpa only [left, id_eq] using (hasDerivAt_id t).div_const (2 : ℝ)
  have right_derivative (t : ℝ) : HasDerivAt right (-1 / 2) t := by
    simpa only [right, id_eq, neg_div] using ((hasDerivAt_id t).div_const (2 : ℝ)).const_sub 1
  have left_original := (integrable_comp_mul_deriv_iff_of_deriv_nonneg left_cont
    (fun t _ => left_derivative t) (fun _ _ => by norm_num)).mp left_pullback
  have right_original := (integrable_comp_mul_deriv_iff_of_deriv_nonpos right_cont
    (fun t _ => right_derivative t) (fun _ _ => by norm_num)).mp right_pullback
  have hl : IntervalIntegrable f volume 0 (1 / 2) := by simpa [left] using left_original
  have hr : IntervalIntegrable f volume (1 / 2) 1 := by
    simpa only [right, zero_div, sub_zero, one_div, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] using right_original.symm
  exact hl.trans hr

/-- The two continuous profiles in the exercise. -/
def squareHalfProfile (t : ℝ) : ℝ := Real.sqrt 2 * (1 - t ^ 2 / 2) ^ (-2 / 3 : ℝ)

/-- The cubic substitution is taken from the right endpoint. -/
def cubicHalfProfile (t : ℝ) : ℝ := 3 * (2 : ℝ) ^ (-1 / 3 : ℝ) * (1 - t ^ 3 / 2) ^ (-1 / 2 : ℝ)

private theorem half_power_neg {r : ℝ} : (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-r) := by
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem two_square (t : ℝ) : substitutedIntegrand
    (leftFactor (fun _ => 1) (-1 / 2) (-2 / 3)) (-1 / 2) 2 t = squareHalfProfile t := by
  have pre : (2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, half_power_neg]
    calc
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  unfold substitutedIntegrand substitutedExponent leftFactor squareHalfProfile
  norm_num
  rw [← mul_assoc, pre]

private theorem three_cube (t : ℝ) : substitutedIntegrand
    (rightFactor (fun _ => 1) (-1 / 2) (-2 / 3)) (-2 / 3) 3 t = cubicHalfProfile t := by
  unfold substitutedIntegrand substitutedExponent rightFactor cubicHalfProfile
  norm_num [half_power_neg]
  ring

/-- Math Workspace anchor: h-9677e5455e04738c
The two named substitutions give the integrals of the continuous profiles in the answer. -/
theorem exercise_bisection_integrals :
    (∫ x in (0 : ℝ)..(1 / 2), x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-2 / 3 : ℝ)) =
      (∫ t in (0 : ℝ)..1, squareHalfProfile t) ∧
    (∫ x in (1 / 2 : ℝ)..1, x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-2 / 3 : ℝ)) =
      ∫ t in (0 : ℝ)..1, cubicHalfProfile t := by
  simpa only [twoEndpointIntegrand, mul_one, two_square, three_cube] using
    twoEndpoint_half_integrals (v := fun _ => 1) (by norm_num : (-1 : ℝ) < -1 / 2)
      (by norm_num : (-1 : ℝ) < -2 / 3) continuousOn_const (p := 2) (q := 3) (by decide) (by decide)

/-- Math Workspace anchor: h-b7cf04f6688cf7cc
Both pullbacks are continuous, with the exact four endpoint values from the paired solution. -/
theorem exercise_bisection_endpoints :
    ContinuousOn squareHalfProfile unitInterval ∧ ContinuousOn cubicHalfProfile unitInterval ∧
    squareHalfProfile 0 = Real.sqrt 2 ∧ squareHalfProfile 1 = (2 : ℝ) ^ (7 / 6 : ℝ) ∧
    cubicHalfProfile 0 = 3 * (2 : ℝ) ^ (-1 / 3 : ℝ) ∧
    cubicHalfProfile 1 = 3 * (2 : ℝ) ^ (1 / 6 : ℝ) := by
  have smooth (k : ℕ) (r : ℝ) : ContinuousOn (fun t : ℝ => (1 - t ^ k / 2) ^ r) unitInterval := by
    have cont : ContinuousOn (fun t : ℝ => 1 - t ^ k / 2) unitInterval := by fun_prop
    apply cont.rpow_const
    intro t ht
    have power_le : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
    exact Or.inl (by linarith)
  refine ⟨continuousOn_const.mul (smooth 2 _), continuousOn_const.mul (smooth 3 _), ?_, ?_, ?_, ?_⟩
  · norm_num [squareHalfProfile]
  · rw [squareHalfProfile, Real.sqrt_eq_rpow]
    norm_num
    rw [half_power_neg, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · norm_num [cubicHalfProfile]
  · unfold cubicHalfProfile
    norm_num
    rw [half_power_neg, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num

end
end MathLibrary.NumericalAnalysis.Quadrature.Endpoint
