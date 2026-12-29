import MathLibrary.GeometricMeasureTheory.RadialVolumeCompensation.RadialVolumeMomentPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace MathLibrary.GeometricMeasureTheory

open Filter
open scoped BigOperators Topology

private noncomputable def momentTermWeight (d : ℕ) (moment : ℕ → ℝ) (k : ℕ) : ℝ :=
  (d.choose k : ℝ) * moment k

private noncomputable def momentTermSlope (d : ℕ) (moment : ℕ → ℝ) (c : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  momentTermWeight d moment k * (((d - k : ℕ) : ℝ) * (1 + c t) ^ (d - k - 1) * deriv c t * t ^ k +
     (1 + c t) ^ (d - k) * (k : ℝ) * t ^ (k - 1))

private theorem hasDerivAt_moment_term (d : ℕ) (moment : ℕ → ℝ) (c : ℝ → ℝ) (k : ℕ) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun x : ℝ => (d.choose k : ℝ) * (1 + c x) ^ (d - k) * x ^ k * moment k)
      (momentTermSlope d moment c k t) t := by
  have hC : HasDerivAt (fun x : ℝ => 1 + c x) (deriv c t) t := hc.hasDerivAt.const_add 1
  have h := ((hC.fun_pow (d - k)).mul ((hasDerivAt_id t).fun_pow k)).const_mul (momentTermWeight d moment k)
  convert h using 1
  · funext x
    simp only [momentTermWeight, id_eq, Pi.mul_apply]
    ring
  · simp only [momentTermSlope, id_eq, mul_one]
    ring

private theorem hasDerivAt_moment_curve (d : ℕ) (moment : ℕ → ℝ) (c : ℝ → ℝ) {t : ℝ}
    (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun x : ℝ => radialVolumeMomentPolynomial d moment (x, c x))
      (∑ k ∈ Finset.range (d + 1), momentTermSlope d moment c k t) t := by
  exact (HasDerivAt.fun_sum (u := Finset.range (d + 1)) fun k _ => hasDerivAt_moment_term d moment c k hc).sub_const 1

private theorem sum_momentTermSlope_zero (d : ℕ) (moment : ℕ → ℝ) (c : ℝ → ℝ)
    (hm0 : moment 0 = 1) (hm1 : moment 1 = 0) (hc0 : c 0 = 0) :
    (∑ k ∈ Finset.range (d + 1), momentTermSlope d moment c k 0) = (d : ℝ) * deriv c 0 := by
  rw [Finset.sum_eq_single (0 : ℕ)]
  · simp [momentTermSlope, momentTermWeight, hm0, hc0]
  · intro k _ hk
    rcases k with _ | k
    · exact (hk rfl).elim
    rcases k with _ | k
    · simp [momentTermSlope, momentTermWeight, hm1]
    · simp [momentTermSlope]
  · simp

private noncomputable def momentTermSecondAtZero (d : ℕ) (moment : ℕ → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  momentTermWeight d moment k * (((d - k : ℕ) : ℝ) * a * (0 : ℝ) ^ k +
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (k - 2))

private theorem hasDerivAt_momentTermSlope_zero (d : ℕ) (moment : ℕ → ℝ) (c : ℝ → ℝ) (k : ℕ)
    (hc0 : c 0 = 0) (hcFirst : HasDerivAt c 0 0)
    (hcSecond : HasDerivAt (deriv c) (deriv (deriv c) 0) 0) :
    HasDerivAt (momentTermSlope d moment c k) (momentTermSecondAtZero d moment (deriv (deriv c) 0) k) 0 := by
  have hc1 : deriv c 0 = 0 := hcFirst.deriv
  have hPoly (n : ℕ) : HasDerivAt (fun t : ℝ => (1 + c t) ^ n) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => 1 + c t) 0 0 := hcFirst.const_add 1
    simpa only [mul_zero] using h.fun_pow n
  have hTime (n : ℕ) : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * (0 : ℝ) ^ (n - 1)) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).fun_pow n
  have hLeft := (((hPoly (d - k - 1)).mul hcSecond).mul (hTime k)).const_mul (((d - k : ℕ)) : ℝ)
  have hRight := ((hPoly (d - k)).mul (hTime (k - 1))).const_mul (k : ℝ)
  have h := (hLeft.add hRight).const_mul (momentTermWeight d moment k)
  convert h using 1
  · funext t
    simp only [momentTermSlope, Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [momentTermSecondAtZero, Pi.mul_apply, hc0, hc1, add_zero, one_pow, zero_mul, mul_zero, zero_add,
      one_mul, Nat.sub_sub]
    ring

private theorem sum_momentTermSecondAtZero {d : ℕ} (hd : 2 ≤ d) (moment : ℕ → ℝ) (a : ℝ)
    (hm0 : moment 0 = 1) :
    (∑ k ∈ Finset.range (d + 1), momentTermSecondAtZero d moment a k) =
      (d : ℝ) * a + (d : ℝ) * ((d - 1 : ℕ) : ℝ) * moment 2 := by
  have h0 : (∑ k ∈ Finset.range (d + 1), momentTermWeight d moment k *
      (((d - k : ℕ) : ℝ) * a * (0 : ℝ) ^ k)) = (d : ℝ) * a := by
    rw [Finset.sum_eq_single (0 : ℕ)]
    · simp [momentTermWeight, hm0]
    · intro k _ hk
      rw [zero_pow hk, mul_zero, mul_zero]
    · simp
  have h2 : (∑ k ∈ Finset.range (d + 1), momentTermWeight d moment k *
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (k - 2))) = 2 * (d.choose 2 : ℝ) * moment 2 := by
    rw [Finset.sum_eq_single (2 : ℕ)]
    · norm_num [momentTermWeight]
      ring
    · intro k _ hk
      by_cases hSmall : k < 2
      · have hkCases : k = 0 ∨ k = 1 := by omega
        rcases hkCases with rfl | rfl <;> simp
      · have hPow : k - 2 ≠ 0 := by omega
        rw [zero_pow hPow, mul_zero, mul_zero]
    · intro hk
      exact (hk (Finset.mem_range.mpr (by omega))).elim
  have hdOne : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  simp only [momentTermSecondAtZero, mul_add, Finset.sum_add_distrib, h0, h2, Nat.cast_choose_two, hdOne]
  ring

/-- For a twice continuously differentiable branch solving the actual moment equation near zero,
vanishing first moment implies vanishing first derivative and determines the second derivative. -/
theorem radialVolumeMomentPolynomial_implicit_jets {d : ℕ} (hd : 2 ≤ d) (moment : ℕ → ℝ)
    (hm0 : moment 0 = 1) (hm1 : moment 1 = 0) {c : ℝ → ℝ} (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0 = 0)
    (hRoot : ∀ᶠ t in 𝓝 (0 : ℝ), radialVolumeMomentPolynomial d moment (t, c t) = 0) :
    deriv c 0 = 0 ∧ deriv (deriv c) 0 = -((d - 1 : ℕ) : ℝ) * moment 2 := by
  let F : ℝ → ℝ := fun t => radialVolumeMomentPolynomial d moment (t, c t)
  have hZero : F =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := hRoot
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c t :=
    (hc.eventually (by norm_num)).mono fun _ ht => ht.differentiableAt (by norm_num)
  have hDeriv : deriv F =ᶠ[𝓝 (0 : ℝ)] fun t => ∑ k ∈ Finset.range (d + 1), momentTermSlope d moment c k t :=
    hNear.mono fun _ ht => (hasDerivAt_moment_curve d moment c ht).deriv
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hFirstProduct : (d : ℝ) * deriv c 0 = 0 := calc
    _ = ∑ k ∈ Finset.range (d + 1), momentTermSlope d moment c k 0 := (sum_momentTermSlope_zero d moment c hm0 hm1 hc0).symm
    _ = deriv F 0 := hDeriv.eq_of_nhds.symm
    _ = 0 := by simpa only [deriv_const] using hZero.deriv_eq
  have hFirst : deriv c 0 = 0 := (mul_eq_zero.mp hFirstProduct).resolve_left hD
  refine ⟨hFirst, ?_⟩
  have hcFirst : HasDerivAt c 0 0 := ((hc.differentiableAt (by norm_num)).hasDerivAt).congr_deriv hFirst
  have hcSecond : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 := by
    have h : ContDiffAt ℝ 1 (deriv c) 0 := hc.derivWithin (by norm_num)
    exact h.differentiableAt_one.hasDerivAt
  have hSumSecond := HasDerivAt.fun_sum (u := Finset.range (d + 1)) fun k _ =>
    hasDerivAt_momentTermSlope_zero d moment c k hc0 hcFirst hcSecond
  have hSecondSum : (∑ k ∈ Finset.range (d + 1), momentTermSecondAtZero d moment (deriv (deriv c) 0) k) = 0 := calc
    _ = deriv (fun t => ∑ k ∈ Finset.range (d + 1), momentTermSlope d moment c k t) 0 := hSumSecond.deriv.symm
    _ = deriv (deriv F) 0 := hDeriv.deriv_eq.symm
    _ = 0 := by simpa only [deriv_const', deriv_const] using hZero.deriv.deriv_eq
  rw [sum_momentTermSecondAtZero hd moment _ hm0] at hSecondSum
  have hSecondProduct : (d : ℝ) * (deriv (deriv c) 0 + ((d - 1 : ℕ) : ℝ) * moment 2) = 0 := by
    rw [mul_add, ← mul_assoc, hSecondSum]
  have hSecond := (mul_eq_zero.mp hSecondProduct).resolve_left hD
  linarith only [hSecond]

end MathLibrary.GeometricMeasureTheory
