import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace MathLibrary.Probability.NormalLimits

private theorem norm_sub_le_integral_of_derivative {f g : ℝ → ℂ} {H : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ s, HasDerivAt f (g s) s) (hg : Continuous g)
    (hH : Continuous H) (hBound : ∀ s ∈ Icc 0 r, ‖g s‖ ≤ H s) :
    ‖f r-f 0‖ ≤ ∫ s in (0 : ℝ)..r, H s := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (hg.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_of_norm_le hr
    (ae_of_all _ fun s hs => hBound s (Ioc_subset_Icc_self hs)) (hH.intervalIntegrable _ _)

/-- The imaginary-axis quadratic Taylor remainder has the global third-order bound.
The real path from zero to one has third derivative of constant norm. -/
theorem norm_imaginary_exp_quadratic_remainder (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (x : ℂ)^2/2‖ ≤ |x|^3/6 := by
  let z := (x : ℂ) * Complex.I
  let g := fun s : ℝ => Complex.exp ((s : ℂ)*z)
  let r₂ := fun s : ℝ => z^2 * (g s-1)
  let r₁ := fun s : ℝ => z * (g s-1) - z^2 * (s : ℂ)
  let r₀ := fun s : ℝ => g s - 1 - z * (s : ℂ) - z^2 * (s : ℂ)^2 / 2
  have hR (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hg (s : ℝ) : HasDerivAt g (g s * z) s := by
    simpa only [g, one_mul] using ((hR s).mul_const z).cexp
  have hr₂ (s : ℝ) : HasDerivAt r₂ (z^3 * g s) s := by
    convert ((hg s).sub_const 1).const_mul (z^2) using 1
    ring
  have hr₁ (s : ℝ) : HasDerivAt r₁ (r₂ s) s := by
    convert (((hg s).sub_const 1).const_mul z).sub ((hR s).const_mul (z^2)) using 1
    simp only [r₂]
    ring
  have hr₀ (s : ℝ) : HasDerivAt r₀ (r₁ s) s := by
    convert (((hg s).sub_const 1).sub ((hR s).const_mul z)).sub
      ((((hR s).pow 2).const_mul (z^2)).div_const 2) using 1
    simp only [r₁, Nat.cast_ofNat]
    ring
  have hNorm (s : ℝ) : ‖z^3 * g s‖ = |x|^3 := by
    have hG : ‖g s‖ = 1 := by
      change ‖Complex.exp ((s : ℂ) * ((x : ℂ) * Complex.I))‖ = 1
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_pow, hG, mul_one]
    simp [z]
  have hZero₂ : r₂ 0 = 0 := by simp [r₂,g]
  have hZero₁ : r₁ 0 = 0 := by simp [r₁,g]
  have hZero₀ : r₀ 0 = 0 := by simp [r₀,g]
  have hBound₂ (t : ℝ) (ht : 0 ≤ t) : ‖r₂ t‖ ≤ |x|^3*t := by
    have h := norm_sub_le_integral_of_derivative ht hr₂ (by dsimp only [g]; fun_prop)
      (continuous_const : Continuous (fun _ : ℝ => |x|^3)) (fun s _ => (hNorm s).le)
    rw [hZero₂, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at h
    exact h
  have hBound₁ (t : ℝ) (ht : 0 ≤ t) : ‖r₁ t‖ ≤ |x|^3*t^2/2 := by
    have h := norm_sub_le_integral_of_derivative ht hr₁ (by dsimp only [r₂,g]; fun_prop)
      (by fun_prop : Continuous (fun s : ℝ => |x|^3*s)) (fun s hs => hBound₂ s hs.1)
    rw [hZero₁, sub_zero, intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide), sub_zero] at h
    convert h using 1
    ring
  have h := norm_sub_le_integral_of_derivative (r := 1) zero_le_one hr₀
    (by dsimp only [r₁,g]; fun_prop) (by fun_prop : Continuous (fun s : ℝ => (|x|^3/2)*s^2))
    (fun s hs => by
      convert hBound₁ s hs.1 using 1
      ring)
  rw [hZero₀, sub_zero, intervalIntegral.integral_const_mul, integral_pow] at h
  have hSq : z^2 = -(x : ℂ)^2 := by
    change ((x : ℂ) * Complex.I)^2 = -(x : ℂ)^2
    rw [mul_pow,Complex.I_sq]
    ring
  have hr : r₀ 1 = Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ)*Complex.I + (x : ℂ)^2/2 := by
    simp only [r₀,g,Complex.ofReal_one,one_mul,mul_one,one_pow,hSq,z,neg_div]
    ring
  rw [← hr]
  convert h using 1
  norm_num
  ring

end MathLibrary.Probability.NormalLimits
