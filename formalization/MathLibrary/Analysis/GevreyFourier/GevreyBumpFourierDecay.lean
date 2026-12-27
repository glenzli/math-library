import MathLibrary.Analysis.Gevrey.GevreyBump
import MathLibrary.Analysis.GevreyFourier.GevreyFourierDecay

namespace MathLibrary.Analysis

open Set
open scoped ContDiff

/-- A stretched-exponential bound of exponent at least one yields a uniform
ordinary exponential bound at the same rate, after enlarging the prefactor. -/
theorem exp_bound_of_rpow_exp_bound {u : ℝ → ℝ} {β C c : ℝ}
    (hβ : 1 ≤ β) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hu : ∀ ξ : ℝ, u ξ ≤ C * Real.exp (-(c * |ξ| ^ β))) (ξ : ℝ) :
    u ξ ≤ C * Real.exp c * Real.exp (-(c * |ξ|)) := by
  have hFrequency : |ξ| ≤ 1 + |ξ| ^ β := by
    by_cases hLarge : 1 ≤ |ξ|
    · have hPower : |ξ| ≤ |ξ| ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLarge hβ
      exact hPower.trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_of_not_ge hLarge).trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have hScaled := mul_le_mul_of_nonneg_left hFrequency hc
  rw [mul_add, mul_one] at hScaled
  calc
    u ξ ≤ C * Real.exp (-(c * |ξ| ^ β)) := hu ξ
    _ ≤ C * Real.exp (c + -(c * |ξ|)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hScaled])) hC
    _ = _ := by rw [Real.exp_add, mul_assoc]

private theorem reciprocal_gevrey_bump_order {p : ℝ} (hp : 0 < p) :
    1 / (1 + p⁻¹) = p / (p + 1) := by
  field_simp [hp.ne', show p + 1 ≠ 0 by positivity, show 1 + p⁻¹ ≠ 0 by positivity]

/-- A faster decay than the critical bump exponent gives an estimate at the
Fourier exponent of a strictly smaller Gevrey order, including exponents above one. -/
theorem exists_subcritical_gevrey_decay_of_faster_fourier_exponent
    {u : ℝ → ℝ} {p β C c : ℝ} (hp : 0 < p) (hFaster : p / (p + 1) < β)
    (hC : 0 < C) (hc : 0 < c)
    (hu : ∀ ξ : ℝ, u ξ ≤ C * Real.exp (-(c * |ξ| ^ β))) :
    ∃ σ D : ℝ, 1 ≤ σ ∧ σ < 1 + p⁻¹ ∧ 0 < D ∧
      ∀ ξ : ℝ, u ξ ≤ D * Real.exp (-(c * |ξ| ^ (1 / σ))) := by
  by_cases hβ : β ≤ 1
  · have hCrit : 0 < p / (p + 1) := by positivity
    have hβpos := hCrit.trans hFaster
    have hσlt := one_div_lt_one_div_of_lt hCrit hFaster
    rw [← reciprocal_gevrey_bump_order hp] at hσlt
    simp only [one_div, inv_inv] at hσlt
    refine ⟨1 / β, C, one_le_one_div hβpos hβ, by simpa only [one_div] using hσlt, hC, ?_⟩
    simpa only [one_div, inv_inv] using hu
  · have hOrder : 1 < 1 + p⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr hp)
    refine ⟨1, C * Real.exp c, le_rfl, hOrder, mul_pos hC (Real.exp_pos _), ?_⟩
    simpa only [div_one, Real.rpow_one] using
      exp_bound_of_rpow_exp_bound (le_of_not_ge hβ) hC.le hc.le hu

/-- The actual compactly supported bump has the critical angular-frequency decay. -/
theorem gevreyBump_fourier_decay {p : ℝ} (hp : 0 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ξ : ℝ,
      ‖∫ x : ℝ, Complex.exp (-(x : ℂ) * ξ * Complex.I) * (gevreyBump p x : ℂ)‖ ≤
        C * Real.exp (-(c * |ξ| ^ (p / (p + 1)))) := by
  obtain ⟨hSmooth, C, hC, A, hA, hDeriv⟩ := gevreyBump_global_bound hp
  let f (x : ℝ) : ℂ := gevreyBump p x
  have hSmoothC : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hSmooth
  have hCompactR : HasCompactSupport (gevreyBump p) := by
    change IsCompact (tsupport (gevreyBump p))
    rw [tsupport_gevreyBump]
    exact isCompact_Icc
  have hCompactC : HasCompactSupport f := hCompactR.mono fun x hx hZero =>
    hx (by simp [f, hZero])
  have hNorm (n : ℕ) (x : ℝ) : ‖iteratedDeriv n f x‖ = |iteratedDeriv n (gevreyBump p) x| := by
    simpa only [f, Function.comp_def, Complex.ofRealLI_apply, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs] using Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        (hSmooth.contDiffAt (x := x)) (i := n) (WithTop.coe_le_coe.mpr le_top)
  have hOrder : 1 ≤ 1 + p⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hp.le)
  obtain ⟨C₁, c₁, hC₁, hc₁, hFourier⟩ :=
    exists_stretched_exp_fourier_bound hOrder hA hC hSmoothC hCompactC fun n x => by
      rw [hNorm]
      exact hDeriv n x
  exact ⟨C₁, c₁, hC₁, hc₁, by simpa only [f, reciprocal_gevrey_bump_order hp] using hFourier⟩

end MathLibrary.Analysis
