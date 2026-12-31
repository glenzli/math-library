import MathLibrary.MathematicalGeophysicalModels.TwoLayerBetaThreshold

namespace MathLibrary.MathematicalGeophysicalModels

open Complex
open scoped ComplexConjugate

/-- The weighted potential-vorticity gradient identity for any growing mode.
The two layer amplitudes of such a mode are both nonzero.

Math Workspace anchor: h-81a2d6d6583ef641
-/
theorem twoLayer_growing_mode_pv_gradient_identity
    (F β U mean k ℓ : ℝ) (c : ℂ) (v : Fin 2 → ℂ) (hF : 0 < F)
    (hc : 0 < c.im) (hv : v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0)
    (heq : twoLayerModeEquations (↑(k ^ 2 + ℓ ^ 2 : ℝ)) F β U (c - mean) v) :
    let φ₁ := v 0 + v 1
    let φ₂ := v 0 - v 1
    φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧
      (β + 2 * F * U) * normSq φ₁ / normSq ((↑(mean + U : ℝ) : ℂ) - c) +
        (β - 2 * F * U) * normSq φ₂ / normSq ((↑(mean - U : ℝ) : ℂ) - c) = 0 := by
  dsimp only
  let s : ℝ := k ^ 2 + ℓ ^ 2
  let φ₁ := v 0 + v 1
  let φ₂ := v 0 - v 1
  let r₁ := -((s : ℂ) + F) * φ₁ + F * φ₂
  let r₂ := -((s : ℂ) + F) * φ₂ + F * φ₁
  let d₁ : ℂ := (↑(mean + U : ℝ) : ℂ) - c
  let d₂ : ℂ := (↑(mean - U : ℝ) : ℂ) - c
  let Q₁ := β + 2 * F * U
  let Q₂ := β - 2 * F * U
  change φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧ Q₁ * normSq φ₁ / normSq d₁ + Q₂ * normSq φ₂ / normSq d₂ = 0
  have hFn : (F : ℂ) ≠ 0 := ofReal_ne_zero.mpr hF.ne'
  have hd₁ : d₁.im = -c.im := by simp [d₁, sub_im]
  have hd₂ : d₂.im = -c.im := by simp [d₂, sub_im]
  have nonzeroD (d : ℂ) (hd : d.im = -c.im) : d ≠ 0 := by
    intro h
    exact hc.ne' (by simpa [h] using hd.symm)
  have hd₁' : d₁ = (U : ℂ) - (c - mean) := by
    dsimp only [d₁]
    push_cast
    ring
  have hd₂' : d₂ = -(U : ℂ) - (c - mean) := by
    dsimp only [d₂]
    push_cast
    ring
  dsimp only [twoLayerModeEquations] at heq
  push_cast at heq
  have row₁ : d₁ * r₁ + (Q₁ : ℂ) * φ₁ = 0 := by
    rw [hd₁']
    dsimp only [r₁, Q₁, s, φ₁, φ₂]
    push_cast
    exact heq.1
  have row₂ : d₂ * r₂ + (Q₂ : ℂ) * φ₂ = 0 := by
    rw [hd₂']
    dsimp only [r₂, Q₂, s, φ₁, φ₂]
    push_cast
    exact heq.2
  have hφ₁ : φ₁ ≠ 0 := by
    intro hz
    have hcross : d₁ * ((F : ℂ) * φ₂) = 0 := by simpa [r₁, hz] using row₁
    have hother := (mul_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (nonzeroD d₁ hd₁))).resolve_left hFn
    exact hv.elim (fun h => h hz) (fun h => h hother)
  have hφ₂ : φ₂ ≠ 0 := by
    intro hz
    have hcross : d₂ * ((F : ℂ) * φ₁) = 0 := by simpa [r₂, hz] using row₂
    have hother := (mul_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (nonzeroD d₂ hd₂))).resolve_left hFn
    exact hv.elim (fun h => h hother) (fun h => h hz)
  refine ⟨hφ₁, hφ₂, ?_⟩
  have hreal : (r₁ * conj φ₁ + r₂ * conj φ₂).im = 0 := by
    simp only [r₁, r₂, add_mul, add_im, mul_im, mul_re, neg_im, neg_re, add_re,
      ofReal_im, ofReal_re, conj_re, conj_im]
    ring
  have term_im (d r φ : ℂ) (Q : ℝ) (hd : d.im = -c.im)
      (hrow : d * r + (Q : ℂ) * φ = 0) :
      (r * conj φ).im = -c.im * (Q * normSq φ / normSq d) := by
    have hr : d * r = -(Q : ℂ) * φ := by linear_combination hrow
    have hquot : r * conj φ = -(↑(Q * normSq φ : ℝ) : ℂ) / d := by
      apply (eq_div_iff (nonzeroD d hd)).mpr
      calc
        r * conj φ * d = (d * r) * conj φ := by ring
        _ = -(Q : ℂ) * (φ * conj φ) := by rw [hr, mul_assoc]
        _ = -(↑(Q * normSq φ : ℝ) : ℂ) := by rw [mul_conj, ofReal_mul, neg_mul]
    rw [hquot, div_im]
    simp only [neg_im, ofReal_im, neg_zero, zero_mul, zero_div, neg_re, ofReal_re, hd, zero_sub]
    ring
  rw [add_im, term_im d₁ r₁ φ₁ Q₁ hd₁ row₁, term_im d₂ r₂ φ₂ Q₂ hd₂ row₂, ← mul_add] at hreal
  exact (mul_eq_zero.mp hreal).resolve_left (neg_ne_zero.mpr hc.ne')

/-- Strictly opposite background potential-vorticity gradients are also sufficient for
existence of a growing mode when the wavenumbers are unrestricted.

Math Workspace anchor: h-81a2d6d6583ef641
-/
theorem twoLayer_continuous_growth_iff_pv_gradients_opposite (F β U mean : ℝ) (hF : 0 < F) :
    (∃ (k ℓ : ℝ) (c : ℂ), 0 < k ∧ twoLayerGrowingMode F β U mean k ℓ c) ↔
      (β + 2 * F * U) * (β - 2 * F * U) < 0 := by
  have hscale : 0 < 2 * F := by positivity
  rw [twoLayer_beta_continuous_growth_iff F β U mean hF, div_lt_iff₀ hscale,
    ← sq_lt_sq₀ (abs_nonneg β) (mul_nonneg (abs_nonneg U) hscale.le), mul_pow, sq_abs, sq_abs]
  have hproduct :
      (β + 2 * F * U) * (β - 2 * F * U) = β ^ 2 - U ^ 2 * (2 * F) ^ 2 := by ring
  rw [hproduct, sub_neg]

/-- A growing mode at any wavevector with positive along-flow wavenumber requires strictly
opposite background potential-vorticity gradients.

Math Workspace anchor: h-81a2d6d6583ef641
-/
theorem twoLayer_growing_mode_pv_gradients_opposite (F β U mean k ℓ : ℝ)
    (c : ℂ) (hF : 0 < F) (hk : 0 < k) (hmode : twoLayerGrowingMode F β U mean k ℓ c) :
    (β + 2 * F * U) * (β - 2 * F * U) < 0 :=
  (twoLayer_continuous_growth_iff_pv_gradients_opposite F β U mean hF).mp ⟨k, ℓ, c, hk, hmode⟩

end MathLibrary.MathematicalGeophysicalModels
