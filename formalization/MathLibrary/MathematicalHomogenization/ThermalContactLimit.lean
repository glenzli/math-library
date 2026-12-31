import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing flux and layer energy with a nonzero contact temperature jump -/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- Common flux for total bulk resistance `S`, layer resistance `R`, and
prescribed left-to-right temperature drop `Δ`. -/
def thermalContactFlux (S R Δ : ℝ) : ℝ :=
  Δ / (S + R)

/-- The minimum of the thin-layer energy with its actual contact traces. -/
def thermalContactEnergy (S R Δ : ℝ) : ℝ :=
  R * thermalContactFlux S R Δ ^ 2 / 2

/-- Exercise 26.5. As contact resistance diverges, the flux and the
thin-layer energy tend to zero, while the layer's drop tends to the
prescribed temperature difference. The final clause is an epsilon estimate
valid beyond a single common resistance threshold.
Math Workspace anchor: h-2513f79bebc93f31 -/
theorem insulating_contact_limit (left right Δ : ℝ) (hleft : 0 < left) (hright : 0 < right)
    (hΔ : Δ ≠ 0) :
    let S := left + right
    (∀ R : ℝ, 0 ≤ R → thermalContactEnergy S R Δ = Δ ^ 2 * R / (2 * (S + R) ^ 2)) ∧
    0 < |Δ| ∧
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ R ≥ B,
      |thermalContactFlux S R Δ| < ε ∧
      |R * thermalContactFlux S R Δ - Δ| < ε ∧
      |thermalContactEnergy S R Δ| < ε := by
  let S := left + right
  have hS : 0 < S := add_pos hleft hright
  change (∀ R : ℝ, 0 ≤ R → thermalContactEnergy S R Δ = Δ ^ 2 * R / (2 * (S + R) ^ 2)) ∧
    0 < |Δ| ∧ _
  have henergy (R : ℝ) (hR : 0 ≤ R) :
      thermalContactEnergy S R Δ = Δ ^ 2 * R / (2 * (S + R) ^ 2) := by
    have hd : S + R ≠ 0 := (add_pos_of_pos_of_nonneg hS hR).ne'
    unfold thermalContactEnergy thermalContactFlux
    field_simp
  refine ⟨henergy, abs_pos.mpr hΔ, ?_⟩
  intro ε hε
  let D := |Δ|
  let B := (1 + D + S * D + D ^ 2) / ε
  have hD : 0 ≤ D := abs_nonneg _
  have hSD : 0 ≤ S * D := mul_nonneg hS.le hD
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg _
  have hB : 0 ≤ B := div_nonneg (by linarith) hε.le
  refine ⟨B, hB, ?_⟩
  intro R hR
  have hR₀ : 0 ≤ R := hB.trans hR
  have hd : 0 < S + R := add_pos_of_pos_of_nonneg hS hR₀
  have hthreshold : 1 + D + S * D + D ^ 2 ≤ R * ε := (div_le_iff₀ hε).mp hR
  have hεS : 0 < ε * S := mul_pos hε hS
  have hflux : D < ε * (S + R) := by nlinarith
  have hjump : S * D < ε * (S + R) := by nlinarith
  have hpower : D ^ 2 < ε * (2 * (S + R)) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [thermalContactFlux, abs_div, abs_of_pos hd]
    exact (div_lt_iff₀ hd).mpr hflux
  · have hdiff : R * thermalContactFlux S R Δ - Δ = -(S * thermalContactFlux S R Δ) := by
      unfold thermalContactFlux
      field_simp [hd.ne']
      ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos hS, thermalContactFlux, abs_div, abs_of_pos hd,
      ← mul_div_assoc]
    exact (div_lt_iff₀ hd).mpr hjump
  · have hE₀ : 0 ≤ thermalContactEnergy S R Δ := by
      unfold thermalContactEnergy
      positivity
    have hfactor :
        thermalContactEnergy S R Δ = (R / (S + R)) * (D ^ 2 / (2 * (S + R))) := by
      rw [henergy R hR₀, show D ^ 2 = Δ ^ 2 from sq_abs Δ]
      field_simp [hd.ne']
    have hreduced : R / (S + R) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    have hbound : D ^ 2 / (2 * (S + R)) < ε := (div_lt_iff₀ (by positivity)).mpr hpower
    rw [abs_of_nonneg hE₀, hfactor]
    exact (mul_le_of_le_one_left (by positivity) hreduced).trans_lt hbound

end

end MathLibrary.MathematicalHomogenization
