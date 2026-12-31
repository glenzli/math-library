import MathLibrary.MathematicalHomogenization.ThermalContactLimit

/-! # Two thin-layer halves with different conductivity scalings -/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- Each half has thickness `δ / 2`. Their respective conductivities are
`a * δ` and `b`. -/
def splitLayerResistances (a b δ : ℝ) : ℝ × ℝ :=
  ((δ / 2) / (a * δ), (δ / 2) / b)

/-- Common heat flux and the two local temperature drops, in their physical order. -/
def splitLayerReadout (S a b Δ δ : ℝ) : ℝ × ℝ × ℝ :=
  let (left, right) := splitLayerResistances a b δ
  let q := thermalContactFlux S (left + right) Δ
  (q, left * q, right * q)

/-- Exercise 26.2. The first half retains its exact resistance, the second
half loses it in the limit, and only the first half contributes the limiting
temperature jump.
Math Workspace anchor: h-bd09318e006e4948 -/
theorem split_thin_contact_limit (R_left R_right a b Δ : ℝ)
    (hl : 0 < R_left) (hr : 0 < R_right) (ha : 0 < a) (hb : 0 < b) :
    let S := R_left + R_right
    let L := (2 * a)⁻¹
    let q₀ := thermalContactFlux S L Δ
    (∀ δ : ℝ, 0 < δ →
      let r := splitLayerResistances a b δ
      r.1 = L ∧ r.2 = δ / (2 * b) ∧ r.1 + r.2 = L + δ / (2 * b)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ δ, 0 < δ → δ < η →
        let z := splitLayerReadout S a b Δ δ
        |z.1 - q₀| < ε ∧ |z.2.1 - L * q₀| < ε ∧ |z.2.2| < ε := by
  let S := R_left + R_right
  let L := (2 * a)⁻¹
  let d₀ := S + L
  let q₀ := Δ / d₀
  have hS : 0 < S := add_pos hl hr
  have hL : 0 < L := inv_pos.mpr (by positivity)
  have hdenom : 0 < d₀ := add_pos hS hL
  have hresistance (δ : ℝ) (hδ : 0 < δ) :
      splitLayerResistances a b δ = (L, δ / (2 * b)) := by
    apply Prod.ext
    · change (δ / 2) / (a * δ) = (2 * a)⁻¹
      field_simp [ha.ne', hδ.ne']
    · change (δ / 2) / b = δ / (2 * b)
      rw [div_div]
  dsimp only
  refine ⟨?_, ?_⟩
  · intro δ hδ
    rw [hresistance δ hδ]
    exact ⟨rfl, rfl, rfl⟩
  · change ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ δ, 0 < δ → δ < η →
      let z := splitLayerReadout S a b Δ δ
      |z.1 - q₀| < ε ∧ |z.2.1 - L * q₀| < ε ∧ |z.2.2| < ε
    intro ε hε
    let M := |Δ| / d₀
    let Q := M / d₀
    let C := 1 + M + Q + L * Q
    have hM : 0 ≤ M := div_nonneg (abs_nonneg _) hdenom.le
    have hQ : 0 ≤ Q := div_nonneg hM hdenom.le
    have hLQ : 0 ≤ L * Q := mul_nonneg hL.le hQ
    have hC : 0 < C := by dsimp [C]; linarith
    refine ⟨(2 * b) * ε / C, by positivity, ?_⟩
    intro δ hδ hδη
    let w := δ / (2 * b)
    let q := Δ / (d₀ + w)
    have hw : 0 < w := by dsimp [w]; positivity
    have htotal : 0 < d₀ + w := add_pos hdenom hw
    have hsmall : w * C < ε := by
      have hmul := (lt_div_iff₀ hC).mp hδη
      calc
        _ = (δ * C) / (2 * b) := by dsimp [w]; ring
        _ < ε := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hstate : splitLayerReadout S a b Δ δ = (q, L * q, w * q) := by
      unfold splitLayerReadout
      rw [hresistance δ hδ]
      simp [thermalContactFlux, q, d₀, w, add_assoc]
    have hflux : |q| ≤ M := by
      dsimp [q, M]
      rw [abs_div, abs_of_pos htotal]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hdenom (le_add_of_nonneg_right hw.le)
    have hdiff : q - q₀ = -(w / d₀) * q := by
      dsimp only [q, q₀]
      field_simp [hdenom.ne', htotal.ne']
      ring
    have hdiffBound : |q - q₀| ≤ w * Q := by
      rw [hdiff, neg_mul, abs_neg, abs_mul, abs_of_nonneg (div_nonneg hw.le hdenom.le)]
      calc
        _ ≤ (w / d₀) * M := mul_le_mul_of_nonneg_left hflux (div_nonneg hw.le hdenom.le)
        _ = w * Q := by dsimp [Q]; ring
    have hleftBound : |L * q - L * q₀| ≤ w * (L * Q) := by
      rw [← mul_sub, abs_mul, abs_of_pos hL]
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hdiffBound hL.le
    have hrightBound : |w * q| ≤ w * M := by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_mul_of_nonneg_left hflux hw.le
    rw [hstate]
    refine ⟨hdiffBound.trans_lt ?_, hleftBound.trans_lt ?_, hrightBound.trans_lt ?_⟩
    · exact (mul_le_mul_of_nonneg_left (show Q ≤ C from by dsimp [C]; linarith) hw.le).trans_lt hsmall
    · exact (mul_le_mul_of_nonneg_left (show L * Q ≤ C from by dsimp [C]; linarith) hw.le).trans_lt hsmall
    · exact (mul_le_mul_of_nonneg_left (show M ≤ C from by dsimp [C]; linarith) hw.le).trans_lt hsmall

end

end MathLibrary.MathematicalHomogenization
