import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MathLibrary.KineticTheoryOfGases.InflowExtrapolation

noncomputable section

/-- The diffusion coefficient of the two-speed inflow model. -/
def diffusionCoefficient (v ν : ℝ) : ℝ := v ^ 2 / ν

/-- The extrapolation length at either endpoint of the interval. -/
def extrapolationLength (v ν ε : ℝ) : ℝ := ε * v / ν

/-- The density slope in equation (11.4). -/
def slope (L v ν ε a b : ℝ) : ℝ := 2 * (b - a) / (L + 2 * extrapolationLength v ν ε)

/-- The affine steady density, extended to the whole line. -/
def density (L v ν ε a b x : ℝ) : ℝ :=
  2 * a + (x + extrapolationLength v ν ε) * slope L v ν ε a b

/-- The rightward steady flux in equation (11.4). -/
def flux (L v ν ε a b : ℝ) : ℝ := -diffusionCoefficient v ν * slope L v ν ε a b

/-- Math Workspace anchor: h-a576840ed3ff0ffd
The affine density attains the two prescribed values at the extrapolated endpoints.
The flux denominator splits into the interior resistance and two equal endpoint resistances. -/
theorem exercise_11_2 {L v ν ε a b : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hν : 0 < ν) (hε : 0 < ε) :
    let D := diffusionCoefficient v ν
    let ℓ := extrapolationLength v ν ε
    density L v ν ε a b (-ℓ) = 2 * a ∧
      density L v ν ε a b (L + ℓ) = 2 * b ∧
      flux L v ν ε a b = 2 * (a - b) / (L / D + ℓ / D + ℓ / D) ∧
      ℓ / D = ε / v ∧
      flux L v ν ε a b = 2 * (a - b) / (L / D + 2 * ε / v) := by
  intro D ℓ
  let m := slope L v ν ε a b
  have hD : 0 < D := div_pos (pow_pos hv _) hν
  have hℓ : 0 < ℓ := div_pos (mul_pos hε hv) hν
  have hlength : 0 < L + 2 * ℓ := add_pos hL (mul_pos (by norm_num) hℓ)
  have hm : m * (L + 2 * ℓ) = 2 * (b - a) := div_mul_cancel₀ _ hlength.ne'
  have hresistance : L / D + ℓ / D + ℓ / D = (L + 2 * ℓ) / D := by ring
  have hresistance_pos : 0 < L / D + ℓ / D + ℓ / D := by
    rw [hresistance]
    exact div_pos hlength hD
  have hscale : (L + 2 * ℓ) / D * D = L + 2 * ℓ := div_mul_cancel₀ _ hD.ne'
  have hendpoint : ℓ / D = ε / v := by
    change (ε * v / ν) / (v ^ 2 / ν) = ε / v
    field_simp [hv.ne', hν.ne']
  have hflux : flux L v ν ε a b = 2 * (a - b) / (L / D + ℓ / D + ℓ / D) := by
    apply (eq_div_iff hresistance_pos.ne').mpr
    change -D * m * (L / D + ℓ / D + ℓ / D) = _
    calc
      _ = -(m * (((L + 2 * ℓ) / D) * D)) := by rw [hresistance]; ring
      _ = _ := by rw [hscale, hm]; ring
  refine ⟨?_, ?_, hflux, hendpoint, ?_⟩
  · change 2 * a + (-ℓ + ℓ) * m = 2 * a
    simp
  · change 2 * a + (L + ℓ + ℓ) * m = 2 * b
    rw [show L + ℓ + ℓ = L + 2 * ℓ by ring, mul_comm _ m, hm]
    ring
  · rw [hflux, hendpoint]
    congr 1
    ring

/-- Math Workspace anchor: h-a576840ed3ff0ffd
Equal inflow values give zero flux. -/
theorem flux_eq_zero_of_equal_inflow (L v ν ε a : ℝ) : flux L v ν ε a a = 0 := by
  simp [flux, slope]

end

end MathLibrary.KineticTheoryOfGases.InflowExtrapolation
