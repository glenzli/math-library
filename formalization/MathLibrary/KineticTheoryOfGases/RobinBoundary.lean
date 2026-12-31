import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MathLibrary.KineticTheoryOfGases.RobinBoundary

noncomputable section

/-- Exchange coefficient for a wall with reflection probability `r`. -/
def exchangeCoefficient (v ε r : ℝ) : ℝ := v / ε * ((1 - r) / (1 + r))

/-- Reflection probability used to match the desired exchange coefficient `κ`. -/
def reflectionProbability (v ε κ : ℝ) : ℝ := (v - ε * κ) / (v + ε * κ)

/-- Math Workspace anchor: h-cfee020aebc84cfd
The wall law in incoming and outgoing densities is equivalent to
the exchange law in total density and outward flux. -/
theorem reflection_law_iff_exchange {v ε r : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hr : 0 ≤ r ∧ r ≤ 1) (fIn fOut g : ℝ) :
    fIn = r * fOut + (1 - r) * g / 2 ↔
      (v / ε) * (fOut - fIn) = exchangeCoefficient v ε r * (fIn + fOut - g) := by
  have hrden : 1 + r ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hr.1).ne'
  rw [exchangeCoefficient, mul_assoc, (mul_right_inj' (div_ne_zero hv.ne' hε.ne')),
    div_mul_eq_mul_div, eq_div_iff hrden]
  constructor
  · intro h
    linear_combination -2 * h
  · intro h
    linear_combination -(1 / 2 : ℝ) * h

/-- Math Workspace anchor: h-cfee020aebc84cfd
Every admissible prescribed coefficient is matched exactly by a
physical reflection probability. -/
theorem reflectionProbability_matches {v ε κ : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hκ : 0 ≤ κ) (hfit : ε * κ ≤ v) :
    (0 ≤ reflectionProbability v ε κ ∧ reflectionProbability v ε κ ≤ 1) ∧
      exchangeCoefficient v ε (reflectionProbability v ε κ) = κ := by
  have hprod : 0 ≤ ε * κ := mul_nonneg hε.le hκ
  have hvden : 0 < v + ε * κ := add_pos_of_pos_of_nonneg hv hprod
  have hr : 0 ≤ reflectionProbability v ε κ :=
    div_nonneg (sub_nonneg.mpr hfit) hvden.le
  have hupper : reflectionProbability v ε κ ≤ 1 :=
    (div_le_one hvden).mpr ((sub_le_self _ hprod).trans (le_add_of_nonneg_right hprod))
  have hrden : 1 + reflectionProbability v ε κ ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one hr).ne'
  refine ⟨⟨hr, hupper⟩, ?_⟩
  have hratio : (1 - reflectionProbability v ε κ) / (1 + reflectionProbability v ε κ) =
      ε * κ / v := by
    apply (div_eq_div_iff hrden hv.ne').mpr
    unfold reflectionProbability
    field_simp [hvden.ne']
    ring
  rw [exchangeCoefficient, hratio]
  field_simp [hv.ne', hε.ne']

end

end MathLibrary.KineticTheoryOfGases.RobinBoundary
