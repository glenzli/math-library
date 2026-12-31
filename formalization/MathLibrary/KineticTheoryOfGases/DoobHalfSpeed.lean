import MathLibrary.KineticTheoryOfGases.AsymmetricDrift
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace MathLibrary.KineticTheoryOfGases.DoobHalfSpeed

open AsymmetricDrift TwoStateDiffusion

noncomputable section

/-- The chapter's `r` at the shifted tilt `q = c k - (a - b) / 2`. -/
def radial (a b q : ℝ) : ℝ := Real.sqrt (q ^ 2 + a * b)

/-- The two Doob-transformed jump rates of (17.2), in state order. -/
def rates (a b q : ℝ) : ℝ × ℝ := (radial a b q - q, radial a b q + q)

private theorem radial_properties {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    0 < radial a b q ∧ radial a b q ^ 2 = q ^ 2 + a * b :=
  have h := add_pos_of_nonneg_of_pos (sq_nonneg q) (mul_pos ha hb)
  ⟨Real.sqrt_pos_of_pos h, Real.sq_sqrt h.le⟩

/-- Math Workspace anchor: h-1f9d0517084bc813
Both off-diagonal rates are strictly positive for every shifted tilt. -/
theorem rates_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    0 < (rates a b q).1 ∧ 0 < (rates a b q).2 := by
  have habs : |q| < radial a b q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg q) (lt_add_of_pos_right _ (mul_pos ha hb))
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  exact ⟨sub_pos.mpr hhi, by unfold rates; linarith only [hlo]⟩

/-- Math Workspace anchor: h-1f9d0517084bc813
The stationary mean of the transformed chain equals the chapter's `c q / r`. -/
theorem meanVelocity_rates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c q : ℝ) :
    meanVelocity (rates a b q).1 (rates a b q).2 c = c * q / radial a b q := by
  have hr := (radial_properties ha hb q).1.ne'
  simp only [meanVelocity_formula, rates]
  rw [show radial a b q + q - (radial a b q - q) = 2 * q by ring,
      show radial a b q - q + (radial a b q + q) = 2 * radial a b q by ring]
  field_simp [hr]

private theorem halfSpeed_iff_radial {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (q : ℝ) : meanVelocity (rates a b q).1 (rates a b q).2 c = c / 2 ↔ radial a b q = 2 * q := by
  have hr := (radial_properties ha hb q).1.ne'
  rw [meanVelocity_rates ha hb, div_eq_div_iff hr (by norm_num), mul_assoc,
    mul_right_inj' hc.ne', mul_comm q (2 : ℝ)]
  exact eq_comm

private theorem halfSpeed_parameter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.sqrt (a * b) / Real.sqrt 3 ∧ 3 * (Real.sqrt (a * b) / Real.sqrt 3) ^ 2 = a * b := by
  have hab := mul_pos ha hb
  have h3 : (0 : ℝ) < 3 := by norm_num
  refine ⟨div_pos (Real.sqrt_pos_of_pos hab) (Real.sqrt_pos_of_pos h3), ?_⟩
  rw [div_pow, Real.sq_sqrt hab.le, Real.sq_sqrt h3.le]
  ring

/-- Math Workspace anchor: h-1f9d0517084bc813
The target mean `c / 2` fixes the two jump rates and the positive-state probability. -/
theorem exercise_17_3_rates {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (q : ℝ)
    (hmean : meanVelocity (rates a b q).1 (rates a b q).2 c = c / 2) :
    rates a b q = (Real.sqrt (a * b) / Real.sqrt 3, Real.sqrt (3 * a * b)) ∧
      (stationaryWeights (rates a b q).1 (rates a b q).2).1 = 3 / 4 := by
  obtain ⟨hrpos, hrsq⟩ := radial_properties ha hb q
  obtain ⟨hrootpos, hrootsq⟩ := halfSpeed_parameter ha hb
  have hr := (halfSpeed_iff_radial ha hb hc q).mp hmean
  have hqpos : 0 < q := by linarith only [hrpos, hr]
  have hq3 : 3 * q ^ 2 = a * b := by
    rw [hr] at hrsq
    nlinarith only [hrsq]
  have hq : q = Real.sqrt (a * b) / Real.sqrt 3 :=
    (sq_eq_sq₀ hqpos.le hrootpos.le).mp (by linarith only [hq3, hrootsq])
  have hq₂ : 3 * q = Real.sqrt (3 * a * b) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hq3]
  constructor
  · apply Prod.ext
    · change radial a b q - q = _
      rw [hr]
      linarith only [hq]
    · change radial a b q + q = _
      rw [hr]
      linarith only [hq₂]
  · simp only [stationaryWeights, rates, hr]
    have hden : 0 < (2 * q - q) + (2 * q + q) := by linarith only [hqpos]
    apply (div_eq_div_iff hden.ne' (by norm_num)).mpr
    ring

/-- Math Workspace anchor: h-1f9d0517084bc813
An actual finite tilt `k` realizes the requested half-speed mean. -/
theorem exercise_17_3_exists {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ k : ℝ, let q := c * k - (a - b) / 2
      meanVelocity (rates a b q).1 (rates a b q).2 c = c / 2 := by
  let q₀ := Real.sqrt (a * b) / Real.sqrt 3
  let k := (q₀ + (a - b) / 2) / c
  have hq : c * k - (a - b) / 2 = q₀ := by
    unfold k
    field_simp [hc.ne']
    ring
  obtain ⟨hqpos, hq3⟩ := halfSpeed_parameter ha hb
  obtain ⟨hrpos, hrsq⟩ := radial_properties ha hb q₀
  refine ⟨k, ?_⟩
  dsimp only
  rw [hq, halfSpeed_iff_radial ha hb hc]
  exact (sq_eq_sq₀ hrpos.le (mul_nonneg (by norm_num) hqpos.le)).mp (by
    rw [hrsq]
    change q₀ ^ 2 + a * b = (2 * q₀) ^ 2
    nlinarith only [hq3])

end

end MathLibrary.KineticTheoryOfGases.DoobHalfSpeed
