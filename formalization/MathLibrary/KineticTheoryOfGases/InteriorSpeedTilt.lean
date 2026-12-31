import MathLibrary.KineticTheoryOfGases.AsymmetricSpeedCost
import Mathlib.Tactic.Positivity

namespace MathLibrary.KineticTheoryOfGases.InteriorSpeedTilt

open DoobHalfSpeed DoobZeroDrift

noncomputable section

/-- The real Legendre expression using the chapter's scaled cumulant in (16.1). -/
def legendreScore (a b c w k : ℝ) : ℝ :=
  k * w - (radial a b (c * k - (a - b) / 2) - (a + b) / 2)

/-- The explicit parameter from (16.4), for a speed in the open support interval. -/
def interiorTilt (a b c w : ℝ) : ℝ :=
  (a - b) / (2 * c) + Real.sqrt (a * b) / c * ((w / c) / Real.sqrt (1 - (w / c) ^ 2))

private theorem scalarScore_max {s l m : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hunit : l ^ 2 + m ^ 2 = 1) (q : ℝ) :
    m * q - Real.sqrt (q ^ 2 + s ^ 2) ≤ -(s * l) ∧
      (m * q - Real.sqrt (q ^ 2 + s ^ 2) = -(s * l) ↔ q = s * m / l) := by
  let r := Real.sqrt (q ^ 2 + s ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = q ^ 2 + s ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg q) (sq_nonneg s))
  have hnorm : (s * l + m * q) ^ 2 + (q * l - s * m) ^ 2 = r ^ 2 := by
    calc
      _ = (q ^ 2 + s ^ 2) * (l ^ 2 + m ^ 2) := by ring
      _ = _ := by rw [hunit, mul_one, hrsq]
  change m * q - r ≤ -(s * l) ∧ (m * q - r = -(s * l) ↔ q = s * m / l)
  have hle : s * l + m * q ≤ r := by
    apply le_of_sq_le_sq _ hr
    linarith only [hnorm, sq_nonneg (q * l - s * m)]
  refine ⟨by linarith only [hle], ?_⟩
  constructor
  · intro heq
    have he : r = s * l + m * q := by linarith only [heq]
    rw [he] at hnorm
    have hz : (q * l - s * m) ^ 2 = 0 := by linarith only [hnorm]
    exact (eq_div_iff hl.ne').mpr (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · rintro rfl
    have hcross : s * m / l * l - s * m = 0 := by rw [div_mul_cancel₀ _ hl.ne', sub_self]
    have hnonneg : 0 ≤ s * l + m * (s * m / l) := by
      rw [show m * (s * m / l) = s * m ^ 2 / l by ring]
      exact add_nonneg (mul_nonneg hs.le hl.le) (div_nonneg (mul_nonneg hs.le (sq_nonneg m)) hl.le)
    rw [hcross, zero_pow two_ne_zero, add_zero] at hnorm
    have heq := (sq_eq_sq₀ hnonneg hr).mp hnorm
    linarith only [heq]

/-- Math Workspace anchor: h-25a3d99c2d1fff8b
For an interior speed, (16.4) is the unique maximizing tilt and its value is (16.3). -/
theorem interiorTilt_unique_max {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : |w| < c) :
    legendreScore a b c w (interiorTilt a b c w) = supportedRate a b c w ∧
      ∀ k : ℝ, legendreScore a b c w k ≤ legendreScore a b c w (interiorTilt a b c w) ∧
        (legendreScore a b c w k = legendreScore a b c w (interiorTilt a b c w) ↔
          k = interiorTilt a b c w) := by
  let m := w / c
  let s := Real.sqrt (a * b)
  let l := Real.sqrt (1 - m ^ 2)
  let q (k : ℝ) := c * k - (a - b) / 2
  let k₀ := interiorTilt a b c w
  let offset := w * (a - b) / (2 * c) + (a + b) / 2
  have hmAbs : |m| < 1 := by
    dsimp only [m]
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hw
  have hmSq : m ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa only [abs_one] using hmAbs)
  have hInterior : 0 < 1 - m ^ 2 := sub_pos.mpr (by simpa only [one_pow] using hmSq)
  have hs : 0 < s := Real.sqrt_pos_of_pos (mul_pos ha hb)
  have hssq : s ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hl : 0 < l := Real.sqrt_pos_of_pos hInterior
  have hlSq : l ^ 2 = 1 - m ^ 2 := Real.sq_sqrt hInterior.le
  have hunit : l ^ 2 + m ^ 2 = 1 := by rw [hlSq, sub_add_cancel]
  have hq₀ : q k₀ = s * m / l := by
    change c * ((a - b) / (2 * c) + s / c * (m / l)) - (a - b) / 2 = _
    field_simp [hc.ne', hl.ne']
    ring
  have hscore (k : ℝ) : legendreScore a b c w k =
      m * q k - Real.sqrt (q k ^ 2 + s ^ 2) + offset := by
    have hwk : k * w = m * q k + w * (a - b) / (2 * c) := by
      dsimp only [m, q]
      field_simp [hc.ne']
      ring
    unfold legendreScore radial
    rw [hwk, hssq]
    change m * q k + w * (a - b) / (2 * c) - (Real.sqrt (q k ^ 2 + a * b) - (a + b) / 2) =
      m * q k - Real.sqrt (q k ^ 2 + a * b) + (w * (a - b) / (2 * c) + (a + b) / 2)
    ring
  have hmax (k : ℝ) := scalarScore_max hs hl hunit (q k)
  have hvalue : legendreScore a b c w k₀ = -(s * l) + offset := by
    rw [hscore, (hmax k₀).2.mpr hq₀]
  have hrate : supportedRate a b c w = -(s * l) + offset := by
    dsimp only [supportedRate, s, l, m, offset]
    ring
  refine ⟨hvalue.trans hrate.symm, fun k => ⟨?_, ?_⟩⟩
  · rw [hscore k, hvalue]
    exact add_le_add_left (hmax k).1 offset
  · constructor
    · intro he
      rw [hscore k, hvalue] at he
      have hq := ((hmax k).2.mp (add_right_cancel he)).trans hq₀.symm
      dsimp only [q] at hq
      exact (mul_right_inj' hc.ne').mp (by linarith only [hq])
    · rintro rfl
      rfl

end

end MathLibrary.KineticTheoryOfGases.InteriorSpeedTilt
