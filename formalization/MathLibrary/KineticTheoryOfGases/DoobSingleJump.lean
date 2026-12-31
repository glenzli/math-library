import MathLibrary.KineticTheoryOfGases.DoobHalfSpeed
import Mathlib.Analysis.Complex.Exponential

namespace MathLibrary.KineticTheoryOfGases.DoobSingleJump

open Set
open DoobHalfSpeed (radial rates rates_pos)

noncomputable section

/-- The interior jump-time density for a path starting positive with exactly one jump.
The last exponential accounts for having no second jump before the observation time. -/
def oneJumpDensity (a b t jumpTime : ℝ) : ℝ :=
  if jumpTime ∈ Ioo 0 t then
    a * Real.exp (-a * jumpTime) * Real.exp (-b * (t - jumpTime))
  else 0

/-- Math Workspace anchor: h-a6795218eb524f2d
The one-jump density ratio has the displacement exponential and the negative-state
to positive-state eigenvector ratio from (17.4). -/
theorem exercise_17_4 {a b c k t jumpTime : ℝ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hjump : jumpTime ∈ Ioo 0 t) :
    let q := c * k - (a - b) / 2
    let r := radial a b q
    let aTilt := (rates a b q).1
    let bTilt := (rates a b q).2
    let ψ := r - (a + b) / 2
    let hPlus := a
    let hMinus := r - q
    let displacement := c * jumpTime - c * (t - jumpTime)
    0 < oneJumpDensity a b t jumpTime ∧
      0 < oneJumpDensity aTilt bTilt t jumpTime ∧
      aTilt / a = hMinus / hPlus ∧
      aTilt - a = ψ - k * c ∧ bTilt - b = ψ + k * c ∧
      -(aTilt - a) * jumpTime - (bTilt - b) * (t - jumpTime) = k * displacement - ψ * t ∧
      oneJumpDensity aTilt bTilt t jumpTime / oneJumpDensity a b t jumpTime =
        Real.exp (k * displacement - ψ * t) * (hMinus / hPlus) := by
  intro q r aTilt bTilt ψ hPlus hMinus displacement
  have hTilt : 0 < aTilt := (rates_pos ha hb q).1
  have hPlusDiff : aTilt - a = ψ - k * c := by
    change (r - q) - a = (r - (a + b) / 2) - k * c
    dsimp only [q]
    ring
  have hMinusDiff : bTilt - b = ψ + k * c := by
    change (r + q) - b = (r - (a + b) / 2) + k * c
    dsimp only [q]
    ring
  have hExponent : -(aTilt - a) * jumpTime - (bTilt - b) * (t - jumpTime) =
      k * displacement - ψ * t := by
    rw [hPlusDiff, hMinusDiff]
    dsimp only [displacement]
    ring
  have density_pos (a' b' : ℝ) (ha' : 0 < a') : 0 < oneJumpDensity a' b' t jumpTime := by
    rw [oneJumpDensity, if_pos hjump]
    exact mul_pos (mul_pos ha' (Real.exp_pos _)) (Real.exp_pos _)
  refine ⟨density_pos a b ha, density_pos aTilt bTilt hTilt, rfl, hPlusDiff, hMinusDiff, hExponent, ?_⟩
  simp only [oneJumpDensity, if_pos hjump]
  calc
    _ = (Real.exp (-aTilt * jumpTime) / Real.exp (-a * jumpTime) *
        (Real.exp (-bTilt * (t - jumpTime)) / Real.exp (-b * (t - jumpTime)))) * (aTilt / a) := by
      field_simp [ha.ne', Real.exp_ne_zero]
    _ = _ := by
      rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add]
      have hexp : (-aTilt * jumpTime - -a * jumpTime) +
          (-bTilt * (t - jumpTime) - -b * (t - jumpTime)) = k * displacement - ψ * t := by
        calc
          _ = -(aTilt - a) * jumpTime - (bTilt - b) * (t - jumpTime) := by ring
          _ = _ := hExponent
      rw [hexp]
      rfl

end

end MathLibrary.KineticTheoryOfGases.DoobSingleJump
