import MathLibrary.MathematicalRelativity.CausalConePaths
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # First meetings on a circular cylinder and the rotating clock's proper time -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set MeasureTheory
open scoped Interval

/-- The true periodic angle coordinate of the trace with constant angular rate `u`.
Math Workspace anchor: h-818c90261f12846a -/
def circularAngle (u t : ℝ) : AddCircle (2 * Real.pi) := (u * t : ℝ)

/-- The first strictly positive time at which the actual periodic angle traces meet.
Math Workspace anchor: h-818c90261f12846a -/
def FirstCircularMeeting (u Ω t : ℝ) : Prop :=
    0 < t ∧ circularAngle u t = circularAngle Ω t ∧
      ∀ s, 0 < s → circularAngle u s = circularAngle Ω s → t ≤ s

private theorem circular_meeting_lift (u Ω t : ℝ) :
    circularAngle u t = circularAngle Ω t ↔ ∃ z : ℤ, (z : ℝ) * (2 * Real.pi) = (u - Ω) * t := by
  rw [circularAngle, circularAngle, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff, sub_mul]
  simp only [zsmul_eq_mul]

private theorem first_circular_meeting_pos {u Ω : ℝ} (h : 0 < u - Ω) :
    FirstCircularMeeting u Ω ((2 * Real.pi) / (u - Ω)) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨div_pos hπ h, (circular_meeting_lift _ _ _).2 ⟨1, ?_⟩, ?_⟩
  · rw [Int.cast_one, one_mul, mul_div_cancel₀ _ h.ne']
  · intro s hs hMeet
    obtain ⟨z, hz⟩ := (circular_meeting_lift _ _ _).1 hMeet
    have hzPos : 0 < (z : ℝ) := pos_of_mul_pos_left (hz.symm ▸ mul_pos h hs) hπ.le
    have hzInt : 0 < z := by exact_mod_cast hzPos
    have hzOne : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    refine (div_le_iff₀ h).2 ?_
    calc
      2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
      _ ≤ (z : ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_right hzOne hπ.le
      _ = s * (u - Ω) := hz.trans (mul_comm _ _)

private theorem first_circular_meeting_symm {u Ω t : ℝ} (h : FirstCircularMeeting u Ω t) :
    FirstCircularMeeting Ω u t := ⟨h.1, h.2.1.symm, fun s hs hs' => h.2.2 s hs hs'.symm⟩

private abbrev circleAxis (i : Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ i

/-- The actual rotating clock worldline in the ambient Minkowski spacetime.
Math Workspace anchor: h-818c90261f12846a -/
def rotatingClockWorldline (c R Ω t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (c * t, (R * Real.cos (Ω * t)) • circleAxis 0 + (R * Real.sin (Ω * t)) • circleAxis 1)

private theorem rotatingClock_hasDerivAt (c R Ω t : ℝ) :
    HasDerivAt (rotatingClockWorldline c R Ω)
      (c, (R * (-Real.sin (Ω * t) * Ω)) • circleAxis 0 + (R * (Real.cos (Ω * t) * Ω)) • circleAxis 1) t := by
  have hPhase : HasDerivAt (fun s : ℝ => Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have h₀ := (((Real.hasDerivAt_cos (Ω * t)).comp t hPhase).const_mul R).smul (hasDerivAt_const t (circleAxis 0))
  have h₁ := (((Real.hasDerivAt_sin (Ω * t)).comp t hPhase).const_mul R).smul (hasDerivAt_const t (circleAxis 1))
  have hT : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  change HasDerivAt (fun s => (c * s,
    (R * Real.cos (Ω * s)) • circleAxis 0 + (R * Real.sin (Ω * s)) • circleAxis 1)) _ t
  simpa [Function.comp_def] using HasDerivAt.prodMk hT (h₀.add h₁)

/-- Coordinate differentiation of the ambient circular trajectory gives the invariant
squared interval per unit laboratory time.
Math Workspace anchor: h-818c90261f12846a -/
theorem rotatingClock_square_velocity (c R Ω t : ℝ) :
    spacetimeSquare (deriv (rotatingClockWorldline c R Ω) t) = c ^ 2 - (R * Ω) ^ 2 := by
  rw [(rotatingClock_hasDerivAt c R Ω t).deriv, spacetimeSquare_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]
  calc
    _ = (R * Ω) ^ 2 * (Real.sin (Ω * t) ^ 2 + Real.cos (Ω * t) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The clock measures the integral of the actual squared interval rate, in time units.
Math Workspace anchor: h-818c90261f12846a -/
def rotatingClockProperTime (c R Ω t : ℝ) : ℝ :=
  ∫ s in 0..t, Real.sqrt (spacetimeSquare (deriv (rotatingClockWorldline c R Ω) s)) / c

private theorem circular_clock_rate {c R Ω : ℝ} (hc : 0 < c) :
    Real.sqrt (c ^ 2 - (R * Ω) ^ 2) / c = Real.sqrt (1 - (R * Ω / c) ^ 2) := by
  have hEq : c ^ 2 - (R * Ω) ^ 2 = c ^ 2 * (1 - (R * Ω / c) ^ 2) := by field_simp
  rw [hEq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_comm, mul_div_cancel_right₀ _ hc.ne']

/-- Integration of the actual circular worldline gives a constant factor multiplying the
laboratory time. In the timelike regime this is the rotating clock's proper time.
Math Workspace anchor: h-818c90261f12846a -/
theorem rotatingClockProperTime_eq {c R Ω : ℝ} (hc : 0 < c) (t : ℝ) :
    rotatingClockProperTime c R Ω t = Real.sqrt (1 - (R * Ω / c) ^ 2) * t := by
  simp only [rotatingClockProperTime, rotatingClock_square_velocity, circular_clock_rate hc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Both specified times are genuinely the first noninitial meetings on the periodic
circle, and the rotating observer measures the signed proper-time difference in (11.1).
Math Workspace anchor: h-818c90261f12846a -/
theorem rotating_clock_first_arrivals {c R Ω : ℝ} (hc : 0 < c) (hR : 0 < R) (hβ : |R * Ω / c| < 1) :
    let tPlus := 2 * Real.pi / (c / R - Ω)
    let tMinus := 2 * Real.pi / (c / R + Ω)
    FirstCircularMeeting (c / R) Ω tPlus ∧ FirstCircularMeeting (-(c / R)) Ω tMinus ∧
    tPlus - tMinus = 4 * Real.pi * R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2) ∧
    rotatingClockProperTime c R Ω tPlus - rotatingClockProperTime c R Ω tMinus =
      4 * Real.pi * R ^ 2 * Ω / (c ^ 2 * Real.sqrt (1 - (R * Ω / c) ^ 2)) := by
  intro tPlus tMinus
  obtain ⟨hl, hu⟩ := abs_lt.mp hβ
  have hp : 0 < c / R - Ω := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hR).2
    have h := (div_lt_iff₀ hc).1 hu
    simpa [mul_comm] using h
  have hn : 0 < c / R + Ω := by
    change 0 < c / R + Ω
    have h : -(c / R) < Ω := by
      rw [← neg_div]
      apply (div_lt_iff₀ hR).2
      simpa [mul_comm] using (lt_div_iff₀ hc).1 hl
    linarith
  have hMinus : 0 < Ω - (-(c / R)) := by rw [sub_neg_eq_add, add_comm]; exact hn
  have hSub : 0 < 1 - (R * Ω / c) ^ 2 := by
    have hsq : (R * Ω / c) ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
    linarith
  have hQ : c ^ 2 - (R * Ω) ^ 2 = c ^ 2 * (1 - (R * Ω / c) ^ 2) := by field_simp
  have hTime : tPlus - tMinus = 4 * Real.pi * R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2) := by
    dsimp only [tPlus, tMinus]
    have hMinusRaw : c / R - Ω = (c - R * Ω) / R := by
      field_simp
    have hPlusRaw : c / R + Ω = (c + R * Ω) / R := by
      field_simp
    have hMinusC : c - R * Ω ≠ 0 := by
      have h := (div_lt_iff₀ hc).1 hu
      linarith
    have hPlusC : c + R * Ω ≠ 0 := by
      have h := (lt_div_iff₀ hc).1 hl
      linarith
    have hFactored : c ^ 2 - (R * Ω) ^ 2 = (c - R * Ω) * (c + R * Ω) := by ring
    rw [hMinusRaw, hPlusRaw, hFactored, div_div_eq_mul_div, div_div_eq_mul_div]
    field_simp
    ring
  refine ⟨first_circular_meeting_pos hp, ?_, hTime, ?_⟩
  · have h := first_circular_meeting_symm (first_circular_meeting_pos hMinus)
    simpa only [tMinus, sub_neg_eq_add, add_comm] using h
  · let k := Real.sqrt (1 - (R * Ω / c) ^ 2)
    have hk : 0 < k := Real.sqrt_pos.mpr hSub
    have hkSq : k ^ 2 = 1 - (R * Ω / c) ^ 2 := Real.sq_sqrt hSub.le
    have hQk : c ^ 2 - (R * Ω) ^ 2 = c ^ 2 * k ^ 2 := by rw [hkSq, hQ]
    simp only [rotatingClockProperTime_eq hc]
    rw [← mul_sub, hTime, hQk]
    change k * (4 * Real.pi * R ^ 2 * Ω / (c ^ 2 * k ^ 2)) =
      4 * Real.pi * R ^ 2 * Ω / (c ^ 2 * k)
    field_simp

end

end MathLibrary.MathematicalRelativity
