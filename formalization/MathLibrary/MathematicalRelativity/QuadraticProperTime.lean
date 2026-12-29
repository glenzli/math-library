import MathLibrary.MathematicalRelativity.MaximalProperTime
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # An exact curved proper-time integral and its strict straight-line comparison -/

namespace MathLibrary.MathematicalRelativity

open Set MeasureTheory
open scoped Interval

noncomputable section

/-- The actual curve of the quadratic proper-time exercise.
Math Workspace anchor: h-fb6f0f2553dca97c -/
def quadraticClock (s : ℝ) : MinkowskiPlane := (s, s ^ 2 / 4)

private theorem quadraticClock_hasDerivAt (s : ℝ) :
    HasDerivAt quadraticClock (1, s / 2) s := by
  have h : HasDerivAt quadraticClock (1, (2 * s) / 4) s := by
    simpa [quadraticClock] using
      (hasDerivAt_id s).prodMk (((hasDerivAt_id s).pow 2).div_const 4)
  have he : 2 * s / 4 = s / 2 := by ring
  rwa [he] at h

/-- The curve satisfies the actual piecewise future timelike definition on the closed interval.
Math Workspace anchor: h-fb6f0f2553dca97c -/
theorem quadraticClock_isPiecewiseFutureTimelike : IsPiecewiseFutureTimelike quadraticClock 0 1 := by
  have hc : ContDiff ℝ 1 quadraticClock := by
    unfold quadraticClock
    fun_prop
  refine ⟨zero_lt_one, hc.continuous.continuousOn, ⟨{
    size := 1
    point := fun i => if i = 0 then 0 else 1
    first := rfl
    last := rfl
    ordered := ?_
    smooth := fun _ _ => hc.contDiffOn
    future := ?_
  }⟩⟩
  · intro i hi
    have he : i = 0 := by omega
    subst i
    norm_num
  · intro i hi s hs
    have he : i = 0 := by omega
    subst i
    change s ∈ Ioo 0 1 at hs
    change IsFutureTimelike (derivWithin quadraticClock (Icc 0 1) s)
    rw [(quadraticClock_hasDerivAt s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s (Ioo_subset_Icc_self hs))]
    change |s / 2| < 1
    rw [abs_of_nonneg (div_nonneg hs.1.le two_pos.le)]
    linarith [hs.2]

private def semicirclePrimitive (r : ℝ) : ℝ :=
  r * Real.sqrt (1 - r ^ 2) + Real.arcsin r

private theorem semicirclePrimitive_hasDerivAt {r : ℝ} (hr : |r| < 1) :
    HasDerivAt semicirclePrimitive (2 * Real.sqrt (1 - r ^ 2)) r := by
  have hrr : r ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.2 (by simpa only [abs_one] using hr)
  have hpos : 0 < 1 - r ^ 2 := sub_pos.2 (by simpa using hrr)
  have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)
  obtain ⟨hlo, hup⟩ := abs_lt.mp hr
  have ha := Real.hasDerivAt_arcsin (ne_of_gt hlo) (ne_of_lt hup)
  let z := Real.sqrt (1 - r ^ 2)
  have hout : HasDerivAt semicirclePrimitive (z + r * (-(2 * r) / (2 * z)) + 1 / z) r := by
    simpa only [semicirclePrimitive, id_eq, one_mul, z] using
      (((hasDerivAt_id r).mul (hq.sqrt hpos.ne')).add ha)
  have hnonzero : z ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : z ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hpos.le
  have hcoeff : z + r * (-(2 * r) / (2 * z)) + 1 / z = 2 * z := by
    field_simp [hnonzero]
    nlinarith only [hsq]
  rwa [hcoeff] at hout

private theorem quadraticProperTime_integral :
    (∫ s in (0 : ℝ)..1, Real.sqrt (1 - (s / 2) ^ 2)) = Real.pi / 6 + Real.sqrt 3 / 4 := by
  have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - (s / 2) ^ 2)) := by fun_prop
  have hderiv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => semicirclePrimitive (t / 2)) (Real.sqrt (1 - (s / 2) ^ 2)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hr : |s / 2| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h := (semicirclePrimitive_hasDerivAt hr).comp s ((hasDerivAt_id s).div_const 2)
    convert h using 1
    simp only [one_div]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have ha : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hsqrt : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hzero : semicirclePrimitive (0 / 2) = 0 := by norm_num [semicirclePrimitive]
  have hone : semicirclePrimitive (1 / 2) = (1 / 2) * (Real.sqrt 3 / 2) + Real.pi / 6 := by
    rw [semicirclePrimitive, ha, show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, hsqrt]
  rw [hzero, hone, sub_zero]
  ring

/-- The quadratic path's proper time, the actual straight segment's proper time, and the strict bound.
Math Workspace anchor: h-fb6f0f2553dca97c -/
theorem quadraticClock_properTime_comparison :
    properTime quadraticClock 0 1 = Real.pi / 6 + Real.sqrt 3 / 4 ∧
    properTime (straightTimeSegment (0, 0) (1, 1/4) 0 1) 0 1 = Real.sqrt 15 / 4 ∧
    properTime quadraticClock 0 1 < Real.sqrt 15 / 4 := by
  have hA : quadraticClock 0 = (0, 0) := by norm_num [quadraticClock]
  have hB : quadraticClock 1 = (1, 1/4) := by norm_num [quadraticClock]
  have hAB : |((1, 1/4) : MinkowskiPlane).2 - ((0, 0) : MinkowskiPlane).2| <
      ((1, 1/4) : MinkowskiPlane).1 - ((0, 0) : MinkowskiPlane).1 := by norm_num
  have hroot : Real.sqrt (1 ^ 2 - (1 / 4 : ℝ) ^ 2) = Real.sqrt 15 / 4 := by
    rw [show (1 ^ 2 - (1 / 4 : ℝ) ^ 2) = 15 / 16 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 15),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hstraight := (straightTimeSegment_attains (a := 0) (b := 1) zero_lt_one hAB).2.2.2
  have hmax := straight_properTime_maximum quadraticClock_isPiecewiseFutureTimelike hA hB hAB
  have hle : properTime quadraticClock 0 1 ≤ Real.sqrt 15 / 4 := by
    simpa only [sub_zero, hroot] using hmax.1
  refine ⟨?_, ?_, lt_of_le_of_ne hle ?_⟩
  · unfold properTime
    simpa only [(quadraticClock_hasDerivAt _).deriv, properTimeDensity, quadraticForm_apply,
      one_pow] using quadraticProperTime_integral
  · simpa only [sub_zero, hroot] using hstraight
  · intro he
    have he' : properTime quadraticClock 0 1 = Real.sqrt (1 ^ 2 - (1 / 4 : ℝ) ^ 2) :=
      he.trans hroot.symm
    have hm := hmax.2.1 (by simpa only [sub_zero] using he')
      (1/2) (by norm_num [mem_Icc])
    norm_num [quadraticClock] at hm

end

end MathLibrary.MathematicalRelativity
