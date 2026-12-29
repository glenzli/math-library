import MathLibrary.MathematicalRelativity.RotatingSynchronization

/-! # Numerical and orientation checks for rotating-clock arrivals -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- For the stated units the first meetings, clock difference, and one-turn
laboratory synchronization gap have the values computed in Exercise 11.1.
Math Workspace anchor: h-2a9f25214d61545a -/
theorem rotating_arrivals_worked_example :
    FirstCircularMeeting 2 1 (2 * Real.pi) ∧
      FirstCircularMeeting (-2) 1 (2 * Real.pi / 3) ∧
      rotatingClockProperTime 4 2 1 (2 * Real.pi) -
        rotatingClockProperTime 4 2 1 (2 * Real.pi / 3) = 2 * Real.pi * Real.sqrt 3 / 3 ∧
      ∀ lab, IsRotatingSynchronizationLift 4 2 1 lab →
        lab (2 * Real.pi) - lab 0 = 2 * Real.pi / 3 ∧
        rotatingClockProperTime 4 2 1 (lab (2 * Real.pi)) -
          rotatingClockProperTime 4 2 1 (lab 0) = Real.pi * Real.sqrt 3 / 3 := by
  have hArrivals := rotating_clock_first_arrivals (c := 4) (R := 2) (Ω := 1)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hArrivals
  norm_num at hArrivals
  have hClock (t : ℝ) : rotatingClockProperTime 4 2 1 t = (Real.sqrt 3 / 2) * t := by
    have hc : 0 < (4 : ℝ) := by norm_num
    have hRad : 1 - ((2 : ℝ) * 1 / 4) ^ 2 = 3 / 4 := by norm_num
    have hFour : Real.sqrt (4 : ℝ) = 2 := calc
      Real.sqrt 4 = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
    rw [rotatingClockProperTime_eq hc, hRad, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) 4, hFour]
  refine ⟨hArrivals.1, hArrivals.2.1, ?_, ?_⟩
  · simp only [hClock]
    ring
  · intro lab hLift
    have hTime : lab (2 * Real.pi) - lab 0 = 2 * Real.pi / 3 := by
      have h := (rotating_synchronization_holonomy (by norm_num) (by norm_num)
        (by norm_num) hLift).2.2.2.1
      norm_num at h
      rw [h]
      ring
    refine ⟨hTime, ?_⟩
    simp only [hClock, ← mul_sub, hTime]
    ring

/-- Reversing the angular velocity preserves the signal labels, swaps their actual
first times, and reverses both signed gaps.
Math Workspace anchor: h-bfd517593310ae2e -/
theorem rotating_arrivals_reverse_turn {c R Ω : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hβ : |R * Ω / c| < 1) :
    let tPlus := 2 * Real.pi / (c / R - Ω)
    let tMinus := 2 * Real.pi / (c / R + Ω)
    FirstCircularMeeting (c / R) (-Ω) tMinus ∧ FirstCircularMeeting (-(c / R)) (-Ω) tPlus ∧
      Real.sqrt (1 - (R * (-Ω) / c) ^ 2) = Real.sqrt (1 - (R * Ω / c) ^ 2) ∧
      rotatingClockProperTime c R (-Ω) tMinus - rotatingClockProperTime c R (-Ω) tPlus =
        -(rotatingClockProperTime c R Ω tPlus - rotatingClockProperTime c R Ω tMinus) ∧
      ∀ labForward labReverse, IsRotatingSynchronizationLift c R Ω labForward →
        IsRotatingSynchronizationLift c R (-Ω) labReverse →
        labReverse (2 * Real.pi) - labReverse 0 = -(labForward (2 * Real.pi) - labForward 0) := by
  intro tPlus tMinus
  have hβNeg : |R * (-Ω) / c| < 1 := by simpa only [mul_neg, neg_div, abs_neg] using hβ
  have hArrivals := rotating_clock_first_arrivals hc hR hβNeg
  dsimp only at hArrivals
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hArrivals
  refine ⟨hArrivals.1, hArrivals.2.1, ?_, ?_, ?_⟩
  · simp only [mul_neg, neg_div, neg_sq]
  · simp only [rotatingClockProperTime_eq hc, mul_neg, neg_div, neg_sq]
    ring
  · intro labForward labReverse hf hr
    rw [(rotating_synchronization_holonomy hc hR hβ hf).2.2.2.1,
      (rotating_synchronization_holonomy hc hR hβNeg hr).2.2.2.1]
    simp only [mul_neg, neg_sq, neg_div]

/-- In the static case both actual first times are the circumference divided by
the signal speed, the clock reads laboratory time, and the synchronization gap
vanishes.
Math Workspace anchor: h-bfd517593310ae2e -/
theorem rotating_arrivals_static_check {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    let t := 2 * Real.pi * R / c
    FirstCircularMeeting (c / R) 0 t ∧ FirstCircularMeeting (-(c / R)) 0 t ∧
      rotatingClockProperTime c R 0 t = t ∧
      ∀ lab, IsRotatingSynchronizationLift c R 0 lab →
        lab (2 * Real.pi) - lab 0 = 0 := by
  intro t
  have hβ : |R * (0 : ℝ) / c| < 1 := by simp
  obtain ⟨hPlus, hMinus, _, _⟩ := rotating_clock_first_arrivals hc hR hβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [t, sub_zero, div_div_eq_mul_div] using hPlus
  · simpa only [t, add_zero, div_div_eq_mul_div] using hMinus
  · simp [rotatingClockProperTime_eq hc]
  · intro lab hLift
    simpa using (rotating_synchronization_holonomy hc hR hβ hLift).2.2.2.1

end

end MathLibrary.MathematicalRelativity
