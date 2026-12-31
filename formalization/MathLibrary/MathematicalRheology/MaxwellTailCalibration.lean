import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Maxwell spectrum from a tail and a right derivative -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped Topology

/-- Relaxation modulus after grouping equal rates into two branches, with the
equilibrium modulus `P`, branch moduli `cSlow` and `cFast`, and rates `rSlow` and `rFast`.

Math Workspace anchor: h-1acab38d7b1442fb
-/
noncomputable def twoMaxwellRelaxation (P cSlow cFast rSlow rFast : ℝ) : ℝ → ℝ :=
  fun t => P + cSlow * Real.exp (-rSlow * t) + cFast * Real.exp (-rFast * t)

private theorem tendsto_exp_neg_rate {rate : ℝ} (hRate : 0 < rate) :
    Tendsto (fun t : ℝ => Real.exp (-rate * t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)

/-- The instantaneous value, equilibrium limit and right derivative of the
grouped relaxation modulus.

Math Workspace anchor: h-1acab38d7b1442fb
-/
theorem two_maxwell_readouts (P cSlow cFast : ℝ) {rSlow rFast : ℝ}
    (hrSlow : 0 < rSlow) (hrFast : 0 < rFast) :
    twoMaxwellRelaxation P cSlow cFast rSlow rFast 0 = P + cSlow + cFast ∧
    Tendsto (twoMaxwellRelaxation P cSlow cFast rSlow rFast) atTop (𝓝 P) ∧
    derivWithin (twoMaxwellRelaxation P cSlow cFast rSlow rFast) (Ici 0) 0 =
      -(cSlow * rSlow + cFast * rFast) := by
  refine ⟨by simp [twoMaxwellRelaxation], ?_, ?_⟩
  · have hP : Tendsto (fun _ : ℝ => P) atTop (𝓝 P) := tendsto_const_nhds
    have hs := (tendsto_exp_neg_rate hrSlow).const_mul cSlow
    have hf := (tendsto_exp_neg_rate hrFast).const_mul cFast
    have hSum : Tendsto (twoMaxwellRelaxation P cSlow cFast rSlow rFast)
        atTop (𝓝 (P + cSlow * 0 + cFast * 0)) := (hP.add hs).add hf
    simpa only [mul_zero, add_zero] using hSum
  · have hBranch (c rate : ℝ) :
        HasDerivAt (fun t : ℝ => c * Real.exp (-rate * t)) (c * -rate) 0 := by
      have hScale : HasDerivAt (fun t : ℝ => -rate * t) (-rate) 0 := by
        simpa only [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-rate)
      simpa only [mul_zero, Real.exp_zero, one_mul] using hScale.exp.const_mul c
    have h : HasDerivAt (twoMaxwellRelaxation P cSlow cFast rSlow rFast)
        (0 + cSlow * -rSlow + cFast * -rFast) 0 :=
      ((hasDerivAt_const (0 : ℝ) P).add (hBranch cSlow rSlow)).add (hBranch cFast rFast)
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
    ring

private theorem scaled_two_maxwell_factorization (P cSlow cFast rSlow rFast ρ t : ℝ) :
    Real.exp (ρ * t) * (twoMaxwellRelaxation P cSlow cFast rSlow rFast t - P) =
      Real.exp ((ρ - rSlow) * t) * (cSlow + cFast * Real.exp (-(rFast - rSlow) * t)) := by
  have hs : Real.exp (ρ * t) * Real.exp (-rSlow * t) = Real.exp ((ρ - rSlow) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hf : Real.exp (ρ * t) * Real.exp (-rFast * t) =
      Real.exp ((ρ - rSlow) * t) * Real.exp (-(rFast - rSlow) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold twoMaxwellRelaxation
  calc
    _ = cSlow * (Real.exp (ρ * t) * Real.exp (-rSlow * t)) +
        cFast * (Real.exp (ρ * t) * Real.exp (-rFast * t)) := by ring
    _ = _ := by rw [hs, hf]; ring

/-- The scaled relaxation tail tends to zero, to the slow modulus, or to
positive infinity according to the scaling rate relative to the slow rate.

Math Workspace anchor: h-1acab38d7b1442fb
-/
theorem scaled_two_maxwell_tail (P cFast ρ : ℝ) {cSlow rSlow rFast : ℝ}
    (hcSlow : 0 < cSlow) (hRates : rSlow < rFast) :
    let tail := fun t : ℝ => Real.exp (ρ * t) * (twoMaxwellRelaxation P cSlow cFast rSlow rFast t - P)
    (ρ < rSlow → Tendsto tail atTop (𝓝 0)) ∧
    (ρ = rSlow → Tendsto tail atTop (𝓝 cSlow)) ∧
    (rSlow < ρ → Tendsto tail atTop atTop) := by
  have hBracket : Tendsto (fun t : ℝ => cSlow + cFast * Real.exp (-(rFast - rSlow) * t))
      atTop (𝓝 cSlow) := by
    simpa using (tendsto_exp_neg_rate (sub_pos.mpr hRates)).const_mul cFast |>.const_add cSlow
  have hFactor := scaled_two_maxwell_factorization P cSlow cFast rSlow rFast ρ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hScale : Tendsto (fun t : ℝ => Real.exp ((ρ - rSlow) * t)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_exp_neg_rate (sub_pos.mpr h)
    simpa only [zero_mul] using (hScale.mul hBracket).congr (fun t => (hFactor t).symm)
  · refine hBracket.congr fun t => ?_
    rw [hFactor, h, sub_self, zero_mul, Real.exp_zero, one_mul]
  · have hScale : Tendsto (fun t : ℝ => Real.exp ((ρ - rSlow) * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))
    exact (hScale.atTop_mul_pos hcSlow hBracket).congr (fun t => (hFactor t).symm)

/-- The four specified readings determine the two rates, moduli and
viscosities. The recovered parameters also yield the specified readings.

Math Workspace anchor: h-1acab38d7b1442fb
-/
theorem maxwell_from_tail_and_initial_slope {P cSlow cFast rSlow rFast : ℝ}
    (_hP : 0 ≤ P) (hcSlow : 0 < cSlow) (_hcFast : 0 < cFast) (hSlowPos : 0 < rSlow) (hRates : rSlow < rFast) :
    let G := twoMaxwellRelaxation P cSlow cFast rSlow rFast
    (G 0 = 8 ∧ Tendsto G atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => Real.exp (t / 4) * (G t - 1)) atTop (𝓝 3) ∧
      derivWithin G (Ici 0) 0 = -(19 / 4)) ↔
    P = 1 ∧ cSlow = 3 ∧ cFast = 4 ∧ rSlow = 1 / 4 ∧ rFast = 1 ∧ cSlow / rSlow = 12 ∧ cFast / rFast = 4 := by
  dsimp only
  have hFastPos : 0 < rFast := hSlowPos.trans hRates
  obtain ⟨hStart, hLimit, hSlope⟩ := two_maxwell_readouts P cSlow cFast hSlowPos hFastPos
  constructor
  · rintro ⟨hValue, hEnd, hTail, hDerivative⟩
    have hPlatform : P = 1 := tendsto_nhds_unique hLimit hEnd
    have hTail' : Tendsto (fun t : ℝ => Real.exp ((1 / 4 : ℝ) * t) *
        (twoMaxwellRelaxation P cSlow cFast rSlow rFast t - P)) atTop (𝓝 3) := by
      simpa only [hPlatform, div_eq_mul_inv, one_mul, mul_comm (4 : ℝ)⁻¹] using hTail
    obtain ⟨hBelow, hEqual, hAbove⟩ := scaled_two_maxwell_tail P cFast (1 / 4) hcSlow hRates
    have hSlowRate : rSlow = 1 / 4 := by
      rcases lt_trichotomy rSlow (1 / 4 : ℝ) with h | h | h
      · exact (not_tendsto_atTop_of_tendsto_nhds hTail' (hAbove h)).elim
      · exact h
      · have := tendsto_nhds_unique hTail' (hBelow h)
        norm_num at this
    have hSlowWeight : cSlow = 3 := tendsto_nhds_unique (hEqual hSlowRate.symm) hTail'
    have hFastWeight : cFast = 4 := by linarith [hStart.symm.trans hValue]
    have hFastRate : rFast = 1 := by
      have h := hSlope.symm.trans hDerivative
      rw [hSlowRate, hSlowWeight, hFastWeight] at h
      linarith
    refine ⟨hPlatform, hSlowWeight, hFastWeight, hSlowRate, hFastRate, ?_, ?_⟩
    · norm_num [hSlowWeight, hSlowRate]
    · norm_num [hFastWeight, hFastRate]
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, _, _⟩
    have hTail := (scaled_two_maxwell_tail 1 4 (1 / 4) hcSlow hRates).2.1 rfl
    norm_num at hStart hSlope
    refine ⟨hStart, hLimit, ?_, hSlope⟩
    simpa only [div_eq_mul_inv, one_mul, mul_comm (4 : ℝ)⁻¹] using hTail

end MathLibrary.MathematicalRheology
