import MathLibrary.MathematicalRelativity.RotatingClockArrivals
import Mathlib.Topology.Algebra.Order.Field

/-! # Proper-time arrival limits for positive rotating angular speed -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The two actual proper-time arrivals for the linear speed parameter `β = RΩ/c`.
Math Workspace anchor: h-5e781ac78f837089 -/
def rotatingProperArrivals (c R β : ℝ) : ℝ × ℝ :=
  let Ω := β * c / R
  (rotatingClockProperTime c R Ω (2 * Real.pi / (c / R - Ω)),
   rotatingClockProperTime c R Ω (2 * Real.pi / (c / R + Ω)))

private theorem rotating_root_ratio {β : ℝ} (hMinus : 0 < 1 - β) (hPlus : 0 < 1 + β) :
    Real.sqrt (1 - β ^ 2) / (1 - β) = Real.sqrt ((1 + β) / (1 - β)) := by
  have hFactor : 1 - β ^ 2 = (1 + β) * (1 - β) := by ring
  rw [hFactor, Real.sqrt_mul hPlus.le, Real.sqrt_div hPlus.le]
  apply (div_eq_div_iff hMinus.ne' (Real.sqrt_pos.mpr hMinus).ne').2
  rw [mul_assoc, ← pow_two, Real.sq_sqrt hMinus.le]

private theorem rotating_root_ratio_neg {β : ℝ} (hMinus : 0 < 1 - β) (hPlus : 0 < 1 + β) :
    Real.sqrt (1 - β ^ 2) / (1 + β) = Real.sqrt ((1 - β) / (1 + β)) := by
  have hM : 0 < 1 - (-β) := by simpa only [sub_neg_eq_add] using hPlus
  have hP : 0 < 1 + (-β) := by simpa only [sub_eq_add_neg] using hMinus
  simpa only [sub_neg_eq_add, ← sub_eq_add_neg, neg_sq] using rotating_root_ratio hM hP

/-- These are the measured times of the first meetings, expressed in the
dimensionless speed parameter used in Exercise 11.3.
Math Workspace anchor: h-5e781ac78f837089 -/
theorem rotatingProperArrivals_eq {c R β : ℝ} (hc : 0 < c) (hR : 0 < R) (hβ : |β| < 1) :
    (rotatingProperArrivals c R β =
      ((2 * Real.pi * R / c) * Real.sqrt ((1 + β) / (1 - β)),
       (2 * Real.pi * R / c) * Real.sqrt ((1 - β) / (1 + β)))) ∧
      let Ω := β * c / R
      FirstCircularMeeting (c / R) Ω (2 * Real.pi / (c / R - Ω)) ∧
        FirstCircularMeeting (-(c / R)) Ω (2 * Real.pi / (c / R + Ω)) := by
  obtain ⟨hLo, hHi⟩ := abs_lt.mp hβ
  have hMinus : 0 < 1 - β := by linarith
  have hPlus : 0 < 1 + β := by linarith
  have hRecover : R * (β * c / R) / c = β := by field_simp
  have hDenPlus : c / R - β * c / R = (c / R) * (1 - β) := by ring
  have hDenMinus : c / R + β * c / R = (c / R) * (1 + β) := by ring
  refine ⟨?_, ?_⟩
  · simp only [rotatingProperArrivals, rotatingClockProperTime_eq hc, hRecover, hDenPlus, hDenMinus,
      ← rotating_root_ratio hMinus hPlus, ← rotating_root_ratio_neg hMinus hPlus]
    apply Prod.ext <;> dsimp only <;> field_simp [hMinus.ne', hPlus.ne']
  · dsimp only
    have hPhysical : |R * (β * c / R) / c| < 1 := by simpa only [hRecover] using hβ
    have hFirst := rotating_clock_first_arrivals hc hR hPhysical
    exact ⟨hFirst.1, hFirst.2.1⟩

/-- For positive rotation the first positive-direction arrival is later, and its
proper time is exactly three times the other precisely at `β = 1/2`.
Math Workspace anchor: h-5e781ac78f837089 -/
theorem rotatingProperArrivals_tripled_iff {c R β : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hβ : 0 < β) (hβOne : β < 1) :
    let p := rotatingProperArrivals c R β
    p.2 < p.1 ∧ (p.1 = 3 * p.2 ↔ β = 1 / 2) := by
  intro p
  have hMinus : 0 < 1 - β := by linarith
  have hPlus : 0 < 1 + β := by linarith
  have hForm : p = _ := (rotatingProperArrivals_eq hc hR (abs_lt.mpr ⟨by linarith, hβOne⟩)).1
  have hn : 0 < p.2 := by
    rw [hForm]
    apply mul_pos (by positivity)
    exact Real.sqrt_pos.mpr (div_pos hMinus hPlus)
  have hCross : (1 - β) * p.1 = (1 + β) * p.2 := by
    rw [hForm]
    simp only [← rotating_root_ratio hMinus hPlus, ← rotating_root_ratio_neg hMinus hPlus]
    field_simp [hMinus.ne', hPlus.ne']
  refine ⟨lt_of_mul_lt_mul_left ?_ hMinus.le, ?_⟩
  · calc
      (1 - β) * p.2 < (1 + β) * p.2 := mul_lt_mul_of_pos_right (by linarith) hn
      _ = (1 - β) * p.1 := hCross.symm
  · constructor
    · intro hD
      rw [hD] at hCross
      have hZero : (2 - 4 * β) * p.2 = 0 := by linarith only [hCross]
      have h := (mul_eq_zero.mp hZero).resolve_right hn.ne'
      linarith
    · intro hValue
      apply mul_left_cancel₀ hMinus.ne'
      calc
        (1 - β) * p.1 = (1 + β) * p.2 := hCross
        _ = (1 - β) * (3 * p.2) := by rw [hValue]; ring

/-- With fixed positive radius and light speed, the actual positive-direction
proper arrival diverges to infinity and the other tends to zero as `β → 1⁻`.
Math Workspace anchor: h-5e781ac78f837089 -/
theorem rotatingProperArrivals_tendsto_at_light_speed {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Tendsto (fun β => (rotatingProperArrivals c R β).1) (𝓝[<] (1 : ℝ)) atTop ∧
      Tendsto (fun β => (rotatingProperArrivals c R β).2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let l := 𝓝[<] (1 : ℝ)
  let k := 2 * Real.pi * R / c
  have hk : 0 < k := by dsimp [k]; positivity
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hId : Tendsto (fun β : ℝ => β) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hMinus : Tendsto (fun β : ℝ => 1 - β) l (𝓝 0) := by simpa using hOne.sub hId
  have hPlus : Tendsto (fun β : ℝ => 1 + β) l (𝓝 2) := by
    convert hOne.add hId using 1
    norm_num
  have hUpper : ∀ᶠ β in l, β < 1 := self_mem_nhdsWithin
  have hDen : Tendsto (fun β : ℝ => 1 - β) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hMinus, hUpper.mono fun _ h => sub_pos.mpr h⟩
  have hInverse := tendsto_inv_nhdsGT_zero.comp hDen
  have hLarge : Tendsto (fun β : ℝ => (1 + β) / (1 - β)) l atTop := by
    simpa only [div_eq_mul_inv, mul_comm, Function.comp_def] using
      hInverse.atTop_mul_pos (by norm_num : (0 : ℝ) < 2) hPlus
  have hSmall : Tendsto (fun β : ℝ => (1 - β) / (1 + β)) l (𝓝 0) := by
    simpa using hMinus.div hPlus (by norm_num : (2 : ℝ) ≠ 0)
  have hGood : ∀ᶠ β in l, |β| < 1 := by
    have hNear : ∀ᶠ β in 𝓝 (1 : ℝ), 0 < β := Ioi_mem_nhds (by norm_num)
    have hLower : ∀ᶠ β in l, 0 < β := hNear.filter_mono nhdsWithin_le_nhds
    filter_upwards [hUpper, hLower] with β hb hl
    exact abs_lt.mpr ⟨by linarith, hb⟩
  have hForward : Tendsto (fun β : ℝ => k * Real.sqrt ((1 + β) / (1 - β))) l atTop :=
    (Real.tendsto_sqrt_atTop.comp hLarge).const_mul_atTop hk
  have hBack : Tendsto (fun β : ℝ => k * Real.sqrt ((1 - β) / (1 + β))) l (𝓝 0) := by
    have hK : Tendsto (fun _ : ℝ => k) l (𝓝 k) := tendsto_const_nhds
    simpa only [Real.sqrt_zero, mul_zero] using hK.mul hSmall.sqrt
  refine ⟨hForward.congr' ?_, hBack.congr' ?_⟩
  · filter_upwards [hGood] with β hβ
    exact (congrArg Prod.fst (rotatingProperArrivals_eq hc hR hβ).1).symm
  · filter_upwards [hGood] with β hβ
    exact (congrArg Prod.snd (rotatingProperArrivals_eq hc hR hβ).1).symm

end

end MathLibrary.MathematicalRelativity
