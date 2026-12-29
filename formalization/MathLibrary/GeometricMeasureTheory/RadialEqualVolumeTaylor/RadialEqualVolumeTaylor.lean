import MathLibrary.GeometricMeasureTheory.RadialEqualVolumeTaylor.BinomialPowerTail
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphStrictVolume
import Mathlib.Data.Nat.Choose.Cast

/-! # The second-order mean imposed by exact radial volume preservation -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- Exact equality with the volume of the unit ball fixes the spherical mean
to second order with an explicit dimension-only remainder bound.

Math Workspace anchor: h-3a05cb35bb6dd086
-/
theorem radial_graph_equal_volume_second_order {m : ℕ} (hm : 2 ≤ m + 1)
    {u : 𝕊[m] → ℝ} (hu : Continuous u) {ε : ℝ}
    (hε : ε < 1 / 2) (hSmall : ∀ θ, |u θ| ≤ ε)
    (hVolume :
      (volume : Measure 𝔼[m + 1]).real (radial_graph_domain (fun θ => 1 + u θ)) =
        (volume : Measure 𝔼[m + 1]).real (ball 0 1)) :
    ∃ R : ℝ,
      (∫ θ, u θ ∂radialSphereArea m) =
        -(m : ℝ) / 2 * (∫ θ, u θ ^ 2 ∂radialSphereArea m) + R ∧
      |R| ≤ (2 : ℝ) ^ (m + 1) * ε * (∫ θ, u θ ^ 2 ∂radialSphereArea m) := by
  let μ := radialSphereArea m
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  let M : ℝ := ∫ θ, u θ ∂μ
  let L : ℝ := ∫ θ, u θ ^ 2 ∂μ
  let tail : 𝕊[m] → ℝ := fun θ => binomialPowerTail (m + 1) 3 (u θ)
  let T : ℝ := ∫ θ, tail θ ∂μ
  have hdOne : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hd : 0 < d := zero_lt_one.trans_le hdOne
  have hRadius : Continuous (fun θ => 1 + u θ) := continuous_const.add hu
  have hPositive (θ : 𝕊[m]) : 0 < 1 + u θ := by
    have hLower := (abs_le.mp (hSmall θ)).1
    linarith only [hLower, hε]
  have hPower : (∫ θ, (1 + u θ) ^ (m + 1) ∂μ) = μ.real univ :=
    (radial_graph_same_volume_iff_power_integral hRadius hPositive).mp hVolume
  have hCoeff : ((m + 1).choose 2 : ℝ) = d * (m : ℝ) / 2 := by
    rw [Nat.cast_choose_two]
    dsimp [d]
    push_cast
    ring
  have hExpansion (θ : 𝕊[m]) :
      (1 + u θ) ^ (m + 1) = 1 + d * u θ + (d * m / 2) * u θ ^ 2 + tail θ := by
    simpa only [tail, hCoeff] using one_add_pow_eq_quadratic_add_tail hm (u θ)
  have hIntU : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntSq : Integrable (fun θ => u θ ^ 2) μ :=
    (hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntTail : Integrable tail μ :=
    ((continuous_binomialPowerTail _ _).comp hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hExpandedIntegral : (∫ θ, (1 + u θ) ^ (m + 1) ∂μ) =
      μ.real univ + d * M + (d * m / 2) * L + T := by
    calc
      _ = ∫ θ, 1 + d * u θ + (d * m / 2) * u θ ^ 2 + tail θ ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hExpansion)
      _ = _ := by
        have hOne : Integrable (fun _ : 𝕊[m] => (1 : ℝ)) μ := integrable_const _
        have hLinear : Integrable (fun θ => 1 + d * u θ) μ := hOne.add (hIntU.const_mul d)
        have hSquare := hIntSq.const_mul (d * m / 2)
        have hQuadratic : Integrable (fun θ => 1 + d * u θ + (d * m / 2) * u θ ^ 2) μ :=
          hLinear.add hSquare
        rw [integral_add hQuadratic hIntTail, integral_add hLinear hSquare,
          integral_add hOne (hIntU.const_mul _)]
        simp only [integral_const, smul_eq_mul, mul_one, integral_const_mul, M, L, T]
  have hSum : d * M + (d * m / 2) * L + T = 0 := by
    rw [hPower] at hExpandedIntegral
    linarith only [hExpandedIntegral]
  have hBound : |T| ≤ (2 : ℝ) ^ (m + 1) * ε * L := by
    have hεOne : ε ≤ 1 := hε.le.trans (by norm_num)
    have hTailBound (θ : 𝕊[m]) :
        |tail θ| ≤ ((2 : ℝ) ^ (m + 1) * ε) * u θ ^ 2 := by
      simpa only [tail, show (3 : ℕ) - 2 = 1 by decide, pow_one] using
        abs_binomialPowerTail_le (m + 1) 3 (by decide) (hSmall θ) hεOne
    calc
      |T| ≤ ∫ θ, |tail θ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ θ, ((2 : ℝ) ^ (m + 1) * ε) * u θ ^ 2 ∂μ :=
        integral_mono hIntTail.abs (hIntSq.const_mul _) hTailBound
      _ = _ := by rw [integral_const_mul]
  refine ⟨-T / d, ?_, ?_⟩
  · change M = -(m : ℝ) / 2 * L + -T / d
    apply mul_left_cancel₀ hd.ne'
    calc
      d * M = -(d * m / 2 * L) - T := by linarith only [hSum]
      _ = _ := by
        field_simp [hd.ne']
        ring
  · change |-T / d| ≤ (2 : ℝ) ^ (m + 1) * ε * L
    rw [abs_div, abs_neg, abs_of_pos hd]
    exact (div_le_self (abs_nonneg T) hdOne).trans hBound

end MathLibrary.GeometricMeasureTheory
