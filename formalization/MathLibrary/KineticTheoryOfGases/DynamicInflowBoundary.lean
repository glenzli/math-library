import MathLibrary.KineticTheoryOfGases.InflowExtrapolation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

namespace MathLibrary.KineticTheoryOfGases.DynamicInflowBoundary

open Filter Set
open scoped Topology
open InflowExtrapolation (extrapolationLength)

private theorem eliminate_flux {ρ j data : ℝ → ℝ} {t v ν ε sign spatialDerivative : ℝ}
    (hv : 0 < v) (hρ : DifferentiableAt ℝ ρ t) (hj : DifferentiableAt ℝ j t)
    (hdata : DifferentiableAt ℝ data t)
    (hboundary : (fun s => ρ s + (sign * ε / v) * j s) =ᶠ[𝓝 t] (fun s => 2 * data s))
    (hmoment : ε ^ 2 * deriv j t + v ^ 2 * spatialDerivative = -ν * j t) :
    ε ^ 2 * (deriv ρ t - 2 * deriv data t) + ν * (ρ t - 2 * data t) =
      sign * ε * v * spatialDerivative := by
  let c := sign * ε / v
  have hvalue : ρ t + c * j t = 2 * data t := hboundary.eq_of_nhds
  have hsum : HasDerivAt (fun s => ρ s + c * j s) (deriv ρ t + c * deriv j t) t :=
    hρ.hasDerivAt.add (hj.hasDerivAt.const_mul c)
  have hderivative : deriv ρ t + c * deriv j t = 2 * deriv data t :=
    (hsum.congr_of_eventuallyEq hboundary.symm).unique (hdata.hasDerivAt.const_mul 2)
  calc
    _ = -c * (ε ^ 2 * deriv j t + ν * j t) := by
      rw [show deriv ρ t - 2 * deriv data t = -c * deriv j t by linarith only [hderivative],
        show ρ t - 2 * data t = -c * j t by linarith only [hvalue]]
      ring
    _ = c * v ^ 2 * spatialDerivative := by
      rw [show ε ^ 2 * deriv j t + ν * j t = -(v ^ 2 * spatialDerivative) by linarith only [hmoment]]
      ring
    _ = _ := by
      dsimp only [c]
      field_simp [hv.ne']

/-- Math Workspace anchor: h-784e3c155bd5a069
Eliminating the flux from (11.2) and (11.3) gives opposite spatial signs at the two ends. -/
theorem exercise_11_3 {ρ j : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t L v ν ε : ℝ}
    (hv : 0 < v)
    (hρ₀ : DifferentiableAt ℝ (fun s => ρ s 0) t)
    (hρL : DifferentiableAt ℝ (fun s => ρ s L) t)
    (hj₀ : DifferentiableAt ℝ (fun s => j s 0) t)
    (hjL : DifferentiableAt ℝ (fun s => j s L) t)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t)
    (hleft : (fun s => ρ s 0 + ε / v * j s 0) =ᶠ[𝓝 t] (fun s => 2 * a s))
    (hright : (fun s => ρ s L - ε / v * j s L) =ᶠ[𝓝 t] (fun s => 2 * b s))
    (hmoment₀ : ε ^ 2 * deriv (fun s => j s 0) t + v ^ 2 * derivWithin (ρ t) (Icc 0 L) 0 =
      -ν * j t 0)
    (hmomentL : ε ^ 2 * deriv (fun s => j s L) t + v ^ 2 * derivWithin (ρ t) (Icc 0 L) L =
      -ν * j t L) :
    ε ^ 2 * (deriv (fun s => ρ s 0) t - 2 * deriv a t) + ν * (ρ t 0 - 2 * a t) =
      ε * v * derivWithin (ρ t) (Icc 0 L) 0 ∧
    ε ^ 2 * (deriv (fun s => ρ s L) t - 2 * deriv b t) + ν * (ρ t L - 2 * b t) =
      -(ε * v * derivWithin (ρ t) (Icc 0 L) L) := by
  constructor
  · have hside := eliminate_flux (sign := 1) hv hρ₀ hj₀ ha (by simpa only [one_mul] using hleft) hmoment₀
    simpa only [one_mul] using hside
  · have hside := eliminate_flux (sign := -1) hv hρL hjL hb
      (by simpa only [neg_one_mul, one_mul, neg_div, neg_mul, sub_eq_add_neg] using hright) hmomentL
    simpa only [neg_one_mul, one_mul, neg_mul] using hside

/-- Math Workspace anchor: h-784e3c155bd5a069
When the time derivatives vanish, the density has a minus sign at the left and a plus sign
at the right in the extrapolation terms. -/
theorem steady_boundary_signs {v ν ε a b ρ₀ ρL spatial₀ spatialL : ℝ} (hν : 0 < ν) :
    let ℓ := extrapolationLength v ν ε
    (ν * (ρ₀ - 2 * a) = ε * v * spatial₀ ↔ ρ₀ - ℓ * spatial₀ = 2 * a) ∧
    (ν * (ρL - 2 * b) = -(ε * v * spatialL) ↔ ρL + ℓ * spatialL = 2 * b) := by
  intro ℓ
  have hdivide (value data spatial : ℝ) :
      ν * (value - 2 * data) = ε * v * spatial ↔ value - 2 * data = ℓ * spatial := by
    have hscale : ε * v * spatial / ν = ℓ * spatial := by
      change ε * v * spatial / ν = (ε * v / ν) * spatial
      ring
    rw [← hscale, eq_div_iff hν.ne', mul_comm (value - 2 * data) ν]
  constructor
  · rw [hdivide]
    constructor <;> intro h <;> linarith only [h]
  · rw [show -(ε * v * spatialL) = ε * v * (-spatialL) by ring, hdivide, mul_neg]
    constructor <;> intro h <;> linarith only [h]

end MathLibrary.KineticTheoryOfGases.DynamicInflowBoundary
