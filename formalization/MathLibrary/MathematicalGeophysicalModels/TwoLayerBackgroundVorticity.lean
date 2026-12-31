import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalGeophysicalModels

noncomputable section

/-- The affine streamfunction of a layer with uniform along-flow velocity. -/
def twoLayerBackgroundStreamfunction (U _x y : ℝ) : ℝ := -U * y

/-- The original potential vorticity of one layer evaluated in the affine background. -/
def twoLayerBackgroundVorticity (F β U V x y : ℝ) : ℝ :=
  deriv (fun x' => deriv (fun t => twoLayerBackgroundStreamfunction U t y) x') x +
  deriv (fun y' => deriv (twoLayerBackgroundStreamfunction U x) y') y +
  F * (twoLayerBackgroundStreamfunction V x y - twoLayerBackgroundStreamfunction U x y) + β * y

/-- The sum of the second coordinate derivatives of an affine background streamfunction.

Math Workspace anchor: h-c7d2c38ea529e316
-/
theorem twoLayer_background_laplacian_zero (U x y : ℝ) :
    deriv (fun x' => deriv (fun t => twoLayerBackgroundStreamfunction U t y) x') x +
      deriv (fun y' => deriv (twoLayerBackgroundStreamfunction U x) y') y = 0 := by
  have dy (z : ℝ) : deriv (twoLayerBackgroundStreamfunction U x) z = -U :=
    (hasDerivAt_const_mul (x := z) (-U)).deriv
  have hx : deriv (fun x' => deriv (fun t => twoLayerBackgroundStreamfunction U t y) x') x = 0 := by
    simp [twoLayerBackgroundStreamfunction]
  have hy : deriv (fun y' => deriv (twoLayerBackgroundStreamfunction U x) y') y = 0 := by
    simp only [dy, deriv_const]
  rw [hx, hy, add_zero]

/-- The two background potential-vorticity gradients and their signs at zero planetary gradient.

Math Workspace anchor: h-fb9d473f447f496a
Math Workspace anchor: h-c7d2c38ea529e316
-/
theorem twoLayer_background_vorticity_gradients (F β U₁ U₂ x y : ℝ) (hF : 0 < F) :
    deriv (twoLayerBackgroundVorticity F β U₁ U₂ x) y = β + F * (U₁ - U₂) ∧
    deriv (twoLayerBackgroundVorticity F β U₂ U₁ x) y = β + F * (U₂ - U₁) ∧
    deriv (fun _ : ℝ => U₁) y = 0 ∧ deriv (fun _ : ℝ => U₂) y = 0 ∧
    (β = 0 → U₂ < U₁ →
      0 < β + F * (U₁ - U₂) ∧ β + F * (U₂ - U₁) < 0 ∧
        β + F * (U₂ - U₁) = -(β + F * (U₁ - U₂))) := by
  have profile (U V : ℝ) :
      twoLayerBackgroundVorticity F β U V x = fun z => (β + F * (U - V)) * z := by
    funext z
    unfold twoLayerBackgroundVorticity
    rw [twoLayer_background_laplacian_zero, zero_add]
    simp [twoLayerBackgroundStreamfunction]
    ring
  have gradient (U V : ℝ) :
      deriv (twoLayerBackgroundVorticity F β U V x) y = β + F * (U - V) := by
    rw [profile]
    exact (hasDerivAt_const_mul (x := y) (β + F * (U - V))).deriv
  refine ⟨gradient U₁ U₂, gradient U₂ U₁, deriv_const _ _, deriv_const _ _, ?_⟩
  intro hβ hU
  simp only [hβ, zero_add]
  refine ⟨mul_pos hF (sub_pos.mpr hU), mul_neg_of_pos_of_neg hF (sub_neg.mpr hU), ?_⟩
  ring

end

end MathLibrary.MathematicalGeophysicalModels
