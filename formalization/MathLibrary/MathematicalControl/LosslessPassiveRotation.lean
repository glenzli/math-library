import MathLibrary.MathematicalControl.ScalarPassiveCoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conservative rotation in the signed interconnection of two integrators
-/

namespace MathLibrary.MathematicalControl

open Filter
open scoped Topology

noncomputable section

/-- An integrator with output x satisfies the storage inequality with equality and zero dissipation.
Math Workspace anchor: h-2ad188c7caa0f93e. -/
theorem lossless_passive_integrator_storage (x u : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (u t) t) :
    HasDerivAt (fun s => x s ^ 2 / 2) (u t * x t) t := by
  simpa using scalar_passive_component_storage_hasDerivAt 0 x u t (by simpa using hx)

/-- The two scalar outputs of the signed lossless loop from initial state (a,b).
Math Workspace anchor: h-2ad188c7caa0f93e. -/
def losslessPassiveRotation (a b t : ℝ) : ℝ × ℝ :=
  (a * Real.cos t - b * Real.sin t, a * Real.sin t + b * Real.cos t)

/-- The rotation starts at the given initial state.
Math Workspace anchor: h-2ad188c7caa0f93e. -/
theorem lossless_passive_rotation_initial (a b : ℝ) : losslessPassiveRotation a b 0 = (a, b) := by
  simp [losslessPassiveRotation]

/-- The rotation solves both signed interconnection equations at every time.
Math Workspace anchor: h-2ad188c7caa0f93e. -/
theorem lossless_passive_rotation_solves (a b t : ℝ) :
    HasDerivAt (fun s => (losslessPassiveRotation a b s).1) (-(losslessPassiveRotation a b t).2) t ∧
      HasDerivAt (fun s => (losslessPassiveRotation a b s).2) (losslessPassiveRotation a b t).1 t := by
  constructor
  · convert ((Real.hasDerivAt_cos t).const_mul a).sub ((Real.hasDerivAt_sin t).const_mul b) using 1
    dsimp [losslessPassiveRotation]
    ring
  · convert ((Real.hasDerivAt_sin t).const_mul a).add ((Real.hasDerivAt_cos t).const_mul b) using 1
    dsimp [losslessPassiveRotation]
    ring

/-- Every solution of the signed lossless equations agrees with the displayed rotation at its initial state.
Math Workspace anchor: h-2ad188c7caa0f93e. -/
theorem lossless_passive_rotation_unique (x₁ x₂ : ℝ → ℝ)
    (h₁ : ∀ t, HasDerivAt x₁ (-x₂ t) t) (h₂ : ∀ t, HasDerivAt x₂ (x₁ t) t) (t : ℝ) :
    (x₁ t, x₂ t) = losslessPassiveRotation (x₁ 0) (x₂ 0) t := by
  let z := losslessPassiveRotation (x₁ 0) (x₂ 0)
  let e₁ (s : ℝ) := x₁ s - (z s).1
  let e₂ (s : ℝ) := x₂ s - (z s).2
  let V (s : ℝ) := (e₁ s ^ 2 + e₂ s ^ 2) / 2
  have he₁ (s : ℝ) : HasDerivAt e₁ (-e₂ s) s := by
    convert (h₁ s).sub (lossless_passive_rotation_solves (x₁ 0) (x₂ 0) s).1 using 1
    dsimp [e₂, z]
    ring
  have he₂ (s : ℝ) : HasDerivAt e₂ (e₁ s) s := (h₂ s).sub (lossless_passive_rotation_solves (x₁ 0) (x₂ 0) s).2
  have hV (s : ℝ) : HasDerivAt V 0 s := by
    simpa [V] using scalar_passive_signed_energy_hasDerivAt 0 0 e₁ e₂ s
      (by simpa using he₁ s) (by simpa using he₂ s)
  have hconst : V t = V 0 := is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt) (fun s => (hV s).deriv) t 0
  have hzero : V t = 0 := by
    simpa [V, e₁, e₂, z, lossless_passive_rotation_initial] using hconst
  change (e₁ t ^ 2 + e₂ t ^ 2) / 2 = 0 at hzero
  have hzero₁ : e₁ t ^ 2 = 0 := by nlinarith only [hzero, sq_nonneg (e₁ t), sq_nonneg (e₂ t)]
  have hzero₂ : e₂ t ^ 2 = 0 := by nlinarith only [hzero, sq_nonneg (e₁ t), sq_nonneg (e₂ t)]
  exact Prod.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero₁)) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero₂))

/-- The squared Euclidean norm of the whole state, which is also the output, remains constant.
Math Workspace anchor: h-2ad188c7caa0f93e. -/
theorem lossless_passive_rotation_norm_squared (a b t : ℝ) :
    (losslessPassiveRotation a b t).1 ^ 2 + (losslessPassiveRotation a b t).2 ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    _ = (a ^ 2 + b ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      dsimp [losslessPassiveRotation]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- A nonzero initial state does not converge to zero even though the entire state is visible.
Math Workspace anchor: h-2ad188c7caa0f93e. -/
theorem lossless_passive_rotation_not_tendsto_zero (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ¬ Tendsto (losslessPassiveRotation a b) atTop (𝓝 (0, 0)) := by
  intro h
  have hc : Continuous (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hlim : Tendsto (fun _ : ℝ => a ^ 2 + b ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, lossless_passive_rotation_norm_squared] using (hc.tendsto (0, 0)).comp h
  have hzero : a ^ 2 + b ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rcases hne with hn | hn
  · exact (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg b))) hzero
  · exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hn))) hzero

end

end MathLibrary.MathematicalControl
