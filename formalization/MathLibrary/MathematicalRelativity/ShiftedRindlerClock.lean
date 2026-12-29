import MathLibrary.MathematicalRelativity.CausalConePaths
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The shifted Rindler coordinate and its fixed-position clocks -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- The actual Rindler parametrization of the right Minkowski wedge.
Math Workspace anchor: h-5b91c5f51dc613cd -/
def rindlerPlaneChart (c R t ρ : ℝ) : ℝ × ℝ :=
  (ρ * Real.sinh (c * t / R), ρ * Real.cosh (c * t / R))

/-- The image of coordinate increments under the tangent map.
Math Workspace anchor: h-5b91c5f51dc613cd -/
def rindlerPlaneTangent (c R t ρ dt dρ : ℝ) : ℝ × ℝ :=
  (dρ * Real.sinh (c * t / R) + ρ * (Real.cosh (c * t / R) * (c * dt / R)),
   dρ * Real.cosh (c * t / R) + ρ * (Real.sinh (c * t / R) * (c * dt / R)))

/-- The differential comes from the actual chart and has its static Minkowski square.
Math Workspace anchor: h-5b91c5f51dc613cd -/
theorem rindlerPlaneChart_metric (c R t ρ dt dρ : ℝ) :
    HasDerivAt (fun s : ℝ => rindlerPlaneChart c R (t + dt * s) (ρ + dρ * s))
      (rindlerPlaneTangent c R t ρ dt dρ) 0 ∧
    spacetimeSquare (rindlerPlaneTangent c R t ρ dt dρ) =
      (ρ / R) ^ 2 * c ^ 2 * dt ^ 2 - dρ ^ 2 := by
  have ht : HasDerivAt (fun s : ℝ => t + dt * s) dt 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul dt).const_add t
  have hρ : HasDerivAt (fun s : ℝ => ρ + dρ * s) dρ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul dρ).const_add ρ
  let φ := fun s : ℝ => c * (t + dt * s) / R
  have hφ : HasDerivAt φ (c * dt / R) 0 := (ht.const_mul c).div_const R
  have hs := hρ.mul ((Real.hasDerivAt_sinh (φ 0)).comp 0 hφ)
  have hcos := hρ.mul ((Real.hasDerivAt_cosh (φ 0)).comp 0 hφ)
  refine ⟨?_, ?_⟩
  · change HasDerivAt (fun s => ((ρ + dρ * s) * Real.sinh (φ s), (ρ + dρ * s) * Real.cosh (φ s))) _ 0
    simpa [rindlerPlaneTangent, φ, Function.comp_def, add_comm] using HasDerivAt.prodMk hs hcos
  · rw [spacetimeSquare_eq, Real.norm_eq_abs, sq_abs]
    dsimp only [rindlerPlaneTangent]
    calc
      _ = (ρ ^ 2 * (c * dt / R) ^ 2 - dρ ^ 2) *
          (Real.cosh (c * t / R) ^ 2 - Real.sinh (c * t / R) ^ 2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]; ring

/-- The same fixed-radius orbit with its own proper-time parameter.
Math Workspace anchor: h-5b91c5f51dc613cd -/
def rindlerProperClock (c ρ τ : ℝ) : ℝ × ℝ :=
  (ρ * Real.sinh (c * τ / ρ), ρ * Real.cosh (c * τ / ρ))

private theorem rindlerClock_velocity {c ρ : ℝ} (hρ : 0 < ρ) (τ : ℝ) :
    HasDerivAt (rindlerProperClock c ρ) (c * Real.cosh (c * τ / ρ), c * Real.sinh (c * τ / ρ)) τ := by
  have hPhase : HasDerivAt (fun s : ℝ => c * s / ρ) (c / ρ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul c).div_const ρ
  have hs := ((Real.hasDerivAt_sinh (c * τ / ρ)).comp τ hPhase).const_mul ρ
  have hcos := ((Real.hasDerivAt_cosh (c * τ / ρ)).comp τ hPhase).const_mul ρ
  change HasDerivAt (fun s => (ρ * Real.sinh (c * s / ρ), ρ * Real.cosh (c * s / ρ))) _ τ
  convert HasDerivAt.prodMk hs hcos using 1
  apply Prod.ext
  · dsimp only
    field_simp [hρ.ne']
  · dsimp only
    field_simp [hρ.ne']

/-- Along the fixed-position clock, the true proper acceleration points along
the positive coordinate direction and has the stated Minkowski magnitude.
Math Workspace anchor: h-5b91c5f51dc613cd -/
theorem rindlerClock_acceleration {c R ρ : ℝ} (hc : 0 < c) (hR : 0 < R) (hρ : 0 < ρ)
    (τ : ℝ) :
    let t := R * τ / ρ
    let A := (c ^ 2 / ρ) • rindlerPlaneTangent c R t ρ 0 1
    rindlerProperClock c ρ τ = rindlerPlaneChart c R t ρ ∧
      0 < (deriv (rindlerProperClock c ρ) τ).1 ∧
      spacetimeSquare (deriv (rindlerProperClock c ρ) τ) = c ^ 2 ∧
      HasDerivAt (fun s => deriv (rindlerProperClock c ρ) s) A τ ∧
      Real.sqrt (-spacetimeSquare A) = c ^ 2 / ρ := by
  intro t A
  have hPhase : c * t / R = c * τ / ρ := by
    dsimp only [t]
    field_simp [hR.ne', hρ.ne']
  have hVelocity (s : ℝ) := (rindlerClock_velocity (c := c) hρ s).deriv
  have hDerivPhase : HasDerivAt (fun s : ℝ => c * s / ρ) (c / ρ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul c).div_const ρ
  have ht := ((Real.hasDerivAt_cosh (c * τ / ρ)).comp τ hDerivPhase).const_mul c
  have hx := ((Real.hasDerivAt_sinh (c * τ / ρ)).comp τ hDerivPhase).const_mul c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [rindlerProperClock, rindlerPlaneChart, hPhase]
  · rw [hVelocity]
    exact mul_pos hc (Real.cosh_pos _)
  · rw [hVelocity, spacetimeSquare_eq, Real.norm_eq_abs, sq_abs]
    dsimp only
    calc
      _ = c ^ 2 * (Real.cosh (c * τ / ρ) ^ 2 - Real.sinh (c * τ / ρ) ^ 2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
  · simp_rw [hVelocity]
    convert HasDerivAt.prodMk ht hx using 1
    apply Prod.ext <;> simp [A, rindlerPlaneTangent, hPhase, Prod.smul_def, smul_eq_mul] <;> ring
  · rw [spacetimeSquare_eq, Real.norm_eq_abs, sq_abs]
    have hSq : (A.1 ^ 2 - A.2 ^ 2) = -(c ^ 2 / ρ) ^ 2 := by
      simp only [A, rindlerPlaneTangent, hPhase, Prod.smul_def, smul_eq_mul, mul_zero]
      calc
        _ = -((c ^ 2 / ρ) ^ 2) *
            (Real.cosh (c * τ / ρ) ^ 2 - Real.sinh (c * τ / ρ) ^ 2) := by ring
        _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    rw [hSq, neg_neg, Real.sqrt_sq (by positivity : 0 ≤ c ^ 2 / ρ)]

/-- The exercise's coordinate shift identifies the actual two metrics and
computes the direction, magnitude, and reference value of proper acceleration.
Math Workspace anchor: h-5b91c5f51dc613cd -/
theorem shiftedRindler_acceleration_and_metric {c a z : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hz : -(c ^ 2 / a) < z) :
    let R := c ^ 2 / a
    let ρ := z + R
    let N := 1 + a * z / c ^ 2
    (∀ w : ℝ, -R < w ↔ 0 < w + R) ∧ 0 < N ∧ N = ρ / R ∧
      (∀ t dt dz, spacetimeSquare (rindlerPlaneTangent c R t ρ dt dz) = N ^ 2 * c ^ 2 * dt ^ 2 - dz ^ 2) ∧
      c ^ 2 * deriv (fun w : ℝ => Real.log (1 + a * w / c ^ 2)) z = a / N ∧
      (∀ τ, let t := R * τ / ρ
        let A := (a / N) • rindlerPlaneTangent c R t ρ 0 1
        HasDerivAt (fun s => deriv (rindlerProperClock c ρ) s) A τ ∧
          0 < a / N ∧ Real.sqrt (-spacetimeSquare A) = a / N) ∧
      (∀ τ, Real.sqrt (-spacetimeSquare (deriv (fun s => deriv (rindlerProperClock c R) s) τ)) = a) := by
  intro R ρ N
  have hR : 0 < R := by dsimp only [R]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hN : N = ρ / R := by
    dsimp only [N, ρ, R]
    field_simp [hc.ne', ha.ne']
    ring
  have hNpos : 0 < N := hN ▸ div_pos hρ hR
  have hRef : a * R = c ^ 2 := by dsimp only [R]; rw [mul_div_cancel₀ _ ha.ne']
  have hA : a / N = c ^ 2 / ρ := by rw [hN, div_div_eq_mul_div, hRef]
  refine ⟨fun w => ⟨by intro h; linarith, by intro h; linarith⟩, hNpos, hN, ?_, ?_, ?_, ?_⟩
  · intro t dt dz
    rw [(rindlerPlaneChart_metric c R t ρ dt dz).2, ← hN]
  · have hLin : HasDerivAt (fun w : ℝ => 1 + a * w / c ^ 2) (a / c ^ 2) z := by
      simpa using (((hasDerivAt_id z).const_mul a).div_const (c ^ 2)).const_add 1
    have hOuter : HasDerivAt Real.log N⁻¹ N := Real.hasDerivAt_log hNpos.ne'
    change HasDerivAt Real.log (1 + a * z / c ^ 2)⁻¹ (1 + a * z / c ^ 2) at hOuter
    have hComp := hOuter.comp z hLin
    change HasDerivAt (fun w : ℝ => Real.log (1 + a * w / c ^ 2)) (N⁻¹ * (a / c ^ 2)) z at hComp
    have hLog := hComp
    rw [hLog.deriv]
    field_simp [hc.ne', hNpos.ne']
  · intro τ
    dsimp only
    rw [hA]
    have h := rindlerClock_acceleration hc hR hρ τ
    exact ⟨h.2.2.2.1, by positivity, h.2.2.2.2⟩
  · intro τ
    have h := rindlerClock_acceleration hc hR hR τ
    rw [h.2.2.2.1.deriv, h.2.2.2.2, ← hRef, mul_div_cancel_right₀ _ hR.ne']

end

end MathLibrary.MathematicalRelativity
