import MathLibrary.MathematicalGeophysicalModels.TopographicRossbyCosine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.MathematicalGeophysicalModels

/-- The two topographic cosine waves in Exercise 17.5. -/
noncomputable def topographicRossbyTwoWaveHeight (a x y : ℝ) : ℝ :=
  Real.cos (x + 2 * y) + a * Real.cos (2 * x + y)

/-- The zero-initial-data response to the two exactly resonant waves. -/
noncomputable def topographicRossbyTwoWaveResponse (a t x y : ℝ) : ℝ :=
  (-t / 7) * (Real.sin (x + 2 * y) + 2 * a * Real.sin (2 * x + y))

/-- The disturbance potential-vorticity inversion in horizontal coordinates. -/
noncomputable def topographicRossbyPV (deformation : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun z => deriv (fun u => ψ u y) z) x +
    deriv (fun z => deriv (ψ x) z) y - deformation * ψ x y

/-- The horizontal Jacobian in the order of arguments used by the model. -/
noncomputable def topographicRossbyJacobian (p q : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun z => p z y) x * deriv (q x) y - deriv (p x) y * deriv (fun z => q z y) x

/-- The two equal-radius modes solve the linear equation. Their disturbance Jacobian
vanishes, while the topographic Jacobian is generally nonzero.

Math Workspace anchor: h-2094e1c2cce88b43
Math Workspace anchor: h-846bff5885de3053
-/
theorem topographic_rossby_two_wave_resonant_response (a : ℝ) :
    let h := topographicRossbyTwoWaveHeight a
    let ψ := topographicRossbyTwoWaveResponse a
    let q := fun t => topographicRossbyPV 2 (ψ t)
    topographicRossbyInversionFactor 2 1 2 = 7 ∧
    topographicRossbyInversionFactor 2 2 1 = 7 ∧
    topographicRossbyFrequency 2 5 1 1 2 = 0 ∧
    topographicRossbyFrequency 2 5 1 2 1 = 0 ∧
    (∀ x y : ℝ, ψ 0 x y = 0) ∧
    (∀ t x y : ℝ,
      deriv (fun s => ψ s x y) t = deriv (fun z => h z y) x / 7 ∧
      q t x y = -7 * ψ t x y ∧
      deriv (fun s => q s x y) t + deriv (fun z => q t z y) x +
        7 * deriv (fun z => ψ t z y) x = -deriv (fun z => h z y) x ∧
      topographicRossbyJacobian (ψ t) (q t) x y = 0 ∧
      topographicRossbyJacobian (ψ t) h x y = (3 * a * t / 7) *
        (2 * Real.cos (2 * x + y) * Real.sin (x + 2 * y) -
          Real.cos (x + 2 * y) * Real.sin (2 * x + y))) ∧
    (∀ t : ℝ, a ≠ 0 → t ≠ 0 → topographicRossbyJacobian (ψ t) h (-Real.pi / 6) (Real.pi / 3) ≠ 0) := by
  let h := topographicRossbyTwoWaveHeight a
  let ψ := topographicRossbyTwoWaveResponse a
  let q := fun t => topographicRossbyPV 2 (ψ t)
  have affine (s b z : ℝ) : HasDerivAt (fun u => s * u + b) s z := by
    simpa only [mul_one] using ((hasDerivAt_id z).const_mul s).add_const b
  have x₁ (x y : ℝ) : HasDerivAt (fun z => z + 2 * y) 1 x := by
    simpa only [one_mul] using affine 1 (2 * y) x
  have x₂ (x y : ℝ) : HasDerivAt (fun z => 2 * z + y) 2 x := affine 2 y x
  have y₁ (x y : ℝ) : HasDerivAt (fun z => x + 2 * z) 2 y := by
    simpa only [add_comm] using affine 2 x y
  have y₂ (x y : ℝ) : HasDerivAt (fun z => 2 * x + z) 1 y := by
    simpa only [one_mul, add_comm] using affine 1 (2 * x) y
  have hx (t x y : ℝ) : HasDerivAt (fun z => ψ t z y)
      ((-t / 7) * (Real.cos (x + 2 * y) + 4 * a * Real.cos (2 * x + y))) x := by
    convert (((x₁ x y).sin.add ((x₂ x y).sin.const_mul (2 * a))).const_mul (-t / 7)) using 1
    ring
  have hy (t x y : ℝ) : HasDerivAt (fun z => ψ t x z)
      ((-t / 7) * (2 * Real.cos (x + 2 * y) + 2 * a * Real.cos (2 * x + y))) y := by
    convert (((y₁ x y).sin.add ((y₂ x y).sin.const_mul (2 * a))).const_mul (-t / 7)) using 1
    ring
  have hxx (t x y : ℝ) : deriv (fun z => deriv (fun u => ψ t u y) z) x =
      (-t / 7) * (-Real.sin (x + 2 * y) - 8 * a * Real.sin (2 * x + y)) := by
    have hx' (z : ℝ) := (hx t z y).deriv
    simp_rw [hx']
    convert (((x₁ x y).cos.add ((x₂ x y).cos.const_mul (4 * a))).const_mul (-t / 7)).deriv using 1
    ring
  have hyy (t x y : ℝ) : deriv (fun z => deriv (ψ t x) z) y =
      (-t / 7) * (-4 * Real.sin (x + 2 * y) - 2 * a * Real.sin (2 * x + y)) := by
    have hy' (z : ℝ) := (hy t x z).deriv
    simp_rw [hy']
    convert ((((y₁ x y).cos.const_mul 2).add ((y₂ x y).cos.const_mul (2 * a))).const_mul (-t / 7)).deriv using 1
    ring
  have hxtop (x y : ℝ) : deriv (fun z => h z y) x =
      -Real.sin (x + 2 * y) - 2 * a * Real.sin (2 * x + y) := by
    convert ((x₁ x y).cos.add ((x₂ x y).cos.const_mul a)).deriv using 1
    ring
  have hytop (x y : ℝ) : deriv (h x) y = -2 * Real.sin (x + 2 * y) - a * Real.sin (2 * x + y) := by
    convert ((y₁ x y).cos.add ((y₂ x y).cos.const_mul a)).deriv using 1
    ring
  have ht (t x y : ℝ) : HasDerivAt (fun s => ψ s x y)
      (-(Real.sin (x + 2 * y) + 2 * a * Real.sin (2 * x + y)) / 7) t := by
    convert (((hasDerivAt_id t).neg.div_const 7).mul_const
      (Real.sin (x + 2 * y) + 2 * a * Real.sin (2 * x + y))) using 1
    ring
  have hq (t x y : ℝ) : q t x y = -7 * ψ t x y := by
    dsimp only [q, topographicRossbyPV]
    rw [hxx, hyy]
    dsimp only [ψ, topographicRossbyTwoWaveResponse]
    ring
  have hq_x (t x y : ℝ) : deriv (fun z => q t z y) x = -7 * deriv (fun z => ψ t z y) x := by
    simp_rw [hq]
    exact deriv_const_mul _ (hx t x y).differentiableAt
  have hq_y (t x y : ℝ) : deriv (q t x) y = -7 * deriv (ψ t x) y := by
    change deriv (fun z => q t x z) y = _
    simp_rw [hq]
    exact deriv_const_mul _ (hy t x y).differentiableAt
  have hq_t (t x y : ℝ) : deriv (fun s => q s x y) t = -7 * deriv (fun s => ψ s x y) t := by
    simp_rw [hq]
    exact deriv_const_mul _ (ht t x y).differentiableAt
  have topo (t x y : ℝ) : topographicRossbyJacobian (ψ t) h x y = (3 * a * t / 7) *
      (2 * Real.cos (2 * x + y) * Real.sin (x + 2 * y) -
        Real.cos (x + 2 * y) * Real.sin (2 * x + y)) := by
    unfold topographicRossbyJacobian
    rw [(hx t x y).deriv, (hy t x y).deriv, hxtop, hytop]
    ring
  have model (t x y : ℝ) :
      deriv (fun s => ψ s x y) t = deriv (fun z => h z y) x / 7 ∧
      q t x y = -7 * ψ t x y ∧
      deriv (fun s => q s x y) t + deriv (fun z => q t z y) x +
        7 * deriv (fun z => ψ t z y) x = -deriv (fun z => h z y) x ∧
      topographicRossbyJacobian (ψ t) (q t) x y = 0 ∧
      topographicRossbyJacobian (ψ t) h x y = (3 * a * t / 7) *
        (2 * Real.cos (2 * x + y) * Real.sin (x + 2 * y) -
          Real.cos (x + 2 * y) * Real.sin (2 * x + y)) := by
    refine ⟨?_, hq t x y, ?_, ?_, topo t x y⟩
    · rw [(ht t x y).deriv, hxtop]
      ring
    · rw [hq_t, hq_x, (ht t x y).deriv, hxtop]
      ring
    · unfold topographicRossbyJacobian
      rw [hq_x, hq_y]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, model, ?_⟩
  · norm_num [topographicRossbyInversionFactor]
  · norm_num [topographicRossbyInversionFactor]
  · norm_num [topographicRossbyFrequency, topographicRossbyBackgroundGradient, topographicRossbyInversionFactor]
  · norm_num [topographicRossbyFrequency, topographicRossbyBackgroundGradient, topographicRossbyInversionFactor]
  · intro x y
    simp [topographicRossbyTwoWaveResponse]
  · intro t ha ht'
    rw [topo, show -Real.pi / 6 + 2 * (Real.pi / 3) = Real.pi / 2 by ring,
      show 2 * (-Real.pi / 6) + Real.pi / 3 = 0 by ring]
    simp only [Real.cos_zero, Real.sin_zero, Real.sin_pi_div_two, mul_one, mul_zero, sub_zero]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) ht') (by norm_num)) (by norm_num)

end MathLibrary.MathematicalGeophysicalModels
