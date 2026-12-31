import MathLibrary.MathematicalControl.ScalarObserverFeedback

/-!
# The scalar observer feedback equilibrium with constant measurement bias
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix Set
open scoped Topology

noncomputable section

/-- The actual feedback input at the scalar exercise's state and error.
Math Workspace anchor: h-4d214090042ac3f7. -/
def scalarBiasedObserverInput (x e : ℝ) : ℝ := -3 * (x - e)

/-- The plant and biased observer give the affine state and error equations of the exercise.
Math Workspace anchor: h-4d214090042ac3f7. -/
theorem scalar_observer_const_bias_rhs (x e d : ℝ) :
    let u := scalarBiasedObserverInput x e
    let xp := ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![x] + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![u]) 0
    let eh := (luenbergerObserverRhs (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![4]
      ![x - e] ![u] ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![x] + ![d])) 0
    xp = -2 * x + 3 * e ∧ xp - eh = -3 * e - 4 * d := by
  dsimp only [scalarBiasedObserverInput]
  constructor
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_apply]
    ring
  · norm_num [luenbergerObserverRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_apply]
    ring

/-- Solving the actual scalar state, error, and feedback equations gives the unique equilibrium.
Math Workspace anchor: h-4d214090042ac3f7. -/
theorem scalar_observer_biased_equilibrium (d e x u : ℝ) :
    (-3 * e - 4 * d = 0 ∧ -2 * x + 3 * e = 0 ∧ u = scalarBiasedObserverInput x e) ↔
      (e = -4 * d / 3 ∧ x = -2 * d ∧ u = 2 * d) := by
  constructor
  · rintro ⟨he, hx, rfl⟩
    have he' : e = -4 * d / 3 := by linarith
    have hx' : x = -2 * d := by linarith
    refine ⟨he', hx', ?_⟩
    rw [scalarBiasedObserverInput, he', hx']
    ring
  · rintro ⟨rfl, rfl, rfl⟩
    constructor
    · ring
    · constructor
      · ring
      · rw [scalarBiasedObserverInput]
        ring

/-- Subtracting two affine vector fields recovers the already verified no-bias generator.
Math Workspace anchor: h-4d214090042ac3f7. -/
theorem scalar_observer_const_bias_linear_part (x e x' e' d : ℝ) :
    ![-2 * x + 3 * e, -3 * e - 4 * d] - ![-2 * x' + 3 * e', -3 * e' - 4 * d] =
      scalarObserverExerciseMatrix *ᵥ ![x - x', e - e'] := by
  rw [scalar_observer_exercise_rhs]
  funext i
  fin_cases i <;> simp [Pi.sub_apply] <;> ring

/-- Every trajectory approaches the biased equilibrium while the homogeneous rates stay unchanged.
Math Workspace anchor: h-4d214090042ac3f7. -/
theorem scalar_observer_biased_limit (d : ℝ) (x e : ℝ → ℝ)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (-2 * x t + 3 * e t) (Ici 0) t)
    (he : ∀ t ≥ 0, HasDerivWithinAt e (-3 * e t - 4 * d) (Ici 0) t) :
    Tendsto e atTop (𝓝 (-4 * d / 3)) ∧ Tendsto x atTop (𝓝 (-2 * d)) ∧
      Tendsto (fun t => scalarBiasedObserverInput (x t) (e t)) atTop (𝓝 (2 * d)) := by
  let xe := -2 * d
  let ee := -4 * d / 3
  let z (s : ℝ) := x s - xe
  let q (s : ℝ) := e s - ee
  have hx' (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt z (-2 * z s + 3 * q s) (Ici 0) s := by
    convert (hx s hs).sub_const xe using 1
    dsimp [z, q, xe, ee]
    ring
  have he' (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt q (-3 * q s) (Ici 0) s := by
    convert (he s hs).sub_const ee using 1
    dsimp [q, ee]
    ring
  have hform := scalar_observer_exercise_trajectory z q hx' he'
  have hneg (a : ℝ) (ha : a < 0) : Tendsto (fun s : ℝ => Real.exp (a * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).2 tendsto_id)
  have hneg₁ : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := by
    simpa only [neg_mul, one_mul] using hneg (-1) (by norm_num)
  have hinner : Tendsto (fun s => z 0 + 3 * (1 - Real.exp (-s)) * q 0) atTop (𝓝 (z 0 + 3 * q 0)) := by
    simpa only [sub_zero, mul_one] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hneg₁).const_mul 3).mul_const (q 0)).const_add (z 0)
  have hzf : Tendsto (scalarObserverExerciseState (z 0) (q 0)) atTop (𝓝 0) := by
    simpa only [scalarObserverExerciseState, zero_mul] using (hneg (-2) (by norm_num)).mul hinner
  have hqf : Tendsto (scalarObserverExerciseError (q 0)) atTop (𝓝 0) := by
    simpa only [scalarObserverExerciseError, mul_zero] using (hneg (-3) (by norm_num)).const_mul (q 0)
  have hz : Tendsto z atTop (𝓝 0) := hzf.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hform t ht).1.symm)
  have hq : Tendsto q atTop (𝓝 0) := hqf.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hform t ht).2.symm)
  have hxlim : Tendsto x atTop (𝓝 xe) := by simpa only [z, sub_add_cancel, zero_add] using hz.add_const xe
  have helim : Tendsto e atTop (𝓝 ee) := by simpa only [q, sub_add_cancel, zero_add] using hq.add_const ee
  refine ⟨helim, hxlim, ?_⟩
  have hu : -3 * (xe - ee) = 2 * d := by dsimp [xe, ee]; ring
  simpa only [scalarBiasedObserverInput, hu] using (hxlim.sub helim).const_mul (-3)

/-- The biased equilibrium error vanishes exactly when the constant measurement bias vanishes.
Math Workspace anchor: h-4d214090042ac3f7. -/
theorem scalar_observer_biased_zero_error_iff (d : ℝ) : -4 * d / 3 = 0 ↔ d = 0 := by
  constructor
  · intro h
    linarith
  · rintro rfl
    norm_num

end

end MathLibrary.MathematicalControl
