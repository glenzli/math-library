import MathLibrary.MathematicalRelativity.RotatingSynchronization
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Cyclic coordinate momentum and static-clock frequency ratios -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatially varying coefficients of a stationary metric in a product chart.
Math Workspace anchor: h-272bba6c52f5bb44 -/
structure StationaryChartData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  lightSpeed : ℝ
  lapse : E → ℝ
  spatial : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  shift : E → E →ₗ[ℝ] ℝ

namespace StationaryChartData

variable (G : StationaryChartData E)

/-- A static chart is the case with vanishing mixed coefficients.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def static (c : ℝ) (N : E → ℝ) (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    StationaryChartData E := ⟨c, N, h, 0⟩

/-- The bilinear metric at the given spatial point, in time-positive convention.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def pairing (x : E) (u v : ℝ × E) : ℝ :=
  (G.lightSpeed * G.lapse x) ^ 2 * u.1 * v.1 +
    u.1 * G.shift x v.2 + v.1 * G.shift x u.2 - G.spatial x u.2 v.2

/-- The coordinate time translation vector.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def timeAxis : ℝ × E := (1, 0)

/-- The tangent of the constant-position clock in its own proper time.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def clockTangent (x : E) : ℝ × E := ((G.lapse x)⁻¹, 0)

/-- The cyclic-coordinate momentum of the given tangent.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def coordinateEnergy (x : E) (k : ℝ × E) : ℝ := G.pairing x k (timeAxis (E := E))

/-- Phase readout against the actual normalized constant-position clock.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def clockFrequency (x : E) (k : ℝ × E) : ℝ := G.pairing x k (G.clockTangent x)

/-- The quadratic metric Lagrangian for an affinely parametrized curve.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def lagrangian (X k : ℝ × E) : ℝ := G.pairing X.2 k k / 2

/-- The Euler–Lagrange equation of the actual metric Lagrangian in every
constant coordinate direction. The derivatives appearing in the equation
are actual directional derivatives.
Math Workspace anchor: h-272bba6c52f5bb44 -/
def IsAffineGeodesicOn (γ : ℝ → ℝ × E) (a b : ℝ) : Prop :=
  (∀ s ∈ Icc a b, DifferentiableAt ℝ γ s ∧ ∀ w : ℝ × E,
    DifferentiableAt ℝ (fun r : ℝ => G.lagrangian (γ s) (deriv γ s + r • w)) 0) ∧
  ∀ s ∈ Icc a b, ∀ w : ℝ × E, ∃ d,
    HasDerivAt (fun r : ℝ => G.lagrangian (γ s + r • w) (deriv γ s)) d 0 ∧
    HasDerivAt (fun t => deriv (fun r : ℝ => G.lagrangian (γ t) (deriv γ t + r • w)) 0) d s

/-- The time translation selects the future cone; the affine null ray is
understood on a chart where the observer lapse is positive.
Math Workspace anchor: h-272bba6c52f5bb44 -/
structure IsFutureAffineNullRayOn (γ : ℝ → ℝ × E) (a b : ℝ) : Prop where
  geodesic : G.IsAffineGeodesicOn γ a b
  null : ∀ s ∈ Icc a b, G.pairing (γ s).2 (deriv γ s) (deriv γ s) = 0
  future : ∀ s ∈ Icc a b, 0 < G.coordinateEnergy (γ s).2 (deriv γ s)
  lapse_pos : ∀ s ∈ Icc a b, 0 < G.lapse (γ s).2

/-- These are the actual norm and phase readout of a constant-position clock.
Math Workspace anchor: h-272bba6c52f5bb44 -/
theorem clock_readouts (x : E) (hN : 0 < G.lapse x) (k : ℝ × E) :
    0 < (G.clockTangent x).1 ∧
    G.pairing x (G.clockTangent x) (G.clockTangent x) = G.lightSpeed ^ 2 ∧
    G.clockFrequency x k = G.coordinateEnergy x k / G.lapse x := by
  refine ⟨inv_pos.mpr hN, ?_, ?_⟩
  · simp only [pairing, clockTangent, map_zero, mul_zero, add_zero, sub_zero]
    field_simp
  · simp only [clockFrequency, coordinateEnergy, pairing, clockTangent, timeAxis, map_zero,
      mul_zero, add_zero, sub_zero, mul_one, one_mul, div_eq_mul_inv]
    ring

/-- Rescaling the affine wave tangent rescales every clock phase readout
by the same factor.
Math Workspace anchor: h-272bba6c52f5bb44 -/
theorem clock_frequency_rescale (x : E) (k : ℝ × E) (factor : ℝ) :
    G.clockFrequency x (factor • k) = factor * G.clockFrequency x k := by
  simp [clockFrequency, pairing, clockTangent, Prod.smul_def, smul_eq_mul]
  ring

/-- Directional differentiation with respect to time velocity produces the
cyclic-coordinate momentum. This is computed from the kinetic Lagrangian.
Math Workspace anchor: h-272bba6c52f5bb44 -/
theorem lagrangian_time_velocity_derivative (X k : ℝ × E) :
    HasDerivAt (fun r : ℝ => G.lagrangian X (k + r • timeAxis)) (G.coordinateEnergy X.2 k) 0 := by
  have hExpansion (r : ℝ) : G.lagrangian X (k + r • timeAxis) =
      G.lagrangian X k + (G.coordinateEnergy X.2 k) * r + ((G.lightSpeed * G.lapse X.2) ^ 2 / 2) * r ^ 2 := by
    simp [lagrangian, coordinateEnergy, pairing, timeAxis]
    ring
  simp_rw [hExpansion]
  have hLin := ((hasDerivAt_id (0 : ℝ)).const_mul (G.coordinateEnergy X.2 k)).const_add (G.lagrangian X k)
  have hQuad := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((G.lightSpeed * G.lapse X.2) ^ 2 / 2)
  simpa using hLin.add hQuad

private theorem lagrangian_time_position_derivative (X k : ℝ × E) :
    HasDerivAt (fun r : ℝ => G.lagrangian (X + r • timeAxis) k) 0 0 := by
  have hEq : (fun r : ℝ => G.lagrangian (X + r • timeAxis) k) =
      (fun _ : ℝ => G.lagrangian X k) := by
    funext r
    simp [lagrangian, timeAxis]
  rw [hEq]
  exact hasDerivAt_const 0 _

/-- The metric Euler–Lagrange equation yields constancy of the computed cyclic
momentum on the whole affine parameter segment.
Math Workspace anchor: h-272bba6c52f5bb44 -/
theorem coordinate_energy_conserved {γ : ℝ → ℝ × E} {a b : ℝ}
    (hGeo : G.IsAffineGeodesicOn γ a b) :
    ∀ s ∈ Icc a b, G.coordinateEnergy (γ s).2 (deriv γ s) =
      G.coordinateEnergy (γ a).2 (deriv γ a) := by
  let energy := fun t => G.coordinateEnergy (γ t).2 (deriv γ t)
  have hMom : (fun t => deriv (fun r : ℝ => G.lagrangian (γ t) (deriv γ t + r • timeAxis)) 0) =
      energy := by
    funext t
    exact (G.lagrangian_time_velocity_derivative (γ t) (deriv γ t)).deriv
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt energy 0 s := by
    obtain ⟨d, hX, hV⟩ := hGeo.2 s hs timeAxis
    have hd : d = 0 := hX.unique (G.lagrangian_time_position_derivative (γ s) (deriv γ s))
    rwa [hMom, hd] at hV
  have hCont : ContinuousOn energy (Icc a b) := fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt
  have hFixed : ∀ s ∈ Icc a b, energy s = energy a :=
    eq_of_has_deriv_right_eq (g := fun _ => energy a)
      (fun s hs => (hDeriv s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
      (fun s _ => (hasDerivAt_const s (energy a)).hasDerivWithinAt) hCont
      continuous_const.continuousOn rfl
  exact hFixed

/-- The same metric derivation works with stationary mixed terms.
Math Workspace anchor: h-e62a52835e471ea0 -/
theorem stationary_clock_redshift {γ : ℝ → ℝ × E} {a b : ℝ} (hab : a ≤ b)
    (hRay : G.IsFutureAffineNullRayOn γ a b) :
    (∀ s ∈ Icc a b, G.coordinateEnergy (γ s).2 (deriv γ s) =
      G.coordinateEnergy (γ a).2 (deriv γ a)) ∧
    0 < G.clockFrequency (γ a).2 (deriv γ a) ∧
    0 < G.clockFrequency (γ b).2 (deriv γ b) ∧
    G.clockFrequency (γ b).2 (deriv γ b) / G.clockFrequency (γ a).2 (deriv γ a) =
      G.lapse (γ a).2 / G.lapse (γ b).2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hE := G.coordinate_energy_conserved hRay.geodesic
  have hEa := hRay.future a ha
  have hEb := hRay.future b hb
  have hNa := hRay.lapse_pos a ha
  have hNb := hRay.lapse_pos b hb
  have hFa := (G.clock_readouts (γ a).2 hNa (deriv γ a)).2.2
  have hFb := (G.clock_readouts (γ b).2 hNb (deriv γ b)).2.2
  refine ⟨hE, hFa ▸ div_pos hEa hNa, hFb ▸ div_pos hEb hNb, ?_⟩
  rw [hFa, hFb, hE b hb]
  field_simp [hEa.ne', hNa.ne', hNb.ne']

/-- The static specialization uses ordinary positive coordinate-time velocity
for future orientation, as in the textbook statement.
Math Workspace anchor: h-272bba6c52f5bb44 -/
theorem static_clock_redshift (c : ℝ) (N : E → ℝ) (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hc : 0 < c) {γ : ℝ → ℝ × E} {a b : ℝ} (hab : a ≤ b)
    (hGeo : (static c N h).IsAffineGeodesicOn γ a b)
    (hNull : ∀ s ∈ Icc a b, (static c N h).pairing (γ s).2 (deriv γ s) (deriv γ s) = 0)
    (hFuture : ∀ s ∈ Icc a b, 0 < (deriv γ s).1)
    (hN : ∀ s ∈ Icc a b, 0 < N (γ s).2) :
    let G := static c N h
    (∀ s ∈ Icc a b, G.coordinateEnergy (γ s).2 (deriv γ s) =
      G.coordinateEnergy (γ a).2 (deriv γ a)) ∧
    0 < G.clockFrequency (γ a).2 (deriv γ a) ∧
    0 < G.clockFrequency (γ b).2 (deriv γ b) ∧
    G.clockFrequency (γ b).2 (deriv γ b) / G.clockFrequency (γ a).2 (deriv γ a) =
      N (γ a).2 / N (γ b).2 := by
  apply (static c N h).stationary_clock_redshift hab
  refine ⟨hGeo, hNull, ?_, hN⟩
  intro s hs
  have hv := hFuture s hs
  have hn := hN s hs
  simp [coordinateEnergy, pairing, static, timeAxis]
  positivity

/-- A fixed-position stationary clock measures simultaneity by metric
orthogonality, including the mixed contribution.
Math Workspace anchor: h-e62a52835e471ea0 -/
theorem stationary_clock_simultaneity (x : E) (hN : 0 < G.lapse x) (u : ℝ × E) :
    G.pairing x (G.clockTangent x) u = 0 ↔
      (G.lightSpeed * G.lapse x) ^ 2 * u.1 + G.shift x u.2 = 0 := by
  have hFormula : G.pairing x (G.clockTangent x) u =
      ((G.lightSpeed * G.lapse x) ^ 2 * u.1 + G.shift x u.2) / G.lapse x := by
    simp only [pairing, clockTangent, map_zero, LinearMap.zero_apply, mul_zero, add_zero,
      sub_zero, div_eq_mul_inv]
    ring
  rw [hFormula, div_eq_zero_iff]
  simp [hN.ne']

end StationaryChartData

/-- The mixed coefficient of the rotating circular chart reproduces the
previous chapter's true tangent orthogonality; a simultaneous tangent may
have nonzero coordinate-time increment.
Math Workspace anchor: h-e62a52835e471ea0 -/
theorem rotating_stationary_simultaneity {c R Ω : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hβ : |R * Ω / c| < 1) (t θ : ℝ) :
    let N := Real.sqrt (1 - (R * Ω / c) ^ 2)
    (∀ dt dθ, (c * N) ^ 2 * dt + (-(R ^ 2 * Ω)) * dθ = 0 ↔
      spacetimePairing (rotatingCylinderTangent c R Ω t θ 1 0)
        (rotatingCylinderTangent c R Ω t θ dt dθ) = 0) ∧
    (Ω ≠ 0 → ∃ dt : ℝ, dt ≠ 0 ∧
      spacetimePairing (rotatingCylinderTangent c R Ω t θ 1 0)
        (rotatingCylinderTangent c R Ω t θ dt 1) = 0) := by
  intro N
  have hB : (R * Ω / c) ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  have hN_sq : N ^ 2 = 1 - (R * Ω / c) ^ 2 := Real.sq_sqrt (by linarith)
  have hSq : (c * N) ^ 2 = c ^ 2 - (R * Ω) ^ 2 := by
    rw [mul_pow, hN_sq]
    field_simp
  constructor
  · intro dt dθ
    rw [hSq, rotatingCylinder_observer_pairing, neg_mul, ← sub_eq_add_neg]
  · intro hΩ
    have hA : 0 < c ^ 2 - (R * Ω) ^ 2 := by
      rw [← hSq]
      apply sq_pos_of_pos (mul_pos hc (Real.sqrt_pos.mpr (by linarith)))
    refine ⟨R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2),
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hR.ne') hΩ) hA.ne', ?_⟩
    rw [rotatingCylinder_observer_pairing, mul_one, mul_div_cancel₀ _ hA.ne', sub_self]

end

end MathLibrary.MathematicalRelativity
