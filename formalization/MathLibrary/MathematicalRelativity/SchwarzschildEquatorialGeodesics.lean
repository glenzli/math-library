import MathLibrary.MathematicalRelativity.EddingtonFinkelsteinRadialGeodesics
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Calculus.MeanValue

/-! # The equatorial Schwarzschild metric and its affine geodesics -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The angular part of the spherical metric on the equator is the usual
product of the azimuthal tangent components.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEquatorialMetric (M r : ℝ) (u w : ℝ × ℝ × ℝ) : ℝ :=
  schwarzschildExteriorPairing 1 (2 * M) r (LinearMap.mul ℝ ℝ) u w

/-- In time-positive signature the textbook uses minus one half of the
actual metric pairing of the velocity with itself.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEquatorialLagrangian (M : ℝ) (x u : ℝ × ℝ × ℝ) : ℝ :=
  -schwarzschildEquatorialMetric M x.2.1 u u / 2

/-- Coordinate expression of the metric-based action density.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_lagrangian_eq (M : ℝ) (x u : ℝ × ℝ × ℝ) :
    schwarzschildEquatorialLagrangian M x u =
      (-schwarzschildF (2 * M) x.2.1 * u.1 ^ 2 +
        u.2.1 ^ 2 / schwarzschildF (2 * M) x.2.1 + x.2.1 ^ 2 * u.2.2 ^ 2) / 2 := by
  simp [schwarzschildEquatorialLagrangian, schwarzschildEquatorialMetric,
    schwarzschildExteriorPairing]
  ring

/-- An equatorial curve and its three coordinate functions.
Math Workspace anchor: h-5080c0921d539b0f -/
structure SchwarzschildEquatorialCurve where
  time : ℝ → ℝ
  radius : ℝ → ℝ
  azimuth : ℝ → ℝ

namespace SchwarzschildEquatorialCurve

/-- The position in the time, radius and azimuth chart.
Math Workspace anchor: h-5080c0921d539b0f -/
def point (X : SchwarzschildEquatorialCurve) (s : ℝ) : ℝ × ℝ × ℝ :=
  (X.time s, X.radius s, X.azimuth s)

/-- The tangent defined by actual derivatives of all coordinate functions.
Math Workspace anchor: h-5080c0921d539b0f -/
def tangent (X : SchwarzschildEquatorialCurve) (s : ℝ) : ℝ × ℝ × ℝ :=
  (deriv X.time s, deriv X.radius s, deriv X.azimuth s)

end SchwarzschildEquatorialCurve

/-- Exterior affine geodesic equation in the equatorial chart. The
Euler–Lagrange condition is an equality of actual derivatives for every
coordinate direction.
Math Workspace anchor: h-5080c0921d539b0f -/
structure IsSchwarzschildEquatorialAffineAt (M : ℝ) (X : SchwarzschildEquatorialCurve)
    (s : ℝ) : Prop where
  exterior : 2 * M < X.radius s
  time_diff : DifferentiableAt ℝ X.time s
  radius_diff : DifferentiableAt ℝ X.radius s
  azimuth_diff : DifferentiableAt ℝ X.azimuth s
  radial_rate_diff : DifferentiableAt ℝ (deriv X.radius) s
  euler_lagrange : ∀ w : ℝ × ℝ × ℝ,
    HasDerivAt (fun τ => deriv (fun z : ℝ =>
      schwarzschildEquatorialLagrangian M (X.point τ) (X.tangent τ + z • w)) 0)
      (deriv (fun z : ℝ =>
        schwarzschildEquatorialLagrangian M (X.point s + z • w) (X.tangent s)) 0) s

/-- The energy is the negative of the cyclic time momentum.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEquatorialEnergy (M : ℝ) (X : SchwarzschildEquatorialCurve) (s : ℝ) : ℝ :=
  schwarzschildF (2 * M) (X.radius s) * deriv X.time s

/-- The cyclic azimuth momentum, with sign.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEquatorialAngularMomentum (X : SchwarzschildEquatorialCurve) (s : ℝ) : ℝ :=
  X.radius s ^ 2 * deriv X.azimuth s

/-- The radial momentum of the negative half-metric action density.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEquatorialRadialMomentum (M : ℝ) (X : SchwarzschildEquatorialCurve) (s : ℝ) : ℝ :=
  deriv X.radius s / schwarzschildF (2 * M) (X.radius s)

/-- The coefficient of the radial displacement in the action derivative.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEquatorialRadialForce (M r : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  -(2 * M / r ^ 2) * u.1 ^ 2 / 2 -
    (2 * M / r ^ 2) * u.2.1 ^ 2 / (2 * schwarzschildF (2 * M) r ^ 2) +
    r * u.2.2 ^ 2

/-- The normalized radial potential for either causal character.
Math Workspace anchor: h-5080c0921d539b0f -/
def schwarzschildEffectivePotential (M κ ℓ r : ℝ) : ℝ :=
  schwarzschildF (2 * M) r * (κ + ℓ ^ 2 / r ^ 2)

/-- The exterior Schwarzschild coefficient is strictly positive.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_F_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    0 < schwarzschildF (2 * M) r := by
  have hrPos : 0 < r := (show 0 < 2 * M by positivity).trans hr
  exact sub_pos.mpr ((div_lt_one hrPos).2 hr)

/-- The derivative of the actual effective potential.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_effective_potential_hasDerivAt (M κ ℓ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildEffectivePotential M κ ℓ)
      ((2 * M / r ^ 2) * (κ + ℓ ^ 2 / r ^ 2) -
        schwarzschildF (2 * M) r * (2 * ℓ ^ 2 / r ^ 3)) r := by
  have h := (schwarzschildF_hasDerivAt (2 * M) hr).mul
    ((hasDerivAt_const r κ).add
      ((hasDerivAt_const r (ℓ ^ 2)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr)))
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_add, zero_sub, Pi.add_apply, Pi.div_apply]
  field_simp
  ring

/-- The directional velocity derivative, derived from the metric Lagrangian.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_lagrangian_velocity (M : ℝ) (x u w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun z : ℝ => schwarzschildEquatorialLagrangian M x (u + z • w))
      (-(schwarzschildF (2 * M) x.2.1 * u.1) * w.1 +
        u.2.1 / schwarzschildF (2 * M) x.2.1 * w.2.1 + x.2.1 ^ 2 * u.2.2 * w.2.2) 0 := by
  let p := -(schwarzschildF (2 * M) x.2.1 * u.1) * w.1 +
    u.2.1 / schwarzschildF (2 * M) x.2.1 * w.2.1 + x.2.1 ^ 2 * u.2.2 * w.2.2
  have hExpansion (z : ℝ) :
      schwarzschildEquatorialLagrangian M x (u + z • w) =
        schwarzschildEquatorialLagrangian M x u + p * z +
          schwarzschildEquatorialLagrangian M x w * z ^ 2 := by
    simp only [p, schwarzschild_equatorial_lagrangian_eq, Prod.add_def, Prod.smul_def, smul_eq_mul]
    ring
  simp_rw [hExpansion]
  have hLin := ((hasDerivAt_id (0 : ℝ)).const_mul p).const_add
    (schwarzschildEquatorialLagrangian M x u)
  have hQuad := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (schwarzschildEquatorialLagrangian M x w)
  simpa [p] using hLin.add hQuad

/-- The directional position derivative is purely radial, so time and azimuth
are both cyclic coordinates.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_lagrangian_position {M : ℝ} (hM : 0 < M)
    {x : ℝ × ℝ × ℝ} (hx : 2 * M < x.2.1) (u w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun z : ℝ => schwarzschildEquatorialLagrangian M (x + z • w) u)
      (schwarzschildEquatorialRadialForce M x.2.1 u * w.2.1) 0 := by
  have hn : x.2.1 ≠ 0 := ((show 0 < 2 * M by positivity).trans hx).ne'
  have hRad := ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).const_add x.2.1
  have hAtZero : x.2.1 + (0 : ℝ) * w.2.1 = x.2.1 := by simp
  have hRad' : HasDerivAt (fun z : ℝ => x.2.1 + z * w.2.1) w.2.1 0 := by simpa using hRad
  have hF : HasDerivAt (fun z : ℝ => schwarzschildF (2 * M) (x.2.1 + z * w.2.1))
      ((2 * M / x.2.1 ^ 2) * w.2.1) 0 := by
    have h := schwarzschildF_hasDerivAt (2 * M) hn
    rw [← hAtZero] at h
    simpa [Function.comp_def] using h.comp 0 hRad'
  have hDen : schwarzschildF (2 * M) (x.2.1 + (0 : ℝ) * w.2.1) ≠ 0 := by
    rw [hAtZero]
    exact (schwarzschild_equatorial_F_pos hM hx).ne'
  have h := (((hF.neg.mul_const (u.1 ^ 2)).add
      ((hasDerivAt_const (0 : ℝ) (u.2.1 ^ 2)).div hF hDen)).add
      ((hRad'.pow 2).mul_const (u.2.2 ^ 2))).div_const 2
  simp only [schwarzschild_equatorial_lagrangian_eq, Prod.add_def, Prod.smul_def, smul_eq_mul]
  convert h using 1
  simp only [schwarzschildEquatorialRadialForce, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, zero_mul, zero_sub]
  ring_nf

/-- The directional variational equation is equivalent to the three computed
momentum equations, so the latter can also construct actual affine geodesics.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_euler_lagrange_iff {M s : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve) (hR : 2 * M < X.radius s) :
    (∀ w : ℝ × ℝ × ℝ, HasDerivAt (fun τ => deriv (fun z : ℝ =>
      schwarzschildEquatorialLagrangian M (X.point τ) (X.tangent τ + z • w)) 0)
      (deriv (fun z : ℝ =>
        schwarzschildEquatorialLagrangian M (X.point s + z • w) (X.tangent s)) 0) s) ↔
    HasDerivAt (schwarzschildEquatorialEnergy M X) 0 s ∧
      HasDerivAt (schwarzschildEquatorialAngularMomentum X) 0 s ∧
      HasDerivAt (schwarzschildEquatorialRadialMomentum M X)
        (schwarzschildEquatorialRadialForce M (X.radius s) (X.tangent s)) s := by
  have hVel (τ : ℝ) (w : ℝ × ℝ × ℝ) :
      deriv (fun z : ℝ => schwarzschildEquatorialLagrangian M (X.point τ) (X.tangent τ + z • w)) 0 =
        -(schwarzschildEquatorialEnergy M X τ) * w.1 +
          schwarzschildEquatorialRadialMomentum M X τ * w.2.1 +
          schwarzschildEquatorialAngularMomentum X τ * w.2.2 :=
    (schwarzschild_equatorial_lagrangian_velocity M (X.point τ) (X.tangent τ) w).deriv
  have hPos (w : ℝ × ℝ × ℝ) :
      deriv (fun z : ℝ => schwarzschildEquatorialLagrangian M (X.point s + z • w) (X.tangent s)) 0 =
        schwarzschildEquatorialRadialForce M (X.radius s) (X.tangent s) * w.2.1 :=
    (schwarzschild_equatorial_lagrangian_position hM (x := X.point s) hR (X.tangent s) w).deriv
  simp_rw [hVel, hPos]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hTime := h (1, 0, 0)
      simp only [mul_one, mul_zero, add_zero] at hTime
      have hTimeNeg := hTime.neg
      change HasDerivAt (fun τ => -(-schwarzschildEquatorialEnergy M X τ)) (-0) s at hTimeNeg
      simpa only [neg_neg, neg_zero] using hTimeNeg
    · simpa using h (0, 0, 1)
    · simpa using h (0, 1, 0)
  · rintro ⟨hT, hA, hR⟩ w
    simpa using ((hT.neg.mul_const w.1).add (hR.mul_const w.2.1)).add (hA.mul_const w.2.2)

private theorem schwarzschild_equatorial_norm_identity {M r κ : ℝ} {u : ℝ × ℝ × ℝ}
    (hF : schwarzschildF (2 * M) r ≠ 0)
    (hNorm : schwarzschildEquatorialMetric M r u u = κ) :
    u.2.1 ^ 2 + schwarzschildEffectivePotential M κ (r ^ 2 * u.2.2) r =
      (schwarzschildF (2 * M) r * u.1) ^ 2 := by
  simp [schwarzschildEquatorialMetric, schwarzschildExteriorPairing] at hNorm
  unfold schwarzschildEffectivePotential
  rw [← hNorm]
  field_simp
  ring

private theorem schwarzschild_equatorial_radial_acceleration_identity {M r κ : ℝ}
    {u : ℝ × ℝ × ℝ} (hF : schwarzschildF (2 * M) r ≠ 0) (hr : r ≠ 0)
    (hNorm : schwarzschildEquatorialMetric M r u u = κ) :
    schwarzschildF (2 * M) r * schwarzschildEquatorialRadialForce M r u +
      u.2.1 * ((2 * M / r ^ 2) * u.2.1) / schwarzschildF (2 * M) r =
      -deriv (schwarzschildEffectivePotential M κ (r ^ 2 * u.2.2)) r / 2 := by
  simp [schwarzschildEquatorialMetric, schwarzschildExteriorPairing] at hNorm
  rw [(schwarzschild_effective_potential_hasDerivAt M κ (r ^ 2 * u.2.2) hr).deriv]
  rw [← hNorm]
  unfold schwarzschildEquatorialRadialForce
  field_simp
  ring

/-- The first radial equation and the equivalence of the radial momentum
equation with the second radial equation, including a point of zero speed.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_radial_motion {M κ s : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve) (hex : 2 * M < X.radius s)
    (hRad : DifferentiableAt ℝ X.radius s)
    (hNorm : schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = κ) :
    (deriv X.radius s ^ 2 +
        schwarzschildEffectivePotential M κ (schwarzschildEquatorialAngularMomentum X s) (X.radius s) =
        schwarzschildEquatorialEnergy M X s ^ 2) ∧
      (HasDerivAt (schwarzschildEquatorialRadialMomentum M X)
        (schwarzschildEquatorialRadialForce M (X.radius s) (X.tangent s)) s ↔
      HasDerivAt (deriv X.radius)
        (-deriv (schwarzschildEffectivePotential M κ (schwarzschildEquatorialAngularMomentum X s))
          (X.radius s) / 2) s) := by
  let r := X.radius s
  let F := schwarzschildF (2 * M) r
  let u := X.tangent s
  let Q := schwarzschildEquatorialRadialForce M r u
  let A := -deriv (schwarzschildEffectivePotential M κ (schwarzschildEquatorialAngularMomentum X s)) r / 2
  let D := (2 * M / r ^ 2) * deriv X.radius s
  have hr : r ≠ 0 := ((show 0 < 2 * M by positivity).trans hex).ne'
  have hF : F ≠ 0 := (schwarzschild_equatorial_F_pos hM hex).ne'
  refine ⟨schwarzschild_equatorial_norm_identity hF hNorm, ?_⟩
  have hA : F * Q + deriv X.radius s * D / F = A :=
    schwarzschild_equatorial_radial_acceleration_identity hF hr hNorm
  have hCF : HasDerivAt (fun s => schwarzschildF (2 * M) (X.radius s)) D s :=
    (schwarzschildF_hasDerivAt (2 * M) hr).comp s hRad.hasDerivAt
  have hQ : (A * F - deriv X.radius s * D) / F ^ 2 = Q := by
    rw [← hA]
    field_simp
    ring
  constructor
  · intro hMom
    have h := hMom.mul hCF
    have hEq : (fun τ => schwarzschildEquatorialRadialMomentum M X τ *
        schwarzschildF (2 * M) (X.radius τ)) =ᶠ[𝓝 s] deriv X.radius := by
      filter_upwards [hCF.continuousAt.eventually_ne hF] with τ hτ
      exact div_mul_cancel₀ _ hτ
    have hDiff := h.congr_of_eventuallyEq hEq.symm
    change HasDerivAt (deriv X.radius) (Q * F + deriv X.radius s / F * D) s at hDiff
    convert hDiff using 1
    change A = Q * F + deriv X.radius s / F * D
    rw [← hA]
    ring
  · intro hAcc
    have h := hAcc.div hCF hF
    change HasDerivAt (schwarzschildEquatorialRadialMomentum M X)
      ((A * F - deriv X.radius s * D) / F ^ 2) s at h
    rwa [hQ] at h

private theorem constantOn_Icc_of_hasDerivAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, HasDerivAt f 0 s) : ∀ s ∈ Icc a b, f s = f a :=
  constant_of_has_deriv_right_zero
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h s (mem_Icc_of_Ico hs)).hasDerivWithinAt)

/-- Proposition 14.1 with genuine cyclic conservation and the two radial
equations on the full affine segment.
Math Workspace anchor: h-5080c0921d539b0f -/
theorem schwarzschild_equatorial_radial_equations {M κ a b : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hNorm : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = κ) :
    ∀ s ∈ Icc a b,
      schwarzschildEquatorialEnergy M X s = schwarzschildEquatorialEnergy M X a ∧
      schwarzschildEquatorialAngularMomentum X s = schwarzschildEquatorialAngularMomentum X a ∧
      deriv X.radius s ^ 2 + schwarzschildEffectivePotential M κ
        (schwarzschildEquatorialAngularMomentum X a) (X.radius s) =
          schwarzschildEquatorialEnergy M X a ^ 2 ∧
      HasDerivAt (deriv X.radius)
        (-deriv (schwarzschildEffectivePotential M κ (schwarzschildEquatorialAngularMomentum X a))
          (X.radius s) / 2) s := by
  have hMomentum (s : ℝ) (hs : s ∈ Icc a b) :=
    (schwarzschild_equatorial_euler_lagrange_iff hM X (hGeodesic s hs).exterior).1
      (hGeodesic s hs).euler_lagrange
  have hE := constantOn_Icc_of_hasDerivAt_zero (fun s hs => (hMomentum s hs).1)
  have hL := constantOn_Icc_of_hasDerivAt_zero (fun s hs => (hMomentum s hs).2.1)
  intro s hs
  have hMotion := schwarzschild_equatorial_radial_motion hM X (hGeodesic s hs).exterior
    (hGeodesic s hs).radius_diff (hNorm s hs)
  have hAcc := hMotion.2.1 (hMomentum s hs).2.2
  refine ⟨hE s hs, hL s hs, ?_, ?_⟩
  · simpa only [hE s hs, hL s hs] using hMotion.1
  · simpa only [hL s hs] using hAcc

/-- On a future radial null segment the sign is constant, the radius is
affine in the parameter, and the actual ratio of coordinate derivatives is
the signed Schwarzschild coefficient at light speed one.
Math Workspace anchor: h-8bbc9f0f0231c8cc -/
theorem schwarzschild_equatorial_radial_null_affine {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hNull : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (hE : 0 < schwarzschildEquatorialEnergy M X a)
    (hAngular : schwarzschildEquatorialAngularMomentum X a = 0) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧ ∀ s ∈ Icc a b,
      X.radius s = X.radius a + sign * schwarzschildEquatorialEnergy M X a * (s - a) ∧
      HasDerivAt X.radius (sign * schwarzschildEquatorialEnergy M X a) s ∧
      deriv X.radius s / deriv X.time s = sign * schwarzschildF (2 * M) (X.radius s) := by
  let e := schwarzschildEquatorialEnergy M X a
  have hV : schwarzschildEffectivePotential M 0 (schwarzschildEquatorialAngularMomentum X a) =
      fun _ => 0 := by
    funext r
    simp [schwarzschildEffectivePotential, hAngular]
  have hEquations := schwarzschild_equatorial_radial_equations hM X hGeodesic hNull
  have hRate (s : ℝ) (hs : s ∈ Icc a b) :
      (deriv X.radius s) ^ 2 = e ^ 2 ∧ HasDerivAt (deriv X.radius) 0 s := by
    obtain ⟨_, _, hEnergy, hAcceleration⟩ := hEquations s hs
    refine ⟨?_, ?_⟩
    · simpa [hV, e] using hEnergy
    · simpa [hV] using hAcceleration
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hSign : ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧ deriv X.radius a = sign * e := by
    have hMul : (deriv X.radius a - e) * (deriv X.radius a + e) = 0 := by
      nlinarith only [(hRate a ha).1]
    rcases mul_eq_zero.mp hMul with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; linarith⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; linarith⟩
  obtain ⟨sign, hSign, hInit⟩ := hSign
  have hVel (s : ℝ) (hs : s ∈ Icc a b) : deriv X.radius s = sign * e :=
    (constantOn_Icc_of_hasDerivAt_zero (fun u hu => (hRate u hu).2) s hs).trans hInit
  have hRad (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt X.radius (sign * e) s := by
    rw [← hVel s hs]
    exact (hGeodesic s hs).radius_diff.hasDerivAt
  have hAffineDeriv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun u => X.radius u - sign * e * (u - a)) 0 s := by
    have h := (hRad s hs).sub (((hasDerivAt_id s).sub_const a).const_mul (sign * e))
    simpa using h
  refine ⟨sign, hSign, ?_⟩
  intro s hs
  refine ⟨?_, hRad s hs, ?_⟩
  · have h := constantOn_Icc_of_hasDerivAt_zero hAffineDeriv s hs
    change X.radius s - sign * e * (s - a) = X.radius a - sign * e * (a - a) at h
    linarith
  · let F := schwarzschildF (2 * M) (X.radius s)
    have hF : 0 < F := schwarzschild_equatorial_F_pos hM (hGeodesic s hs).exterior
    have hTime : F * deriv X.time s = e := (hEquations s hs).1
    have hT : 0 < deriv X.time s := by
      rw [mul_comm] at hTime
      rw [show deriv X.time s = e / F from (eq_div_iff hF.ne').2 hTime]
      exact div_pos hE hF
    change deriv X.radius s / deriv X.time s = sign * F
    rw [hVel s hs]
    apply (div_eq_iff hT.ne').2
    rw [mul_assoc, hTime]

end

end MathLibrary.MathematicalRelativity
