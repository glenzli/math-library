import MathLibrary.MathematicalRelativity.FLRWPhotonDistances

/-! Static FLRW pulse families and the antipodal focus in positive spatial curvature. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- An actual static radial route emitted at cosmic time `s` and received a cosmic time
`gap` later. Its past-directed affine parameter begins at the observer.
Math Workspace anchor: h-efdedb819d60404d -/
noncomputable def flrwStaticPulse (a₀ gap s u : ℝ) : ℝ × ℝ :=
  (s + gap - u, u/a₀)

private theorem static_pulse_derivative (a₀ gap s u : ℝ) :
    HasDerivAt (flrwStaticPulse a₀ gap s) (-1, 1/a₀) u := by
  have h : HasDerivAt (id : ℝ → ℝ) 1 u := hasDerivAt_id _
  exact (h.const_sub (s+gap)).prodMk (h.div_const a₀)

/-- A constant positive scale makes every member of the static pulse family a true
past-directed radial affine null geodesic.
Math Workspace anchor: h-efdedb819d60404d -/
theorem flrw_static_pulse_affine {a₀ : ℝ} (ha : 0 < a₀) (gap s : ℝ) :
    IsFLRWPastRadialNullOn (fun _ => a₀) (flrwStaticPulse a₀ gap s) univ := by
  intro u _
  have hd := static_pulse_derivative a₀ gap s u
  have hdall : deriv (flrwStaticPulse a₀ gap s) = fun _ => ((-1 : ℝ), 1/a₀) :=
    funext (fun q => (static_pulse_derivative a₀ gap s q).deriv)
  have hs : ∀ t : ℝ, deriv (fun _ : ℝ => a₀) t = 0 := fun t => (hasDerivAt_const t a₀).deriv
  refine ⟨hd.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hdall]
    simpa [flrwRadialConnection, hs] using hasDerivAt_const u ((-1 : ℝ), 1/a₀)
  · rw [hd.deriv]
    simp only [flrwRadialPairing, mul_neg, mul_one, neg_neg]
    field_simp [ha.ne']
    ring
  · rw [hd.deriv]
    norm_num
  · rw [hd.deriv]
    exact one_div_pos.mpr ha

/-- Static redshift and both operational distances for the actual shifted pulse family.
Math Workspace anchor: h-efdedb819d60404d -/
theorem flrw_static_pulse_distances {a₀ gap s energy interval : ℝ}
    (ha : 0 < a₀) (hg : 0 < gap) (K : FLRWCurvatureSign)
    (hBranch : K = .positive → gap/a₀ < Real.pi)
    {sky : OpticalScreenMatrix} (hSky : sky.det ≠ 0) (hE : 0 < energy) (hInt : 0 < interval) :
    let γ := flrwStaticPulse a₀ gap s
    let r := a₀ * flrwSpatialRadius K (gap/a₀)
    flrwRadialRedshift γ gap 0 = 0 ∧ (γ gap).2 = gap/a₀ ∧
      flrwAngularDiameterDistance r sky = r ∧ flrwLuminosityDistance r energy interval 1 1 = r := by
  let γ := flrwStaticPulse a₀ gap s
  let receive : ℝ → ℝ := fun q => q+gap
  have hγ : IsFLRWPastRadialNullOn (fun _ => a₀) γ (Icc 0 gap) :=
    fun u _ => flrw_static_pulse_affine ha gap s u (mem_univ _)
  have hReceiveDer : HasDerivAt receive 1 (γ gap).1 := (hasDerivAt_id _).add_const gap
  have hFamily : ∀ᶠ u in 𝓝 (γ gap).1,
      ∃ (β : ℝ → ℝ × ℝ) (v w : ℝ), v < w ∧
        IsFLRWPastRadialNullOn (fun _ => a₀) β (Icc v w) ∧
        MapsTo (fun q => (β q).1) (Icc v w) univ ∧
          (β w).1 = u ∧ (β v).1 = receive u ∧ (β w).2 = (γ gap).2 ∧ (β v).2 = 0 := by
    apply Eventually.of_forall
    intro u
    refine ⟨flrwStaticPulse a₀ gap u, 0, gap, hg,
      (fun v _ => flrw_static_pulse_affine ha gap u v (mem_univ _)),
      fun _ _ => mem_univ _, ?_, ?_, rfl, ?_⟩
    · simp [flrwStaticPulse]
    · simp [flrwStaticPulse, receive]
    · simp [flrwStaticPulse]
  have hh := flrw_radial_distance_duality (a := fun _ => a₀) (γ := γ) (receive := receive)
    (D := univ) (obs := 0) (em := gap) (K := K) (energy := energy) (interval := interval) (sky := sky)
    isOpen_univ ordConnected_univ hg hγ (fun _ _ => mem_univ _)
    (fun _ _ => ha) (fun _ _ => differentiableAt_const _)
    (by simp [γ, flrwStaticPulse]) hBranch (by simp [γ, flrwStaticPulse, receive])
    hReceiveDer.differentiableAt hFamily hE hInt hSky
  obtain ⟨_, hArrival, hEnergy, hDA, _, hDL, _⟩ := hh
  have hRed : flrwRadialRedshift γ gap 0 = 0 := by
    have h := hArrival.deriv.symm.trans hReceiveDer.deriv
    linarith
  rw [hRed, add_zero, inv_one] at hEnergy
  rw [hRed, add_zero, hEnergy, hReceiveDer.deriv, one_mul] at hDL
  exact ⟨hRed, rfl, hDA, hDL⟩

/-- Substitution of the actual flat and spherical spatial profiles in the static distances.
Math Workspace anchor: h-efdedb819d60404d -/
theorem flrw_static_flat_and_spherical {a₀ gap s energy interval : ℝ}
    (ha : 0 < a₀) (hg : 0 < gap) {sky : OpticalScreenMatrix} (hSky : sky.det ≠ 0)
    (hE : 0 < energy) (hInt : 0 < interval) :
    let γ := flrwStaticPulse a₀ gap s
    let sphericalRadius := a₀ * Real.sin (gap/a₀)
    flrwRadialRedshift γ gap 0 = 0 ∧ (γ gap).2 = gap/a₀ ∧
      flrwAngularDiameterDistance gap sky = gap ∧
      flrwLuminosityDistance gap energy interval 1 1 = gap ∧
      (gap/a₀ < Real.pi →
        flrwAngularDiameterDistance sphericalRadius sky = sphericalRadius ∧
        flrwLuminosityDistance sphericalRadius energy interval 1 1 = sphericalRadius) := by
  have hFlat := flrw_static_pulse_distances (s := s) ha hg .zero (by intro h; cases h) hSky hE hInt
  rw [(flrw_spatial_profiles _).2.1, mul_div_cancel₀ gap ha.ne'] at hFlat
  refine ⟨hFlat.1, hFlat.2.1, hFlat.2.2.1, hFlat.2.2.2, ?_⟩
  intro hPi
  have hSphere := flrw_static_pulse_distances (s := s) ha hg .positive (fun _ => hPi) hSky hE hInt
  rw [(flrw_spatial_profiles _).1] at hSphere
  exact hSphere.2.2

/-- The comoving three-sphere point reached a radial distance `χ` along a unit sky direction.
Math Workspace anchor: h-efdedb819d60404d -/
noncomputable def flrwSphericalRayPoint (dir : Fin 3 → ℝ) (χ : ℝ) : ℝ × (Fin 3 → ℝ) :=
  (Real.cos χ, fun i => Real.sin χ * dir i)

/-- The parametrized radial coordinates lie on the unit three-sphere for every unit direction.
Math Workspace anchor: h-efdedb819d60404d -/
theorem flrw_spherical_ray_unit {dir : Fin 3 → ℝ} (hDir : ∑ i, dir i ^ 2 = 1) (χ : ℝ) :
    (flrwSphericalRayPoint dir χ).1^2 + ∑ i, (flrwSphericalRayPoint dir χ).2 i ^ 2 = 1 := by
  simp only [flrwSphericalRayPoint, mul_pow, ← Finset.mul_sum, hDir, mul_one]
  exact Real.cos_sq_add_sin_sq χ

/-- Every direction meets the same antipodal point; the true angular wavefront has zero area.
Math Workspace anchor: h-efdedb819d60404d -/
theorem flrw_static_positive_antipode (a₀ : ℝ) :
    (∀ dir, flrwSphericalRayPoint dir Real.pi = (-1, 0)) ∧
      flrwSphericalWavefrontArea (a₀ * flrwSpatialRadius .positive Real.pi) = 0 := by
  constructor
  · intro dir
    ext
    · simp [flrwSphericalRayPoint]
    · simp [flrwSphericalRayPoint]
  · rw [(flrw_spatial_profiles _).1]
    simp [flrwSphericalWavefrontArea]

end MathLibrary.MathematicalRelativity
