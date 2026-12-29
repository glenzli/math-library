import MathLibrary.MathematicalRelativity.ThinLensMassSheet
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Projection of the static three-dimensional Poisson equation onto the angular screen. -/

open Filter InnerProductSpace MeasureTheory
open scoped Gradient Interval RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

/-- The Euclidean Laplacian of a transverse function, as the trace of its actual Hessian.
Math Workspace anchor: h-d67bd546a63247e5 -/
noncomputable def thinLensTransverseLaplacian (ψ : ThinLensScreen → ℝ) (x : ThinLensScreen) : ℝ :=
  LinearMap.trace ℝ ThinLensScreen (fderiv ℝ (∇ ψ) x).toLinearMap

/-- The Euclidean spatial Laplacian split into the two transverse and one axial dimensions.
Math Workspace anchor: h-d67bd546a63247e5 -/
noncomputable def thinLensSpatialLaplacian (Φ : ThinLensScreen → ℝ → ℝ)
    (ξ : ThinLensScreen) (z : ℝ) : ℝ :=
  thinLensTransverseLaplacian (fun p => Φ p z) ξ + deriv (deriv (Φ ξ)) z

/-- The physical surface density is the actual axial integral of the volume density.
Math Workspace anchor: h-d67bd546a63247e5 -/
noncomputable def thinLensProjectedDensity (ρ : ThinLensScreen → ℝ → ℝ) (ξ : ThinLensScreen) : ℝ :=
  ∫ z, ρ ξ z

/-- The physical critical density at the given static lens and source distances.
Math Workspace anchor: h-d67bd546a63247e5 -/
noncomputable def thinLensCriticalDensity (G c Dd Ds : ℝ) : ℝ :=
  c^2*Ds/(4*Real.pi*G*Dd*(Ds-Dd))

/-- The physical convergence reads the projected density at the actual transverse intercept.
Math Workspace anchor: h-d67bd546a63247e5 -/
noncomputable def thinLensDensityConvergence (G c Dd Ds : ℝ)
    (ρ : ThinLensScreen → ℝ → ℝ) (θ : ThinLensScreen) : ℝ :=
  thinLensProjectedDensity ρ (Dd • θ)/thinLensCriticalDensity G c Dd Ds

/-- The actual projected potential from the static physical Fermat function, with the
normalization before taking any angular derivatives.
Math Workspace anchor: h-d67bd546a63247e5 -/
noncomputable def thinLensProjectedAngularPotential (c Dd Ds : ℝ)
    (Φ : ThinLensScreen → ℝ → ℝ) (reference θ : ThinLensScreen) : ℝ :=
  (2*(Ds-Dd)/(c^2*Dd*Ds))*thinLensRelativePotential Φ reference (Dd • θ)

/-- The physical Fermat function already used for the lens Jacobian uses this same
projected angular potential.
Math Workspace anchor: h-d67bd546a63247e5 -/
theorem thin_lens_projected_fermat (c Dd Ds : ℝ) (Φ : ThinLensScreen → ℝ → ℝ)
    (reference β : ThinLensScreen) :
    thinLensAngularFermat (thinLensProjectedAngularPotential c Dd Ds Φ reference) β =
      fun θ => thinLensFermatPotential c Dd Ds Φ reference θ β :=
  thin_lens_angular_fermat_from_relative_potential c Dd Ds Φ reference β

private theorem thin_lens_scale_gradient {F : ThinLensScreen → ℝ} {x : ThinLensScreen}
    {k d : ℝ} (h : DifferentiableAt ℝ F (d • x)) :
    HasGradientAt (fun y : ThinLensScreen => k*F (d • y)) ((k*d) • ∇ F (d • x)) x := by
  have hScale : HasFDerivAt (fun y : ThinLensScreen => d • y)
      (d • ContinuousLinearMap.id ℝ ThinLensScreen) x := (hasFDerivAt_id x).const_smul d
  have hComp := (h.hasGradientAt.hasFDerivAt.comp x hScale).const_mul k
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hComp using 1
  ext1 v
  simp [toDual_apply_apply]
  ring

/-- The actual Hessian trace picks up two powers of the transverse length-to-angle
scale when the relative potential is evaluated at the image intercept.
Math Workspace anchor: h-d67bd546a63247e5 -/
theorem thin_lens_scaled_laplacian {F : ThinLensScreen → ℝ} {x : ThinLensScreen}
    {k d : ℝ} {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hNear : ∀ᶠ p in 𝓝 (d • x), DifferentiableAt ℝ F p)
    (hH : HasFDerivAt (∇ F) H (d • x)) :
    thinLensTransverseLaplacian (fun y => k*F (d • y)) x =
      k*d^2 * LinearMap.trace ℝ ThinLensScreen H.toLinearMap := by
  have hScale : HasFDerivAt (fun y : ThinLensScreen => d • y)
      (d • ContinuousLinearMap.id ℝ ThinLensScreen) x := (hasFDerivAt_id x).const_smul d
  have hc := (hH.comp x hScale).const_smul (k*d)
  have hComp := hc.congr_of_eventuallyEq
    ((hScale.continuousAt.eventually hNear).mono fun _ h => (thin_lens_scale_gradient (k := k) h).gradient)
  have hMap : (k*d) • H.comp (d • ContinuousLinearMap.id ℝ ThinLensScreen) = (k*d^2) • H := by
    ext1 v
    simp [smul_smul, pow_two, mul_assoc]
  unfold thinLensTransverseLaplacian
  rw [hComp.fderiv, hMap]
  change LinearMap.trace ℝ ThinLensScreen ((k*d^2) • H.toLinearMap) = _
  rw [map_smul]
  rfl

/-- The integral of the actual axial second derivative is the difference of the endpoint
limits of the first derivative. Both endpoints in the static model have limit zero.
Math Workspace anchor: h-d67bd546a63247e5 -/
theorem thin_lens_axial_boundary_cancels {f : ℝ → ℝ}
    (hd : ∀ z, DifferentiableAt ℝ (deriv f) z)
    (hI : Integrable (deriv (deriv f))) (hTop : Tendsto (deriv f) atTop (𝓝 0))
    (hBot : Tendsto (deriv f) atBot (𝓝 0)) :
    (∫ z, deriv (deriv f) z) = 0 := by
  have hIntegral := intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  have hLimit : Tendsto (fun R : ℝ => deriv f R - deriv f (-R)) atTop (𝓝 0) := by
    simpa only [sub_zero] using hTop.sub (hBot.comp tendsto_neg_atTop_atBot)
  have hEquate : Tendsto (fun R : ℝ => ∫ z in -R..R, deriv (deriv f) z) atTop (𝓝 0) := by
    apply hLimit.congr'
    filter_upwards with R
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => (hd z).hasDerivAt) (hI.intervalIntegrable)).symm
  exact tendsto_nhds_unique hIntegral hEquate

/-- The actual projected Poisson identity. The differentiation-under-the-integral
hypothesis concerns the physical transverse Hessian trace, before angular rescaling.
Math Workspace anchor: h-d67bd546a63247e5 -/
theorem thin_lens_projected_poisson {G c Dd Ds : ℝ} (hG : 0 < G) (hc : 0 < c)
    (hd : 0 < Dd) (hds : Dd < Ds) (Φ ρ : ThinLensScreen → ℝ → ℝ)
    (reference θ : ThinLensScreen)
    (hPoisson : ∀ z, thinLensSpatialLaplacian Φ (Dd • θ) z = 4*Real.pi*G*ρ (Dd • θ) z)
    (hρ : Integrable (ρ (Dd • θ)))
    (hTransverse : Integrable (fun z => thinLensTransverseLaplacian (fun p => Φ p z) (Dd • θ)))
    (hAxial : ∀ z, DifferentiableAt ℝ (deriv (Φ (Dd • θ))) z)
    (hTop : Tendsto (deriv (Φ (Dd • θ))) atTop (𝓝 0))
    (hBot : Tendsto (deriv (Φ (Dd • θ))) atBot (𝓝 0))
    {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hNear : ∀ᶠ p in 𝓝 (Dd • θ), DifferentiableAt ℝ (thinLensRelativePotential Φ reference) p)
    (hH : HasFDerivAt (∇ (thinLensRelativePotential Φ reference)) H (Dd • θ))
    (hExchange : LinearMap.trace ℝ ThinLensScreen H.toLinearMap =
      ∫ z, thinLensTransverseLaplacian (fun p => Φ p z) (Dd • θ)) :
    let ψ := thinLensProjectedAngularPotential c Dd Ds Φ reference
    thinLensTransverseLaplacian ψ θ = (2*(Ds-Dd)*Dd/(c^2*Ds)) *
      (∫ z, 4*Real.pi*G*ρ (Dd • θ) z - deriv (deriv (Φ (Dd • θ))) z) ∧
    thinLensTransverseLaplacian ψ θ = 2*thinLensDensityConvergence G c Dd Ds ρ θ := by
  let ξ := Dd • θ
  let D : ℝ → ℝ := fun z => thinLensTransverseLaplacian (fun p => Φ p z) ξ
  let A : ℝ → ℝ := deriv (deriv (Φ ξ))
  let C := 4*Real.pi*G
  have hDensity : Integrable (fun z => C*ρ ξ z) := hρ.const_mul C
  have hSum (z : ℝ) : D z+A z = C*ρ ξ z := hPoisson z
  have hDiff : A = fun z => C*ρ ξ z-D z := by
    funext z
    linarith only [hSum z]
  have hIA : Integrable A := by rw [hDiff]; exact hDensity.sub hTransverse
  have hZero : (∫ z, A z) = 0 := thin_lens_axial_boundary_cancels hAxial hIA hTop hBot
  have hTrans : D = fun z => C*ρ ξ z-A z := by
    funext z
    linarith only [hSum z]
  have hCoeff : (2*(Ds-Dd)/(c^2*Dd*Ds))*Dd^2 = 2*(Ds-Dd)*Dd/(c^2*Ds) := by
    field_simp [hc.ne', hd.ne', (hd.trans hds).ne']
  have hLap : thinLensTransverseLaplacian (thinLensProjectedAngularPotential c Dd Ds Φ reference) θ =
      (2*(Ds-Dd)*Dd/(c^2*Ds)) * ∫ z, C*ρ ξ z-A z := by
    unfold thinLensProjectedAngularPotential
    rw [thin_lens_scaled_laplacian hNear hH, hCoeff, hExchange, ← hTrans]
  refine ⟨hLap, ?_⟩
  rw [hLap, integral_sub hDensity hIA, hZero, sub_zero, integral_const_mul]
  unfold thinLensDensityConvergence thinLensCriticalDensity thinLensProjectedDensity
  dsimp only [ξ, C]
  field_simp [hc.ne', hG.ne', hd.ne', (hd.trans hds).ne', (sub_pos.mpr hds).ne', Real.pi_ne_zero]

/-- Adding a linear harmonic term leaves the projected Laplacian unchanged, so convergence
alone cannot fix the local potential.
Math Workspace anchor: h-d67bd546a63247e5 -/
theorem thin_lens_linear_harmonic_ambiguity {F : ThinLensScreen → ℝ} {x : ThinLensScreen}
    {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hNear : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ F p)
    (hH : HasFDerivAt (∇ F) H x) (L : ThinLensScreen →L[ℝ] ℝ) :
    thinLensTransverseLaplacian (fun p => F p+L p) x = thinLensTransverseLaplacian F x := by
  let g := (toDual ℝ ThinLensScreen).symm L
  have hBase (p : ThinLensScreen) : HasGradientAt L g p :=
    hasFDerivAt_iff_hasGradientAt.mp L.hasFDerivAt
  have hAdd (p : ThinLensScreen) (h : DifferentiableAt ℝ F p) :
      HasGradientAt (fun z => F z+L z) (∇ F p+g) p := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact h.hasGradientAt.hasFDerivAt.add (hBase p).hasFDerivAt
  have hNew := (hH.add_const g).congr_of_eventuallyEq (hNear.mono fun p hp => (hAdd p hp).gradient)
  unfold thinLensTransverseLaplacian
  rw [hNew.fderiv, hH.fderiv]

end MathLibrary.MathematicalRelativity
