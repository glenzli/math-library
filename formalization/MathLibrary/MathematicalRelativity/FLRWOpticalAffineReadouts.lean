import MathLibrary.MathematicalRelativity.FLRWOpticalEvolution
import MathLibrary.MathematicalRelativity.FLRWArrivalAndFlux

/-! Observer-side right derivatives and invariant FLRW distances under an affine change. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

private theorem flrw_radius_nonneg_on_past_branch {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {u : ℝ}
    {K : FLRWCurvatureSign} (ha : 0 < a (γ u).1) (hχ : 0 ≤ (γ u).2)
    (hBranch : K = .positive → (γ u).2 < Real.pi) : 0 ≤ flrwBeamRadius a γ K u := by
  refine mul_nonneg ha.le ?_
  rcases hχ.eq_or_lt with hz | hp
  · rw [← hz]
    cases K <;> norm_num [flrwSpatialRadius, flrwCurvatureValue, opticalCurvatureSine]
  · exact (flrw_spatial_radius_pos hp hBranch).le

private theorem flrw_angle_distance_on_nonneg_radius {r : ℝ} {sky : OpticalScreenMatrix}
    (hr : 0 ≤ r) (hsky : sky.det ≠ 0) : flrwAngularDiameterDistance r sky = r := by
  have hd := (Real.sqrt_pos.mpr (abs_pos.mpr hsky)).ne'
  rw [flrwAngularDiameterDistance, flrw_angular_area_density_scale, mul_div_cancel_right₀ _ hd, Real.sqrt_sq hr]

/-- The actual angular-diameter distance on the physical past branch has the indicated right
derivative at the observer's vertex, without normalizing the affine frequency.
Math Workspace anchor: h-c137f5e44379d399 -/
theorem flrw_angular_diameter_vertex_right_derivative {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {I : Set ℝ} {obs : ℝ} {sky : OpticalScreenMatrix} (K : FLRWCurvatureSign)
    (hγ : IsFLRWPastRadialNullOn a γ I) (ho : obs ∈ I)
    (ha : 0 < a (γ obs).1) (haD : DifferentiableAt ℝ a (γ obs).1) (hχ : (γ obs).2 = 0)
    (hSky : sky.det ≠ 0) (hPast : ∀ᶠ u in 𝓝[Ici obs] obs,
      0 < a (γ u).1 ∧ 0 ≤ (γ u).2 ∧ (K = .positive → (γ u).2 < Real.pi)) :
    HasDerivWithinAt (fun u => flrwAngularDiameterDistance (flrwBeamRadius a γ K u) sky)
      (flrwRadialFrequency γ obs) (Ici obs) obs := by
  have hd := (flrw_beam_radius_vertex K hγ ho ha haD hχ).hasDerivWithinAt (s := Ici obs)
  apply hd.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr (le_refl obs))
  filter_upwards [hPast] with u hu
  exact flrw_angle_distance_on_nonneg_radius (flrw_radius_nonneg_on_past_branch hu.1 hu.2.1 hu.2.2) hSky

private theorem flrw_affine_readout_point (γ : ℝ → ℝ × ℝ) {c : ℝ} (hc : c ≠ 0) (b u : ℝ) :
    flrwAffineRadialReadout γ c b (c*u+b) = γ u := by
  unfold flrwAffineRadialReadout
  congr 1
  field_simp
  ring

/-- On the same physical past branch, changing the affine scale divides the actual right
derivative of angular distance by the same positive scale.
Math Workspace anchor: h-c137f5e44379d399 -/
theorem flrw_affine_angular_diameter_vertex {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {I : Set ℝ} {obs c : ℝ} {sky : OpticalScreenMatrix} (K : FLRWCurvatureSign)
    (hc : 0 < c) (b : ℝ) (hγ : IsFLRWPastRadialNullOn a γ I) (ho : obs ∈ I)
    (ha : 0 < a (γ obs).1) (haD : DifferentiableAt ℝ a (γ obs).1) (hχ : (γ obs).2 = 0)
    (hSky : sky.det ≠ 0) (hPast : ∀ᶠ u in 𝓝[Ici obs] obs,
      0 < a (γ u).1 ∧ 0 ≤ (γ u).2 ∧ (K = .positive → (γ u).2 < Real.pi)) :
    HasDerivWithinAt (fun u => flrwAngularDiameterDistance
      (flrwBeamRadius a (flrwAffineRadialReadout γ c b) K u) sky)
      (flrwRadialFrequency γ obs / c) (Ici (c*obs+b)) (c*obs+b) := by
  let s := c*obs+b
  let f : ℝ → ℝ := fun u => (u-b)/c
  have hf0 : f s = obs := by
    dsimp [f, s]
    field_simp [hc.ne']
    ring
  have hId : HasDerivAt (id : ℝ → ℝ) 1 s := hasDerivAt_id _
  have hf : HasDerivAt f c⁻¹ s := by simpa only [one_div] using (hId.sub_const b).div_const c
  have hWithin : Tendsto f (𝓝[Ici s] s) (𝓝[Ici obs] obs) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hf0]
      exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      change obs ≤ (v-b)/c
      exact (le_div_iff₀ hc).mpr (by
        change c*obs+b ≤ v at hv
        linarith)
  let D := flrwBeamRadius a (flrwAffineRadialReadout γ c b) K
  have hD : HasDerivAt (flrwBeamRadius a γ K) (flrwRadialFrequency γ obs) (f s) := by
    rw [hf0]
    exact flrw_beam_radius_vertex K hγ ho ha haD hχ
  have hd : HasDerivAt D (flrwRadialFrequency γ obs / c) s := by
    simpa only [D, div_eq_mul_inv] using hD.comp s hf
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr (le_refl s))
  filter_upwards [hWithin.eventually hPast] with u hu
  exact flrw_angle_distance_on_nonneg_radius
    (flrw_radius_nonneg_on_past_branch hu.1 hu.2.1 hu.2.2) hSky

/-- The unchanged physical emission and reception events have the same redshift and both
distance readouts after a positive affine change and coordinate relabeling.
Math Workspace anchor: h-c137f5e44379d399 -/
theorem flrw_affine_physical_distances {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {c : ℝ}
    (hc : 0 < c) (b em obs : ℝ) (K : FLRWCurvatureSign) (sky : OpticalScreenMatrix) (energy interval : ℝ)
    (hEm : DifferentiableAt ℝ γ em) (hObs : DifferentiableAt ℝ γ obs)
    (hω : flrwRadialFrequency γ obs ≠ 0) :
    let β := flrwAffineRadialReadout γ c b
    let βem := c*em+b
    let βobs := c*obs+b
    let η := 1 + flrwRadialRedshift γ em obs
    let η' := 1 + flrwRadialRedshift β βem βobs
    let r := a (γ obs).1 * flrwSpatialRadius K (γ em).2
    let r' := a (β βobs).1 * flrwSpatialRadius K (β βem).2
    η' = η ∧
    flrwAngularDiameterDistance (flrwBeamRadius a β K βem) sky =
      flrwAngularDiameterDistance (flrwBeamRadius a γ K em) sky ∧
    flrwLuminosityDistance r' energy interval η'⁻¹ η' = flrwLuminosityDistance r energy interval η⁻¹ η := by
  dsimp only
  have hRed := flrw_affine_redshift hc b em obs hEm hObs hω
  rw [hRed, flrw_affine_readout_point γ hc.ne' b obs, flrw_affine_readout_point γ hc.ne' b em]
  simp [flrwBeamRadius, flrw_affine_readout_point γ hc.ne' b em]

end MathLibrary.MathematicalRelativity
