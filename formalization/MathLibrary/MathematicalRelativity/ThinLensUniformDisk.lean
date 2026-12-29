import MathLibrary.MathematicalRelativity.ThinLensRadialPoisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual normalized finite disk and its local mass-sheet effect. -/

open Filter MeasureTheory Set
open scoped Gradient Interval Topology

namespace MathLibrary.MathematicalRelativity

/-- The uniform surface convergence on a disk, extended by zero off the disk.
Math Workspace anchor: h-95efd8b85b773c78 -/
noncomputable def thinLensDiskConvergence (K R r : ℝ) : ℝ := if r ≤ R then K else 0

/-- Computing the actual enclosed-mass integral gives a quadratic interior and a constant exterior.
Math Workspace anchor: h-95efd8b85b773c78 -/
theorem thin_lens_disk_enclosed_mass (K : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    thinLensEnclosedMass (thinLensDiskConvergence K R) r =
      if r ≤ R then K*r^2 else K*R^2 := by
  let f : ℝ → ℝ := fun t => thinLensDiskConvergence K R t*t
  have inside (b : ℝ) (hb : 0 ≤ b) (hbR : b ≤ R) :
      (∫ t in 0..b, f t) = K*(b^2/2) := by
    calc
      _ = ∫ t in 0..b, K*t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        intro t ht
        simp [f, thinLensDiskConvergence, ht.2.trans hbR]
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; simp
  by_cases h : r ≤ R
  · unfold thinLensEnclosedMass
    rw [if_pos h]
    change 2*(∫ t in 0..r, f t) = _
    rw [inside _ hr h]
    ring
  · have hRr := (lt_of_not_ge h).le
    have hi₁ : IntervalIntegrable f volume 0 R := by
      have hbase : IntervalIntegrable (fun t : ℝ => K*t) volume 0 R :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 R
      refine hbase.congr ?_
      rw [uIoc_of_le hR.le]
      intro t ht
      simp [f, thinLensDiskConvergence, ht.2]
    have hout : EqOn (fun _ : ℝ => (0 : ℝ)) f (Ι R r) := by
      rw [uIoc_of_le hRr]
      intro t ht
      simp [f, thinLensDiskConvergence, not_le.mpr ht.1]
    have hzeroInt : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume R r :=
      intervalIntegrable_const
    have hi₂ : IntervalIntegrable f volume R r := hzeroInt.congr hout
    have hzero : (∫ t in R..r, f t) = 0 := by
      rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall hout), intervalIntegral.integral_const]
      simp
    unfold thinLensEnclosedMass
    rw [if_neg h]
    change 2*(∫ t in 0..r, f t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, inside _ hR.le le_rfl, hzero]
    ring

/-- The radial potential of the disk, normalized to be zero at the rim.
Math Workspace anchor: h-51ddbf758757b653 -/
noncomputable def thinLensDiskPotential (K R r : ℝ) : ℝ :=
  if r ≤ R then K*(r^2-R^2)/2 else K*R^2*Real.log (r/R)

/-- The actual radial lens deflection computed from the enclosed disk mass.
Math Workspace anchor: h-95efd8b85b773c78 -/
noncomputable def thinLensDiskDeflection (K R r : ℝ) : ℝ :=
  if r ≤ R then K*r else K*R^2/r

/-- The true profile derivative exists even at the rim where the surface density jumps.
Math Workspace anchor: h-51ddbf758757b653 -/
theorem thin_lens_disk_radial_derivative (K : ℝ) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    HasDerivAt (thinLensDiskPotential K R) (thinLensDiskDeflection K R r) r := by
  have hInner (t : ℝ) :
      HasDerivAt (fun q : ℝ => K*(q^2-R^2)/2) (K*t) t := by
    have hd := ((((hasDerivAt_id t).pow 2).sub_const (R^2)).const_mul K).div_const 2
    convert hd using 1
    norm_num
    ring
  have hOuter {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun q : ℝ => K*R^2*Real.log (q/R)) (K*R^2/t) t := by
    have hd := (((hasDerivAt_id t).div_const R).log (div_ne_zero ht.ne' hR.ne')).const_mul (K*R^2)
    convert hd using 1
    simp only [id_eq]
    field_simp [ht.ne', hR.ne']
  rcases lt_trichotomy r R with h | heq | h
  · unfold thinLensDiskDeflection
    rw [if_pos h.le]
    apply (hInner r).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with q hq
    exact if_pos hq.le
  · subst r
    rw [thinLensDiskDeflection, if_pos le_rfl]
    have hi : HasDerivWithinAt (thinLensDiskPotential K R) (K*R) (Iic R) R :=
      (hInner R).hasDerivWithinAt.congr_of_mem (fun q hq => if_pos hq) (by simp : R ∈ Iic R)
    have hConst : K*R^2/R = K*R := by field_simp [hR.ne']
    have hOuterAt := hOuter hR
    rw [hConst] at hOuterAt
    have ho : HasDerivWithinAt (thinLensDiskPotential K R) (K*R) (Ici R) R := by
      apply hOuterAt.hasDerivWithinAt.congr_of_mem _ (by simp : R ∈ Ici R)
      intro q hq
      rcases eq_or_lt_of_le (mem_Ici.mp hq) with heq | ht
      · subst q
        simp [thinLensDiskPotential, div_self hR.ne']
      · exact if_neg ht.not_ge
    have hBoth := hi.union ho
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hBoth
  · unfold thinLensDiskDeflection
    rw [if_neg h.not_ge]
    apply (hOuter (hR.trans h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with q hq
    exact if_neg hq.not_ge

/-- The deflection coincides with the actual normalized enclosed mass divided by radius.
Math Workspace anchor: h-95efd8b85b773c78 -/
theorem thin_lens_disk_deflection_mass (K : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    thinLensDiskDeflection K R r = thinLensEnclosedMass (thinLensDiskConvergence K R) r/r := by
  rw [thin_lens_disk_enclosed_mass K hR hr.le]
  unfold thinLensDiskDeflection
  by_cases h : r ≤ R
  · rw [if_pos h, if_pos h]
    field_simp [hr.ne']
  · rw [if_neg h, if_neg h]

/-- Both the normalized potential and its actual radial derivative are continuous at the
rim, where their respective values are zero and KR.
Math Workspace anchor: h-51ddbf758757b653 -/
theorem thin_lens_disk_rim (K : ℝ) {R : ℝ} (hR : 0 < R) :
    thinLensDiskPotential K R R = 0 ∧ deriv (thinLensDiskPotential K R) R = K*R ∧
      ContinuousAt (thinLensDiskPotential K R) R ∧ ContinuousAt (deriv (thinLensDiskPotential K R)) R := by
  have hDeriv : deriv (thinLensDiskPotential K R) = thinLensDiskDeflection K R :=
    funext fun t => (thin_lens_disk_radial_derivative K hR t).deriv
  have hK : Continuous (fun t : ℝ => K*t) := continuous_const.mul continuous_id
  have hi : ContinuousWithinAt (thinLensDiskDeflection K R) (Iic R) R :=
    hK.continuousAt.continuousWithinAt.congr_of_mem (fun q hq => if_pos hq) (by simp : R ∈ Iic R)
  have hOuter : ContinuousAt (fun t : ℝ => K*R^2/t) R :=
    continuousAt_const.div continuousAt_id hR.ne'
  have ho : ContinuousWithinAt (thinLensDiskDeflection K R) (Ici R) R := by
    apply hOuter.continuousWithinAt.congr_of_mem _ (by simp : R ∈ Ici R)
    intro q hq
    rcases eq_or_lt_of_le (mem_Ici.mp hq) with heq | ht
    · subst q
      rw [thinLensDiskDeflection, if_pos le_rfl]
      field_simp [hR.ne']
    · exact if_neg ht.not_ge
  have hC : ContinuousAt (thinLensDiskDeflection K R) R := by
    have hBoth := hi.union ho
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hBoth
  exact ⟨by simp [thinLensDiskPotential], by rw [hDeriv]; simp [thinLensDiskDeflection],
    (thin_lens_disk_radial_derivative K hR R).continuousAt, by rw [hDeriv]; exact hC⟩

/-- Away from a nonzero disk the exterior deflection cannot be that of the globally
uniform sheet of the same convergence.
Math Workspace anchor: h-95efd8b85b773c78 -/
theorem thin_lens_disk_exterior_not_uniform {K R r : ℝ} (hK : K ≠ 0) (hR : 0 < R)
    (hr : R < r) :
    thinLensDiskDeflection K R r ≠ K*r := by
  intro h
  unfold thinLensDiskDeflection at h
  rw [if_neg hr.not_ge] at h
  have hr0 := hR.trans hr
  field_simp [hr0.ne', hK] at h
  have hs := (sq_lt_sq₀ hR.le hr0.le).mpr hr
  nlinarith only [hs, h]

/-- Adding the physical finite disk replacing the infinite formal sheet.
Math Workspace anchor: h-95efd8b85b773c78 -/
noncomputable def thinLensDiskAdjusted (factor R : ℝ) (ψ : ThinLensScreen → ℝ)
    (θ : ThinLensScreen) : ℝ :=
  factor*ψ θ+thinLensRadialPotential (thinLensDiskPotential (1-factor) R) θ

/-- On the disk interior the exact relative potential differs from the full sheet by a
constant fixed by the normalization at the rim.
Math Workspace anchor: h-95efd8b85b773c78 -/
theorem thin_lens_disk_interior_sheet (factor R : ℝ) (ψ : ThinLensScreen → ℝ)
    {θ : ThinLensScreen} (hθ : ‖θ‖ < R) :
    thinLensDiskAdjusted factor R ψ θ =
      thinLensMassSheet factor ψ θ - (1-factor)*R^2/2 := by
  unfold thinLensDiskAdjusted thinLensRadialPotential thinLensDiskPotential thinLensMassSheet
  rw [if_pos hθ.le]
  ring

private theorem thin_lens_disk_interior_gradient {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    {R : ℝ} (hθ : ‖θ‖ < R) (hψ : DifferentiableAt ℝ ψ θ) (factor : ℝ) :
    HasGradientAt (thinLensDiskAdjusted factor R ψ) (∇ (thinLensMassSheet factor ψ) θ) θ := by
  have hg := (thin_lens_mass_sheet_gradient hψ factor).differentiableAt.hasGradientAt.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  apply (hg.sub_const ((1-factor)*R^2/2)).congr_of_eventuallyEq
  have hNear : ∀ᶠ p in 𝓝 θ, ‖p‖ < R := continuous_norm.continuousAt.eventually (gt_mem_nhds hθ)
  exact hNear.mono fun _ hp => thin_lens_disk_interior_sheet factor R ψ hp

/-- Images in the disk interior satisfy the same mass-sheet source equation and exact
stationarity relation. Local constancy of the additive change also preserves the mass-sheet
Jacobian there.
Math Workspace anchor: h-95efd8b85b773c78 -/
theorem thin_lens_disk_interior_image {factor R : ℝ} (hFactor : 0 < factor)
    {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen} (hθ : ‖θ‖ < R)
    (hNear : ∀ᶠ p in 𝓝 θ, DifferentiableAt ℝ ψ p) (β : ThinLensScreen) :
    thinLensImageToSource (thinLensDiskAdjusted factor R ψ) θ = factor • thinLensImageToSource ψ θ ∧
      (fderiv ℝ (thinLensAngularFermat (thinLensDiskAdjusted factor R ψ) (factor • β)) θ = 0 ↔
        fderiv ℝ (thinLensAngularFermat ψ β) θ = 0) ∧
      fderiv ℝ (thinLensImageToSource (thinLensDiskAdjusted factor R ψ)) θ =
        fderiv ℝ (thinLensImageToSource (thinLensMassSheet factor ψ)) θ := by
  have hψ := hNear.self_of_nhds
  have hSource (p : ThinLensScreen) (hp : ‖p‖ < R) (hpψ : DifferentiableAt ℝ ψ p) :
      thinLensImageToSource (thinLensDiskAdjusted factor R ψ) p =
        thinLensImageToSource (thinLensMassSheet factor ψ) p := by
    unfold thinLensImageToSource
    rw [(thin_lens_disk_interior_gradient hp hpψ factor).gradient]
  have hLocal : thinLensImageToSource (thinLensDiskAdjusted factor R ψ) =ᶠ[𝓝 θ]
      thinLensImageToSource (thinLensMassSheet factor ψ) := by
    have hInt : ∀ᶠ p in 𝓝 θ, ‖p‖ < R := continuous_norm.continuousAt.eventually (gt_mem_nhds hθ)
    filter_upwards [hInt, hNear] with p hp hpψ
    exact hSource p hp hpψ
  refine ⟨(hSource θ hθ hψ).trans (thin_lens_mass_sheet_source_map hψ factor), ?_, hLocal.fderiv_eq⟩
  rw [thin_lens_stationary_iff (thin_lens_disk_interior_gradient hθ hψ factor).differentiableAt,
    hSource θ hθ hψ,
    ← thin_lens_stationary_iff (thin_lens_mass_sheet_gradient hψ factor).differentiableAt]
  exact thin_lens_mass_sheet_stationary_iff hFactor hψ β

/-- The finite disk reproduces the exact Fermat difference between two interior paths
because they share the same interior reference constant.
Math Workspace anchor: h-95efd8b85b773c78 -/
theorem thin_lens_disk_interior_delay (factor R : ℝ)
    (ψ : ThinLensScreen → ℝ) (β : ThinLensScreen) {θ₁ θ₂ : ThinLensScreen}
    (h₁ : ‖θ₁‖ < R) (h₂ : ‖θ₂‖ < R) :
    thinLensFermatDifference (thinLensDiskAdjusted factor R ψ) (factor • β) θ₁ θ₂ =
      factor*thinLensFermatDifference ψ β θ₁ θ₂ := by
  rw [← thin_lens_mass_sheet_delay]
  unfold thinLensFermatDifference thinLensAngularFermat
  rw [thin_lens_disk_interior_sheet factor R ψ h₁, thin_lens_disk_interior_sheet factor R ψ h₂]
  ring

end MathLibrary.MathematicalRelativity
