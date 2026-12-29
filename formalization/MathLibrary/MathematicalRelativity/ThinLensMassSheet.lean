import MathLibrary.MathematicalRelativity.ThinLensFermatDifferential
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-! Mass-sheet transformations on the actual Euclidean angular lens plane. -/

open InnerProductSpace MeasureTheory
open scoped Gradient Pointwise RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

/-- The two-dimensional mass-sheet transform of the actual projected potential.
Math Workspace anchor: h-ec580e5aaa1247e5 -/
noncomputable def thinLensMassSheet (factor : ℝ) (ψ : ThinLensScreen → ℝ)
    (θ : ThinLensScreen) : ℝ :=
  factor*ψ θ + (1-factor)*(‖θ‖^2/2)

/-- The convergence determined by the projected potential, namely half its angular
Laplacian in the two-dimensional Euclidean model.
Math Workspace anchor: h-ec580e5aaa1247e5 -/
noncomputable def thinLensPotentialConvergence (ψ : ThinLensScreen → ℝ) (θ : ThinLensScreen) : ℝ :=
  LinearMap.trace ℝ ThinLensScreen (fderiv ℝ (∇ ψ) θ).toLinearMap / 2

private theorem thin_lens_half_norm_gradient (θ : ThinLensScreen) :
    HasGradientAt (fun x : ThinLensScreen => ‖x‖^2/2) θ θ := by
  have h := thin_lens_angular_fermat_gradient (ψ := fun _ : ThinLensScreen => (0 : ℝ))
    (θ := θ) (differentiableAt_const 0) 0
  have hz : ∇ (fun _ : ThinLensScreen => (0 : ℝ)) θ = 0 :=
    (hasGradientAt_const (c := (0 : ℝ)) (x := θ)).gradient
  have heq : thinLensAngularFermat (fun _ : ThinLensScreen => (0 : ℝ)) 0 =
      fun x => ‖x‖^2/2 := by
    funext x
    simp [thinLensAngularFermat]
  rw [heq, hz, sub_zero, sub_zero] at h
  exact h

/-- The gradient for the true transformed potential, before subtracting it from the image angle.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_gradient {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    (hψ : DifferentiableAt ℝ ψ θ) (factor : ℝ) :
    HasGradientAt (thinLensMassSheet factor ψ) (factor • ∇ ψ θ + (1-factor) • θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact (hψ.hasGradientAt.hasFDerivAt.const_mul factor).add
    ((thin_lens_half_norm_gradient θ).hasFDerivAt.const_mul (1-factor))

private theorem thin_lens_mass_sheet_hessian {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hψ : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ψ x) (hH : HasFDerivAt (∇ ψ) H θ) (factor : ℝ) :
    HasFDerivAt (∇ (thinLensMassSheet factor ψ))
      (factor • H + (1-factor) • ContinuousLinearMap.id ℝ ThinLensScreen) θ := by
  apply ((hH.const_smul factor).add ((hasFDerivAt_id θ).const_smul (1-factor))).congr_of_eventuallyEq
  filter_upwards [hψ] with x hx
  exact (thin_lens_mass_sheet_gradient hx factor).gradient

/-- The sheet adds the constant convergence 1 − factor as a consequence of the angular trace.
Math Workspace anchor: h-ec580e5aaa1247e5 -/
theorem thin_lens_mass_sheet_convergence {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hψ : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ψ x) (hH : HasFDerivAt (∇ ψ) H θ) (factor : ℝ) :
    thinLensPotentialConvergence (thinLensMassSheet factor ψ) θ =
      factor*thinLensPotentialConvergence ψ θ + (1-factor) := by
  unfold thinLensPotentialConvergence
  rw [(thin_lens_mass_sheet_hessian hψ hH factor).fderiv, hH.fderiv]
  change LinearMap.trace ℝ ThinLensScreen (factor • H.toLinearMap +
      (1-factor) • LinearMap.id)/2 =
    factor*(LinearMap.trace ℝ ThinLensScreen H.toLinearMap/2)+(1-factor)
  simp only [map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, smul_eq_mul]
  ring

/-- The exact inequality on the original convergence for the transformed density to stay
nonnegative at this image location.
Math Workspace anchor: h-ec580e5aaa1247e5 -/
theorem thin_lens_mass_sheet_nonnegative_iff {factor κ : ℝ} (hFactor : 0 < factor) :
    0 ≤ factor*κ+(1-factor) ↔ (factor-1)/factor ≤ κ := by
  rw [div_le_iff₀ hFactor]
  constructor <;> intro h <;> linarith only [h]

/-- The actual image-to-source map is rescaled on the same angular image coordinates.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_source_map {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    (hψ : DifferentiableAt ℝ ψ θ) (factor : ℝ) :
    thinLensImageToSource (thinLensMassSheet factor ψ) θ = factor • thinLensImageToSource ψ θ := by
  unfold thinLensImageToSource
  rw [(thin_lens_mass_sheet_gradient hψ factor).gradient]
  module

/-- Relative to the actual rescaled source, the stationary points have identical image
coordinates in both directions.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_stationary_iff {factor : ℝ} (hFactor : 0 < factor)
    {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen} (hψ : DifferentiableAt ℝ ψ θ)
    (β : ThinLensScreen) :
    fderiv ℝ (thinLensAngularFermat (thinLensMassSheet factor ψ) (factor • β)) θ = 0 ↔
      fderiv ℝ (thinLensAngularFermat ψ β) θ = 0 := by
  rw [thin_lens_stationary_iff (thin_lens_mass_sheet_gradient hψ factor).differentiableAt,
    thin_lens_stationary_iff hψ, thin_lens_mass_sheet_source_map hψ factor]
  constructor
  · intro h
    calc
      β = factor⁻¹ • (factor • β) := by rw [smul_smul, inv_mul_cancel₀ hFactor.ne', one_smul]
      _ = factor⁻¹ • (factor • thinLensImageToSource ψ θ) := by rw [h]
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ hFactor.ne', one_smul]
  · intro h
    rw [h]

/-- The actual image-to-source Jacobian is multiplied by the mass-sheet factor.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_jacobian {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hψ : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ψ x) (hH : HasFDerivAt (∇ ψ) H θ) (factor : ℝ) :
    fderiv ℝ (thinLensImageToSource (thinLensMassSheet factor ψ)) θ =
      factor • fderiv ℝ (thinLensImageToSource ψ) θ := by
  have h : HasFDerivAt (thinLensImageToSource ψ) (ContinuousLinearMap.id ℝ ThinLensScreen - H) θ :=
    (hasFDerivAt_id θ).sub hH
  have hSheet := (h.const_smul factor).congr_of_eventuallyEq
    (hψ.mono (fun _ hx => thin_lens_mass_sheet_source_map hx factor))
  rw [hSheet.fderiv, h.fderiv]

/-- The signed determinant of the actual two-dimensional image-to-source Jacobian.
Math Workspace anchor: h-5faa08998d63ed8f -/
noncomputable def thinLensSignedJacobian (ψ : ThinLensScreen → ℝ) (θ : ThinLensScreen) : ℝ :=
  LinearMap.det (fderiv ℝ (thinLensImageToSource ψ) θ).toLinearMap

/-- The signed area magnification at a noncritical image.
Math Workspace anchor: h-5faa08998d63ed8f -/
noncomputable def thinLensSignedMagnification (ψ : ThinLensScreen → ℝ) (θ : ThinLensScreen) : ℝ :=
  (thinLensSignedJacobian ψ θ)⁻¹

/-- The determinant scales by factor², criticality and parity are preserved, and every signed
magnification scales by 1/factor².
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_area_invariants {factor : ℝ} (hFactor : 0 < factor)
    {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen} {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hψ : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ψ x) (hH : HasFDerivAt (∇ ψ) H θ) :
    let sheet := thinLensMassSheet factor ψ
    thinLensSignedJacobian sheet θ = factor^2*thinLensSignedJacobian ψ θ ∧
      (thinLensSignedJacobian sheet θ = 0 ↔ thinLensSignedJacobian ψ θ = 0) ∧
      (0 < thinLensSignedJacobian sheet θ ↔ 0 < thinLensSignedJacobian ψ θ) ∧
      (thinLensSignedJacobian sheet θ < 0 ↔ thinLensSignedJacobian ψ θ < 0) ∧
      thinLensSignedMagnification sheet θ = thinLensSignedMagnification ψ θ/factor^2 := by
  have hs : thinLensSignedJacobian (thinLensMassSheet factor ψ) θ = factor^2*thinLensSignedJacobian ψ θ := by
    unfold thinLensSignedJacobian
    rw [thin_lens_mass_sheet_jacobian hψ hH factor]
    change LinearMap.det (factor • (fderiv ℝ (thinLensImageToSource ψ) θ).toLinearMap) = _
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hFactorsq : 0 < factor^2 := by positivity
  dsimp only
  rw [hs]
  refine ⟨rfl, ?_, mul_pos_iff_of_pos_left hFactorsq, ?_, ?_⟩
  · simp [hFactor.ne']
  · constructor
    · intro h
      by_contra! hnonneg
      exact (not_lt_of_ge (mul_nonneg hFactorsq.le hnonneg)) h
    · exact mul_neg_of_pos_of_neg hFactorsq
  · unfold thinLensSignedMagnification
    rw [hs, mul_inv, div_eq_mul_inv, ← inv_pow]
    ring

/-- The signed magnification ratio between two noncritical images is unchanged.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_magnification_ratio {factor : ℝ} (hFactor : 0 < factor)
    {ψ : ThinLensScreen → ℝ} {θ₁ θ₂ : ThinLensScreen}
    {H₁ H₂ : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hψ₁ : ∀ᶠ x in 𝓝 θ₁, DifferentiableAt ℝ ψ x) (hH₁ : HasFDerivAt (∇ ψ) H₁ θ₁)
    (hψ₂ : ∀ᶠ x in 𝓝 θ₂, DifferentiableAt ℝ ψ x) (hH₂ : HasFDerivAt (∇ ψ) H₂ θ₂)
    (h₂ : thinLensSignedJacobian ψ θ₂ ≠ 0) :
    thinLensSignedMagnification (thinLensMassSheet factor ψ) θ₁ /
        thinLensSignedMagnification (thinLensMassSheet factor ψ) θ₂ =
      thinLensSignedMagnification ψ θ₁ / thinLensSignedMagnification ψ θ₂ := by
  rw [(thin_lens_mass_sheet_area_invariants hFactor hψ₁ hH₁).2.2.2.2,
    (thin_lens_mass_sheet_area_invariants hFactor hψ₂ hH₂).2.2.2.2]
  have hm : thinLensSignedMagnification ψ θ₂ ≠ 0 := inv_ne_zero h₂
  field_simp [hFactor.ne', hm]

/-- The exact Fermat identity, including the additive constant from changing the source.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_fermat (factor : ℝ) (ψ : ThinLensScreen → ℝ) (β θ : ThinLensScreen) :
    thinLensAngularFermat (thinLensMassSheet factor ψ) (factor • β) θ =
      factor*thinLensAngularFermat ψ β θ + (factor^2-factor)*‖β‖^2/2 := by
  unfold thinLensAngularFermat thinLensMassSheet
  rw [norm_sub_sq_real θ (factor • β), norm_sub_sq_real θ β, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The dimensionless difference between two angular Fermat values of the same fixed source.
Math Workspace anchor: h-5faa08998d63ed8f -/
noncomputable def thinLensFermatDifference (ψ : ThinLensScreen → ℝ)
    (β θ₁ θ₂ : ThinLensScreen) : ℝ :=
  thinLensAngularFermat ψ β θ₁ - thinLensAngularFermat ψ β θ₂

/-- Subtraction cancels the common source-dependent constant, leaving the exact delay factor.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_delay (factor : ℝ) (ψ : ThinLensScreen → ℝ)
    (β θ₁ θ₂ : ThinLensScreen) :
    thinLensFermatDifference (thinLensMassSheet factor ψ) (factor • β) θ₁ θ₂ =
      factor*thinLensFermatDifference ψ β θ₁ θ₂ := by
  unfold thinLensFermatDifference
  rw [thin_lens_mass_sheet_fermat, thin_lens_mass_sheet_fermat]
  ring

/-- A reciprocal change in the physical time factor preserves seconds; a fixed positive
factor and a nonzero delay force the mass-sheet factor to be one.
Math Workspace anchor: h-5faa08998d63ed8f -/
theorem thin_lens_mass_sheet_physical_delay {factor T₀ : ℝ} (hFactor : 0 < factor) (hT : 0 < T₀)
    (ψ : ThinLensScreen → ℝ) (β θ₁ θ₂ : ThinLensScreen)
    (hΔ : thinLensFermatDifference ψ β θ₁ θ₂ ≠ 0) :
    let D := thinLensFermatDifference ψ β θ₁ θ₂
    let D' := thinLensFermatDifference (thinLensMassSheet factor ψ) (factor • β) θ₁ θ₂
    (T₀/factor)*D' = T₀*D ∧ (T₀*D' = T₀*D ↔ factor = 1) := by
  dsimp only
  rw [thin_lens_mass_sheet_delay]
  constructor
  · field_simp [hFactor.ne']
  · constructor
    · intro h
      have hh := mul_left_cancel₀ hT.ne' h
      exact mul_right_cancel₀ hΔ (by simpa only [one_mul] using hh)
    · intro h
      rw [h, one_mul]

/-- Euclidean angular area, normalized by the orthonormal coordinate unit square.
Math Workspace anchor: h-2312e0901ed85adf -/
noncomputable def thinLensScreenArea : Measure ThinLensScreen :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.addHaar

instance : thinLensScreenArea.IsAddHaarMeasure := by
  unfold thinLensScreenArea
  infer_instance

/-- Composition multiplies the two true mass-sheet factors, for the potential, source
location, source-plane area, and the same-source Fermat difference.
Math Workspace anchor: h-2312e0901ed85adf -/
theorem thin_lens_mass_sheet_composition {factor₁ factor₂ : ℝ} (hFactor₁ : 0 < factor₁) (hFactor₂ : 0 < factor₂)
    (ψ : ThinLensScreen → ℝ) (β θ₁ θ₂ : ThinLensScreen) (s : Set ThinLensScreen) :
    let sheet := thinLensMassSheet factor₂ (thinLensMassSheet factor₁ ψ)
    let β' := factor₂ • (factor₁ • β)
    sheet = thinLensMassSheet (factor₂*factor₁) ψ ∧ β' = (factor₂*factor₁) • β ∧
      thinLensScreenArea (factor₂ • (factor₁ • s)) = ENNReal.ofReal ((factor₂*factor₁)^2)*thinLensScreenArea s ∧
      thinLensFermatDifference sheet β' θ₁ θ₂ = (factor₂*factor₁)*thinLensFermatDifference ψ β θ₁ θ₂ := by
  have hp : thinLensMassSheet factor₂ (thinLensMassSheet factor₁ ψ) = thinLensMassSheet (factor₂*factor₁) ψ := by
    funext x
    unfold thinLensMassSheet
    ring
  refine ⟨hp, smul_smul _ _ _, ?_, ?_⟩
  · rw [smul_smul]
    simpa only [finrank_euclideanSpace_fin] using
      Measure.addHaar_smul_of_nonneg thinLensScreenArea (mul_pos hFactor₂ hFactor₁).le s
  · rw [hp, smul_smul, thin_lens_mass_sheet_delay]

/-- The reciprocal operation restores the original angular potential and source.
Math Workspace anchor: h-2312e0901ed85adf -/
theorem thin_lens_mass_sheet_undo {factor : ℝ} (hFactor : 0 < factor)
    (ψ : ThinLensScreen → ℝ) (β : ThinLensScreen) :
    thinLensMassSheet factor⁻¹ (thinLensMassSheet factor ψ) = ψ ∧ factor⁻¹ • (factor • β) = β := by
  have h := (thin_lens_mass_sheet_composition hFactor (inv_pos.mpr hFactor) ψ β 0 0 ∅).1
  rw [inv_mul_cancel₀ hFactor.ne'] at h
  rw [smul_smul, inv_mul_cancel₀ hFactor.ne', one_smul]
  exact ⟨h.trans (by funext x; simp [thinLensMassSheet]), rfl⟩

/-- With the specified actual Fermat difference, the new delay, both distance choices,
and signed magnification ratio are the exact rational values in the worked example.
Math Workspace anchor: h-77e59a964a53342f -/
theorem thin_lens_mass_sheet_twenty_day_case {ψ : ThinLensScreen → ℝ} {β θ₁ θ₂ θ : ThinLensScreen}
    {H : ThinLensScreen →L[ℝ] ThinLensScreen}
    (hΔ : thinLensFermatDifference ψ β θ₁ θ₂ = 3/25) (hJ : thinLensSignedJacobian ψ θ ≠ 0)
    (hψ : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ψ x) (hH : HasFDerivAt (∇ ψ) H θ) :
    let sheet := thinLensMassSheet (4/5) ψ
    let D' := thinLensFermatDifference sheet ((4/5 : ℝ) • β) θ₁ θ₂
    20*thinLensFermatDifference ψ β θ₁ θ₂ = 12/5 ∧ D' = 12/125 ∧
      20*D' = 48/25 ∧ 25*D' = 12/5 ∧
      thinLensSignedMagnification sheet θ / thinLensSignedMagnification ψ θ = 25/16 := by
  have hd := thin_lens_mass_sheet_delay (4/5) ψ β θ₁ θ₂
  rw [hΔ] at hd
  norm_num at hd
  dsimp only
  rw [hΔ, hd]
  refine ⟨by norm_num, rfl, by norm_num, by norm_num, ?_⟩
  rw [(thin_lens_mass_sheet_area_invariants (show 0 < (4/5 : ℝ) by norm_num) hψ hH).2.2.2.2]
  have hm : thinLensSignedMagnification ψ θ ≠ 0 := inv_ne_zero hJ
  field_simp [hm]
  ring

/-- Multiplying the normalized convergence equation by the critical density gives the
one physical surface density required by this source plane.
Math Workspace anchor: h-c0a5c660fe649e2e -/
theorem thin_lens_mass_sheet_physical_density_iff {factor σ original changed : ℝ} (hσ : 0 < σ) :
    changed/σ = factor*(original/σ)+(1-factor) ↔
      changed = factor*original+(1-factor)*σ := by
  constructor
  · intro h
    field_simp [hσ.ne'] at h
    linarith only [h]
  · intro h
    rw [h]
    field_simp [hσ.ne']

/-- If two distinct critical densities are used in a shared region where the physical
surface density takes two different values, the same exact mass-sheet operation on both
source planes must be trivial.
Math Workspace anchor: h-c0a5c660fe649e2e -/
theorem thin_lens_two_distinct_source_sheets {factor₁ factor₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ : σ₁ ≠ σ₂)
    {s : Set ThinLensScreen} {surface changed : ThinLensScreen → ℝ}
    (hvar : ∃ p ∈ s, ∃ q ∈ s, surface p ≠ surface q)
    (h₁ : ∀ p ∈ s, changed p/σ₁ = factor₁*(surface p/σ₁)+(1-factor₁))
    (h₂ : ∀ p ∈ s, changed p/σ₂ = factor₂*(surface p/σ₂)+(1-factor₂)) :
    factor₁ = 1 ∧ factor₂ = 1 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hvar
  have hSame (x : ThinLensScreen) (hx : x ∈ s) :
      factor₁*surface x+(1-factor₁)*σ₁ = factor₂*surface x+(1-factor₂)*σ₂ :=
    ((thin_lens_mass_sheet_physical_density_iff hσ₁).mp (h₁ x hx)).symm.trans
      ((thin_lens_mass_sheet_physical_density_iff hσ₂).mp (h₂ x hx))
  have hDiff : (factor₁-factor₂)*(surface p-surface q) = 0 := by linear_combination hSame p hp - hSame q hq
  have hFactor := sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right (sub_ne_zero.mpr hpq))
  have hScale : (1-factor₂)*(σ₁-σ₂) = 0 := by
    have h := hSame p hp
    rw [hFactor] at h
    linear_combination h
  have hOne := (sub_eq_zero.mp ((mul_eq_zero.mp hScale).resolve_right (sub_ne_zero.mpr hσ))).symm
  exact ⟨hFactor.trans hOne, hOne⟩

end MathLibrary.MathematicalRelativity
