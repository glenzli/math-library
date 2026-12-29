import MathLibrary.MathematicalRelativity.PointMassLensProjection
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-! The two stationary images of the point lens and the physical time between them. -/

open Filter InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

/-- The actual dimensionless point-mass Fermat function on the punctured screen.
Math Workspace anchor: h-3ab0f056e6e6732a -/
noncomputable def pointLensFermat (y x : ThinLensScreen) : ℝ :=
  thinLensAngularFermat (fun p => Real.log ‖p‖) y x

/-- The separation of the two roots in signed coordinates along the source direction.
Math Workspace anchor: h-3ab0f056e6e6732a -/
noncomputable def pointLensSeparation (u : ℝ) : ℝ := Real.sqrt (u^2+4)

/-- Signed coordinate of the outer image.
Math Workspace anchor: h-3ab0f056e6e6732a -/
noncomputable def pointLensOuter (u : ℝ) : ℝ := (u+pointLensSeparation u)/2

/-- Signed coordinate of the inner image.
Math Workspace anchor: h-3ab0f056e6e6732a -/
noncomputable def pointLensInner (u : ℝ) : ℝ := (u-pointLensSeparation u)/2

private theorem point_lens_separation_sq (u : ℝ) : pointLensSeparation u ^ 2 = u^2+4 :=
  Real.sq_sqrt (by positivity)

private theorem point_lens_separation_lt (u : ℝ) : |u| < pointLensSeparation u := by
  apply (sq_lt_sq₀ (abs_nonneg u) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  linarith

/-- Root signs, sum, and product. The coordinates stay nonzero even at exact alignment.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_root_algebra (u : ℝ) :
    0 < pointLensOuter u ∧ pointLensInner u < 0 ∧
      pointLensOuter u + pointLensInner u = u ∧ pointLensOuter u * pointLensInner u = -1 := by
  have hs := point_lens_separation_lt u
  have hup := (le_abs_self u).trans_lt hs
  have hd := (neg_le_abs u).trans_lt hs
  unfold pointLensOuter pointLensInner
  exact ⟨by linarith, by linarith, by ring, by nlinarith only [point_lens_separation_sq u]⟩

/-- At each genuine image, the signed geometric offset is the reciprocal of its coordinate.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_root_correction (u : ℝ) :
    pointLensOuter u-u = (pointLensOuter u)⁻¹ ∧
      pointLensInner u-u = (pointLensInner u)⁻¹ := by
  obtain ⟨ho, hi, hs, hp⟩ := point_lens_root_algebra u
  constructor
  · field_simp [ho.ne']
    nlinarith only [hp, congrArg (fun t => pointLensOuter u*t) hs]
  · field_simp [hi.ne]
    nlinarith only [hp, congrArg (fun t => pointLensInner u*t) hs]

/-- The outer image has norm greater than one, and the inner image lies inside that circle.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_root_radii {u : ℝ} (hu : 0 < u) :
    1 < pointLensOuter u ∧ ‖pointLensInner u‖ < 1 := by
  obtain ⟨ho, hi, hs, hp⟩ := point_lens_root_algebra u
  have hSq : 1 < pointLensOuter u ^ 2 := by
    nlinarith only [hp, congrArg (fun t => pointLensOuter u*t) hs, mul_pos ho hu]
  have houter := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) ho.le).mp (by simpa only [one_pow] using hSq)
  rw [Real.norm_eq_abs, abs_of_neg hi]
  exact ⟨houter, by
    nlinarith only [hp, mul_pos (sub_pos.mpr houter) (neg_pos.mpr hi)]⟩

private theorem point_lens_signed_equation {u t : ℝ} (ht : t ≠ 0) :
    u = t-t⁻¹ ↔ t = pointLensOuter u ∨ t = pointLensInner u := by
  obtain ⟨_, _, hs, hp⟩ := point_lens_root_algebra u
  constructor
  · intro h
    have hpoly : t^2-u*t-1 = 0 := by
      field_simp [ht] at h
      nlinarith only [h]
    have hfac : (t-pointLensOuter u)*(t-pointLensInner u) = 0 := by
      calc
        _ = t^2-(pointLensOuter u+pointLensInner u)*t+pointLensOuter u*pointLensInner u := by ring
        _ = 0 := by rw [hs, hp]; linarith only [hpoly]
    exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
  · intro h
    obtain ⟨h₁, h₂⟩ := point_lens_root_correction u
    rcases h with h | h
    · rw [h]
      linarith only [h₁]
    · rw [h]
      linarith only [h₂]

/-- The actual two-dimensional stationary condition away from the centre.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_stationary_equation {x : ThinLensScreen} (hx : x ≠ 0) (y : ThinLensScreen) :
    fderiv ℝ (pointLensFermat y) x = 0 ↔ y = (1-(‖x‖^2)⁻¹) • x := by
  have hgrad := point_lens_log_norm_gradient hx
  change fderiv ℝ (thinLensAngularFermat (fun p : ThinLensScreen => Real.log ‖p‖) y) x = 0 ↔ _
  rw [thin_lens_stationary_iff hgrad.differentiableAt, thinLensImageToSource,
    hgrad.gradient, sub_smul, one_smul]

/-- For a nonzero source the two genuine stationary points are the two signed roots along
its unit direction; there are no additional points off that line.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_two_stationary_points {u : ℝ} (hu : 0 < u)
    {e x : ThinLensScreen} (he : ‖e‖ = 1) (hx : x ≠ 0) :
    fderiv ℝ (pointLensFermat (u • e)) x = 0 ↔
      x = pointLensOuter u • e ∨ x = pointLensInner u • e := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  rw [point_lens_stationary_equation hx]
  have reduced (t : ℝ) (ht : t ≠ 0) :
      (1-(‖t • e‖^2)⁻¹)*t = t-t⁻¹ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    field_simp [ht]
  constructor
  · intro h
    let a := 1-(‖x‖^2)⁻¹
    have ha : a ≠ 0 := by
      intro hz
      rw [show 1-(‖x‖^2)⁻¹ = a from rfl, hz, zero_smul] at h
      exact (smul_ne_zero hu.ne' he0) h
    let t := a⁻¹*u
    have hxt : x = t • e := by
      rw [show t = a⁻¹*u from rfl, ← smul_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have ht : t ≠ 0 := by
      intro hz
      exact hx (by rw [hxt, hz, zero_smul])
    have huEq : u = t-t⁻¹ := by
      rw [hxt, smul_smul, reduced t ht] at h
      exact (smul_left_injective ℝ he0) h
    rcases (point_lens_signed_equation ht).mp huEq with h | h
    · exact Or.inl (hxt.trans (by rw [h]))
    · exact Or.inr (hxt.trans (by rw [h]))
  · intro h
    have key (t : ℝ) (ht : t ≠ 0) (htRoot : t = pointLensOuter u ∨ t = pointLensInner u) :
        u • e = (1-(‖t • e‖^2)⁻¹) • t • e := by
      rw [smul_smul, reduced t ht, ← (point_lens_signed_equation ht).mpr htRoot]
    obtain ⟨ho, hi, _, _⟩ := point_lens_root_algebra u
    rcases h with h | h
    · rw [h]
      exact key _ ho.ne' (Or.inl rfl)
    · rw [h]
      exact key _ hi.ne (Or.inr rfl)

/-- The Hessian of the actual angular Fermat function in radius and transverse directions.
The gradient of the logarithmic term is unit inversion, so the library inversion
differential supplies the orthogonal reflection.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_fermat_hessian {x : ThinLensScreen} (hx : x ≠ 0) (y : ThinLensScreen) :
    fderiv ℝ (∇ (pointLensFermat y)) x =
      ContinuousLinearMap.id ℝ ThinLensScreen -
        ((‖x‖^2)⁻¹ • (((ℝ ∙ x)ᗮ).reflection : ThinLensScreen →L[ℝ] ThinLensScreen)) := by
  have hInv := EuclideanGeometry.hasFDerivAt_inversion (R := 1) (c := 0) hx
  simp only [dist_zero_right, sub_zero, one_div, inv_pow] at hInv
  have hEq : (∇ fun p : ThinLensScreen => Real.log ‖p‖) =ᶠ[𝓝 x] EuclideanGeometry.inversion 0 1 := by
    filter_upwards [eventually_ne_nhds hx] with p hp
    rw [(point_lens_log_norm_gradient hp).gradient]
    simp [EuclideanGeometry.inversion]
  have hNear : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ (fun v : ThinLensScreen => Real.log ‖v‖) p :=
    (eventually_ne_nhds hx).mono fun p hp => (point_lens_log_norm_gradient hp).differentiableAt
  exact (thin_lens_jacobian_fermat_hessian hNear (hInv.congr_of_eventuallyEq hEq) y).2

/-- Radial and tangential eigenvalues of the actual point-lens Hessian.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_hessian_radial_tangential {x : ThinLensScreen} (hx : x ≠ 0)
    (y : ThinLensScreen) :
    let H := fderiv ℝ (∇ (pointLensFermat y)) x
    H x = (1+(‖x‖^2)⁻¹) • x ∧
      ∀ v ∈ (ℝ ∙ x)ᗮ, H v = (1-(‖x‖^2)⁻¹) • v := by
  dsimp only
  rw [point_lens_fermat_hessian hx y]
  constructor
  · simp [Submodule.reflection_orthogonalComplement_singleton_eq_neg, add_smul, sub_eq_add_neg]
  · intro v hv
    simp [Submodule.reflection_mem_subspace_eq_self hv, sub_smul]

/-- The point-mass Fermat function restricted to the actual line in the source direction.
Math Workspace anchor: h-3ab0f056e6e6732a -/
noncomputable def pointLensCollinearFermat (u t : ℝ) : ℝ :=
  (t-u)^2/2 - Real.log |t|

/-- The actual two-dimensional Fermat value on a signed ray coordinate.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_fermat_on_source_line {e : ThinLensScreen} (he : ‖e‖ = 1) (u t : ℝ) :
    pointLensFermat (u • e) (t • e) = pointLensCollinearFermat u t := by
  unfold pointLensFermat thinLensAngularFermat pointLensCollinearFermat
  rw [← sub_smul]
  simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

/-- Late minus early time before applying the physical time unit.
Math Workspace anchor: h-3ab0f056e6e6732a -/
noncomputable def pointLensNormalizedDelay (u : ℝ) : ℝ :=
  pointLensCollinearFermat u (pointLensInner u) - pointLensCollinearFermat u (pointLensOuter u)

/-- The separate geometric and logarithmic terms in the actual late-minus-early delay.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_delay_terms (u : ℝ) :
    (pointLensInner u-u)^2/2 - (pointLensOuter u-u)^2/2 = u*pointLensSeparation u/2 ∧
      Real.log |pointLensOuter u| - Real.log |pointLensInner u| =
        Real.log ((pointLensSeparation u+u)/(pointLensSeparation u-u)) := by
  obtain ⟨ho, hi, _, _⟩ := point_lens_root_algebra u
  constructor
  · unfold pointLensInner pointLensOuter
    ring
  · rw [abs_of_pos ho, abs_of_neg hi, ← Real.log_div ho.ne' (neg_ne_zero.mpr hi.ne)]
    congr 1
    unfold pointLensOuter pointLensInner
    have h := (le_abs_self u).trans_lt (point_lens_separation_lt u)
    field_simp [(sub_pos.mpr h).ne', (sub_neg.mpr h).ne]
    ring

/-- Closed form for the actual dimensionless delay and the two contributions to it.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_normalized_delay (u : ℝ) :
    pointLensNormalizedDelay u =
      u*pointLensSeparation u/2 + Real.log ((pointLensSeparation u+u)/(pointLensSeparation u-u)) := by
  obtain ⟨hg, hl⟩ := point_lens_delay_terms u
  unfold pointLensNormalizedDelay pointLensCollinearFermat
  rw [← hg, ← hl]
  ring

/-- Both terms in the late-minus-early delay are strictly positive for a nonzero source.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_delay_terms_pos {u : ℝ} (hu : 0 < u) :
    0 < u*pointLensSeparation u/2 ∧
      0 < Real.log ((pointLensSeparation u+u)/(pointLensSeparation u-u)) := by
  have hsu := (le_abs_self u).trans_lt (point_lens_separation_lt u)
  have hs := hu.trans hsu
  have hden := sub_pos.mpr hsu
  exact ⟨by positivity, Real.log_pos ((lt_div_iff₀ hden).mpr (by linarith))⟩

/-- Convert the Fermat values at the true images back to the physical time difference,
including the Einstein scale and cancellation of the common reference potential.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_physical_image_delay {m c Dd Ds u : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hd : 0 < Dd) (hds : Dd < Ds) {reference e : ThinLensScreen} (href : reference ≠ 0)
    (he : ‖e‖ = 1) :
    let E := Real.sqrt (pointLensEinsteinSquared m c Dd Ds)
    let y := u • e
    let inner := pointLensInner u • e
    let outer := pointLensOuter u • e
    thinLensTimeUnit c Dd Ds *
        (thinLensFermatPotential c Dd Ds (fun p => pointMassAxialPotential m ‖p‖)
          reference (E • inner) (E • y) -
        thinLensFermatPotential c Dd Ds (fun p => pointMassAxialPotential m ‖p‖)
          reference (E • outer) (E • y)) =
      (4*m/c^3) * (u*pointLensSeparation u/2 +
        Real.log ((pointLensSeparation u+u)/(pointLensSeparation u-u))) := by
  let E := Real.sqrt (pointLensEinsteinSquared m c Dd Ds)
  let y := u • e
  let inner := pointLensInner u • e
  let outer := pointLensOuter u • e
  obtain ⟨ho, hi, _, _⟩ := point_lens_root_algebra u
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hin : inner ≠ 0 := smul_ne_zero hi.ne he0
  have hout : outer ≠ 0 := smul_ne_zero ho.ne' he0
  have hSq : 0 < pointLensEinsteinSquared m c Dd Ds := by
    unfold pointLensEinsteinSquared
    have hs := hd.trans hds
    have hgap := sub_pos.mpr hds
    positivity
  have hE := (Real.sqrt_pos.mpr hSq).ne'
  let T := thinLensTimeUnit c Dd Ds
  let A := fun x : ThinLensScreen =>
    thinLensFermatPotential c Dd Ds (fun p => pointMassAxialPotential m ‖p‖)
      reference (E • x) (E • y)
  let K := Real.log (‖reference‖/(Dd*E))
  have hT : T * E^2 = 4*m/c^3 := by
    change T * (Real.sqrt (pointLensEinsteinSquared m c Dd Ds))^2 = _
    rw [Real.sq_sqrt hSq.le]
    exact point_lens_einstein_time_unit hc hd hds
  have hA₁ : A inner/E^2 = pointLensFermat y inner + K :=
    point_lens_fermat_normalization hm hc hd hds href hin y
  have hA₂ : A outer/E^2 = pointLensFermat y outer + K :=
    point_lens_fermat_normalization hm hc hd hds href hout y
  change T*(A inner-A outer) = _
  calc
    _ = (T*E^2)*(A inner/E^2-A outer/E^2) := by
      field_simp [show E ≠ 0 from hE]
    _ = (4*m/c^3)*pointLensNormalizedDelay u := by
      rw [hT, hA₁, hA₂]
      dsimp only [y, inner, outer]
      rw [point_lens_fermat_on_source_line he, point_lens_fermat_on_source_line he]
      unfold pointLensNormalizedDelay
      ring
    _ = _ := by rw [point_lens_normalized_delay]

local instance : Fact (Module.finrank ℝ ThinLensScreen = 2) := ⟨finrank_euclideanSpace_fin⟩

private noncomputable def pointLensOrientation : Orientation ℝ ThinLensScreen (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- Each nonzero image has a nonzero transverse direction in its true two-dimensional screen.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_transverse_exists {x : ThinLensScreen} (hx : x ≠ 0) :
    ∃ v : ThinLensScreen, v ≠ 0 ∧ v ∈ (ℝ ∙ x)ᗮ := by
  refine ⟨pointLensOrientation.rightAngleRotation x, ?_, ?_⟩
  · intro h
    exact hx (pointLensOrientation.rightAngleRotation.injective (by simpa using h))
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simp)

/-- The signed area Jacobian is the product of the actual radial and transverse eigenvalues.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_hessian_det {x : ThinLensScreen} (hx : x ≠ 0) (y : ThinLensScreen) :
    LinearMap.det ((fderiv ℝ (∇ (pointLensFermat y)) x).toLinearMap) =
      (1+(‖x‖^2)⁻¹)*(1-(‖x‖^2)⁻¹) := by
  let b := pointLensOrientation.basisRightAngleRotation x hx
  let H := fderiv ℝ (∇ (pointLensFermat y)) x
  have hb0 : b 0 = x := by simp [b]
  have hb1 : b 1 = pointLensOrientation.rightAngleRotation x := by simp [b]
  have hperp : b 1 ∈ (ℝ ∙ x)ᗮ := by
    rw [hb1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simp)
  have h := point_lens_hessian_radial_tangential hx y
  have h₀ : H (b 0) = (1+(‖x‖^2)⁻¹) • b 0 := by
    rw [hb0]
    exact h.1
  have h₁ : H (b 1) = (1-(‖x‖^2)⁻¹) • b 1 := h.2 _ hperp
  change LinearMap.det H.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h₀, h₁]

private theorem point_lens_fermat_displacement {x y h : ThinLensScreen} (hx : x ≠ 0)
    (hz : x+h ≠ 0) (hstat : y = (1-(‖x‖^2)⁻¹) • x) :
    pointLensFermat y (x+h)-pointLensFermat y x =
      ‖h‖^2/2 + (‖x‖^2)⁻¹*⟪x,h⟫_ℝ - Real.log (‖x+h‖^2/‖x‖^2)/2 := by
  have hxy : x-y = (‖x‖^2)⁻¹ • x := by rw [hstat, sub_smul, one_smul, sub_sub_cancel]
  have hnorm : ‖x+h-y‖^2 = ‖x-y‖^2 + 2*⟪x-y,h⟫_ℝ + ‖h‖^2 := by
    rw [show x+h-y = (x-y)+h by abel, norm_add_sq_real]
  unfold pointLensFermat thinLensAngularFermat
  dsimp only
  rw [hnorm, hxy, real_inner_smul_left,
    Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- A stationary point outside the Einstein circle is a strict minimum on the punctured
screen. The global inequality follows by comparing the change of the log with its tangent.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_outer_strict_minimum {x y : ThinLensScreen} (hr : 1 < ‖x‖)
    (hstat : fderiv ℝ (pointLensFermat y) x = 0) {z : ThinLensScreen} (hz : z ≠ 0)
    (hzx : z ≠ x) : pointLensFermat y x < pointLensFermat y z := by
  have hx : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr)
  let h := z-x
  have heq : x+h = z := by dsimp [h]; abel
  have hchange := point_lens_fermat_displacement hx (show x+h ≠ 0 by rwa [heq])
    ((point_lens_stationary_equation hx y).mp hstat)
  have hn : 0 < ‖x‖^2 := by positivity
  have hratio : ‖x+h‖^2/‖x‖^2 - 1 =
      2*((‖x‖^2)⁻¹ * ⟪x,h⟫_ℝ) + (‖x‖^2)⁻¹*‖h‖^2 := by
    rw [norm_add_sq_real]
    field_simp [hn.ne']
    ring
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ‖x+h‖^2/‖x‖^2 by rw [heq]; positivity)
  rw [hratio] at hlog
  have hCoef : 0 < 1-(‖x‖^2)⁻¹ := by
    rw [sub_pos, inv_lt_one₀ hn]
    nlinarith only [sq_nonneg (‖x‖-1), hr]
  have hh : 0 < ‖h‖^2 := by
    have hh0 : h ≠ 0 := sub_ne_zero.mpr hzx
    positivity
  have hp := mul_pos hCoef hh
  rw [heq] at hchange hlog
  linarith only [hlog, hchange, hp]

private theorem point_lens_inner_radial_rises {x y : ThinLensScreen} (hx : x ≠ 0)
    (hstat : y = (1-(‖x‖^2)⁻¹) • x) {t : ℝ} (ht : 0 < t) :
    pointLensFermat y x < pointLensFermat y ((1+t) • x) := by
  have heq : x + t • x = (1+t) • x := by rw [add_smul, one_smul]
  have hPos : 0 < 1+t := by positivity
  have hchange := point_lens_fermat_displacement hx
    (show x+t • x ≠ 0 by rw [heq]; exact smul_ne_zero hPos.ne' hx) hstat
  rw [heq, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hPos] at hchange
  have hn := norm_ne_zero_iff.mpr hx
  have hv : (((1+t)*‖x‖)^2/‖x‖^2) = (1+t)^2 := by
    field_simp [hn]
  have ht' : (‖x‖^2)⁻¹*(t*‖x‖^2) = t := by field_simp [hn]
  rw [hv, ht', Real.log_pow] at hchange
  push_cast at hchange
  have hlog := Real.log_le_sub_one_of_pos hPos
  have hpos : 0 < (t*‖x‖)^2/2 := by
    have hnx := norm_pos_iff.mpr hx
    positivity
  linarith only [hchange, hlog, hpos]

private theorem point_lens_inner_tangent_falls {x y v : ThinLensScreen}
    (hx : x ≠ 0) (hv : v ≠ 0) (hvperp : v ∈ (ℝ ∙ x)ᗮ)
    (hstat : y = (1-(‖x‖^2)⁻¹) • x) {t : ℝ} (ht : 0 < t)
    (hsmall : (t*‖v‖)^2 < 1-‖x‖^2) :
    x+t • v ≠ 0 ∧ pointLensFermat y (x+t • v) < pointLensFermat y x := by
  let a := ‖x‖^2
  let q := (t*‖v‖)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : 0 < q := by
    dsimp [q]
    have hn := norm_pos_iff.mpr hv
    positivity
  have hsum : 0 < a+q := add_pos ha hq
  have hu : a+q < 1 := by linarith only [show q < 1-a from hsmall]
  have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvperp
  have hi : ⟪x,t • v⟫_ℝ = 0 := by simp [real_inner_smul_right, horth]
  have hnorm : ‖t • v‖^2 = q := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hnormSum : ‖x+t • v‖^2 = a+q := by rw [norm_add_sq_real, hi, hnorm]; simp [a]
  have hne : x+t • v ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnormSum
    norm_num at hnormSum
    linarith only [hnormSum, hsum]
  have hchange := point_lens_fermat_displacement hx hne hstat
  rw [hnormSum, hnorm, hi, mul_zero, add_zero] at hchange
  change pointLensFermat y (x+t • v) - pointLensFermat y x =
    q/2 - Real.log ((a+q)/a)/2 at hchange
  have hOne : 1-((a+q)/a)⁻¹ = q/(a+q) := by
    field_simp [ha.ne', hsum.ne']
    ring
  have hLog := Real.one_sub_inv_le_log_of_pos (div_pos hsum ha)
  rw [hOne] at hLog
  have hLess : q < q/(a+q) := (lt_div_iff₀ hsum).mpr (by
    nlinarith only [mul_pos hq (sub_pos.mpr hu)])
  exact ⟨hne, by linarith only [hchange, hLog, hLess]⟩

/-- At a stationary point inside the Einstein circle there are true higher and lower
Fermat values in every neighbourhood of the point.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_inner_saddle {x y : ThinLensScreen} (hx : x ≠ 0) (hr : ‖x‖ < 1)
    (hstat : fderiv ℝ (pointLensFermat y) x = 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ z : ThinLensScreen, z ≠ 0 ∧ ‖z-x‖ < ε ∧ pointLensFermat y x < pointLensFermat y z) ∧
      (∃ z : ThinLensScreen, z ≠ 0 ∧ ‖z-x‖ < ε ∧ pointLensFermat y z < pointLensFermat y x) := by
  have hEquation := (point_lens_stationary_equation hx y).mp hstat
  obtain ⟨v, hv, horth⟩ := point_lens_transverse_exists hx
  have hA : 0 < 1-‖x‖^2 := by
    have hp : 0 < 1+‖x‖ := by positivity
    nlinarith only [mul_pos (sub_pos.mpr hr) hp]
  have ht : ∀ᶠ (t : ℝ) in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hrad : Continuous (fun t : ℝ => ‖(1+t) • x-x‖) := by fun_prop
  have hRsmall : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), ‖(1+t) • x-x‖ < ε :=
    hrad.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨t, ht0, htR⟩ := (ht.and (hRsmall.filter_mono nhdsWithin_le_nhds)).exists
  have ht₁ : 0 < 1+t := by positivity
  refine ⟨⟨(1+t) • x, smul_ne_zero ht₁.ne' hx, htR, point_lens_inner_radial_rises hx hEquation ht0⟩, ?_⟩
  have htan : Continuous (fun t : ℝ => ‖x+t • v-x‖) := by fun_prop
  have hTsmall : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), ‖x+t • v-x‖ < ε :=
    htan.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hpow : Continuous (fun t : ℝ => (t*‖v‖)^2) := by fun_prop
  have hB : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), (t*‖v‖)^2 < 1-‖x‖^2 :=
    hpow.continuousAt.eventually (gt_mem_nhds (by simpa using hA))
  obtain ⟨s, hs0, hsT, hsB⟩ := (ht.and ((hTsmall.and hB).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hZ, hF⟩ := point_lens_inner_tangent_falls hx hv horth hEquation hs0 hsB
  exact ⟨x+s • v, hZ, hsT, hF⟩

/-- The positive-radius outer image and the opposite inner image have positive and negative
area parity, respectively.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_two_image_parities {u : ℝ} (hu : 0 < u) {e : ThinLensScreen} (he : ‖e‖ = 1) :
    let y := u • e
    let outer := pointLensOuter u • e
    let inner := pointLensInner u • e
    0 < LinearMap.det ((fderiv ℝ (∇ (pointLensFermat y)) outer).toLinearMap) ∧
      LinearMap.det ((fderiv ℝ (∇ (pointLensFermat y)) inner).toLinearMap) < 0 := by
  dsimp only
  obtain ⟨ho, hi, _, _⟩ := point_lens_root_algebra u
  obtain ⟨ho1, hi1⟩ := point_lens_root_radii hu
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  rw [point_lens_hessian_det (smul_ne_zero ho.ne' he0), point_lens_hessian_det (smul_ne_zero hi.ne he0)]
  simp only [norm_smul, he, mul_one]
  have hOuter : 1 < ‖pointLensOuter u‖ := by rwa [Real.norm_eq_abs, abs_of_pos ho]
  have hO2 : 0 < ‖pointLensOuter u‖^2 := by positivity
  have hI0 := norm_pos_iff.mpr hi.ne
  have hI2 : 0 < ‖pointLensInner u‖^2 := by positivity
  refine ⟨mul_pos (by positivity) ?_, mul_neg_of_pos_of_neg (by positivity) ?_⟩
  · rw [sub_pos, inv_lt_one₀ hO2]
    nlinarith only [hOuter, sq_nonneg (‖pointLensOuter u‖-1)]
  · rw [sub_neg, one_lt_inv₀ hI2]
    nlinarith only [mul_pos (sub_pos.mpr hi1) (show 0 < 1+‖pointLensInner u‖ from by positivity)]

/-- On the actual screen the outer root is a strict minimum and the inner root a saddle.
Math Workspace anchor: h-3ab0f056e6e6732a -/
theorem point_lens_two_image_classes {u : ℝ} (hu : 0 < u) {e : ThinLensScreen} (he : ‖e‖ = 1) :
    let y := u • e
    let outer := pointLensOuter u • e
    let inner := pointLensInner u • e
    (∀ z : ThinLensScreen, z ≠ 0 → z ≠ outer → pointLensFermat y outer < pointLensFermat y z) ∧
      (∀ ε : ℝ, 0 < ε →
        (∃ z : ThinLensScreen, z ≠ 0 ∧ ‖z-inner‖ < ε ∧ pointLensFermat y inner < pointLensFermat y z) ∧
        (∃ z : ThinLensScreen, z ≠ 0 ∧ ‖z-inner‖ < ε ∧ pointLensFermat y z < pointLensFermat y inner)) := by
  let y := u • e
  let outer := pointLensOuter u • e
  let inner := pointLensInner u • e
  obtain ⟨ho, hi, _, _⟩ := point_lens_root_algebra u
  obtain ⟨ho1, hi1⟩ := point_lens_root_radii hu
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hO0 : outer ≠ 0 := smul_ne_zero ho.ne' he0
  have hI0 : inner ≠ 0 := smul_ne_zero hi.ne he0
  have hO : 1 < ‖outer‖ := by
    dsimp only [outer]
    rwa [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ho]
  have hI : ‖inner‖ < 1 := by
    dsimp only [inner]
    rwa [norm_smul, he, mul_one]
  have hOstat : fderiv ℝ (pointLensFermat y) outer = 0 :=
    (point_lens_two_stationary_points hu he hO0).mpr (Or.inl rfl)
  have hIstat : fderiv ℝ (pointLensFermat y) inner = 0 :=
    (point_lens_two_stationary_points hu he hI0).mpr (Or.inr rfl)
  exact ⟨fun _ hz hzO => point_lens_outer_strict_minimum hO hOstat hz hzO,
    fun _ hε => point_lens_inner_saddle hI0 hI hIstat hε⟩

/-- The exact coefficients and the separate delays for the actual two-image sample.
Math Workspace anchor: h-1f54a158c8c8552b -/
theorem point_lens_two_image_sample_values :
    pointLensSeparation (3/2) = 5/2 ∧
      pointLensOuter (3/2) = 2 ∧ pointLensInner (3/2) = -(1/2) ∧
      (pointLensOuter (3/2)-3/2)^2/2 = 1/8 ∧
      (pointLensInner (3/2)-3/2)^2/2 = 2 ∧
      Real.log |pointLensOuter (3/2)| - Real.log |pointLensInner (3/2)| = Real.log 4 ∧
      pointLensNormalizedDelay (3/2) = 15/8 + Real.log 4 := by
  have hs : pointLensSeparation (3/2) = 5/2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have ho : pointLensOuter (3/2) = 2 := by unfold pointLensOuter; rw [hs]; norm_num
  have hi : pointLensInner (3/2) = -(1/2) := by unfold pointLensInner; rw [hs]; norm_num
  refine ⟨hs, ho, hi, by norm_num [ho], by norm_num [hi], ?_, ?_⟩
  · rw [(point_lens_delay_terms (3/2)).2, hs]
    norm_num
  · rw [point_lens_normalized_delay, hs]
    norm_num

/-- The four eigenvalues in the worked example are values of the real two-dimensional
Hessians, along the physical radial and transverse directions of each image.
Math Workspace anchor: h-1f54a158c8c8552b -/
theorem point_lens_two_image_sample_hessian {e : ThinLensScreen} (he : ‖e‖ = 1) :
    let y := (3/2 : ℝ) • e
    let outer := (2 : ℝ) • e
    let inner := (-(1/2) : ℝ) • e
    let H₁ := fderiv ℝ (∇ (pointLensFermat y)) outer
    let H₂ := fderiv ℝ (∇ (pointLensFermat y)) inner
    H₁ outer = (5/4 : ℝ) • outer ∧
      (∀ v ∈ (ℝ ∙ outer)ᗮ, H₁ v = (3/4 : ℝ) • v) ∧
      H₂ inner = (5 : ℝ) • inner ∧
      (∀ v ∈ (ℝ ∙ inner)ᗮ, H₂ v = (-3 : ℝ) • v) := by
  let y := (3/2 : ℝ) • e
  let outer := (2 : ℝ) • e
  let inner := (-(1/2) : ℝ) • e
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hO : outer ≠ 0 := smul_ne_zero (by norm_num) he0
  have hI : inner ≠ 0 := smul_ne_zero (by norm_num) he0
  have hoNorm : ‖outer‖ = 2 := by norm_num [outer, norm_smul, he, Real.norm_eq_abs]
  have hiNorm : ‖inner‖ = 1/2 := by norm_num [inner, norm_smul, he, Real.norm_eq_abs]
  have ho := point_lens_hessian_radial_tangential hO y
  have hi := point_lens_hessian_radial_tangential hI y
  dsimp only at ho hi
  rw [hoNorm] at ho
  rw [hiNorm] at hi
  norm_num at ho hi
  refine ⟨ho.1, ho.2, hi.1, ?_⟩
  intro v hv
  change (fderiv ℝ (∇ (pointLensFermat y)) inner) v = (-3 : ℝ) • v
  simpa only [neg_smul] using hi.2 v hv

end MathLibrary.MathematicalRelativity
