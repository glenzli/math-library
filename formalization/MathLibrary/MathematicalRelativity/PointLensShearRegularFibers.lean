import MathLibrary.MathematicalRelativity.PointLensCausticGeometry
import MathLibrary.MathematicalRelativity.PointLensShearImages
import MathLibrary.MathematicalRelativity.PointLensShearProperness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Regular fibres and local conservation of image counts for the true sheared point lens. -/

open Filter Set Topology
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- The actual image positions over one source, with the singular centre excluded. -/
abbrev PointLensShearFiber (γ : ℝ) (y : ThinLensScreen) := ↥(pointLensShearPreimage γ {y})

/-- The sheared lens as a map from its punctured image plane. -/
noncomputable def pointLensShearPuncturedMap (γ : ℝ) (x : {x : ThinLensScreen // x ≠ 0}) : ThinLensScreen :=
  pointLensShearMap γ x.1

/-- Compact annular inverse images give a proper map on the physical image domain.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_punctured_proper {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsProperMap (pointLensShearPuncturedMap γ) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(point_lens_shear_continuous_on γ).restrict, ?_⟩
  intro K hK
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq : Subtype.val '' (pointLensShearPuncturedMap γ ⁻¹' K) = pointLensShearPreimage γ K := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
    · rintro ⟨hx, hIn⟩
      exact ⟨⟨x, hx⟩, hIn, rfl⟩
  rw [hEq]
  exact point_lens_shear_compact_preimage hγ hγ₁ hK

/-- The actual lens map is smooth at every point of the punctured image plane.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_map_smooth (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (pointLensShearMap γ) x := by
  have h0 : ContDiffAt ℝ ⊤ (fun p : ThinLensScreen => p 0) x := contDiffAt_piLp_apply 2
  have h1 : ContDiffAt ℝ ⊤ (fun p : ThinLensScreen => p 1) x := contDiffAt_piLp_apply 2
  have hN : ContDiffAt ℝ ⊤ (fun p : ThinLensScreen => ‖p‖ ^ 2) x := by
    have hEq : (fun p : ThinLensScreen => ‖p‖ ^ 2) = fun p => p 0 ^ 2 + p 1 ^ 2 :=
      funext point_lens_plane_norm_sq
    rw [hEq]
    exact (h0.pow 2).add (h1.pow 2)
  have hS := (contDiffAt_inv ℝ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x hN
  let F := fun p : ThinLensScreen => pointLensPlane ((1 - γ - (‖p‖ ^ 2)⁻¹) * p 0)
    ((1 + γ - (‖p‖ ^ 2)⁻¹) * p 1)
  have hF : ContDiffAt ℝ ⊤ F x := by
    apply contDiffAt_piLp' 2
    intro i
    fin_cases i
    · exact (contDiffAt_const.sub hS).mul h0
    · exact (contDiffAt_const.sub hS).mul h1
  exact hF.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds hx] with p hp
    exact point_lens_shear_map_coordinates γ hp)

private theorem shear_derivative_det_eq (γ : ℝ) (x : ThinLensScreen) :
    (fderiv ℝ (pointLensShearMap γ) x).det = (pointLensShearJacobian γ x).det := by
  have h := congrArg Inv.inv (point_lens_shear_signed_magnification_eq γ x)
  simpa only [thinLensSignedMagnification, thinLensSignedJacobian, ContinuousLinearMap.det,
    pointLensShearMap, inv_inv] using h

private theorem shear_det_continuous_at (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    ContinuousAt (fun p => (pointLensShearJacobian γ p).det) x := by
  have h := ContinuousLinearMap.continuous_det.continuousAt.comp
    ((point_lens_shear_map_smooth γ hx).continuousAt_fderiv (by simp))
  have hEq : (fun p => (fderiv ℝ (pointLensShearMap γ) p).det) = fun p => (pointLensShearJacobian γ p).det :=
    funext (shear_derivative_det_eq γ)
  rwa [← hEq]

/-- Noncritical image positions have a genuine local inverse branch of the physical lens.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_local_inverse (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0)
    (hDet : (pointLensShearJacobian γ x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph ThinLensScreen ThinLensScreen,
      x ∈ e.source ∧ (e : ThinLensScreen → ThinLensScreen) = pointLensShearMap γ := by
  let L := fderiv ℝ (pointLensShearMap γ) x
  have hL : L.det ≠ 0 := by dsimp [L]; rwa [shear_derivative_det_eq]
  let E := L.toContinuousLinearEquivOfDetNeZero hL
  have h : HasStrictFDerivAt (pointLensShearMap γ) (E : ThinLensScreen →L[ℝ] ThinLensScreen) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (point_lens_shear_map_smooth γ hx).hasStrictFDerivAt (by simp)
  exact ⟨h.toOpenPartialHomeomorph _, h.mem_toOpenPartialHomeomorph_source, h.toOpenPartialHomeomorph_coe⟩

private theorem shear_regular_det {γ : ℝ} {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ)
    (p : PointLensShearFiber γ y) : (pointLensShearJacobian γ p.1).det ≠ 0 := by
  intro h
  exact hy ⟨p.1, ⟨p.2.1, h⟩, p.2.2⟩

/-- A source outside the caustic has a finite image fibre: compactness plus isolated image positions.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_regular_fiber_finite {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ) : (pointLensShearPreimage γ {y}).Finite := by
  let S := pointLensShearPreimage γ {y}
  have hComp : IsCompact S := point_lens_shear_compact_preimage hγ hγ₁ isCompact_singleton
  apply hComp.finite
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro p hp
  let q : PointLensShearFiber γ y := ⟨p, hp⟩
  obtain ⟨e, heP, heMap⟩ := point_lens_shear_local_inverse γ hp.1 (shear_regular_det hy q)
  refine ⟨e.source, e.open_source, ?_⟩
  ext z
  constructor
  · intro hz
    apply mem_singleton_iff.mpr
    exact e.injOn hz.1 heP (by rw [heMap]; exact hz.2.2.trans hp.2.symm)
  · rintro rfl
    exact ⟨heP, hp⟩

/-- At a source outside the caustic, all sufficiently nearby fibres are in bijection via the
actual local inverse branches. A branch retains the sign of its image-to-source determinant.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_regular_fiber_locally_equiv {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ) :
    ∀ᶠ z in 𝓝 y, ∃ e : PointLensShearFiber γ y ≃ PointLensShearFiber γ z,
      ∀ p : PointLensShearFiber γ y,
        0 < (pointLensShearJacobian γ p.1).det ↔ 0 < (pointLensShearJacobian γ (e p).1).det := by
  classical
  let P := PointLensShearFiber γ y
  have hFinite := point_lens_shear_regular_fiber_finite hγ hγ₁ hy
  letI : Finite P := hFinite.to_subtype
  obtain ⟨U, hU, hDisjoint⟩ := hFinite.t2_separation
  have hE (p : P) := point_lens_shear_local_inverse γ p.2.1 (shear_regular_det hy p)
  choose E hEp hEm using hE
  let W (p : P) : Set ThinLensScreen := (E p).source ∩ U p.1 ∩ {x | x ≠ 0}
  have hWOpen (p : P) : IsOpen (W p) := ((E p).open_source.inter (hU p.1).2).inter (isClosed_singleton (x := (0 : ThinLensScreen))).isOpen_compl
  have hWPt (p : P) : p.1 ∈ W p := ⟨⟨hEp p, (hU p.1).1⟩, p.2.1⟩
  have hEy (p : P) : (E p) p.1 = y := by rw [hEm p]; exact p.2.2
  have hY (p : P) : y ∈ (E p).target := by rw [← hEy p]; exact (E p).map_source (hEp p)
  have hBack (p : P) : (E p).symm y = p.1 :=
    (congrArg (fun w : ThinLensScreen => (E p).symm w) (hEy p).symm).trans ((E p).left_inv (hEp p))
  have hBranch (p : P) : ContinuousAt (E p).symm y := (E p).continuousAt_symm (hY p)
  have hNear (p : P) : ∀ᶠ z in 𝓝 y,
      z ∈ (E p).target ∧ (E p).symm z ∈ W p ∧
        (0 < (pointLensShearJacobian γ p.1).det ↔ 0 < (pointLensShearJacobian γ ((E p).symm z)).det) := by
    have hT := (E p).open_target.mem_nhds (hY p)
    have hN := (hBranch p).eventually_mem ((hWOpen p).mem_nhds (by rw [hBack p]; exact hWPt p))
    have hJ := (shear_det_continuous_at γ p.2.1)
    have hCont : ContinuousAt (fun z => (pointLensShearJacobian γ ((E p).symm z)).det) y :=
      (by simpa only [hBack p] using hJ : ContinuousAt (fun z => (pointLensShearJacobian γ z).det) ((E p).symm y)).comp (hBranch p)
    by_cases hpos : 0 < (pointLensShearJacobian γ p.1).det
    · have hp : 0 < (pointLensShearJacobian γ ((E p).symm y)).det := by rw [hBack p]; exact hpos
      filter_upwards [hT, hN, hCont.eventually_mem (Ioi_mem_nhds hp)] with z hz hw hs
      exact ⟨hz, hw, iff_of_true hpos hs⟩
    · have hneg : (pointLensShearJacobian γ p.1).det < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (shear_regular_det hy p)
      have hn : (pointLensShearJacobian γ ((E p).symm y)).det < 0 := by rw [hBack p]; exact hneg
      filter_upwards [hT, hN, hCont.eventually_mem (Iio_mem_nhds hn)] with z hz hw hs
      exact ⟨hz, hw, iff_of_false hpos (not_lt_of_ge hs.le)⟩
  let Bad : Set {x : ThinLensScreen // x ≠ 0} := Subtype.val ⁻¹' (⋃ p : P, W p)ᶜ
  have hBad : IsClosed Bad := (isOpen_iUnion hWOpen).isClosed_compl.preimage continuous_subtype_val
  have hAvoid : y ∉ pointLensShearPuncturedMap γ '' Bad := by
    rintro ⟨p, hp, hEq⟩
    exact hp (mem_iUnion.mpr ⟨(⟨p.1, p.2, hEq⟩ : P), hWPt ⟨p.1, p.2, hEq⟩⟩)
  have hNoEscape : ∀ᶠ z in 𝓝 y, z ∉ pointLensShearPuncturedMap γ '' Bad :=
    ((point_lens_shear_punctured_proper hγ hγ₁).isClosedMap _ hBad).isOpen_compl.mem_nhds hAvoid
  filter_upwards [Filter.eventually_all.mpr hNear, hNoEscape] with z hZ hOut
  let G (p : P) : PointLensShearFiber γ z := ⟨(E p).symm z, (hZ p).2.1.2, by
    have hh := (E p).right_inv (hZ p).1
    rw [hEm p] at hh
    exact hh⟩
  have hInj : Function.Injective G := by
    intro p q h
    by_contra hpq
    have hVal : p.1 ≠ q.1 := fun he => hpq (Subtype.ext he)
    have hDis := hDisjoint p.2 q.2 hVal
    have hA := (hZ p).2.1.1.2
    have hB := (hZ q).2.1.1.2
    have hEq : (E p).symm z = (E q).symm z := congrArg Subtype.val h
    rw [← hEq] at hB
    exact Set.disjoint_left.mp hDis hA hB
  have hSurj : Function.Surjective G := by
    intro q
    have hIn : q.1 ∈ ⋃ p : P, W p := by
      by_contra hh
      exact hOut ⟨⟨q.1, q.2.1⟩, hh, q.2.2⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp hIn
    refine ⟨p, Subtype.ext ?_⟩
    have hEq : (E p) q.1 = z := by rw [hEm p]; exact q.2.2
    change (E p).symm z = q.1
    exact (congrArg (fun w : ThinLensScreen => (E p).symm w) hEq.symm).trans ((E p).left_inv hp.1.1)
  exact ⟨Equiv.ofBijective G ⟨hInj, hSurj⟩, fun p => (hZ p).2.2⟩

/-- The total number and the positive-Jacobian number are both locally constant off the caustic.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_regular_counts_locally {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {y : ThinLensScreen} (hy : y ∉ pointLensCausticSet γ) :
    ∀ᶠ z in 𝓝 y, Nat.card (PointLensShearFiber γ z) = Nat.card (PointLensShearFiber γ y) ∧
      Nat.card {p : PointLensShearFiber γ z // 0 < (pointLensShearJacobian γ p.1).det} =
        Nat.card {p : PointLensShearFiber γ y // 0 < (pointLensShearJacobian γ p.1).det} := by
  filter_upwards [point_lens_shear_regular_fiber_locally_equiv hγ hγ₁ hy] with z hz
  obtain ⟨e, he⟩ := hz
  exact ⟨Nat.card_congr e.symm, Nat.card_congr (e.subtypeEquiv he).symm⟩

end MathLibrary.MathematicalRelativity
