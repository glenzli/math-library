import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.JordanRiemannSubstitution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Triangular change of variables for a Jordan integral

The derivatives are continuous representatives on the closed parameter
sets. The result derives the image geometry and the two signed factors
in the Jacobian from that data.
-/

open BoxIntegral MeasureTheory Set Filter
open scoped Interval Topology Matrix

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

private abbrev Plane := ℝ × ℝ

/-- The map whose first output depends only on the first input. -/
def triangularPlaneMap (φ : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (φ p.1, ψ p)

/-- The differential with the first scalar derivative in its first row. -/
noncomputable def triangularPlaneDifferential (u : ℝ) (v : (ℝ × ℝ) →L[ℝ] ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (u • ContinuousLinearMap.fst ℝ ℝ ℝ).prod v

/-- The signed triangular Jacobian is the product of the two diagonal entries. -/
theorem triangularPlaneDifferential_det (u : ℝ) (v : (ℝ × ℝ) →L[ℝ] ℝ) :
    (triangularPlaneDifferential u v).det = u * v (0, 1) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  have hm : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (triangularPlaneDifferential u v).toLinearMap = !![u, 0; v (1, 0), v (0, 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triangularPlaneDifferential, LinearMap.toMatrix_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rw [hm, Matrix.det_fin_two_of]
  ring

private theorem triangularPlaneMap_hasFDerivWithinAt {a b c d : ℝ} {φ φ' : ℝ → ℝ} {ψ : Plane → ℝ}
    {ψ' : Plane → Plane →L[ℝ] ℝ} {p : Plane}
    (hφ : HasDerivWithinAt φ (φ' p.1) (Icc a b) p.1)
    (hψ : HasFDerivWithinAt ψ (ψ' p) (Icc a b ×ˢ Icc c d) p) :
    HasFDerivWithinAt (triangularPlaneMap φ ψ) (triangularPlaneDifferential (φ' p.1) (ψ' p))
      (Icc a b ×ˢ Icc c d) p := by
  have hf : HasFDerivWithinAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (Icc a b ×ˢ Icc c d) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  have hφc := hφ.comp_hasFDerivWithinAt p hf (fun _ h => h.1)
  exact hφc.prodMk hψ

private theorem triangularPlaneDifferential_continuousOn {a b c d : ℝ}
    {φ' : ℝ → ℝ} {ψ' : Plane → Plane →L[ℝ] ℝ}
    (hφ : ContinuousOn φ' (Icc a b)) (hψ : ContinuousOn ψ' (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : Plane => triangularPlaneDifferential (φ' p.1) (ψ' p)) (Icc a b ×ˢ Icc c d) := by
  have hf := hφ.comp continuous_fst.continuousOn (fun _ h => h.1 :
    MapsTo Prod.fst (Icc a b ×ˢ Icc c d) (Icc a b))
  let he : ((Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) ≃L[ℝ] (Plane →L[ℝ] Plane) :=
    ContinuousLinearMap.prodL ℝ
  have hleft : ContinuousOn (fun p : Plane => φ' p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Icc a b ×ˢ Icc c d) := hf.smul continuousOn_const
  have hProd := he.continuous.comp_continuousOn (hleft.prodMk hψ)
  simpa only [triangularPlaneDifferential, Function.comp_def, he, ContinuousLinearMap.prodL_apply] using hProd

private theorem continuous_nonzero_sign {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hS : IsPreconnected S) (hne : S.Nonempty) (hf : ContinuousOn f S) (hnz : ∀ x ∈ S, f x ≠ 0) :
    (∀ x ∈ S, 0 < f x) ∨ (∀ x ∈ S, f x < 0) := by
  have hconnected := (hS.image f hf).ordConnected
  obtain ⟨x, hx⟩ := hne
  rcases lt_or_gt_of_ne (hnz x hx) with hxneg | hxpos
  · right
    intro y hy
    by_contra! hyn
    obtain ⟨z, hz, hz0⟩ := hconnected.out (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hxneg.le, hyn⟩)
    exact hnz z hz hz0
  · left
    intro y hy
    by_contra! hyn
    obtain ⟨z, hz, hz0⟩ := hconnected.out (mem_image_of_mem f hy) (mem_image_of_mem f hx)
      (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨hyn, hxpos.le⟩)
    exact hnz z hz hz0

private theorem monotone_or_antitone_of_fixed_sign {l r : ℝ} {f f' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc l r)) (hd : ∀ x ∈ Icc l r, HasDerivWithinAt f (f' x) (Icc l r) x)
    (hs : (∀ x ∈ Icc l r, 0 < f' x) ∨ (∀ x ∈ Icc l r, f' x < 0)) :
    StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r) := by
  have hi (x : ℝ) (hx : x ∈ interior (Icc l r)) : HasDerivWithinAt f (f' x) (interior (Icc l r)) x :=
    (hd x (interior_subset hx)).mono interior_subset
  rcases hs with hpos | hneg
  · exact Or.inl (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc hi
      (fun x hx => hpos x (interior_subset hx)))
  · exact Or.inr (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hc hi
      (fun x hx => hneg x (interior_subset hx)))

private theorem injectiveOn_and_interval_image {l r : ℝ} {f : ℝ → ℝ}
    (hlr : l ≤ r) (hc : ContinuousOn f (Icc l r)) (h : StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r)) :
    InjOn f (Icc l r) ∧ f '' Icc l r = uIcc (f l) (f r) := by
  have hl := left_mem_Icc.mpr hlr
  have hr := right_mem_Icc.mpr hlr
  rcases h with h | h
  · refine ⟨h.injOn, ?_⟩
    rw [ContinuousOn.image_Icc_of_monotoneOn hlr hc h.monotoneOn, uIcc_of_le (h.monotoneOn hl hr hlr)]
  · refine ⟨h.injOn, ?_⟩
    rw [ContinuousOn.image_Icc_of_antitoneOn hlr hc h.antitoneOn, uIcc_of_ge (h.antitoneOn hl hr hlr)]

private theorem exists_continuousOn_image_inverse {S : Set ℝ} {f : ℝ → ℝ}
    (hc : IsCompact S) (hf : ContinuousOn f S) (hinj : InjOn f S) :
    ∃ g : ℝ → ℝ, ContinuousOn g (f '' S) ∧ ∀ x ∈ f '' S, g x ∈ S ∧ f (g x) = x := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let e := Equiv.Set.imageOfInjOn f S hinj
  have hE : Continuous e := (continuousOn_iff_continuous_restrict.mp hf).subtype_mk _
  let k := e.toHomeomorphOfContinuousClosed hE hE.isClosedMap
  let g (x : ℝ) := if hx : x ∈ f '' S then (k.symm ⟨x, hx⟩ : ℝ) else 0
  refine ⟨g, continuousOn_iff_continuous_restrict.mpr ?_, ?_⟩
  · have h : (f '' S).restrict g = (fun x : f '' S => (k.symm x : ℝ)) := by
      funext x
      simp only [Set.restrict_apply, g, dif_pos x.property]
    rw [h]
    exact continuous_subtype_val.comp k.symm.continuous
  · intro x hx
    rw [show g x = (k.symm ⟨x, hx⟩ : ℝ) from dif_pos hx]
    exact ⟨(k.symm ⟨x, hx⟩).property, congrArg Subtype.val (k.apply_symm_apply ⟨x, hx⟩)⟩

private theorem vertical_slice_derivative {a b c d s t : ℝ} {ψ : Plane → ℝ}
    {ψ' : Plane → Plane →L[ℝ] ℝ}
    (hψ : ∀ p ∈ Icc a b ×ˢ Icc c d, HasFDerivWithinAt ψ (ψ' p) (Icc a b ×ˢ Icc c d) p)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    HasDerivWithinAt (fun y => ψ (s, y)) (ψ' (s, t) (0, 1)) (Icc c d) t := by
  have hst : HasDerivAt (fun y => (s, y)) ((0, 1) : Plane) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  exact (hψ (s, t) ⟨hs, ht⟩).comp_hasDerivWithinAt t hst.hasDerivWithinAt (fun _ h => ⟨hs, h⟩)

private theorem triangular_image_frontier {R : Set Plane} {T : Plane → Plane} {D : Plane → Plane →L[ℝ] Plane}
    (hR : IsCompact R) (hRfr : HasJordanZeroArea (frontier R)) (hC : ContinuousOn D R)
    (hD : ∀ p ∈ R, HasFDerivWithinAt T (D p) R p) (hnz : ∀ p ∈ R, (D p).det ≠ 0) :
    IsCompact (T '' R) ∧ HasJordanZeroArea (frontier (T '' R)) := by
  letI : (volume : Measure Plane).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  have hTc : ContinuousOn T R := fun p hp => (hD p hp).continuousWithinAt
  have hK := hR.image_of_continuousOn hTc
  have hAt (p : Plane) (hp : p ∈ interior R) : HasFDerivAt T (D p) p :=
    (hD p (interior_subset hp)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  have hEq : EqOn (fderiv ℝ T) D (interior R) := fun p hp => (hAt p hp).fderiv
  have hDiff : ContDiffOn ℝ 1 T (interior R) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_interior).mpr
      ⟨fun p hp => (hAt p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr ((hC.mono interior_subset).congr fun _ hp => hEq hp)
  have hSub : frontier (T '' R) ⊆ T '' frontier R := by
    intro y hy
    have hyK : y ∈ T '' R := by simpa only [hK.isClosed.closure_eq] using hy.1
    obtain ⟨p, hp, rfl⟩ := hyK
    refine ⟨p, ⟨subset_closure hp, ?_⟩, rfl⟩
    intro hpI
    let E := ((D p).toLinearMap.equivOfDetNeZero (hnz p hp)).toContinuousLinearEquiv
    have hDeriv : HasStrictFDerivAt T (E : Plane →L[ℝ] Plane) p := by
      simpa only [E, hEq hpI] using
        (hDiff.contDiffAt (isOpen_interior.mem_nhds hpI)).hasStrictFDerivAt (by decide)
    apply hy.2
    apply mem_interior_iff_mem_nhds.mpr
    rw [← hDeriv.map_nhds_eq_of_equiv]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp hpI)
  have hfsub : frontier R ⊆ R := frontier_subset_iff_isClosed.mpr hR.isClosed
  have hdif : DifferentiableOn ℝ T (frontier R) := fun x hx =>
    ((hD x (hfsub hx)).mono hfsub).differentiableWithinAt
  have hKm := measure_mono_null hSub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdif hRfr.volume_eq_zero)
  exact ⟨hK, hasJordanZeroArea_of_isCompact_of_volume_eq_zero
    (hK.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hK.isClosed)) hKm⟩


private theorem continuousOn_inner_darboux {a b c d : ℝ} {w : Plane → ℝ}
    (hcd : c ≤ d) (hw : ContinuousOn w (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s => orientedIntegral (fun t => w (s, t)) c d) (Icc a b) := by
  let g (s : Icc a b) (t : ℝ) := w (s, projIcc c d hcd t)
  have hC : Continuous (Function.uncurry g) :=
    hw.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))) (fun x => by
        exact ⟨x.1.property, (projIcc c d hcd x.2).property⟩)
  have hInt := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hC c d
  apply continuousOn_iff_continuous_restrict.mpr
  convert hInt using 1
  funext s
  change orientedIntegral (fun t => w (s, t)) c d = ∫ t in c..d, g s t
  have hSlice : ContinuousOn (fun t => w (s, t)) (uIcc c d) := by
    rw [uIcc_of_le hcd]
    exact hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨s.property, ht⟩)
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hSlice]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hcd] at ht
  change w (s, t) = w (s, projIcc c d hcd t)
  rw [projIcc_of_mem hcd ht]

private theorem setIntegral_rectangle_eq_iterated_darboux {a b c d : ℝ} {w : Plane → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hw : ContinuousOn w (Icc a b ×ˢ Icc c d)) :
    (∫ p in Icc a b ×ˢ Icc c d, w p) =
      orientedIntegral (fun s => orientedIntegral (fun t => w (s, t)) c d) a b := by
  have hI : IntegrableOn w (Icc a b ×ˢ Icc c d) (volume : Measure Plane) :=
    hw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIprod : IntegrableOn w (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hI
  have hOuter (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in Icc c d, w (s, t)) = orientedIntegral (fun t => w (s, t)) c d := by
    have hSlice : ContinuousOn (fun t => w (s, t)) (uIcc c d) := by
      rw [uIcc_of_le hcd]
      exact hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hs, ht⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
      ← orientedIntegral_eq_intervalIntegral_of_continuousOn hSlice]
  rw [Measure.volume_eq_prod, setIntegral_prod w hIprod,
    setIntegral_congr_fun measurableSet_Icc hOuter, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← orientedIntegral_eq_intervalIntegral_of_continuousOn
      (by simpa only [uIcc_of_le hab] using continuousOn_inner_darboux hcd hw)]

/-- Triangular substitution for a closed parameter rectangle. Continuous
derivative data suffice on that rectangle, including the case of a
degenerate side. The right-hand side is an iterated Darboux integral. -/
theorem triangular_structure_jordan_substitution {a b c d : ℝ}
    {φ φ' : ℝ → ℝ} {ψ f : ℝ × ℝ → ℝ} {ψ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hφ : ∀ s ∈ Icc a b, HasDerivWithinAt φ (φ' s) (Icc a b) s)
    (hφc : ContinuousOn φ' (Icc a b)) (hφnz : ∀ s ∈ Icc a b, φ' s ≠ 0)
    (hψ : ∀ p ∈ Icc a b ×ˢ Icc c d, HasFDerivWithinAt ψ (ψ' p) (Icc a b ×ˢ Icc c d) p)
    (hψc : ContinuousOn ψ' (Icc a b ×ˢ Icc c d))
    (hψnz : ∀ p ∈ Icc a b ×ˢ Icc c d, ψ' p (0, 1) ≠ 0)
    (hf : ContinuousOn f (triangularPlaneMap φ ψ '' (Icc a b ×ˢ Icc c d))) :
    let R := Icc a b ×ˢ Icc c d
    let T := triangularPlaneMap φ ψ
    let Ω := T '' R
    let D (p : Plane) := triangularPlaneDifferential (φ' p.1) (ψ' p)
    let W (p : Plane) := f (T p) * |φ' p.1 * ψ' p (0, 1)|
    (∀ p ∈ R, HasFDerivWithinAt T (D p) R p ∧
      HasDerivWithinAt (fun t => ψ (p.1, t)) (ψ' p (0, 1)) (Icc c d) p.2 ∧
      (D p).det = φ' p.1 * ψ' p (0, 1) ∧
      (a < b → c < d → (fderivWithin ℝ T R p).det = φ' p.1 * ψ' p (0, 1))) ∧
      ((∀ s ∈ Icc a b, 0 < φ' s) ∨ ∀ s ∈ Icc a b, φ' s < 0) ∧
      ((∀ p ∈ R, 0 < ψ' p (0, 1)) ∨ ∀ p ∈ R, ψ' p (0, 1) < 0) ∧
      InjOn T R ∧ Prod.fst '' Ω = uIcc (φ a) (φ b) ∧
      (∃ inv : ℝ → ℝ, ContinuousOn inv (uIcc (φ a) (φ b)) ∧
        ContinuousOn (fun x => ψ (inv x, c)) (uIcc (φ a) (φ b)) ∧
        ContinuousOn (fun x => ψ (inv x, d)) (uIcc (φ a) (φ b)) ∧
        ∀ x ∈ uIcc (φ a) (φ b), inv x ∈ Icc a b ∧ φ (inv x) = x ∧
          {y : ℝ | (x, y) ∈ Ω} = uIcc (ψ (inv x, c)) (ψ (inv x, d))) ∧
      IsCompact Ω ∧ HasJordanZeroArea (frontier Ω) ∧
      (∃ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' Ω ⊆ J.Icc) ∧
      ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' Ω ⊆ J.Icc →
        jordanIntegralOnBox J Ω f =
          orientedIntegral (fun s => orientedIntegral (fun t => W (s, t)) c d) a b := by
  intro R T Ω D W
  letI : (volume : Measure Plane).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hc : c ∈ Icc c d := left_mem_Icc.mpr hcd
  have hφCont : ContinuousOn φ (Icc a b) := fun s hs => (hφ s hs).continuousWithinAt
  have hψCont : ContinuousOn ψ R := fun p hp => (hψ p hp).continuousWithinAt
  have hPt : ContinuousOn (fun p : Plane => ψ' p (0, 1)) R := hψc.clm_apply continuousOn_const
  have hΦsign := continuous_nonzero_sign (convex_Icc a b).isPreconnected ⟨a, ha⟩ hφc hφnz
  have hΨsign := continuous_nonzero_sign ((convex_Icc a b).prod (convex_Icc c d)).isPreconnected
    ⟨(a, c), ha, hc⟩ hPt hψnz
  obtain ⟨hΦinj, hΦimage⟩ := injectiveOn_and_interval_image hab hφCont
    (monotone_or_antitone_of_fixed_sign hφCont hφ hΦsign)
  have hVertical (s : ℝ) (hs : s ∈ Icc a b) :
      InjOn (fun t => ψ (s, t)) (Icc c d) ∧ (fun t => ψ (s, t)) '' Icc c d =
        uIcc (ψ (s, c)) (ψ (s, d)) := by
    have hDc (t : ℝ) (ht : t ∈ Icc c d) := vertical_slice_derivative hψ hs ht
    have hC : ContinuousOn (fun t => ψ (s, t)) (Icc c d) := fun t ht => (hDc t ht).continuousWithinAt
    have hS : (∀ t ∈ Icc c d, 0 < ψ' (s, t) (0, 1)) ∨ ∀ t ∈ Icc c d, ψ' (s, t) (0, 1) < 0 :=
      hΨsign.elim (fun h => Or.inl fun t ht => h (s, t) ⟨hs, ht⟩)
        (fun h => Or.inr fun t ht => h (s, t) ⟨hs, ht⟩)
    exact injectiveOn_and_interval_image hcd hC (monotone_or_antitone_of_fixed_sign hC hDc hS)
  have hInj : InjOn T R := by
    rintro ⟨s₁, t₁⟩ hp ⟨s₂, t₂⟩ hq he
    have hs : s₁ = s₂ := hΦinj hp.1 hq.1 (congrArg Prod.fst he)
    subst s₂
    have ht := (hVertical s₁ hp.1).1 hp.2 hq.2 (congrArg Prod.snd he)
    exact Prod.ext rfl ht
  have hProj : Prod.fst '' Ω = uIcc (φ a) (φ b) := by
    rw [← hΦimage]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := hx
      obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨p.1, hp.1, he⟩
    · intro hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨T (s, c), ⟨(s, c), ⟨hs, hc⟩, rfl⟩, rfl⟩
  have hSlice :
      ∃ inv : ℝ → ℝ, ContinuousOn inv (uIcc (φ a) (φ b)) ∧
        ContinuousOn (fun x => ψ (inv x, c)) (uIcc (φ a) (φ b)) ∧
        ContinuousOn (fun x => ψ (inv x, d)) (uIcc (φ a) (φ b)) ∧
        ∀ x ∈ uIcc (φ a) (φ b), inv x ∈ Icc a b ∧ φ (inv x) = x ∧
          {y : ℝ | (x, y) ∈ Ω} = uIcc (ψ (inv x, c)) (ψ (inv x, d)) := by
    obtain ⟨inv, hC, hi⟩ := exists_continuousOn_image_inverse isCompact_Icc hφCont hΦinj
    rw [hΦimage] at hC hi
    have hd := right_mem_Icc.mpr hcd
    refine ⟨inv, hC, hψCont.comp (hC.prodMk continuousOn_const) (fun _ hx => ⟨(hi _ hx).1, hc⟩),
      hψCont.comp (hC.prodMk continuousOn_const) (fun _ hx => ⟨(hi _ hx).1, hd⟩), ?_⟩
    intro x hx
    obtain ⟨hx', hxEq⟩ := hi x hx
    refine ⟨hx', hxEq, ?_⟩
    rw [← (hVertical (inv x) hx').2]
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp, he⟩ := hy
      have heX : φ p.1 = x := congrArg Prod.fst he
      have hEq := hΦinj hp.1 hx' (heX.trans hxEq.symm)
      refine ⟨p.2, hp.2, ?_⟩
      exact hEq ▸ congrArg Prod.snd he
    · rintro ⟨t, ht, he⟩
      exact ⟨(inv x, t), ⟨hx', ht⟩, Prod.ext hxEq he⟩
  have hder (p : Plane) (hp : p ∈ R) : HasFDerivWithinAt T (D p) R p :=
    triangularPlaneMap_hasFDerivWithinAt (hφ p.1 hp.1) (hψ p hp)
  have hdet (p : Plane) : (D p).det = φ' p.1 * ψ' p (0, 1) :=
    triangularPlaneDifferential_det _ _
  have hdetnz (p : Plane) (hp : p ∈ R) : (D p).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (hφnz _ hp.1) (hψnz p hp)
  obtain ⟨hR, hRfr⟩ := compact_rectangle_and_jordan_null_frontier hab hcd
  obtain ⟨hΩ, hΩfr⟩ := triangular_image_frontier (show IsCompact R from hR) hRfr
    (triangularPlaneDifferential_continuousOn hφc hψc) hder hdetnz
  have hTc : ContinuousOn T R := fun p hp => (hder p hp).continuousWithinAt
  have hF : ContinuousOn (f ∘ T) R := hf.comp hTc (fun p hp => mem_image_of_mem T hp)
  have hWeight : ContinuousOn W R :=
    hF.mul (((hφc.comp continuous_fst.continuousOn (fun _ hx => hx.1)).mul hPt).abs)
  have hCanonical (p : Plane) (hp : p ∈ R) (ha' : a < b) (hc' : c < d) :
      (fderivWithin ℝ T R p).det = φ' p.1 * ψ' p (0, 1) := by
    rw [(hder p hp).fderivWithin (((uniqueDiffOn_Icc ha').prod (uniqueDiffOn_Icc hc')) p hp), hdet]
  refine ⟨fun p hp => ⟨hder p hp, vertical_slice_derivative hψ hp.1 hp.2, hdet p, hCanonical p hp⟩,
    hΦsign, hΨsign, hInj, hProj, hSlice, hΩ, hΩfr, exists_bounding_box_of_isCompact hΩ, ?_⟩
  intro J hJ
  calc
    jordanIntegralOnBox J Ω f = ∫ p in Ω, f p :=
      jordanIntegralOnBox_eq_setIntegral J hΩ.isBounded hΩfr
        (by rw [hΩ.isClosed.closure_eq]; exact hf) (by rwa [hΩ.isClosed.closure_eq])
    _ = ∫ p in R, W p := by
      simpa only [hdet, W, smul_eq_mul, mul_comm] using
        integral_image_eq_integral_abs_det_fderiv_smul volume hR.isClosed.measurableSet hder hInj f
    _ = _ := setIntegral_rectangle_eq_iterated_darboux hab hcd hWeight

end MathLibrary.Analysis
