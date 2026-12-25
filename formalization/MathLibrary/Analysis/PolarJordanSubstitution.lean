import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.JordanRiemannSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polar substitution on a closed annular sector

The standard polar chart provides the Jacobian and injectivity after a shift
of the angle. The parameter edges are kept in the closed sector and their
images have Jordan zero area, including the origin and a full turn's seam.
-/

open BoxIntegral MeasureTheory Set Filter
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

private abbrev Plane := ℝ × ℝ

/-- The closed annular sector, with radius as the first chart coordinate. -/
def polarSector (r₀ r₁ θ₀ θ₁ : ℝ) : Set (ℝ × ℝ) :=
  polarCoord.symm '' (Icc r₀ r₁ ×ˢ Icc θ₀ θ₁)

private theorem polar_injOn_open_sector {r₀ r₁ θ₀ θ₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hwidth : θ₁ - θ₀ ≤ 2 * Real.pi) :
    InjOn polarCoord.symm (Ioo r₀ r₁ ×ˢ Ioo θ₀ θ₁) := by
  let m := θ₀ + Real.pi
  let shift (p : Plane) : Plane := (p.1, p.2 - m)
  have hchart {p : Plane} (hp : p ∈ Ioo r₀ r₁ ×ˢ Ioo θ₀ θ₁) :
      shift p ∈ polarCoord.symm.source := by
    change 0 < p.1 ∧ -Real.pi < p.2 - m ∧ p.2 - m < Real.pi
    exact ⟨hr₀.trans_lt hp.1.1, by dsimp [m]; linarith [hp.2.1],
      by dsimp [m]; linarith [hp.2.2]⟩
  intro p hp q hq heq
  have hrot (a : Plane) :
      polarCoord.symm (shift a) =
        ((polarCoord.symm a).1 * Real.cos m + (polarCoord.symm a).2 * Real.sin m,
         (polarCoord.symm a).2 * Real.cos m - (polarCoord.symm a).1 * Real.sin m) := by
    change (a.1 * Real.cos (a.2 - m), a.1 * Real.sin (a.2 - m)) =
      (a.1 * Real.cos a.2 * Real.cos m + a.1 * Real.sin a.2 * Real.sin m,
       a.1 * Real.sin a.2 * Real.cos m - a.1 * Real.cos a.2 * Real.sin m)
    rw [Real.cos_sub, Real.sin_sub, mul_add, mul_sub]
    simp only [mul_assoc]
  have hshift : shift p = shift q :=
    polarCoord.symm.injOn (hchart hp) (hchart hq) (by rw [hrot, hrot, heq])
  have hx := congrArg Prod.fst hshift
  have hy := congrArg Prod.snd hshift
  change p.1 = q.1 at hx
  change p.2 - m = q.2 - m at hy
  exact Prod.ext hx (by linarith only [hy])

private theorem polar_contDiff : ContDiff ℝ 1 (polarCoord.symm : Plane → Plane) := by
  change ContDiff ℝ 1 (fun p : Plane => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
  fun_prop

private theorem isOpen_polar_image_open_sector {r₀ r₁ θ₀ θ₁ : ℝ} (hr₀ : 0 ≤ r₀) :
    IsOpen (polarCoord.symm '' (Ioo r₀ r₁ ×ˢ Ioo θ₀ θ₁)) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨p, hp, rfl⟩
  have hdet : (fderivPolarCoordSymm p).det ≠ 0 := by
    rw [det_fderivPolarCoordSymm]
    exact (hr₀.trans_lt hp.1.1).ne'
  let E := ((fderivPolarCoordSymm p).toLinearMap.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 1 (polarCoord.symm : Plane → Plane) p := polar_contDiff.contDiffAt
  have hs : HasStrictFDerivAt polarCoord.symm (E : Plane →L[ℝ] Plane) p := by
    simpa only [E, (hasFDerivAt_polarCoord_symm p).fderiv] using
      hc.hasStrictFDerivAt (by decide)
  rw [← hs.map_nhds_eq_of_equiv]
  exact image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)

private theorem subset_boundary_image {Q : Set Plane}
    (hQ : IsClosed Q) :
    polarCoord.symm '' Q \ polarCoord.symm '' interior Q ⊆ polarCoord.symm '' frontier Q := by
  rintro _ ⟨⟨p, hp, rfl⟩, hpu⟩
  exact ⟨p, ⟨hQ.closure_eq.symm ▸ hp, fun hi => hpu (mem_image_of_mem _ hi)⟩, rfl⟩

/-- The closed sector is a compact Jordan region. Its boundary is contained
in the image of the parameter edges, which has Jordan zero area. -/
theorem polar_sector_geometry {r₀ r₁ θ₀ θ₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hθ : θ₀ ≤ θ₁) :
    let Q := Icc r₀ r₁ ×ˢ Icc θ₀ θ₁
    let D := polarSector r₀ r₁ θ₀ θ₁
    IsCompact D ∧ frontier D ⊆ polarCoord.symm '' frontier Q ∧
      HasJordanZeroArea (polarCoord.symm '' frontier Q) ∧ HasJordanZeroArea (frontier D) := by
  let Q := Icc r₀ r₁ ×ˢ Icc θ₀ θ₁
  let D := polarSector r₀ r₁ θ₀ θ₁
  obtain ⟨hQ, hQfr⟩ := compact_rectangle_and_jordan_null_frontier hr hθ
  have hD : IsCompact D := hQ.image continuous_polarCoord_symm
  have hQinterior : interior Q = Ioo r₀ r₁ ×ˢ Ioo θ₀ θ₁ := by
    simp only [Q, interior_prod_eq, interior_Icc]
  have hOpen : IsOpen (polarCoord.symm '' interior Q) := by
    rw [hQinterior]
    exact isOpen_polar_image_open_sector hr₀
  have hEdges : HasJordanZeroArea (polarCoord.symm '' frontier Q) :=
    hasJordanZeroArea_image_of_contDiffOn
      (hQ.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hQ.isClosed))
      isOpen_univ (subset_univ _) polar_contDiff.contDiffOn hQfr
  have hSub : frontier D ⊆ polarCoord.symm '' frontier Q := by
    have hi : polarCoord.symm '' interior Q ⊆ interior D :=
      interior_maximal (image_mono interior_subset) hOpen
    intro y hy
    have hyD : y ∈ D := hD.isClosed.closure_eq ▸ hy.1
    exact subset_boundary_image hQ.isClosed ⟨hyD, fun h => hy.2 (hi h)⟩
  have hDfr : IsCompact (frontier D) :=
    hD.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hD.isClosed)
  exact ⟨hD, hSub, hEdges,
    hasJordanZeroArea_of_isCompact_of_volume_eq_zero hDfr
      (measure_mono_null hSub hEdges.volume_eq_zero)⟩

private theorem ae_eq_of_subset_of_diff_covered {s t N : Set Plane}
    (hst : t ⊆ s) (hcov : s \ t ⊆ N) (hN : (volume : Measure Plane) N = 0) :
    s =ᵐ[volume] t := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with p hp
  exact propext ⟨fun hs => not_not.mp fun ht => hp (hcov ⟨hs, ht⟩), fun ht => hst ht⟩

private theorem setIntegral_polar_parameters {r₀ r₁ θ₀ θ₁ : ℝ} {W : Plane → ℝ}
    (hr : r₀ ≤ r₁) (hθ : θ₀ ≤ θ₁) (hW : ContinuousOn W (Icc r₀ r₁ ×ˢ Icc θ₀ θ₁)) :
    (∫ p in Icc r₀ r₁ ×ˢ Icc θ₀ θ₁, W p) =
      orientedIntegral (fun θ => orientedIntegral (fun r => W (r, θ)) r₀ r₁) θ₀ θ₁ := by
  have hSlice (θ : ℝ) (hθmem : θ ∈ Icc θ₀ θ₁) :
      ContinuousOn (fun r => W (r, θ)) (uIcc r₀ r₁) := by
    rw [uIcc_of_le hr]
    exact hW.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, hθmem⟩)
  have hOuterCont : ContinuousOn
      (fun θ => orientedIntegral (fun r => W (r, θ)) r₀ r₁) (Icc θ₀ θ₁) := by
    let g (θ : Icc θ₀ θ₁) (r : ℝ) : ℝ := W (projIcc r₀ r₁ hr r, θ)
    have hg : Continuous (Function.uncurry g) :=
      hW.comp_continuous ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨(projIcc r₀ r₁ hr p.2).property, p.1.property⟩)
    have hParam := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hg r₀ r₁
    apply continuousOn_iff_continuous_restrict.mpr
    convert hParam using 1
    funext θ
    change orientedIntegral (fun r => W (r, θ)) r₀ r₁ = ∫ r in r₀..r₁, g θ r
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (hSlice θ θ.property)]
    refine intervalIntegral.integral_congr fun r h => ?_
    change W (r, θ) = W (projIcc r₀ r₁ hr r, θ)
    rw [projIcc_of_mem hr (uIcc_of_le hr ▸ h)]
  have hWswap : ContinuousOn (fun p : Plane => W p.swap) (Icc θ₀ θ₁ ×ˢ Icc r₀ r₁) :=
    hW.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩)
  have hInt : IntegrableOn (fun p : Plane => W p.swap) (Icc θ₀ θ₁ ×ˢ Icc r₀ r₁)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hWswap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hInner (θ : ℝ) (hθmem : θ ∈ Icc θ₀ θ₁) :
      (∫ r in Icc r₀ r₁, W (r, θ)) = orientedIntegral (fun r => W (r, θ)) r₀ r₁ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
      orientedIntegral_eq_intervalIntegral_of_continuousOn (hSlice θ hθmem)]
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hInt]
  change (∫ θ in Icc θ₀ θ₁, ∫ r in Icc r₀ r₁, W (r, θ)) = _
  rw [setIntegral_congr_fun measurableSet_Icc hInner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hθ, ← orientedIntegral_eq_intervalIntegral_of_continuousOn
      (by simpa only [uIcc_of_le hθ] using hOuterCont)]

private theorem setIntegral_polar_sector {r₀ r₁ θ₀ θ₁ : ℝ} {f : Plane → ℝ}
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hθ : θ₀ ≤ θ₁) (hwidth : θ₁ - θ₀ ≤ 2 * Real.pi)
    (hf : ContinuousOn f (polarSector r₀ r₁ θ₀ θ₁)) :
    (∫ p in polarSector r₀ r₁ θ₀ θ₁, f p) =
      orientedIntegral (fun θ =>
        orientedIntegral (fun r => f (r * Real.cos θ, r * Real.sin θ) * r) r₀ r₁) θ₀ θ₁ := by
  let Q := Icc r₀ r₁ ×ˢ Icc θ₀ θ₁
  let U := Ioo r₀ r₁ ×ˢ Ioo θ₀ θ₁
  let W (p : Plane) := f (polarCoord.symm p) * p.1
  have hUinterior : interior Q = U := by simp only [Q, U, interior_prod_eq, interior_Icc]
  have hUQ : U ⊆ Q := hUinterior ▸ interior_subset
  have hUmeas : MeasurableSet U := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨_, hQfr⟩ := compact_rectangle_and_jordan_null_frontier hr hθ
  obtain ⟨_, _, hEdges, _⟩ := polar_sector_geometry hr₀ hr hθ
  have hQUsub : Q \ U ⊆ frontier Q := fun _ hp =>
    ⟨subset_closure hp.1, fun hi => hp.2 (hUinterior ▸ hi)⟩
  have hQU : Q =ᵐ[volume] U := ae_eq_of_subset_of_diff_covered hUQ hQUsub hQfr.volume_eq_zero
  have hDU : polarSector r₀ r₁ θ₀ θ₁ =ᵐ[volume] polarCoord.symm '' U := by
    apply ae_eq_of_subset_of_diff_covered (image_mono hUQ) _ hEdges.volume_eq_zero
    rw [← hUinterior]
    exact subset_boundary_image (isClosed_Icc.prod isClosed_Icc)
  have hW : ContinuousOn W Q :=
    (hf.comp continuous_polarCoord_symm.continuousOn (fun _ hp => mem_image_of_mem _ hp)).mul
      continuous_fst.continuousOn
  calc
    (∫ p in polarSector r₀ r₁ θ₀ θ₁, f p) =
        ∫ p in polarCoord.symm '' U, f p := by rw [Measure.restrict_congr_set hDU]
    _ = ∫ p in U, |(fderivPolarCoordSymm p).det| • f (polarCoord.symm p) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hUmeas
        (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
        (polar_injOn_open_sector hr₀ hwidth) f
    _ = ∫ p in U, W p := by
      refine setIntegral_congr_fun hUmeas fun p hp => ?_
      rw [det_fderivPolarCoordSymm, abs_of_pos (hr₀.trans_lt hp.1.1), smul_eq_mul, mul_comm]
    _ = ∫ p in Q, W p := by rw [Measure.restrict_congr_set hQU]
    _ = _ := setIntegral_polar_parameters hr hθ hW

/-- The polar formula for the actual rectangular Riemann integral of the
zero extension from a closed annular sector. The two integrals on the right
are Darboux integrals. Any bounding box is allowed. -/
theorem polar_sector_has_riemann_integral {r₀ r₁ θ₀ θ₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hθ : θ₀ ≤ θ₁) (hwidth : θ₁ - θ₀ ≤ 2 * Real.pi)
    (J : Box (Fin 2))
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' polarSector r₀ r₁ θ₀ θ₁ ⊆ J.Icc)
    (hf : ContinuousOn f (polarSector r₀ r₁ θ₀ θ₁)) :
    let D := polarSector r₀ r₁ θ₀ θ₁
    HasIntegral J IntegrationParams.Riemann
      (((Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' D).indicator (f ∘ Homeomorph.finTwoArrow))
      (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul
      (orientedIntegral (fun θ =>
        orientedIntegral (fun r => f (r * Real.cos θ, r * Real.sin θ) * r) r₀ r₁) θ₀ θ₁) := by
  obtain ⟨hD, _, _, hDfr⟩ := polar_sector_geometry hr₀ hr hθ
  rw [← setIntegral_polar_sector hr₀ hr hθ hwidth hf]
  exact has_riemann_integral_jordan_weight J hD.isBounded hDfr
    (hD.isClosed.closure_eq.symm ▸ hf) (hD.isClosed.closure_eq.symm ▸ hJ)

/-- The Jordan area of the closed annular sector and its iterated Darboux
integral of the radial weight have the same explicit value. -/
theorem polar_sector_jordan_area {r₀ r₁ θ₀ θ₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hθ : θ₀ ≤ θ₁) (hwidth : θ₁ - θ₀ ≤ 2 * Real.pi)
    (J : Box (Fin 2))
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' polarSector r₀ r₁ θ₀ θ₁ ⊆ J.Icc) :
    jordanAreaOnBox J (polarSector r₀ r₁ θ₀ θ₁) = (r₁ ^ 2 - r₀ ^ 2) / 2 * (θ₁ - θ₀) ∧
    (r₁ ^ 2 - r₀ ^ 2) / 2 * (θ₁ - θ₀) =
      orientedIntegral (fun _ => orientedIntegral (fun r => r) r₀ r₁) θ₀ θ₁ := by
  have hJvalue := (polar_sector_has_riemann_integral hr₀ hr hθ hwidth J hJ
    (f := fun _ => (1 : ℝ)) continuousOn_const).integral_eq
  have hA : jordanAreaOnBox J (polarSector r₀ r₁ θ₀ θ₁) =
      orientedIntegral (fun _ => orientedIntegral (fun r => r) r₀ r₁) θ₀ θ₁ := by
    simpa only [jordanAreaOnBox, Function.const_comp, Function.comp_def, one_mul] using hJvalue
  have hInner : orientedIntegral (fun r => r) r₀ r₁ = (r₁ ^ 2 - r₀ ^ 2) / 2 := by
    have hId : ContinuousOn (fun r : ℝ => r) (uIcc r₀ r₁) := continuous_id.continuousOn
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hId, integral_id]
  have hIter : orientedIntegral (fun _ => orientedIntegral (fun r => r) r₀ r₁) θ₀ θ₁ =
      (r₁ ^ 2 - r₀ ^ 2) / 2 * (θ₁ - θ₀) := by
    rw [hInner, orientedIntegral_eq_intervalIntegral_of_continuousOn continuousOn_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  exact ⟨hA.trans hIter, hIter.symm⟩

end MathLibrary.Analysis
