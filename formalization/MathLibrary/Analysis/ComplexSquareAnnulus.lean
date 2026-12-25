import MathLibrary.Analysis.JordanRiemannSubstitution
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Complex squaring on a closed annulus

The real and imaginary coordinates preserve planar Lebesgue measure.
The absolute Jacobian integral is evaluated in polar coordinates on the
source annulus, and each point of the image has two opposite preimages.
-/

open Set Metric MeasureTheory BoxIntegral
open scoped BigOperators ENNReal Matrix Real

namespace MathLibrary.Analysis

noncomputable section

private abbrev Plane := ℝ × ℝ

private abbrev closedAnnulus (a b : ℝ) : Set ℂ := {z | ‖z‖ ∈ Icc a b}

private abbrev fromPlane : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph

private abbrev planeAnnulus (a b : ℝ) : Set Plane := fromPlane ⁻¹' closedAnnulus a b

private theorem fromPlane_preserves_volume : MeasurePreserving (⇑fromPlane) :=
  Complex.volume_preserving_equiv_real_prod.symm

private theorem closedAnnulus_eq_diff (a b : ℝ) :
    closedAnnulus a b = closedBall (0 : ℂ) b \ ball 0 a := by
  ext z
  simp [closedAnnulus, mem_closedBall, mem_ball, dist_zero_right, and_comm]

private theorem closedAnnulus_compact (a b : ℝ) : IsCompact (closedAnnulus a b) := by
  rw [closedAnnulus_eq_diff]
  have h : IsCompact (closedBall (0 : ℂ) b) := isCompact_closedBall 0 b
  exact h.diff isOpen_ball

private theorem closedAnnulus_frontier_null (a b : ℝ) : volume (frontier (closedAnnulus a b)) = 0 := by
  have hOpen : IsOpen {z : ℂ | ‖z‖ ∈ Ioo a b} := isOpen_Ioo.preimage continuous_norm
  have hInterior : {z : ℂ | ‖z‖ ∈ Ioo a b} ⊆ interior (closedAnnulus a b) :=
    interior_maximal (fun _ hz => Ioo_subset_Icc_self hz) hOpen
  have hSpheres : frontier (closedAnnulus a b) ⊆ sphere (0 : ℂ) a ∪ sphere 0 b := by
    intro z hz
    have hAnn : z ∈ closedAnnulus a b :=
      frontier_subset_iff_isClosed.mpr (closedAnnulus_compact a b).isClosed hz
    have hBounds : a ≤ ‖z‖ ∧ ‖z‖ ≤ b := hAnn
    have hNotStrict : ¬(a < ‖z‖ ∧ ‖z‖ < b) := fun ht => hz.2 (hInterior ht)
    rcases not_and_or.mp hNotStrict with ha | hb
    · exact Or.inl (by simpa only [mem_sphere, dist_zero_right] using le_antisymm (le_of_not_gt ha) hBounds.1)
    · exact Or.inr (by simpa only [mem_sphere, dist_zero_right] using le_antisymm hBounds.2 (le_of_not_gt hb))
  exact measure_mono_null hSpheres (measure_union_null
    (Measure.addHaar_sphere volume (0 : ℂ) a) (Measure.addHaar_sphere volume (0 : ℂ) b))

private theorem planeAnnulus_compactJordan (a b : ℝ) :
    IsCompact (planeAnnulus a b) ∧ HasJordanZeroArea (frontier (planeAnnulus a b)) := by
  have hk : IsCompact (planeAnnulus a b) := fromPlane.isCompact_preimage.mpr (closedAnnulus_compact a b)
  have hsub := frontier_subset_iff_isClosed.mpr hk.isClosed
  have hμ : volume (frontier (planeAnnulus a b)) = 0 := by
    change volume (frontier (fromPlane ⁻¹' closedAnnulus a b)) = 0
    rw [← fromPlane.preimage_frontier, fromPlane_preserves_volume.measure_preimage
      (isClosed_frontier.measurableSet.nullMeasurableSet : NullMeasurableSet (frontier (closedAnnulus a b)) volume),
      closedAnnulus_frontier_null]
  exact ⟨hk, hasJordanZeroArea_of_isCompact_of_volume_eq_zero (hk.of_isClosed_subset isClosed_frontier hsub) hμ⟩

private theorem square_mem_big_annulus {z : ℂ} (hz : z ∈ closedAnnulus 1 2) : z ^ 2 ∈ closedAnnulus 1 4 := by
  have hBounds : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := hz
  change 1 ≤ ‖z ^ 2‖ ∧ ‖z ^ 2‖ ≤ 4
  rw [norm_pow]
  constructor <;> nlinarith [norm_nonneg z, hBounds.1, hBounds.2]

/-- On the closed source annulus squaring has exactly the closed target
annulus as image. The fiber at each image point consists of two distinct
opposite points of the source annulus. -/
theorem complex_square_closed_annulus_fibers :
    let A : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
    let B : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4}
    (fun z : ℂ => z ^ 2) '' A = B ∧
      (∀ w ∈ B, ∃ z ∈ A, z ^ 2 = w ∧ z ≠ -z ∧ {u ∈ A | u ^ 2 = w} = {z, -z}) ∧
      ¬ InjOn (fun z : ℂ => z ^ 2) A := by
  have hFibers (w : ℂ) (hw : w ∈ closedAnnulus 1 4) :
      ∃ z ∈ closedAnnulus 1 2, z ^ 2 = w ∧ z ≠ -z ∧
        {u ∈ closedAnnulus 1 2 | u ^ 2 = w} = {z, -z} := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < (2 : ℕ))
    have hBounds : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 := hw
    rw [← hz, norm_pow] at hBounds
    have hzA : z ∈ closedAnnulus 1 2 := by
      change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2
      constructor <;> nlinarith [norm_nonneg z, hBounds.1, hBounds.2]
    have hzpos : 1 ≤ ‖z‖ := hzA.1
    have hzNeg : z ≠ -z := by
      intro h
      have h0 := CharZero.eq_neg_self_iff.mp h
      rw [h0, norm_zero] at hzpos
      norm_num at hzpos
    refine ⟨z, hzA, hz, hzNeg, ?_⟩
    ext u
    constructor
    · rintro ⟨_, hu⟩
      simpa only [mem_insert_iff, mem_singleton_iff] using
        (sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hz.symm))
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨hzA, hz⟩
      · exact ⟨by simpa only [closedAnnulus, mem_setOf_eq, norm_neg] using hzA,
          by simpa only [neg_sq] using hz⟩
  refine ⟨?_, hFibers, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact square_mem_big_annulus hz
    · intro hw
      obtain ⟨z, hz, heq, _, _⟩ := hFibers w hw
      exact ⟨z, hz, heq⟩
  · intro hinj
    have hOne : (1 : ℂ) ∈ closedAnnulus 1 2 := by simp [closedAnnulus]
    have hNeg : (-1 : ℂ) ∈ closedAnnulus 1 2 := by simp [closedAnnulus]
    have hEq := hinj hOne hNeg (show (1 : ℂ) ^ 2 = (-1) ^ 2 by norm_num)
    norm_num at hEq

private def squareInRealCoordinates (p : Plane) : Plane := (p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2)

private theorem square_coordinates (z : ℂ) :
    squareInRealCoordinates (Complex.equivRealProdCLM z) = Complex.equivRealProdCLM (z ^ 2) := by
  apply Prod.ext
  · change z.re ^ 2 - z.im ^ 2 = (z ^ 2).re
    simp [pow_two, Complex.mul_re]
  · change 2 * z.re * z.im = (z ^ 2).im
    simp [pow_two, Complex.mul_im]
    ring

private theorem fromPlane_norm_sq (p : Plane) : ‖fromPlane p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have h := Complex.equivRealProdCLM.apply_symm_apply p
  have hre : (fromPlane p).re = p.1 := congrArg Prod.fst h
  have him : (fromPlane p).im = p.2 := congrArg Prod.snd h
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, pow_two, pow_two]

private def squareDerivative (p : Plane) : Plane →L[ℝ] Plane :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((2 * p.1) • X - (2 * p.2) • Y).prod ((2 * p.2) • X + (2 * p.1) • Y)

private theorem square_hasFDerivAt (p : Plane) :
    HasFDerivAt squareInRealCoordinates (squareDerivative p) p := by
  have hx : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  convert ((hx.pow 2).sub (hy.pow 2)).prodMk ((hx.mul hy).const_mul 2) using 1
  · funext y
    ext <;> simp [squareInRealCoordinates]
    ring
  · apply ContinuousLinearMap.ext
    intro y
    ext <;> simp [squareDerivative]
    ring

private theorem square_jacobian (p : Plane) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ squareInRealCoordinates p).toLinearMap = !![2 * p.1, -2 * p.2; 2 * p.2, 2 * p.1] := by
  rw [(square_hasFDerivAt p).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [squareDerivative, LinearMap.toMatrix_apply,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]

private theorem square_det (p : Plane) :
    (fderiv ℝ squareInRealCoordinates p).det = 4 * (p.1 ^ 2 + p.2 ^ 2) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    square_jacobian, Matrix.det_fin_two_of]
  ring

private theorem square_det_pos (p : Plane) (hp : p ∈ planeAnnulus 1 2) :
    0 < (fderiv ℝ squareInRealCoordinates p).det := by
  have h₁ : 1 ≤ ‖fromPlane p‖ := hp.1
  rw [square_det, ← fromPlane_norm_sq]
  positivity

private theorem big_annulus_volume : volume.real (closedAnnulus 1 4) = 15 * π := by
  rw [closedAnnulus_eq_diff, measureReal_diff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
    measurableSet_ball (isCompact_closedBall (x := (0 : ℂ)) (r := 4)).measure_lt_top.ne]
  simp [Measure.real, Complex.volume_closedBall, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow]
  ring

private theorem source_annulus_radial_integral : ∫ z in closedAnnulus 1 2, (4 * ‖z‖ ^ 2) = 30 * π := by
  let G : ℂ → ℝ := (closedAnnulus 1 2).indicator (fun z => 4 * ‖z‖ ^ 2)
  let u : ℝ → ℝ := (Icc (1 : ℝ) 2).indicator (fun r => 4 * r ^ 3)
  have hpolar (p : Plane) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :
      p.1 • G (Complex.polarCoord.symm p) = u p.1 * 1 := by
    have hp₀ : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp₀]
    have hmem : Complex.polarCoord.symm p ∈ closedAnnulus 1 2 ↔ p.1 ∈ Icc 1 2 := by
      change ‖Complex.polarCoord.symm p‖ ∈ Icc 1 2 ↔ _
      rw [hn]
    by_cases hr : p.1 ∈ Icc (1 : ℝ) 2
    · simp only [G, u, indicator_of_mem (hmem.mpr hr), indicator_of_mem hr, hn, smul_eq_mul, mul_one]
      ring
    · simp only [G, u, indicator_of_notMem (mt hmem.mp hr), indicator_of_notMem hr, smul_zero, zero_mul]
  have hradius : (∫ r in Ioi (0 : ℝ), u r) = 15 := by
    have hsub : Ioi (0 : ℝ) ∩ Icc 1 2 = Icc 1 2 := inter_eq_right.mpr fun _ hx => zero_lt_one.trans_le hx.1
    change (∫ r in Ioi (0 : ℝ), (Icc (1 : ℝ) 2).indicator (fun t => 4 * t ^ 3) r) = 15
    rw [setIntegral_indicator measurableSet_Icc, hsub, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hangle : (∫ _ in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_nonneg]), smul_eq_mul, mul_one]
    ring
  calc
    _ = ∫ z, G z := (integral_indicator (closedAnnulus_compact 1 2).isClosed.measurableSet).symm
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • G (Complex.polarCoord.symm p) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, u p.1 * (1 : ℝ) :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar
    _ = (∫ r in Ioi (0 : ℝ), u r) * ∫ _ in Ioo (-π) π, (1 : ℝ) :=
      MeasureTheory.setIntegral_prod_mul u (fun _ => 1) _ _
    _ = _ := by rw [hradius, hangle]; ring

/-- In real coordinates the source and image of the complex square are
compact Jordan regions. The image area is `15π`, and integrating the
absolute real Jacobian over the source gives `30π`. -/
theorem complex_square_annulus_jordan_area_and_jacobian_integral :
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2)
    let A := Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
    let B := Complex.equivRealProdCLM.symm ⁻¹' {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4}
    (∀ z : ℂ, T (Complex.equivRealProdCLM z) = Complex.equivRealProdCLM (z ^ 2)) ∧
    T '' A = B ∧ ContDiff ℝ 1 T ∧ ¬ InjOn T A ∧
    (∀ p, LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ T p).toLinearMap = !![2 * p.1, -2 * p.2; 2 * p.2, 2 * p.1]) ∧
    (∀ p, (fderiv ℝ T p).det = 4 * (p.1 ^ 2 + p.2 ^ 2)) ∧
    (∀ p ∈ A, 0 < (fderiv ℝ T p).det) ∧
    (IsCompact A ∧ HasJordanZeroArea (frontier A)) ∧ (IsCompact B ∧ HasJordanZeroArea (frontier B)) ∧
    ∀ I J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' A ⊆ I.Icc →
      (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' (T '' A) ⊆ J.Icc →
      jordanAreaOnBox J (T '' A) = 15 * π ∧
      jordanIntegralOnBox I A (fun p => |(fderiv ℝ T p).det|) = 30 * π ∧
      jordanIntegralOnBox I A (fun p => |(fderiv ℝ T p).det|) = 2 * jordanAreaOnBox J (T '' A) := by
  obtain ⟨_, hFibers, hNoninjComplex⟩ := complex_square_closed_annulus_fibers
  have hImage : squareInRealCoordinates '' planeAnnulus 1 2 = planeAnnulus 1 4 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hz : Complex.equivRealProdCLM (fromPlane q) = q := Complex.equivRealProdCLM.apply_symm_apply q
      change fromPlane (squareInRealCoordinates q) ∈ closedAnnulus 1 4
      rw [← hz, square_coordinates, show fromPlane (Complex.equivRealProdCLM (fromPlane q ^ 2)) = fromPlane q ^ 2
        from Complex.equivRealProdCLM.symm_apply_apply _]
      exact square_mem_big_annulus hq
    · intro hp
      obtain ⟨z, hz, heq, _, _⟩ := hFibers (fromPlane p) hp
      refine ⟨Complex.equivRealProdCLM z, ?_, ?_⟩
      · change fromPlane (Complex.equivRealProdCLM z) ∈ closedAnnulus 1 2
        simpa only [show fromPlane (Complex.equivRealProdCLM z) = z from Complex.equivRealProdCLM.symm_apply_apply z] using hz
      · rw [square_coordinates, heq]
        exact Complex.equivRealProdCLM.apply_symm_apply p
  have hNotInj : ¬ InjOn squareInRealCoordinates (planeAnnulus 1 2) := by
    intro h
    apply hNoninjComplex
    intro z hz w hw heq
    apply Complex.equivRealProdCLM.injective
    have hp (v : ℂ) (hv : v ∈ closedAnnulus 1 2) : Complex.equivRealProdCLM v ∈ planeAnnulus 1 2 := by
      change fromPlane (Complex.equivRealProdCLM v) ∈ closedAnnulus 1 2
      simpa only [show fromPlane (Complex.equivRealProdCLM v) = v from Complex.equivRealProdCLM.symm_apply_apply v] using hv
    exact h (hp z hz) (hp w hw) (by rw [square_coordinates, square_coordinates]; exact congrArg _ heq)
  have hSmooth : ContDiff ℝ 1 squareInRealCoordinates := by unfold squareInRealCoordinates; fun_prop
  obtain ⟨hA, hAfrontier⟩ := planeAnnulus_compactJordan 1 2
  obtain ⟨hB, hBfrontier⟩ := planeAnnulus_compactJordan 1 4
  refine ⟨square_coordinates, hImage, hSmooth, hNotInj, square_jacobian, square_det, square_det_pos,
    ⟨hA, hAfrontier⟩, ⟨hB, hBfrontier⟩, ?_⟩
  intro I J hI hJ
  have hArea : jordanAreaOnBox J (squareInRealCoordinates '' planeAnnulus 1 2) = 15 * π := by
    rw [hImage]
    refine (jordanAreaOnBox_eq_volume_of_compact_jordan J hB hBfrontier (hImage ▸ hJ)).trans ?_
    change (volume : Measure Plane).real (fromPlane ⁻¹' closedAnnulus 1 4) = 15 * π
    rw [Measure.real, fromPlane_preserves_volume.measure_preimage (closedAnnulus_compact 1 4).isClosed.measurableSet.nullMeasurableSet]
    exact big_annulus_volume
  have hInt : jordanIntegralOnBox I (planeAnnulus 1 2) (fun p => |(fderiv ℝ squareInRealCoordinates p).det|) =
      30 * π := by
    have hc : Continuous (fun p : Plane => |(fderiv ℝ squareInRealCoordinates p).det|) := by
      simp only [square_det]
      fun_prop
    rw [jordanIntegralOnBox_eq_setIntegral I hA.isBounded hAfrontier hc.continuousOn
      (by rw [hA.isClosed.closure_eq]; exact hI)]
    calc
      _ = ∫ p in planeAnnulus 1 2, (4 * ‖fromPlane p‖ ^ 2) := by
        apply setIntegral_congr_fun hA.isClosed.measurableSet
        intro p hp
        change |(fderiv ℝ squareInRealCoordinates p).det| = 4 * ‖fromPlane p‖ ^ 2
        rw [abs_of_pos (square_det_pos p hp), square_det, fromPlane_norm_sq]
      _ = ∫ z in closedAnnulus 1 2, (4 * ‖z‖ ^ 2) :=
        fromPlane_preserves_volume.setIntegral_preimage_emb fromPlane.measurableEmbedding
          (fun z : ℂ => 4 * ‖z‖ ^ 2) (closedAnnulus 1 2)
      _ = _ := source_annulus_radial_integral
  refine ⟨hArea, hInt, ?_⟩
  change jordanIntegralOnBox I (planeAnnulus 1 2)
    (fun p => |(fderiv ℝ squareInRealCoordinates p).det|) =
      2 * jordanAreaOnBox J (squareInRealCoordinates '' planeAnnulus 1 2)
  rw [hInt, hArea]
  ring

end

end MathLibrary.Analysis
