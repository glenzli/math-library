import MathLibrary.Analysis.JordanRiemannSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact Jordan area of a quadratic perturbation of a square

On the prescribed open square the perturbation is `1/2`-Lipschitz in the
maximum norm. The image area follows from the rectangular Riemann change
of variables and the two one-dimensional linear moments.
-/

open Set MeasureTheory BoxIntegral Filter
open scoped Matrix NNReal Topology

namespace MathLibrary.Analysis

noncomputable section

private abbrev Plane := ℝ × ℝ

private def perturbation (p : Plane) : Plane := (p.2 ^ 2, p.1 ^ 2)

private def quadraticGrid (p : Plane) : Plane := (p.1 + p.2 ^ 2, p.2 + p.1 ^ 2)

private def perturbationDerivative (p : Plane) : Plane →L[ℝ] Plane :=
  ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private def gridDerivative (p : Plane) : Plane →L[ℝ] Plane :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (X + (2 * p.2) • Y).prod (Y + (2 * p.1) • X)

private abbrev quarterSquare : Set Plane := Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)

private abbrev parameterSquare (h : ℝ) : Set Plane := Icc 0 h ×ˢ Icc 0 h

private theorem perturbation_hasFDerivAt (p : Plane) :
    HasFDerivAt perturbation (perturbationDerivative p) p := by
  have hx : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  simpa [perturbation, perturbationDerivative] using (hy.pow 2).prodMk (hx.pow 2)

private theorem grid_hasFDerivAt (p : Plane) : HasFDerivAt quadraticGrid (gridDerivative p) p := by
  have hx : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  simpa [quadraticGrid, gridDerivative] using (hx.add (hy.pow 2)).prodMk (hy.add (hx.pow 2))

private theorem grid_jacobian (p : Plane) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (gridDerivative p).toLinearMap =
      !![1, 2 * p.2; 2 * p.1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gridDerivative, LinearMap.toMatrix_apply,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]

private theorem grid_det (p : Plane) : (fderiv ℝ quadraticGrid p).det = 1 - 4 * p.1 * p.2 := by
  rw [(grid_hasFDerivAt p).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), grid_jacobian, Matrix.det_fin_two_of]
  ring

private theorem quarterSquare_abs (p : Plane) (hp : p ∈ quarterSquare) :
    |p.1| < 1 / 4 ∧ |p.2| < 1 / 4 := by
  exact ⟨abs_lt.mpr ⟨by linarith [hp.1.1], hp.1.2⟩, abs_lt.mpr ⟨by linarith [hp.2.1], hp.2.2⟩⟩

private theorem grid_det_gt (p : Plane) (hp : p ∈ quarterSquare) :
    3 / 4 < (fderiv ℝ quadraticGrid p).det := by
  obtain ⟨hx, hy⟩ := quarterSquare_abs p hp
  have hprod : |p.1 * p.2| < (1 : ℝ) / 16 := by
    rw [abs_mul]
    calc
      _ ≤ (1 / 4) * |p.2| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
      _ < (1 / 4) * (1 / 4) := mul_lt_mul_of_pos_left hy (by norm_num)
      _ = _ := by norm_num
  rw [grid_det]
  linarith [le_abs_self (p.1 * p.2)]

private theorem perturbationDerivative_norm_lt (p : Plane) (hp : p ∈ quarterSquare) :
    ‖perturbationDerivative p‖ < 1 / 2 := by
  obtain ⟨hx, hy⟩ := quarterSquare_abs p hp
  have hmax : max |p.1| |p.2| < 1 / 4 := max_lt_iff.mpr ⟨hx, hy⟩
  refine lt_of_le_of_lt ?_ (by linarith : 2 * max |p.1| |p.2| < 1 / 2)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv₁ : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv₂ : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  change max ‖(2 * p.2) * v.2‖ ‖(2 * p.1) * v.1‖ ≤ _
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact max_le (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hv₂
    (abs_nonneg _) (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hv₁
    (abs_nonneg _) (by positivity))

private theorem perturbation_lipschitz : LipschitzOnWith (1 / 2) perturbation quarterSquare := by
  refine ((convex_Ioo _ _).prod (convex_Ioo _ _)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun p _ => (perturbation_hasFDerivAt p).hasFDerivWithinAt) ?_
  intro p hp
  exact_mod_cast (perturbationDerivative_norm_lt p hp).le

private theorem grid_norm_lower (p q : Plane) (hp : p ∈ quarterSquare) (hq : q ∈ quarterSquare) :
    (1 / 2) * ‖p - q‖ ≤ ‖quadraticGrid p - quadraticGrid q‖ := by
  have hE : ‖perturbation p - perturbation q‖ ≤ (1 / 2) * ‖p - q‖ := by
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      perturbation_lipschitz.dist_le_mul p hp q hq
  have hEq : (quadraticGrid p - quadraticGrid q) - (perturbation p - perturbation q) = p - q := by
    ext <;> simp [quadraticGrid, perturbation] <;> ring
  have htriangle := norm_sub_le (quadraticGrid p - quadraticGrid q) (perturbation p - perturbation q)
  rw [hEq] at htriangle
  linarith

private theorem grid_inj_on : InjOn quadraticGrid quarterSquare := by
  intro p hp q hq h
  have hnorm := grid_norm_lower p q hp hq
  rw [h, sub_self, norm_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

private theorem grid_derivative_zero : fderiv ℝ quadraticGrid (0 : Plane) = ContinuousLinearMap.id ℝ Plane := by
  rw [(grid_hasFDerivAt 0).fderiv]
  apply ContinuousLinearMap.ext
  intro p
  simp [gridDerivative]

private theorem parameterSquare_subset {h : ℝ} (hh : h < 1 / 4) : parameterSquare h ⊆ quarterSquare := by
  intro p hp
  exact ⟨⟨by linarith [hp.1.1], hp.1.2.trans_lt hh⟩, ⟨by linarith [hp.2.1], hp.2.2.trans_lt hh⟩⟩

private theorem parameterSquare_volume {h : ℝ} (hh : 0 ≤ h) : volume.real (parameterSquare h) = h ^ 2 := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul hh, ENNReal.toReal_ofReal (mul_nonneg hh hh), pow_two]

private theorem parameterSquare_jacobian_integral {h : ℝ} (hh : 0 ≤ h) :
    ∫ p in parameterSquare h, (1 - 4 * (p.1 * p.2)) = h ^ 2 - h ^ 4 := by
  have hcompact : IsCompact (parameterSquare h) := isCompact_Icc.prod isCompact_Icc
  have hconst : IntegrableOn (fun _ : Plane => (1 : ℝ)) (parameterSquare h) (volume : Measure Plane) :=
    continuousOn_const.integrableOn_compact hcompact
  have hw : Continuous (fun p : Plane => 4 * (p.1 * p.2)) := by fun_prop
  have hweighted : IntegrableOn (fun p : Plane => 4 * (p.1 * p.2)) (parameterSquare h) (volume : Measure Plane) :=
    hw.continuousOn.integrableOn_compact hcompact
  have hproduct : (∫ p in parameterSquare h, p.1 * p.2) =
      (∫ x in Icc (0 : ℝ) h, x) * (∫ x in Icc (0 : ℝ) h, x) :=
    MeasureTheory.setIntegral_prod_mul id id (Icc 0 h) (Icc 0 h)
  have hmoment : (∫ x in Icc (0 : ℝ) h, x) = h ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh, integral_id]
    norm_num
  rw [MeasureTheory.integral_sub hconst hweighted, setIntegral_const, smul_eq_mul, mul_one,
    parameterSquare_volume hh, MeasureTheory.integral_const_mul, hproduct, hmoment]
  ring

/-- On the open square `(-1/4,1/4)^2`, the quadratic grid is injective with
positive determinant. Its image of `[0,h]^2` has actual Jordan area `h²-h⁴`
whereas the derivative at the origin gives area `h²`. -/
theorem quadratic_square_perturbation_exact_jordan_area :
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2 ^ 2, p.2 + p.1 ^ 2)
    let E : ℝ × ℝ → ℝ × ℝ := fun p => (p.2 ^ 2, p.1 ^ 2)
    let U : Set (ℝ × ℝ) := Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4)
    ContDiff ℝ 1 T ∧ IsOpen U ∧
      (∀ p ∈ U, ‖fderiv ℝ E p‖ < 1 / 2) ∧ LipschitzOnWith (1 / 2) E U ∧
      (∀ p ∈ U, ∀ q ∈ U, (1 / 2) * ‖p - q‖ ≤ ‖T p - T q‖) ∧ InjOn T U ∧
      (∀ p, LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ T p).toLinearMap = !![1, 2 * p.2; 2 * p.1, 1]) ∧
      (∀ p, (fderiv ℝ T p).det = 1 - 4 * p.1 * p.2) ∧
      (∀ p ∈ U, 3 / 4 < (fderiv ℝ T p).det) ∧
      fderiv ℝ T 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
      (∀ h : ℝ, 0 < h → h < 1 / 4 →
        let Q := Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h
        Q ⊆ U ∧ IsCompact (T '' Q) ∧ HasJordanZeroArea (frontier (T '' Q)) ∧
        ∀ I J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' Q ⊆ I.Icc →
            (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' (T '' Q) ⊆ J.Icc →
          let linearArea := jordanAreaOnBox I ((fderiv ℝ T 0) '' Q)
          let exactArea := jordanAreaOnBox J (T '' Q)
          linearArea = h ^ 2 ∧ exactArea = h ^ 2 - h ^ 4 ∧
            exactArea < linearArea ∧ linearArea - exactArea = h ^ 4 ∧
            (linearArea - exactArea) / linearArea = h ^ 2) ∧
      Tendsto (fun h : ℝ => (h ^ 2 - (h ^ 2 - h ^ 4)) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hC : ContDiff ℝ 1 quadraticGrid := by unfold quadraticGrid; fun_prop
  have hU : IsOpen quarterSquare := isOpen_Ioo.prod isOpen_Ioo
  have hDet (p : Plane) (hp : p ∈ quarterSquare) : (fderiv ℝ quadraticGrid p).det ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 3 / 4).trans (grid_det_gt p hp)).ne'
  refine ⟨hC, hU, ?_, perturbation_lipschitz, fun p hp q hq => grid_norm_lower p q hp hq,
    grid_inj_on, ?_, grid_det, grid_det_gt,
    grid_derivative_zero, ?_, ?_⟩
  · intro p hp
    change ‖fderiv ℝ perturbation p‖ < 1 / 2
    rw [(perturbation_hasFDerivAt p).fderiv]
    exact perturbationDerivative_norm_lt p hp
  · intro p
    change LinearMap.toMatrix _ _ (fderiv ℝ quadraticGrid p).toLinearMap = _
    rw [(grid_hasFDerivAt p).fderiv]
    exact grid_jacobian p
  · intro h hh hhi
    have hQU := parameterSquare_subset hhi
    obtain ⟨hQ, hQfrontier⟩ := compact_rectangle_and_jordan_null_frontier hh.le hh.le
    obtain ⟨himage, hfrontier⟩ := compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
      hQ hU hQU hC.contDiffOn grid_inj_on hDet hQfrontier
    refine ⟨hQU, himage, hfrontier, ?_⟩
    intro I J hI hJ
    have hlin : jordanAreaOnBox I ((fderiv ℝ quadraticGrid 0) '' parameterSquare h) = h ^ 2 := by
      rw [grid_derivative_zero, show (ContinuousLinearMap.id ℝ Plane) '' parameterSquare h = parameterSquare h by simp,
        jordanAreaOnBox_eq_volume_of_compact_jordan I hQ hQfrontier hI, parameterSquare_volume hh.le]
    have hweight (p : Plane) (hp : p ∈ parameterSquare h) :
        (1 : ℝ) * |(fderiv ℝ quadraticGrid p).det| = 1 - 4 * (p.1 * p.2) := by
      rw [one_mul, abs_of_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans (grid_det_gt p (hQU hp))), grid_det]
      ring
    have hchange := jordan_riemann_change_of_variables I J hQ hQfrontier hU hQU hC.contDiffOn grid_inj_on
      hDet (f := fun _ => (1 : ℝ)) continuousOn_const hI hJ
    have hexact : jordanAreaOnBox J (quadraticGrid '' parameterSquare h) = h ^ 2 - h ^ 4 := by
      change jordanIntegralOnBox J (quadraticGrid '' parameterSquare h) (fun _ => 1) = _
      rw [hchange]
      have hc : Continuous (fun p : Plane => (1 : ℝ) * |(fderiv ℝ quadraticGrid p).det|) := by
        simp only [one_mul, grid_det]
        fun_prop
      rw [jordanIntegralOnBox_eq_setIntegral I hQ.isBounded hQfrontier hc.continuousOn
        (by rw [hQ.isClosed.closure_eq]; exact hI)]
      exact (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hweight).trans
        (parameterSquare_jacobian_integral hh.le)
    let linearArea := jordanAreaOnBox I ((fderiv ℝ quadraticGrid 0) '' parameterSquare h)
    let exactArea := jordanAreaOnBox J (quadraticGrid '' parameterSquare h)
    have hl : linearArea = h ^ 2 := hlin
    have he : exactArea = h ^ 2 - h ^ 4 := hexact
    change linearArea = h ^ 2 ∧ exactArea = h ^ 2 - h ^ 4 ∧ exactArea < linearArea ∧
      linearArea - exactArea = h ^ 4 ∧ (linearArea - exactArea) / linearArea = h ^ 2
    rw [hl, he]
    refine ⟨rfl, rfl, sub_lt_self _ (pow_pos hh _), sub_sub_cancel _ _, ?_⟩
    rw [sub_sub_cancel]
    field_simp
  · have hfun : (fun h : ℝ => (h ^ 2 - (h ^ 2 - h ^ 4)) / h ^ 2) = fun h => h ^ 2 := by
      funext h
      rw [sub_sub_cancel]
      by_cases hh : h = 0
      · simp [hh]
      · field_simp
    rw [hfun]
    have hc : Continuous (fun h : ℝ => h ^ 2) := continuous_id.pow 2
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

end

end MathLibrary.Analysis
