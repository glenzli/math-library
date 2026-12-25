import MathLibrary.Analysis.JordanRiemannSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Jordan change of variables for sum-product coordinates -/

open Set MeasureTheory BoxIntegral
open scoped Interval

namespace MathLibrary.Analysis

private abbrev square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private abbrev squareNeighborhood : Set (ℝ × ℝ) :=
  Ioo (-(1 / 4) : ℝ) (5 / 4) ×ˢ Ioo (-(1 / 4) : ℝ) (5 / 4)

private def sumProductGrid (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1 - p.2 + p.1 * p.2)

private noncomputable def sumProductGridLinearMap (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (X + Y).prod ((1 + p.2) • X + (p.1 - 1) • Y)

private theorem sumProductGrid_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt sumProductGrid (sumProductGridLinearMap p) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  convert (hx.add hy).prodMk ((hx.sub hy).add (hx.mul hy)) using 1
  apply ContinuousLinearMap.ext
  intro q
  apply Prod.ext
  · simp [sumProductGridLinearMap]
  · simp [sumProductGridLinearMap, smul_eq_mul]; ring

private theorem sumProductGrid_det (p : ℝ × ℝ) : (fderiv ℝ sumProductGrid p).det = p.1 - p.2 - 2 := by
  rw [(sumProductGrid_hasFDerivAt p).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  have hmatrix : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (sumProductGridLinearMap p).toLinearMap = !![1, 1; 1 + p.2, p.1 - 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sumProductGridLinearMap, LinearMap.toMatrix_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rw [hmatrix, Matrix.det_fin_two_of]
  ring

private theorem sumProductGrid_injOn : InjOn sumProductGrid squareNeighborhood := by
  intro p hp q hq he
  have hu : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst he
  have hv : p.1 - p.2 + p.1 * p.2 = q.1 - q.2 + q.1 * q.2 := congrArg Prod.snd he
  have hy : q.2 = p.1 + p.2 - q.1 := by linarith
  have hpos : 0 < 2 + p.2 - q.1 := by linarith [hp.2.1, hq.1.2]
  have heq : (p.1 - q.1) * (2 + p.2 - q.1) = 0 := by
    rw [hy] at hv
    linarith only [hv, show (p.1 - q.1) * (2 + p.2 - q.1) =
      (p.1 - p.2 + p.1 * p.2) -
        (q.1 - (p.1 + p.2 - q.1) + q.1 * (p.1 + p.2 - q.1)) by ring]
  have hx : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos.ne')
  exact Prod.ext hx (by linarith)

private theorem unit_interval_integral_pow (n : ℕ) :
    (∫ x in Icc (0 : ℝ) 1, x ^ n) = 1 / (n + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

private theorem unit_square_xy_pow (m n : ℕ) :
    (∫ p in square, p.1 ^ m * p.2 ^ n) = (1 / ((m : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) := by
  calc
    _ = (∫ x in Icc (0 : ℝ) 1, x ^ m) * ∫ y in Icc (0 : ℝ) 1, y ^ n :=
      setIntegral_prod_mul (fun x : ℝ ↦ x ^ m) (fun y : ℝ ↦ y ^ n) (Icc 0 1) (Icc 0 1)
    _ = _ := by rw [unit_interval_integral_pow, unit_interval_integral_pow]

private theorem unitSquare_integrable {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f square :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem unit_square_grid_area_integral :
    (∫ p in square, (2 : ℝ) - p.1 + p.2) = 2 := by
  have h1 : (∫ _p in square, (1 : ℝ)) = 1 := by simpa using unit_square_xy_pow 0 0
  have hX : (∫ p in square, p.1) = 1 / 2 := by
    have hmoment := unit_square_xy_pow 1 0
    norm_num at hmoment
    simpa using hmoment
  have hY : (∫ p in square, p.2) = 1 / 2 := by
    have hmoment := unit_square_xy_pow 0 1
    norm_num at hmoment
    simpa using hmoment
  have i2 : IntegrableOn (fun _ : ℝ × ℝ ↦ (2 : ℝ)) square := unitSquare_integrable continuous_const
  have ix := unitSquare_integrable continuous_fst
  have iy := unitSquare_integrable continuous_snd
  have ha := integral_add (i2.sub ix) iy
  simp only [Pi.sub_apply] at ha
  rw [ha, integral_sub i2 ix, hX, hY]
  have hc : (∫ _p in square, (2 : ℝ)) = 2 * ∫ _p in square, (1 : ℝ) := by
    simpa only [mul_one] using (integral_const_mul (μ := volume.restrict square) (2 : ℝ) (fun _ ↦ (1 : ℝ)))
  rw [hc, h1]
  norm_num

private theorem unit_square_grid_weight_integral :
    (∫ p in square, (2 * p.1 + p.1 * p.2) * (2 - p.1 + p.2)) = 7 / 3 := by
  have hden (p : ℝ × ℝ) : (2 * p.1 + p.1 * p.2) * (2 - p.1 + p.2) =
      (4 * p.1) - (2 * p.1 ^ 2) + (4 * (p.1 * p.2)) - (p.1 ^ 2 * p.2) + (p.1 * p.2 ^ 2) := by ring
  simp_rw [hden]
  let f (p : ℝ × ℝ) := 4 * p.1
  let g (p : ℝ × ℝ) := 2 * p.1 ^ 2
  let h (p : ℝ × ℝ) := 4 * (p.1 * p.2)
  let u (p : ℝ × ℝ) := p.1 ^ 2 * p.2
  let v (p : ℝ × ℝ) := p.1 * p.2 ^ 2
  change (∫ p in square, f p - g p + h p - u p + v p) = _
  have iF : IntegrableOn f square := unitSquare_integrable (by dsimp [f]; fun_prop)
  have iG : IntegrableOn g square := unitSquare_integrable (by dsimp [g]; fun_prop)
  have iH : IntegrableOn h square := unitSquare_integrable (by dsimp [h]; fun_prop)
  have iU : IntegrableOn u square := unitSquare_integrable (by dsimp [u]; fun_prop)
  have iV : IntegrableOn v square := unitSquare_integrable (by dsimp [v]; fun_prop)
  have ha := integral_add (((iF.sub iG).add iH).sub iU) iV
  have hb := integral_sub ((iF.sub iG).add iH) iU
  have hc := integral_add (iF.sub iG) iH
  simp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
  rw [ha, hb, hc, integral_sub iF iG]
  dsimp only [f, g, h, u, v]
  have h10 : (∫ p in square, p.1) = 1 / 2 := by
    have hmoment := unit_square_xy_pow 1 0
    norm_num at hmoment
    simpa using hmoment
  have h20 : (∫ p in square, p.1 ^ 2) = 1 / 3 := by
    have hmoment := unit_square_xy_pow 2 0
    norm_num at hmoment
    simpa using hmoment
  have h11 : (∫ p in square, p.1 * p.2) = 1 / 4 := by
    have hmoment := unit_square_xy_pow 1 1
    norm_num at hmoment
    simpa using hmoment
  have h21 : (∫ p in square, p.1 ^ 2 * p.2) = 1 / 6 := by
    have hmoment := unit_square_xy_pow 2 1
    norm_num at hmoment
    simpa using hmoment
  have h12 : (∫ p in square, p.1 * p.2 ^ 2) = 1 / 6 := by
    have hmoment := unit_square_xy_pow 1 2
    norm_num at hmoment
    simpa using hmoment
  simp only [integral_const_mul, h10, h20, h11, h21, h12]
  norm_num

private theorem sumProductGrid_along_fixed_sum {u x : ℝ}
    (hx : (x, u - x) ∈ squareNeighborhood) :
    HasDerivAt (fun y ↦ (sumProductGrid (y, u - y)).2) (2 + u - 2 * x) x ∧
      1 / 2 < 2 + u - 2 * x := by
  have hformula (y : ℝ) : (sumProductGrid (y, u - y)).2 = (2 + u) * y - u - y ^ 2 := by
    dsimp [sumProductGrid]
    ring
  have hd := (((hasDerivAt_id' x).const_mul (2 + u)).sub_const u).sub (hasDerivAt_pow 2 x)
  constructor
  · simp_rw [hformula]
    convert hd using 1
    simp
  · linarith [hx.1.2, hx.2.1]

/-- The sum-product map is injective on the stated open square. Its image
of the closed unit square has Jordan area two and rectangular Riemann
integral of the sum of the image coordinates equal to seven thirds. -/
theorem sum_product_grid_jordan_integrals :
    let T (p : ℝ × ℝ) := (p.1 + p.2, p.1 - p.2 + p.1 * p.2)
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let U := Ioo (-(1 / 4) : ℝ) (5 / 4) ×ˢ Ioo (-(1 / 4) : ℝ) (5 / 4)
    let K := T '' Q
    IsOpen U ∧ Q ⊆ U ∧ InjOn T U ∧
    (∀ u x : ℝ, (x, u - x) ∈ U →
      HasDerivAt (fun y ↦ (T (y, u - y)).2) (2 + u - 2 * x) x ∧ 1 / 2 < 2 + u - 2 * x) ∧
    (∀ p ∈ U, (fderiv ℝ T p).det = p.1 - p.2 - 2 ∧ 1 / 2 < |(fderiv ℝ T p).det|) ∧
    IsCompact K ∧ HasJordanZeroArea (frontier K) ∧
    (∃ I : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc) ∧
    ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc →
      jordanAreaOnBox J K = 2 ∧ jordanIntegralOnBox J K (fun p ↦ p.1 + p.2) = 7 / 3 := by
  intro T Q U K
  have hT : ContDiff ℝ 1 T := by dsimp [T]; fun_prop
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hQU : Q ⊆ U := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hInj : InjOn T U := sumProductGrid_injOn
  have hdet (p : ℝ × ℝ) : (fderiv ℝ T p).det = p.1 - p.2 - 2 := sumProductGrid_det p
  have habs (p : ℝ × ℝ) (hp : p ∈ U) : |(fderiv ℝ T p).det| = 2 - p.1 + p.2 := by
    rw [hdet, abs_of_neg (by linarith [hp.1.2, hp.2.1] : p.1 - p.2 - 2 < 0)]
    ring
  have hpos (p : ℝ × ℝ) (hp : p ∈ U) : 1 / 2 < |(fderiv ℝ T p).det| := by
    rw [habs p hp]
    linarith [hp.1.2, hp.2.1]
  have hne (p : ℝ × ℝ) (hp : p ∈ U) : (fderiv ℝ T p).det ≠ 0 :=
    abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans (hpos p hp))
  obtain ⟨hQ, hQfr⟩ := compact_rectangle_and_jordan_null_frontier
    (a := 0) (b := 1) (c := 0) (d := 1) zero_le_one zero_le_one
  have hcl : closure Q = Q := (show IsCompact Q from hQ).isClosed.closure_eq
  obtain ⟨hK, hKfr⟩ := compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
    (show IsCompact Q from hQ) hU hQU hT.contDiffOn hInj hne hQfr
  refine ⟨hU, hQU, hInj, fun _ _ ↦ sumProductGrid_along_fixed_sum, fun p hp ↦ ⟨hdet p, hpos p hp⟩,
    hK, hKfr, exists_bounding_box_of_isCompact hK, ?_⟩
  obtain ⟨I, hI⟩ := exists_bounding_box_of_isCompact (show IsCompact Q from hQ)
  intro J hJ
  have hchange {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      jordanIntegralOnBox J K f = ∫ p in Q, f (T p) * (2 - p.1 + p.2) := by
    rw [jordan_riemann_change_of_variables I J (show IsCompact Q from hQ) hQfr hU hQU
      hT.contDiffOn hInj hne hf.continuousOn hI hJ]
    have hContinuous : ContinuousOn (fun p ↦ f (T p) * |(fderiv ℝ T p).det|) Q := by
      have hTU : ContDiffOn ℝ 1 T U := hT.contDiffOn
      have hd := (hTU.continuousOn_fderiv_of_isOpen hU le_rfl).mono hQU
      exact (hf.comp hT.continuous).continuousOn.mul (ContinuousLinearMap.continuous_det.comp_continuousOn hd).abs
    rw [jordanIntegralOnBox_eq_setIntegral I hQ.isBounded hQfr (by rwa [hcl]) (by rwa [hcl])]
    apply setIntegral_congr_fun hQ.isClosed.measurableSet
    intro p hp
    exact congrArg (f (T p) * ·) (habs p (hQU hp))
  constructor
  · change jordanIntegralOnBox J K (fun _ ↦ (1 : ℝ)) = 2
    rw [hchange continuous_const]
    simpa only [one_mul] using unit_square_grid_area_integral
  · have hWeight : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) := continuous_fst.add continuous_snd
    rw [hchange hWeight]
    have he (p : ℝ × ℝ) : (T p).1 + (T p).2 = 2 * p.1 + p.1 * p.2 := by dsimp [T]; ring
    simp_rw [he]
    exact unit_square_grid_weight_integral

end MathLibrary.Analysis
