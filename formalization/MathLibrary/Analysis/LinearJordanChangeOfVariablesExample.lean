import MathLibrary.Analysis.JordanRiemannSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A linear change of variables with negative determinant -/

open Set MeasureTheory BoxIntegral
open scoped Interval

namespace MathLibrary.Analysis

private noncomputable def linearGridMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (X + Y).prod (X - Y)

private theorem linearGridMap_det : linearGridMap.det = -2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  have hmatrix : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      linearGridMap.toLinearMap = !![1, 1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [linearGridMap, LinearMap.toMatrix_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rw [hmatrix, Matrix.det_fin_two_of]
  norm_num

private theorem linearGridMap_injective : Function.Injective linearGridMap := by
  intro p q h
  have hs : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst h
  have hd : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

private theorem unit_interval_integral_id : (∫ x in Icc (0 : ℝ) 1, x) = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := integral_pow (a := (0 : ℝ)) (b := 1) (n := 1)
  norm_num at h ⊢

/-- The image of the unit square under `(s,t) ↦ (s+t,s-t)` has Jordan area
two. Its rectangular Riemann integral of `u²-v²` is also two. The signed
Jacobian is minus two; the Riemann formula uses its absolute value. -/
theorem linear_unit_square_jordan_integrals :
    let T (p : ℝ × ℝ) := (p.1 + p.2, p.1 - p.2)
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let K := T '' Q
    Function.Injective T ∧ (∀ p, (fderiv ℝ T p).det = -2) ∧
    IsCompact K ∧ HasJordanZeroArea (frontier K) ∧
    (∃ I : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc) ∧
    ∀ J : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc →
      jordanAreaOnBox J K = 2 ∧ jordanIntegralOnBox J K (fun p ↦ p.1 ^ 2 - p.2 ^ 2) = 2 := by
  intro T Q K
  have hT : ContDiff ℝ 1 T := linearGridMap.contDiff
  have hInj : Function.Injective T := linearGridMap_injective
  have hdet (p : ℝ × ℝ) : (fderiv ℝ T p).det = -2 := by
    rw [show fderiv ℝ T p = linearGridMap from linearGridMap.hasFDerivAt.fderiv, linearGridMap_det]
  have hdetne (p : ℝ × ℝ) : (fderiv ℝ T p).det ≠ 0 := by rw [hdet]; norm_num
  obtain ⟨hQ, hQfr⟩ := compact_rectangle_and_jordan_null_frontier
    (a := 0) (b := 1) (c := 0) (d := 1) zero_le_one zero_le_one
  have hclQ : closure Q = Q := (show IsCompact Q from hQ).isClosed.closure_eq
  have hQu : Q ⊆ univ := subset_univ Q
  have hInjU : InjOn T univ := hInj.injOn
  obtain ⟨hK, hKfr⟩ := compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
    (show IsCompact Q from hQ) isOpen_univ hQu hT.contDiffOn hInjU (fun p _ ↦ hdetne p) hQfr
  refine ⟨hInj, hdet, hK, hKfr, exists_bounding_box_of_isCompact hK, ?_⟩
  obtain ⟨I, hI⟩ := exists_bounding_box_of_isCompact (show IsCompact Q from hQ)
  intro J hJ
  have habs (p : ℝ × ℝ) : |(fderiv ℝ T p).det| = 2 := by rw [hdet]; norm_num
  have hchange {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      jordanIntegralOnBox J K f = ∫ p in Q, 2 * f (T p) := by
    rw [jordan_riemann_change_of_variables I J (show IsCompact Q from hQ) hQfr isOpen_univ hQu
      hT.contDiffOn hInjU (fun p _ ↦ hdetne p) hf.continuousOn hI hJ]
    simp_rw [habs, mul_comm _ (2 : ℝ)]
    have hw : Continuous (fun p ↦ (2 : ℝ) * f (T p)) := continuous_const.mul (hf.comp hT.continuous)
    exact jordanIntegralOnBox_eq_setIntegral I hQ.isBounded hQfr
      (by rw [hclQ]; exact hw.continuousOn) (by rwa [hclQ])
  constructor
  · change jordanIntegralOnBox J K (fun _ ↦ (1 : ℝ)) = 2
    rw [hchange continuous_const]
    calc
      _ = (∫ _ in Icc (0 : ℝ) 1, (2 : ℝ)) * ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) :=
        MeasureTheory.setIntegral_prod_mul (fun _ : ℝ ↦ (2 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) (Icc 0 1)
      _ = _ := by simp [Real.volume_Icc, Measure.real]
  · have hw : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) := by fun_prop
    rw [hchange hw]
    have hfactor (p : ℝ × ℝ) : 2 * ((T p).1 ^ 2 - (T p).2 ^ 2) = (8 * p.1) * p.2 := by
      dsimp [T]
      ring
    simp_rw [hfactor]
    calc
      _ = (∫ s in Icc (0 : ℝ) 1, 8 * s) * ∫ t in Icc (0 : ℝ) 1, t :=
        MeasureTheory.setIntegral_prod_mul (fun s : ℝ ↦ 8 * s) id (Icc 0 1) (Icc 0 1)
      _ = _ := by
        rw [integral_const_mul, unit_interval_integral_id]
        norm_num

end MathLibrary.Analysis
