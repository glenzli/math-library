import MathLibrary.GeometricMeasureTheory.SmoothGraph.ScalarGraphArea
import MathLibrary.Analysis.CoareaFormula.ScalarCoareaSliceFactor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Inv

open Function MeasureTheory Set
open scoped ENNReal Gradient

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The actual closed Euclidean rectangle of the exercise.

Math Workspace anchor: h-87f6002a7c96fde0
-/
def xyRectangle : Set 𝔼[2] := {z | z 0 ∈ Icc (1 : ℝ) 2 ∧ z 1 ∈ Icc (0 : ℝ) 1}

/-- The scalar product of the two Cartesian coordinates.

Math Workspace anchor: h-87f6002a7c96fde0
-/
def xyHeight (z : 𝔼[2]) : ℝ := z 0 * z 1

theorem measurableSet_xyRectangle : MeasurableSet xyRectangle :=
  (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)

theorem contDiff_xyHeight : ContDiff ℝ 1 xyHeight :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private theorem xyHeight_gradient_coords (z : 𝔼[2]) :
    (∇ xyHeight z) 0 = z 1 ∧ (∇ xyHeight z) 1 = z 0 := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let q := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd := (p.hasFDerivAt (x := z)).mul (q.hasFDerivAt (x := z))
  have hD : HasFDerivAt xyHeight (p z • q + q z • p) z := hd
  constructor
  · rw [← scalar_derivative_coordinate_eq_gradient hD]
    simp [p, q]
  · rw [← scalar_derivative_coordinate_eq_gradient hD]
    simp [p, q]

/-- The gradient norm uses the two genuine Euclidean partial derivatives.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyHeight_gradient_norm (z : 𝔼[2]) :
    ‖∇ xyHeight z‖ = Real.sqrt ((z 1) ^ 2 + (z 0) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, (xyHeight_gradient_coords z).1,
    (xyHeight_gradient_coords z).2]
  simp only [Real.norm_eq_abs, sq_abs]

theorem xyHeight_gradient_norm_pos {z : 𝔼[2]} (hz : z ∈ xyRectangle) :
    0 < ‖∇ xyHeight z‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have hp := (xyHeight_gradient_coords z).2
  rw [h] at hp
  have hx : (1 : ℝ) ≤ z 0 := hz.1.1
  have h0 : (0 : ℝ) = z 0 := hp
  linarith

private noncomputable def xyLineCoordinate : 𝔼[1] ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' := fun v => by
    change ‖v 0‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private theorem xyLineCoordinate_apply (v : 𝔼[1]) : xyLineCoordinate v = v 0 := rfl

private theorem xyLineCoordinate_symm_apply (r : ℝ) : (xyLineCoordinate.symm r) 0 = r :=
  xyLineCoordinate.apply_symm_apply r

private noncomputable def xyLevelHeight (t : ℝ) (v : 𝔼[1]) : ℝ := t / v 0

/-- The scalar graph from the graph area formula, at the true height `t/x`.

Math Workspace anchor: h-87f6002a7c96fde0
-/
noncomputable def xyLevelGraph (t : ℝ) : 𝔼[1] → 𝔼[2] := scalarEuclideanGraph (xyLevelHeight t)

theorem xyLevelGraph_fst (t : ℝ) (v : 𝔼[1]) : xyLevelGraph t v 0 = v 0 := by
  change (EuclideanSpace.finAddEquivProd (n := 1) (m := 1) (xyLevelGraph t v)).1 0 = v 0
  rw [xyLevelGraph, scalarEuclideanGraph, euclideanGraph_coordinates]

theorem xyLevelGraph_snd (t : ℝ) (v : 𝔼[1]) : xyLevelGraph t v 1 = t / v 0 :=
  scalarEuclideanGraph_height (xyLevelHeight t) v

private theorem xyLevelGraph_eq_euclideanGraph (t : ℝ) :
    xyLevelGraph t = euclideanGraph (xyLineCoordinate.symm ∘ xyLevelHeight t) := by
  funext v
  apply EuclideanSpace.finAddEquivProd.injective
  rw [euclideanGraph_coordinates]
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i
    exact xyLevelGraph_fst t v
  · apply PiLp.ext
    intro i
    fin_cases i
    exact (xyLevelGraph_snd t v).trans (xyLineCoordinate_symm_apply _).symm

private theorem xyLevelHeight_contDiffOn (t : ℝ) :
    ContDiffOn ℝ 1 (xyLevelHeight t) {v : 𝔼[1] | 0 < v 0} :=
  contDiffOn_const.div (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffOn
    fun _ h => ne_of_gt h

/-- The projection of the closed rectangular level slice onto its real
horizontal line, including the genuine fiber at zero and the singleton at two.

Math Workspace anchor: h-87f6002a7c96fde0
-/
noncomputable def xyHorizontalInterval (t : ℝ) : Set ℝ :=
  if 0 ≤ t then Icc (max 1 t) 2 else ∅

private theorem measurableSet_xyHorizontalInterval (t : ℝ) :
    MeasurableSet (xyHorizontalInterval t) := by
  unfold xyHorizontalInterval
  split <;> simp

/-- On the entire closed rectangle, the graph parametrizes precisely the
points on the specified level, including the boundary heights.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyRectangle_level_eq_graph (t : ℝ) :
    xyLevelGraph t '' {v | v 0 ∈ xyHorizontalInterval t} =
      xyRectangle ∩ xyHeight ⁻¹' {t} := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    change v 0 ∈ xyHorizontalInterval t at hv
    by_cases ht : 0 ≤ t
    · rw [xyHorizontalInterval, if_pos ht] at hv
      have hvLower : 1 ≤ v 0 := (le_max_left _ _).trans hv.1
      have hvPos : 0 < v 0 := zero_lt_one.trans_le hvLower
      have htv : t ≤ v 0 := (le_max_right _ _).trans hv.1
      refine ⟨?_, ?_⟩
      · change xyLevelGraph t v 0 ∈ Icc (1 : ℝ) 2 ∧ xyLevelGraph t v 1 ∈ Icc (0 : ℝ) 1
        rw [xyLevelGraph_fst, xyLevelGraph_snd]
        exact ⟨⟨hvLower, hv.2⟩, ⟨div_nonneg ht hvPos.le,
          (div_le_iff₀ hvPos).mpr (by simpa only [one_mul] using htv)⟩⟩
      · change xyHeight (xyLevelGraph t v) = t
        rw [xyHeight, xyLevelGraph_fst, xyLevelGraph_snd]
        field_simp [hvPos.ne']
    · simp [xyHorizontalInterval, ht] at hv
  · rintro ⟨hz, hzt⟩
    change xyHeight z = t at hzt
    let v := xyLineCoordinate.symm (z 0)
    have hx : 0 < z 0 := zero_lt_one.trans_le hz.1.1
    have ht0 : 0 ≤ t := hzt ▸ mul_nonneg hx.le hz.2.1
    have htX : t ≤ z 0 := by
      rw [← hzt, xyHeight]
      exact mul_le_of_le_one_right hx.le hz.2.2
    refine ⟨v, ?_, ?_⟩
    · change xyLineCoordinate v ∈ xyHorizontalInterval t
      rw [xyLineCoordinate.apply_symm_apply, xyHorizontalInterval, if_pos ht0]
      exact ⟨max_le hz.1.1 htX, hz.1.2⟩
    · apply PiLp.ext
      intro i
      fin_cases i
      · change xyLevelGraph t v 0 = z 0
        rw [xyLevelGraph_fst, xyLineCoordinate_symm_apply]
      · change xyLevelGraph t v 1 = z 1
        rw [xyLevelGraph_snd, xyLineCoordinate_symm_apply]
        exact (div_eq_iff hx.ne').mpr (hzt.symm.trans (mul_comm _ _))

private theorem xyLevelHeight_gradient (t : ℝ) {v : 𝔼[1]} (hv : 0 < v 0) :
    DifferentiableAt ℝ (xyLevelHeight t) v ∧ (∇ (xyLevelHeight t) v) 0 = -t / (v 0) ^ 2 := by
  have hDeriv : HasDerivAt (fun r : ℝ => t / r) (-t / (v 0) ^ 2) (v 0) := by
    convert (hasDerivAt_const (v 0) t).div (hasDerivAt_id' (x := v 0)) hv.ne' using 1
    ring
  let p := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd : HasFDerivAt (xyLevelHeight t) ((-t / (v 0)^2) • p) v :=
    hDeriv.comp_hasFDerivAt v p.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [← scalar_derivative_coordinate_eq_gradient hd]
  simp [p]

/-- The scalar graph's area factor and the product-height gradient norm share
exactly the same positive square root at each parameter with positive `x`.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyLevelGraph_factors (t : ℝ) {v : 𝔼[1]} (hv : 0 < v 0) :
    rectangular_gram_jacobian (fderiv ℝ (xyLevelGraph t) v) =
      Real.sqrt (1 + t ^ 2 / (v 0) ^ 4) ∧
    ‖∇ xyHeight (xyLevelGraph t v)‖ = v 0 * Real.sqrt (1 + t ^ 2 / (v 0) ^ 4) := by
  obtain ⟨hDiff, hGrad⟩ := xyLevelHeight_gradient t hv
  constructor
  · rw [xyLevelGraph, scalarEuclideanGraph_gramJacobian hDiff, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, hGrad]
    congr 1
    field_simp
  · rw [xyHeight_gradient_norm, xyLevelGraph_fst, xyLevelGraph_snd]
    have hReal : (t / v 0) ^ 2 + (v 0) ^ 2 = (v 0) ^ 2 * (1 + t ^ 2 / (v 0) ^ 4) := by
      field_simp
      ring
    rw [hReal, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv.le]

/-- Weighted normalized Hausdorff length on the actual closed rectangular
fiber equals the integral of `1/x` on its horizontal interval.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyRectangle_weighted_fiber (t : ℝ) :
    (∫⁻ z in xyRectangle ∩ xyHeight ⁻¹' {t}, ENNReal.ofReal ‖∇ xyHeight z‖⁻¹
      ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2])) =
      ∫⁻ r in xyHorizontalInterval t, ENNReal.ofReal r⁻¹ := by
  let A := xyLineCoordinate ⁻¹' xyHorizontalInterval t
  let V : Set 𝔼[1] := {v | 0 < v 0}
  let w : 𝔼[2] → ℝ≥0∞ := fun z => ENNReal.ofReal (‖∇ xyHeight z‖⁻¹)
  have hV : IsOpen V := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hA : MeasurableSet A := (measurableSet_xyHorizontalInterval t).preimage xyLineCoordinate.continuous.measurable
  have hAV : A ⊆ V := by
    intro v hv
    change v 0 ∈ xyHorizontalInterval t at hv
    unfold xyHorizontalInterval at hv
    split at hv
    · exact zero_lt_one.trans_le ((le_max_left _ _).trans hv.1)
    · exact (notMem_empty _ hv).elim
  have hHeight : ContDiffOn ℝ 1 (xyLineCoordinate.symm ∘ xyLevelHeight t) V :=
    xyLineCoordinate.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn (xyLevelHeight_contDiffOn t)
  have hG : ContDiffOn ℝ 1 (xyLevelGraph t) V := by
    rw [xyLevelGraph_eq_euclideanGraph]
    exact contDiffOn_euclideanGraph hHeight
  have hInj : InjOn (xyLevelGraph t) V := by
    rw [xyLevelGraph_eq_euclideanGraph]
    exact (euclideanGraph_injective _).injOn
  have hRank (v : 𝔼[1]) (hv : v ∈ V) : Injective (fderiv ℝ (xyLevelGraph t) v) := by
    rw [xyLevelGraph_eq_euclideanGraph]
    exact fderiv_euclideanGraph_injective
      ((hHeight.contDiffAt (hV.mem_nhds hv)).differentiableAt (by norm_num))
  have hw : Measurable w := by
    change Measurable (fun z : 𝔼[2] => ENNReal.ofReal ‖∇ xyHeight z‖⁻¹)
    simp_rw [xyHeight_gradient_norm]
    exact ((Real.continuous_sqrt.comp (show Continuous (fun z : 𝔼[2] =>
      (z 1) ^ 2 + (z 0) ^ 2) by fun_prop)).measurable.inv).ennreal_ofReal
  calc
    _ = ∫⁻ z in xyLevelGraph t '' A, w z ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[2]) := by
      have hImage : xyLevelGraph t '' A = xyRectangle ∩ xyHeight ⁻¹' {t} :=
        xyRectangle_level_eq_graph t
      rw [hImage]
    _ = ∫⁻ v in A, w (xyLevelGraph t v) * rectifiableAreaDensity (xyLevelGraph t) v :=
      smoothInjective_areaFormula_weighted_ambient hV hA hAV hG hInj hRank hw
    _ = ∫⁻ v in A, ENNReal.ofReal (xyLineCoordinate v)⁻¹ := by
      refine setLIntegral_congr_fun hA fun v hv => ?_
      obtain ⟨hArea, hGradient⟩ := xyLevelGraph_factors t (hAV hv)
      change ENNReal.ofReal ‖∇ xyHeight (xyLevelGraph t v)‖⁻¹ *
        ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ (xyLevelGraph t) v)) = _
      have hPositive : 0 < v 0 := hAV hv
      have hAreal : 0 < Real.sqrt (1 + t ^ 2 / (v 0) ^ 4) := Real.sqrt_pos.2 (by positivity)
      rw [hArea, hGradient, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hPositive.le hAreal.le)),
        xyLineCoordinate_apply]
      congr 1
      have hCancel (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ * b = a⁻¹ := by
        field_simp
      exact hCancel _ _ hPositive.ne' hAreal.ne'
    _ = _ := xyLineCoordinate.measurePreserving.setLIntegral_comp_preimage
      (measurableSet_xyHorizontalInterval t) measurable_inv.ennreal_ofReal

end MathLibrary.GeometricMeasureTheory
