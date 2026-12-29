import MathLibrary.GeometricMeasureTheory.XYRectangle.XYRectangleLevelGraphs
import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.CountableRegularCoarea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Set
open scoped ENNReal Gradient

namespace MathLibrary.GeometricMeasureTheory

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The specified density representative, with values zero at the outer
endpoints and `log 2` at the internal breakpoint.

Math Workspace anchor: h-87f6002a7c96fde0
-/
noncomputable def xyRectangleDensity (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then Real.log 2 else if 1 ≤ t ∧ t < 2 then Real.log (2 / t) else 0

theorem measurable_xyRectangleDensity : Measurable xyRectangleDensity := by
  refine measurable_const.ite (measurableSet_lt measurable_const measurable_id |>.inter
    (measurableSet_lt measurable_id measurable_const)) ?_
  exact (Real.measurable_log.comp (measurable_const.div measurable_id)).ite
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) measurable_const

theorem xyRectangleDensity_nonneg (t : ℝ) : 0 ≤ xyRectangleDensity t := by
  unfold xyRectangleDensity
  split
  · exact Real.log_nonneg (by norm_num)
  · split
    · rename_i ht
      exact Real.log_nonneg ((le_div_iff₀ (by linarith [ht.1])).mpr (by linarith [ht.2]))
    · exact le_rfl

private theorem lintegral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ x in Icc a b, ENNReal.ofReal x⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  have hC : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) := continuousOn_inv₀.mono (fun x hx => by
    exact ne_of_gt (ha.trans_le hx.1))
  have hInt : IntegrableOn (fun x : ℝ => x⁻¹) (Icc a b) := hC.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x : ℝ => x⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact inv_nonneg.mpr (ha.trans_le hx.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Evaluation of the inverse-gradient fiber for each height in the actual
range, including zero and the endpoint two.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyRectangle_weighted_fiber_log {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    (∫⁻ z in xyRectangle ∩ xyHeight ⁻¹' {t}, ENNReal.ofReal ‖∇ xyHeight z‖⁻¹
      ∂(normalizedHausdorffMeasure 1 : Measure E₂)) =
      ENNReal.ofReal (Real.log (2 / max 1 t)) := by
  rw [xyRectangle_weighted_fiber, xyHorizontalInterval, if_pos ht.1]
  exact lintegral_inv_Icc (zero_lt_one.trans_le (le_max_left _ _)) (max_le (by norm_num) ht.2)

/-- The exact weighted closed fiber agrees with the chosen density at every
nonzero height. The true zero-height fiber has mass `log 2`.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyRectangle_weighted_fiber_eq_density {t : ℝ} (ht : t ≠ 0) :
    (∫⁻ z in xyRectangle ∩ xyHeight ⁻¹' {t}, ENNReal.ofReal ‖∇ xyHeight z‖⁻¹
      ∂(normalizedHausdorffMeasure 1 : Measure E₂)) = ENNReal.ofReal (xyRectangleDensity t) := by
  rcases lt_or_gt_of_ne ht with hNeg | hPos
  · rw [xyRectangle_weighted_fiber, xyHorizontalInterval, if_neg hNeg.not_ge, xyRectangleDensity]
    have hLt : ¬ (0 < t ∧ t < 1) := fun h => hNeg.not_gt h.1
    have hGe : ¬ (1 ≤ t ∧ t < 2) := fun h => (by linarith [h.1] : False)
    simp [hLt, hGe]
  · rcases lt_trichotomy t 2 with hUpper | hTwo | hOut
    · rw [xyRectangle_weighted_fiber_log ⟨hPos.le, hUpper.le⟩, xyRectangleDensity]
      by_cases hOne : t < 1
      · rw [if_pos ⟨hPos, hOne⟩, max_eq_left hOne.le, div_one]
      · rw [if_neg (fun h => hOne h.2), if_pos ⟨le_of_not_gt hOne, hUpper⟩,
          max_eq_right (le_of_not_gt hOne)]
    · subst t
      rw [xyRectangle_weighted_fiber_log (show (2 : ℝ) ∈ Icc 0 2 from ⟨by norm_num, le_rfl⟩)]
      norm_num [xyRectangleDensity]
    · rw [xyRectangle_weighted_fiber, xyHorizontalInterval, if_pos hPos.le, xyRectangleDensity]
      have hEmpty : Icc (max 1 t) (2 : ℝ) = ∅ := Icc_eq_empty (hOut.trans_le (le_max_right _ _)).not_ge
      have hLt : ¬ (0 < t ∧ t < 1) := fun h => (by linarith [h.2] : False)
      have hGe : ¬ (1 ≤ t ∧ t < 2) := fun h => hOut.not_gt h.2
      simp [hEmpty, hLt, hGe]

private theorem measurable_inverse_gradient_xyHeight :
    Measurable (fun z : E₂ => ENNReal.ofReal ‖∇ xyHeight z‖⁻¹) := by
  simp_rw [xyHeight_gradient_norm]
  exact ((Real.continuous_sqrt.comp (show Continuous (fun z : E₂ =>
    (z 1) ^ 2 + (z 0) ^ 2) by fun_prop)).measurable.inv).ennreal_ofReal

/-- The pushforward identity on every Borel height set, obtained by the
regular coarea formula and the actual normalized curve integral.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyRectangle_pushforward_apply {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.map xyHeight ((volume : Measure E₂).restrict xyRectangle)) B =
      ∫⁻ t in B, ENNReal.ofReal (xyRectangleDensity t) := by
  classical
  let T := xyRectangle ∩ xyHeight ⁻¹' B
  let R := scalarRegularPoints xyHeight (univ : Set E₂)
  let w : E₂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖∇ xyHeight z‖⁻¹
  let g := T.indicator w
  have hm : Measurable xyHeight := contDiff_xyHeight.continuous.measurable
  have hT : MeasurableSet T := measurableSet_xyRectangle.inter (hm hB)
  have hTR : T ⊆ R := fun z hz => ⟨mem_univ z, norm_pos_iff.mp (xyHeight_gradient_norm_pos hz.1)⟩
  have hg : Measurable g := measurable_inverse_gradient_xyHeight.indicator hT
  obtain ⟨_, hc⟩ := scalarCoarea_regular (U := (univ : Set E₂)) isOpen_univ
    contDiff_xyHeight.contDiffOn hg
  have hVolume : (Measure.map xyHeight ((volume : Measure E₂).restrict xyRectangle)) B = volume T := by
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), inter_comm]
  have hLeft : (∫⁻ z in R, g z * ENNReal.ofReal ‖∇ xyHeight z‖) = volume T := by
    calc
      _ = ∫⁻ z in R, T.indicator (fun _ => (1 : ℝ≥0∞)) z := by
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ T
        · have hPos : 0 < ‖∇ xyHeight z‖ := xyHeight_gradient_norm_pos hz.1
          simp only [g, w, indicator_of_mem hz, ← ENNReal.ofReal_mul (inv_nonneg.mpr hPos.le),
            inv_mul_cancel₀ hPos.ne', ENNReal.ofReal_one]
        · simp [g, hz]
      _ = ∫⁻ _z in T, (1 : ℝ≥0∞) := by
        rw [lintegral_indicator hT, Measure.restrict_restrict hT, inter_eq_left.mpr hTR]
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hFiber (t : ℝ) :
      (∫⁻ z in R ∩ xyHeight ⁻¹' {t}, g z ∂(normalizedHausdorffMeasure 1 : Measure E₂)) =
        B.indicator (fun s => ∫⁻ z in xyRectangle ∩ xyHeight ⁻¹' {s}, w z
          ∂(normalizedHausdorffMeasure 1 : Measure E₂)) t := by
    dsimp only [g]
    rw [lintegral_indicator hT, Measure.restrict_restrict hT]
    by_cases htB : t ∈ B
    · have hSet : T ∩ (R ∩ xyHeight ⁻¹' {t}) = xyRectangle ∩ xyHeight ⁻¹' {t} := by
        ext z
        constructor
        · rintro ⟨hz, _, hf⟩
          exact ⟨hz.1, hf⟩
        · rintro ⟨hz, hf⟩
          have hValue : xyHeight z = t := hf
          have hzB : xyHeight z ∈ B := by rwa [hValue]
          have hzT : z ∈ T := ⟨hz, hzB⟩
          exact ⟨hzT, hTR hzT, hf⟩
      rw [hSet, indicator_of_mem htB]
    · have hEmpty : T ∩ (R ∩ xyHeight ⁻¹' {t}) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, hf⟩ => htB ?_
        have hValue : xyHeight z = t := hf
        exact hValue ▸ hzT.2
      rw [hEmpty, indicator_of_notMem htB, Measure.restrict_empty, lintegral_zero_measure]
  have hAvoidZero : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
  calc
    _ = ∫⁻ z in R, g z * ENNReal.ofReal ‖∇ xyHeight z‖ := hVolume.trans hLeft.symm
    _ = ∫⁻ t : ℝ, ∫⁻ z in R ∩ xyHeight ⁻¹' {t}, g z
          ∂(normalizedHausdorffMeasure 1 : Measure E₂) := hc
    _ = ∫⁻ t : ℝ, B.indicator (fun s => ∫⁻ z in xyRectangle ∩ xyHeight ⁻¹' {s}, w z
          ∂(normalizedHausdorffMeasure 1 : Measure E₂)) t := lintegral_congr hFiber
    _ = ∫⁻ t : ℝ, B.indicator (fun s => ENNReal.ofReal (xyRectangleDensity s)) t := by
      refine lintegral_congr_ae ?_
      filter_upwards [hAvoidZero] with t ht
      by_cases hMem : t ∈ B
      · simp only [indicator_of_mem hMem]
        exact xyRectangle_weighted_fiber_eq_density ht
      · simp [hMem]
    _ = _ := lintegral_indicator hB _

/-- Equality of the genuine restricted Lebesgue pushforward and the stated
Lebesgue density as measures on the real Borel space.

Math Workspace anchor: h-b154c7dbd20d2d69
-/
theorem xyRectangle_pushforward_eq_density :
    Measure.map xyHeight ((volume : Measure E₂).restrict xyRectangle) =
      (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (xyRectangleDensity t)) := by
  ext B hB
  rw [withDensity_apply _ hB]
  exact xyRectangle_pushforward_apply hB

/-- The source rectangle has actual Euclidean Lebesgue volume one.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem volume_xyRectangle : (volume : Measure E₂) xyRectangle = 1 := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → ℝ := ![2, 1]
  let e : E₂ → (Fin 2 → ℝ) := WithLp.ofLp
  have hR : e ⁻¹' Icc a b = xyRectangle := by
    ext z
    simp [e, xyRectangle, Pi.le_def, Fin.forall_fin_two, a, b, and_assoc, and_left_comm]
  calc
    _ = volume (Icc a b) := by
      rw [← (PiLp.volume_preserving_ofLp (Fin 2)).map_eq,
        Measure.map_apply (PiLp.volume_preserving_ofLp (Fin 2)).measurable measurableSet_Icc, hR]
    _ = _ := by
      rw [Real.volume_Icc_pi, Fin.prod_univ_two]
      norm_num [a, b]

/-- Both the closed rectangle's pushforward and the real integral of the
stated piecewise density have total mass exactly one.

Math Workspace anchor: h-87f6002a7c96fde0
-/
theorem xyRectangle_pushforward_total_mass :
    (Measure.map xyHeight ((volume : Measure E₂).restrict xyRectangle)) univ = 1 ∧
      (∫ t : ℝ, xyRectangleDensity t) = 1 := by
  have hMass : (Measure.map xyHeight ((volume : Measure E₂).restrict xyRectangle)) univ = 1 := by
    rw [Measure.map_apply contDiff_xyHeight.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, volume_xyRectangle]
  have hLIntegral : (∫⁻ t : ℝ, ENNReal.ofReal (xyRectangleDensity t)) = 1 := by
    simpa only [withDensity_apply, MeasurableSet.univ, Measure.restrict_univ] using
      ((congrArg (fun μ : Measure ℝ => μ univ) xyRectangle_pushforward_eq_density).symm.trans hMass)
  refine ⟨hMass, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall xyRectangleDensity_nonneg)
    measurable_xyRectangleDensity.aestronglyMeasurable, hLIntegral, ENNReal.toReal_one]

private theorem hasDerivAt_log_two_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log (2 / t)) (-x⁻¹) x := by
  have hRatio : HasDerivAt (fun t : ℝ => 2 / t) (-2 / x ^ 2) x := by
    convert (hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' (x := x)) hx.ne' using 1
    ring
  convert (Real.hasDerivAt_log (div_ne_zero (by norm_num) hx.ne')).comp x hRatio using 1
  field_simp

/-- Direct integration of the two density branches reproduces the logarithm
and the evaluated primitive `t log(2/t) + t` of the paired solution.

Math Workspace anchor: h-b154c7dbd20d2d69
-/
theorem xyRectangle_density_segment_integrals :
    (∫ t in (0 : ℝ)..1, xyRectangleDensity t) = Real.log 2 ∧
    (∫ t in (1 : ℝ)..2, xyRectangleDensity t) =
      (2 * Real.log (2 / 2) + 2) - (1 * Real.log (2 / 1) + 1) := by
  constructor
  · calc
      _ = ∫ _t in (0 : ℝ)..1, Real.log 2 := by
        simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rcases lt_or_eq_of_le ht.2 with h | rfl
        · simp [xyRectangleDensity, ht.1, h]
        · norm_num [xyRectangleDensity]
      _ = _ := by simp [intervalIntegral.integral_const]
  · have h12 : (1 : ℝ) ≤ 2 := by norm_num
    calc
      _ = ∫ t in (1 : ℝ)..2, Real.log (2 / t) := by
        simp only [intervalIntegral.integral_of_le h12]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rcases lt_or_eq_of_le ht.2 with h | rfl
        · rw [xyRectangleDensity, if_neg (fun hh => ht.1.not_gt hh.2), if_pos ⟨ht.1.le, h⟩]
        · norm_num [xyRectangleDensity]
      _ = _ := by
        have hPos {t : ℝ} (ht : t ∈ uIcc 1 2) : 0 < t :=
          zero_lt_one.trans_le ((uIcc_of_le h12 ▸ ht).1 : 1 ≤ t)
        have hCont : ContinuousOn (fun t : ℝ => Real.log (2 / t)) (uIcc 1 2) :=
          fun t ht => (hasDerivAt_log_two_div (hPos ht)).continuousAt.continuousWithinAt
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * Real.log (2 / t) + t)
          (fun t ht => ?_) hCont.intervalIntegrable
        have hD := (hasDerivAt_id' (x := t).mul (hasDerivAt_log_two_div (hPos ht))).add
          (hasDerivAt_id' (x := t))
        convert hD using 1
        field_simp
        rw [div_self (hPos ht).ne']
        ring

end MathLibrary.GeometricMeasureTheory
