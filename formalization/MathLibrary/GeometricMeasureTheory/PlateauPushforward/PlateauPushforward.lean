import MathLibrary.GeometricMeasureTheory.PlateauPushforward.PlateauHeight
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Gradient

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem plateauCoordinates_volumePreserving :
    MeasurePreserving (fun z : 𝔼[2] => (z 0, z 1)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem plateauX_measurable : Measurable (fun z : 𝔼[2] => z 0) :=
  measurable_fst.comp plateauCoordinates_volumePreserving.measurable

private theorem plateauX_map_restrict :
    Measure.map (fun z : 𝔼[2] => z 0) ((volume : Measure 𝔼[2]).restrict plateauDomain) =
      (volume : Measure ℝ).restrict (Ioo 0 3) := by
  ext s hs
  rw [Measure.map_apply plateauX_measurable hs, Measure.restrict_apply (hs.preimage plateauX_measurable)]
  have hPre : (fun z : 𝔼[2] => z 0) ⁻¹' s ∩ plateauDomain =
      (fun z : 𝔼[2] => (z 0, z 1)) ⁻¹' ((s ∩ Ioo 0 3) ×ˢ Ioo 0 1) := by
    ext z
    simp only [plateauDomain, mem_inter_iff, mem_preimage, mem_prod, and_assoc]
  rw [hPre, plateauCoordinates_volumePreserving.measure_preimage
    ((hs.inter measurableSet_Ioo).prod measurableSet_Ioo).nullMeasurableSet]
  change (volume : Measure ℝ).prod volume ((s ∩ Ioo 0 3) ×ˢ Ioo 0 1) = _
  rw [Measure.prod_prod, Real.volume_Ioo, Measure.restrict_apply hs]
  norm_num

private theorem plateauHeight_continuous : Continuous plateauHeight := by
  unfold plateauHeight
  fun_prop

/-- The strictly rising part of the prescribed interval takes values strictly
between zero and four.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauHeight_maps_positive {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    plateauHeight u ∈ Ioo (0 : ℝ) 4 := by
  have hPos : 0 < u - 1 := sub_pos.2 hu.1
  rw [plateauHeight, max_eq_left hPos.le]
  exact ⟨by positivity, by nlinarith [mul_pos hPos (sub_pos.2 hu.2)]⟩

/-- The inverse of the increasing branch at any height strictly between
zero and four is the stated square-root expression.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauHeight_positive_inverse {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 4) :
    1 + Real.sqrt t ∈ Ioo (1 : ℝ) 3 ∧ plateauHeight (1 + Real.sqrt t) = t := by
  have hSqrtBound := Real.sqrt_lt_sqrt ht.1.le ht.2
  rw [show Real.sqrt (4 : ℝ) = 2 by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hSqrtBound
  exact ⟨⟨by linarith [Real.sqrt_pos.2 ht.1], by linarith⟩,
    (plateauHeight_eq_positive_iff ht.1).2 rfl⟩

/-- The continuous part of the actual pushforward uses the inverse
derivative as density on its genuine open range.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
noncomputable def plateauDensity : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) 4).indicator (fun t => ENNReal.ofReal (1 / (2 * Real.sqrt t)))

private theorem plateauHeight_positive_pushforward :
    Measure.map plateauHeight ((volume : Measure ℝ).restrict (Ioo 1 3)) =
      (volume : Measure ℝ).withDensity plateauDensity := by
  ext s hs
  rw [Measure.map_apply plateauHeight_continuous.measurable hs,
    Measure.restrict_apply (hs.preimage plateauHeight_continuous.measurable), withDensity_apply _ hs]
  let A := Ioo (0 : ℝ) 4 ∩ s
  let g : ℝ → ℝ := fun t => 1 + Real.sqrt t
  have hA : MeasurableSet A := measurableSet_Ioo.inter hs
  have hImg : g '' A = plateauHeight ⁻¹' s ∩ Ioo 1 3 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hg, hgVal⟩ := plateauHeight_positive_inverse ht.1
      exact ⟨by simpa [g, hgVal] using ht.2, hg⟩
    · intro hu
      have ht := plateauHeight_maps_positive hu.2
      exact ⟨plateauHeight u, ⟨ht, hu.1⟩, (plateauHeight_eq_positive_iff ht.1).1 rfl |>.symm⟩
  have hG' (t : ℝ) (ht : t ∈ A) :
      HasDerivWithinAt g (1 / (2 * Real.sqrt t)) A t :=
    ((Real.hasDerivAt_sqrt (ne_of_gt ht.1.1)).const_add 1).hasDerivWithinAt
  have hGInjective : InjOn g A := by
    intro t ht u hu heq
    have htVal : plateauHeight (g t) = t := (plateauHeight_positive_inverse ht.1).2
    have huVal : plateauHeight (g u) = u := (plateauHeight_positive_inverse hu.1).2
    rw [← htVal, ← huVal, heq]
  calc
    _ = ∫⁻ _ in g '' A, (1 : ℝ≥0∞) := by rw [← hImg, setLIntegral_one]
    _ = ∫⁻ t in A, ENNReal.ofReal (|(1 / (2 * Real.sqrt t) : ℝ)|) := by
      simpa only [mul_one] using lintegral_image_eq_lintegral_abs_deriv_mul hA hG' hGInjective (fun _ => 1)
    _ = ∫⁻ t in A, ENNReal.ofReal (1 / (2 * Real.sqrt t)) := by
      apply setLIntegral_congr_fun hA
      intro t _
      change ENNReal.ofReal (|(1 / (2 * Real.sqrt t) : ℝ)|) = ENNReal.ofReal (1 / (2 * Real.sqrt t))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt t))]
    _ = _ := by
      rw [plateauDensity, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]

private theorem plateauHeight_flat_pushforward :
    Measure.map plateauHeight ((volume : Measure ℝ).restrict (Ioc 0 1)) = Measure.dirac 0 := by
  have hEq : plateauHeight =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 1)] (fun _ => (0 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => (plateauHeight_eq_zero_iff u).2 hu.2)
  rw [Measure.map_congr hEq, Measure.map_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- Pushforward of the two-dimensional Lebesgue measure restricted to the
actual open parameter rectangle.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
noncomputable def plateauPushforward : Measure ℝ :=
  Measure.map plateauMap ((volume : Measure 𝔼[2]).restrict plateauDomain)

/-- The pushforward is precisely one mass at height zero plus the
absolutely continuous increasing-branch measure.

Math Workspace anchor: h-777f277772b0505f
-/
theorem plateauPushforward_eq_dirac_add_density :
    plateauPushforward = Measure.dirac 0 + (volume : Measure ℝ).withDensity plateauDensity := by
  change Measure.map (plateauHeight ∘ fun z : 𝔼[2] => z 0) _ = _
  have hSplit : Ioc (0 : ℝ) 1 ∪ Ioo 1 3 = Ioo 0 3 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioo]
    constructor
    · rintro (⟨hx₀, hx₁⟩ | ⟨hx₁, hx₃⟩)
      · exact ⟨hx₀, by linarith⟩
      · exact ⟨by linarith, hx₃⟩
    · intro hx
      by_cases h : x ≤ 1
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, hx.2⟩
  have hDisjoint : Disjoint (Ioc (0 : ℝ) 1) (Ioo 1 3) := by
    exact disjoint_left.2 fun _ hx hy => not_lt_of_ge hx.2 hy.1
  rw [← Measure.map_map plateauHeight_continuous.measurable plateauX_measurable,
    plateauX_map_restrict, ← hSplit, Measure.restrict_union hDisjoint measurableSet_Ioo,
    Measure.map_add _ _ plateauHeight_continuous.measurable, plateauHeight_flat_pushforward,
    plateauHeight_positive_pushforward]

/-- The only point of positive pushforward mass is zero, and its mass is one.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauPushforward_singleton (t : ℝ) :
    plateauPushforward {t} = if t = 0 then 1 else 0 := by
  have hNull : ((volume : Measure ℝ).withDensity plateauDensity) {t} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton t)
  rw [plateauPushforward_eq_dirac_add_density, Measure.add_apply, hNull, add_zero,
    Measure.dirac_apply' 0 (measurableSet_singleton t)]
  simp [Set.indicator_apply, eq_comm]

/-- The absolutely continuous measure has mass two, the atom has mass one
and the entire pushforward has mass three.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauPushforward_masses :
    plateauPushforward {0} = 1 ∧
      ((volume : Measure ℝ).withDensity plateauDensity) univ = 2 ∧ plateauPushforward univ = 3 := by
  have hContinuous : ((volume : Measure ℝ).withDensity plateauDensity) univ = 2 := by
    rw [← plateauHeight_positive_pushforward, Measure.map_apply plateauHeight_continuous.measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hz : ((volume : Measure ℝ).withDensity plateauDensity) {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  rw [plateauPushforward_eq_dirac_add_density]
  simp [hContinuous, hz, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]

/-- The Lebesgue integral of the true Euclidean gradient norm over the
rectangle is four.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateau_gradient_integral : (∫ z in plateauDomain, ‖∇ plateauMap z‖) = 4 := by
  let h (x : ℝ) := 2 * max (x - 1) 0
  have hCont : Continuous h := by dsimp [h]; fun_prop
  simp only [plateauMap_norm_gradient]
  change (∫ z in plateauDomain, h (z 0)) = 4
  rw [← integral_map plateauX_measurable.aemeasurable hCont.aestronglyMeasurable, plateauX_map_restrict,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => plateauHeight_hasDerivAt u) (hCont.intervalIntegrable _ _)]
  norm_num [plateauHeight]

end MathLibrary.GeometricMeasureTheory
