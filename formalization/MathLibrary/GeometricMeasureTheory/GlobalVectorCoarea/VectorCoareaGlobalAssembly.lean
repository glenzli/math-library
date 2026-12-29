import MathLibrary.GeometricMeasureTheory.RegularVectorCoarea.RegularVectorCoarea
import MathLibrary.GeometricMeasureTheory.CriticalVectorFibers.CriticalVectorFibers
import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaPivot
import MathLibrary.GeometricMeasureTheory.VectorCoareaTargetChange.CoareaTargetTransport

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d k : ℕ} {f : 𝔼[d] → 𝔼[k]} {U : Set 𝔼[d]}

/-- The original domain is the disjoint Borel union of its genuine regular and critical sets.

Math Workspace anchor: h-ed02b5497c5828e3
-/
theorem vector_coarea_regular_critical_partition (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    vectorCoareaRegularPoints f U ∪ vectorCriticalPoints f U = U ∧
      Disjoint (vectorCoareaRegularPoints f U) (vectorCriticalPoints f U) ∧
      MeasurableSet (vectorCoareaRegularPoints f U) ∧ MeasurableSet (vectorCriticalPoints f U) := by
  have hCritical : MeasurableSet (vectorCriticalPoints f U) := by
    obtain ⟨K, hK, hUnion⟩ := vectorCriticalPoints_isSigmaCompact hU hf
    rw [← hUnion]
    exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have hDiff : vectorCoareaRegularPoints f U = U \ vectorCriticalPoints f U := by
    ext x
    change (x ∈ U ∧ Surjective (fderiv ℝ f x)) ↔ (x ∈ U ∧ ¬(x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)))
    by_cases hx : x ∈ U <;> simp [hx]
  have hUnion : vectorCoareaRegularPoints f U ∪ vectorCriticalPoints f U = U := by
    rw [hDiff, diff_union_of_subset (show vectorCriticalPoints f U ⊆ U from fun _ hx => hx.1)]
  have hDisjoint : Disjoint (vectorCoareaRegularPoints f U) (vectorCriticalPoints f U) := by
    rw [hDiff]
    exact disjoint_sdiff_left
  exact ⟨hUnion, hDisjoint, hDiff.symm ▸ hU.measurableSet.diff hCritical, hCritical⟩

private theorem vector_coarea_critical_fiber_measurable (hU : IsOpen U) (hf : ContinuousOn f U)
    (hC : MeasurableSet (vectorCriticalPoints f U)) (t : 𝔼[k]) :
    MeasurableSet (vectorCriticalPoints f U ∩ f ⁻¹' {t}) := by
  classical
  let F := U.piecewise f (fun _ => 0)
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const hU.measurableSet
  have hEq : vectorCriticalPoints f U ∩ f ⁻¹' {t} = vectorCriticalPoints f U ∩ F ⁻¹' {t} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, F, piecewise_eq_of_mem U f (fun _ => 0) hx.1.1] using hx.2⟩
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, F, piecewise_eq_of_mem U f (fun _ => 0) hx.1.1] using hx.2⟩
  rw [hEq]
  exact hC.inter (hF (measurableSet_singleton t))

/-- The actual Jacobian kills the critical volume contribution for every nonnegative
weight, including an infinite weight.

Math Workspace anchor: h-ed02b5497c5828e3
-/
theorem vector_coarea_critical_volume_integral_zero (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (g : 𝔼[d] → ℝ≥0∞) :
    (∫⁻ x in vectorCriticalPoints f U,
      g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) = 0 := by
  apply setLIntegral_eq_zero (vector_coarea_regular_critical_partition hU hf).2.2.2
  intro x hx
  change g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x)) = 0
  rw [(coarea_gram_jacobian_eq_zero_iff_not_surjective (fderiv ℝ f x)).mpr hx.2,
    ENNReal.ofReal_zero, mul_zero]

/-- The full weighted fiber profile agrees almost everywhere with the Borel regular
profile, with the actual normalized Hausdorff measure on both fibers.

Math Workspace anchor: h-ed02b5497c5828e3
-/
theorem vector_coarea_full_regular_fiber_ae_eq (hk : 0 < k) (hkd : k ≤ d)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (g : 𝔼[d] → ℝ≥0∞) :
    coarea_fiber_integral U f g =ᵐ[(volume : Measure 𝔼[k])]
      coarea_fiber_integral (vectorCoareaRegularPoints f U) f g := by
  obtain ⟨hUnion, hDisjoint, _, hC⟩ := vector_coarea_regular_critical_partition hU hf
  filter_upwards [criticalVectorLevelFiber_area_ae_zero hk hkd hU hf] with t ht
  have hSplit : U ∩ f ⁻¹' {t} =
      (vectorCoareaRegularPoints f U ∩ f ⁻¹' {t}) ∪ (vectorCriticalPoints f U ∩ f ⁻¹' {t}) := by
    rw [← union_inter_distrib_right, hUnion]
  simp only [coarea_fiber_integral, coarea_level_fiber]
  rw [hSplit, lintegral_union (vector_coarea_critical_fiber_measurable hU hf.continuousOn hC t)
    (hDisjoint.mono inter_subset_left inter_subset_left), setLIntegral_measure_zero _ _ ht, add_zero]

/-- The full coarea formula with the actual complete Lebesgue measurability of the fiber profile.

Math Workspace anchor: h-ed02b5497c5828e3
-/
theorem vector_coarea_formula (hk : 0 < k) (hkd : k ≤ d)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {g : 𝔼[d] → ℝ≥0∞} (hg : Measurable g) :
    NullMeasurable (coarea_fiber_integral U f g) (volume : Measure 𝔼[k]) ∧
      (∫⁻ x in U, g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
        ∫⁻ t : 𝔼[k], coarea_fiber_integral U f g t := by
  obtain ⟨hUnion, hDisjoint, _, hC⟩ := vector_coarea_regular_critical_partition hU hf
  have hRegular : Measurable (coarea_fiber_integral (vectorCoareaRegularPoints f U) f g) ∧
      (∫⁻ x in vectorCoareaRegularPoints f U,
        g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
        ∫⁻ t : 𝔼[k], coarea_fiber_integral (vectorCoareaRegularPoints f U) f g t :=
    regular_vector_coarea hU hf hg
  have hFiber := vector_coarea_full_regular_fiber_ae_eq hk hkd hU hf g
  refine ⟨hRegular.1.nullMeasurable.congr hFiber.symm, ?_⟩
  calc
    _ = ∫⁻ x in vectorCoareaRegularPoints f U,
        g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x)) := by
      have hSplit := lintegral_union (μ := (volume : Measure 𝔼[d])) (f := fun x =>
        g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) hC hDisjoint
      simpa only [hUnion, vector_coarea_critical_volume_integral_zero hU hf g, add_zero] using hSplit
    _ = ∫⁻ t : 𝔼[k], coarea_fiber_integral (vectorCoareaRegularPoints f U) f g t := hRegular.2
    _ = _ := lintegral_congr_ae hFiber.symm

/-- The same formula expressed directly on the completed target Lebesgue measure.

Math Workspace anchor: h-ed02b5497c5828e3
-/
theorem vector_coarea_formula_completed (hk : 0 < k) (hkd : k ≤ d)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {g : 𝔼[d] → ℝ≥0∞} (hg : Measurable g) :
    @Measurable (NullMeasurableSpace 𝔼[k] (volume : Measure 𝔼[k])) ℝ≥0∞ _ _
        (coarea_fiber_integral U f g) ∧
      (∫⁻ x in U, g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
        ∫⁻ t, coarea_fiber_integral U f g t ∂(volume : Measure 𝔼[k]).completion := by
  let μ : Measure 𝔼[k] := volume
  let m := (inferInstance : MeasurableSpace 𝔼[k])
  have hLe : m ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace 𝔼[k] μ)) :=
    fun _ hs => hs.nullMeasurableSet
  have hTrim : μ.completion.trim hLe = μ := by
    apply @Measure.ext 𝔼[k] m
    intro s hs
    exact (trim_measurableSet_eq hLe hs).trans (Measure.completion_apply μ s)
  obtain ⟨hMeas, hEq⟩ := vector_coarea_formula hk hkd hU hf hg
  have hTrimMeas : AEMeasurable (coarea_fiber_integral U f g) (μ.completion.trim hLe) :=
    hTrim.symm ▸ hMeas.aemeasurable
  have hEqual := congrArg (fun ν : @Measure 𝔼[k] m => @lintegral 𝔼[k] m ν (coarea_fiber_integral U f g))
    hTrim.symm
  exact ⟨hMeas.measurable', hEq.trans (hEqual.trans (lintegral_trim_ae hLe hTrimMeas))⟩

end MathLibrary.GeometricMeasureTheory
