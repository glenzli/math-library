import MathLibrary.Analysis.AreaFormula.AreaExceptionalSets
import MathLibrary.Analysis.AreaFormula.FiberCountPartition
import MathLibrary.Analysis.AreaFormula.RelativeJacobianComparison
import MathLibrary.Analysis.AreaFormula.WeightedAreaFromCounting

namespace MathLibrary.Analysis

open Function Filter MeasureTheory Set
open scoped ENNReal Function NNReal Topology

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

private def areaLowerFactor (m : ℕ) (ε : ℝ≥0) : ℝ≥0∞ := (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m

private def areaUpperFactor (m : ℕ) (ε : ℝ≥0) : ℝ≥0∞ := (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m

private theorem eq_of_two_sided_area_comparisons (m : ℕ) {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → ε < 1 →
      areaLowerFactor m ε * a ≤ areaUpperFactor m ε * b ∧
      areaLowerFactor m ε * b ≤ areaUpperFactor m ε * a) : a = b := by
  have hSub : Continuous (fun ε : ℝ≥0 => 1 - ε) := continuous_const.sub continuous_id
  have hAdd : Continuous (fun ε : ℝ≥0 => 1 + ε) := continuous_const.add continuous_id
  have hLowerContinuous : Continuous (areaLowerFactor m) := by
    simpa only [Function.comp_def, areaLowerFactor, ENNReal.coe_pow] using
      ENNReal.continuous_coe.comp (hSub.pow m)
  have hUpperContinuous : Continuous (areaUpperFactor m) := by
    simpa only [Function.comp_def, areaUpperFactor, ENNReal.coe_pow] using
      ENNReal.continuous_coe.comp (hAdd.pow m)
  have hLower : Tendsto (areaLowerFactor m) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    simpa [areaLowerFactor] using (hLowerContinuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hUpper : Tendsto (areaUpperFactor m) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    simpa [areaUpperFactor] using (hUpperContinuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRange : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), 0 < ε ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)),
      (eventually_lt_nhds (show (0 : ℝ≥0) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with ε hPos hSmall
    exact ⟨hPos, hSmall⟩
  have hCompare (c d : ℝ≥0∞)
      (hcd : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), areaLowerFactor m ε * c ≤ areaUpperFactor m ε * d) :
      c ≤ d := by
    simpa only [one_mul] using
      le_of_tendsto_of_tendsto (ENNReal.Tendsto.mul_const hLower (Or.inl one_ne_zero))
        (ENNReal.Tendsto.mul_const hUpper (Or.inl one_ne_zero)) hcd
  exact le_antisymm (hCompare a b (hRange.mono fun ε hε => (h ε hε.1 hε.2).1))
    (hCompare b a (hRange.mono fun ε hε => (h ε hε.1 hε.2).2))

/-- The full fiber count is almost-everywhere measurable and its normalized
Hausdorff integral equals the Gram Jacobian integral on the parameter set.

Math Workspace anchor: h-166c68a17af509b5
-/
theorem lipschitz_area_formula_unweighted {m n : ℕ} (hm : 0 < m)
    {f : Space[m] → Space[n]} {U s : Set Space[m]} {K : ℝ≥0}
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) (hs : s ⊆ U) (hS : MeasurableSet s) :
    AEMeasurable (fun y => ({x ∈ s | f x = y}).encard.toENNReal) μHE[m] ∧
      (∫⁻ x in s, ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ y, ({x ∈ s | f x = y}).encard.toENNReal ∂μHE[m] := by
  let J (x : Space[m]) := ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))
  let count (y : Space[n]) := ({x ∈ s | f x = y}).encard.toENNReal
  let I := ∫⁻ x in s, J x
  let H := ∫⁻ y, count y ∂μHE[m]
  have hSource : I = ∫⁻ x in s ∩ fullRankDifferentiabilitySet f U, J x := by
    simpa only [I, J, one_mul] using
      setLIntegral_mul_gram_jacobian_eq_inter_full_rank hm hU.measurableSet hs hS (fun _ => 1)
  have hTarget := ae_encard_fiber_eq_inter_full_rank hU hf hs
  have hUniform (ε : ℝ≥0) (hε : 0 < ε) (hεOne : ε < 1) :
      AEMeasurable count μHE[m] ∧
        areaLowerFactor m ε * I ≤ areaUpperFactor m ε * H ∧
        areaLowerFactor m ε * H ≤ areaUpperFactor m ε * I := by
    obtain ⟨Q, A, hQBorel, hQDisjoint, hQCover, hQ⟩ :=
      exists_near_linear_borel_partition (f := f) hU.measurableSet hε hεOne
    let P (i : ℕ) := s ∩ Q i
    have hMeasP (i : ℕ) : MeasurableSet (P i) := hS.inter (hQBorel i)
    have hPDisjoint : Pairwise (Disjoint on P) := by
      intro i j hij
      exact (hQDisjoint hij).mono inter_subset_right inter_subset_right
    have hCover : (⋃ i, P i) = s ∩ fullRankDifferentiabilitySet f U := by
      rw [← hQCover, inter_iUnion]
    have hCont (i : ℕ) : ContinuousOn f (P i) := hf.continuousOn.mono (inter_subset_left.trans hs)
    have hInj (i : ℕ) : InjOn f (P i) := by
      intro x hx y hy hxy
      obtain ⟨hA, hChord, _⟩ := hQ i ⟨x, hx.2⟩
      exact injOn_of_relative_linear_chord_bound hA hεOne hChord hx.2 hy.2 hxy
    obtain ⟨hMeas, hCount⟩ :=
      lintegral_encard_fiber_iUnion_of_continuousOn f P hPDisjoint hMeasP hCont hInj (μHE[m])
    rw [hCover] at hMeas hCount
    have hHSum : H = ∑' i, μHE[m] (f '' P i) := (lintegral_congr_ae hTarget).trans hCount
    have hISum : I = ∑' i, ∫⁻ x in P i, J x := by
      rw [hSource, ← hCover, lintegral_iUnion hMeasP hPDisjoint]
    have hLocal (i : ℕ) :
        areaLowerFactor m ε * μHE[m] (f '' P i) ≤ areaUpperFactor m ε * (∫⁻ x in P i, J x) ∧
        areaLowerFactor m ε * (∫⁻ x in P i, J x) ≤ areaUpperFactor m ε * μHE[m] (f '' P i) := by
      by_cases hNonempty : (P i).Nonempty
      · obtain ⟨hA, hChord, hDeriv⟩ := hQ i (hNonempty.mono inter_subset_right)
        exact lintegral_jacobian_image_bounds_of_relative_linear_bound hA hεOne (hMeasP i)
          (fun x hx y hy => hChord x hx.2 y hy.2)
          (fun x hx v => by simpa only [ContinuousLinearMap.sub_apply] using hDeriv x hx.2 v)
      · rw [not_nonempty_iff_eq_empty.mp hNonempty]
        simp
    refine ⟨hMeas.aemeasurable.congr hTarget.symm, ?_, ?_⟩
    · rw [hISum, hHSum]
      simpa only [ENNReal.tsum_mul_left] using ENNReal.tsum_le_tsum (fun i => (hLocal i).2)
    · rw [hISum, hHSum]
      simpa only [ENNReal.tsum_mul_left] using ENNReal.tsum_le_tsum (fun i => (hLocal i).1)
  exact ⟨(hUniform (1 / 2) (by norm_num) (by norm_num)).1,
    eq_of_two_sided_area_comparisons m (fun ε hε hεOne => (hUniform ε hε hεOne).2)⟩

/-- The Lipschitz area formula with a nonnegative Borel weight. The right-hand
side sums the weight over the actual fibers, including infinite fibers.

Math Workspace anchor: h-166c68a17af509b5
-/
theorem lipschitz_area_formula_weighted {m n : ℕ} (hm : 0 < m)
    {f : Space[m] → Space[n]} {U s : Set Space[m]} {K : ℝ≥0}
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) (hs : s ⊆ U) (hS : MeasurableSet s)
    {w : Space[m] → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun y => ∑' x : {x ∈ s | f x = y}, w x) μHE[m] ∧
      (∫⁻ x in s, w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ y, ∑' x : {x ∈ s | f x = y}, w x ∂μHE[m] := by
  have hJ : AEMeasurable (fun x => ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x)))
      (volume.restrict s) := (measurable_ofReal_rectangular_gram_jacobian_fderiv f).aemeasurable
  have hfCont : ContinuousOn f s := hf.continuousOn.mono hs
  have hFiber (y : Space[n]) : MeasurableSet {x ∈ s | f x = y} := by
    have hPre : MeasurableSet (s.restrict f ⁻¹' ({y} : Set Space[n])) :=
      hfCont.restrict.measurable (measurableSet_singleton y)
    have hEq : (Subtype.val : s → Space[m]) '' (s.restrict f ⁻¹' ({y} : Set Space[n])) =
        {x ∈ s | f x = y} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, mem_singleton_iff.mp hz⟩
      · intro hx
        exact ⟨⟨x, hx.1⟩, mem_singleton_iff.mpr hx.2, rfl⟩
    rw [← hEq]
    exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hPre
  have hSlice (t : Set Space[m]) (ht : MeasurableSet t) :=
    lipschitz_area_formula_unweighted hm hU hf (inter_subset_left.trans hs) (hS.inter ht)
  exact weighted_area_formula_of_unweighted hJ hw hFiber
    (fun t ht => (hSlice t ht).1) (fun t ht => (hSlice t ht).2)

/-- The weighted formula for a Borel weight defined only on the parameter set.

Math Workspace anchor: h-166c68a17af509b5
-/
theorem lipschitz_area_formula_weighted_on_subtype {m n : ℕ} (hm : 0 < m)
    {f : Space[m] → Space[n]} {U s : Set Space[m]} {K : ℝ≥0}
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) (hs : s ⊆ U) (hS : MeasurableSet s)
    (w : s → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (fun y => ∑' x : {x ∈ s | f x = y}, w ⟨x.1, x.2.1⟩) μHE[m] ∧
      (∫⁻ x : s, w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x.1))
        ∂(volume : Measure Space[m]).comap Subtype.val) =
      ∫⁻ y, ∑' x : {x ∈ s | f x = y}, w ⟨x.1, x.2.1⟩ ∂μHE[m] := by
  let W := Function.extend (Subtype.val : s → Space[m]) w (fun _ => 0)
  have hEmb := MeasurableEmbedding.subtype_coe hS
  have hW : Measurable W := hEmb.measurable_extend hw measurable_const
  have hExtension (x : s) : W x.1 = w x := hEmb.injective.extend_apply _ _ _
  obtain ⟨hCount, hArea⟩ := lipschitz_area_formula_weighted hm hU hf hs hS hW
  have hFiber (y : Space[n]) : (∑' x : {x ∈ s | f x = y}, W x.1) =
      ∑' x : {x ∈ s | f x = y}, w ⟨x.1, x.2.1⟩ :=
    tsum_congr fun x => hExtension ⟨x.1, x.2.1⟩
  refine ⟨hCount.congr (Filter.Eventually.of_forall hFiber), ?_⟩
  calc
    _ = ∫⁻ x : s, W x.1 * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x.1))
        ∂(volume : Measure Space[m]).comap Subtype.val := by
      apply lintegral_congr
      intro x
      rw [hExtension]
    _ = ∫⁻ x in s, W x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x)) :=
      lintegral_subtype_comap (μ := volume) hS
        (fun x : Space[m] => W x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x)))
    _ = _ := hArea.trans (lintegral_congr hFiber)

end
end MathLibrary.Analysis
