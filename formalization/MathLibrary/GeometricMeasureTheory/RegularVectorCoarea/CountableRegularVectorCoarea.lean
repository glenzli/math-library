import MathLibrary.GeometricMeasureTheory.RegularVectorCoarea.LocalRegularVectorCoarea

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The regular set in the true domain is defined by surjectivity of the actual derivative. -/
def vectorCoareaRegularPoints {d k : ℕ} (f : 𝔼[d] → 𝔼[k]) (U : Set 𝔼[d]) : Set 𝔼[d] :=
  {x | x ∈ U ∧ Surjective (fderiv ℝ f x)}

/-- The local geometric inputs for the weighted transport. The chart is a real open
coordinate homeomorphism with the specified actual derivative ratio. -/
structure RegularVectorCoareaChart {d k : ℕ} (m : ℕ) (f : 𝔼[d] → 𝔼[k]) (U : Set 𝔼[d]) where
  coordinates : 𝔼[d] ≃L[ℝ] 𝔼[m] × 𝔼[k]
  chart : OpenPartialHomeomorph 𝔼[d] (𝔼[m] × 𝔼[k])
  preserves_volume :
    MeasurePreserving coordinates volume ((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k]))
  source_subset : chart.source ⊆ U
  forward_coordinates : ∀ x ∈ chart.source, chart x = ((coordinates x).1, f x)
  smooth_inverse : ContDiffOn ℝ 1 chart.symm chart.target
  derivative_ratio : ∀ z ∈ chart.target,
    rectangular_gram_jacobian (fderiv ℝ (fun y : 𝔼[m] => chart.symm (y, z.2)) z.1) =
      coarea_gram_jacobian (fderiv ℝ f (chart.symm z)) *
        |(fderiv ℝ (coordinates ∘ chart.symm) z).det|

variable {d m k : ℕ} {f : 𝔼[d] → 𝔼[k]} {U : Set 𝔼[d]}

/-- A genuine inverse chart into the source provides an explicit tangent lift for
each target direction, so every point of the chart source is regular. -/
theorem RegularVectorCoareaChart.source_subset_regular
    (C : RegularVectorCoareaChart m f U) (hf : ContDiffOn ℝ 1 f U) :
    C.chart.source ⊆ vectorCoareaRegularPoints f U := by
  intro x hx
  let z := C.chart x
  have hz : z ∈ C.chart.target := C.chart.map_source hx
  have hxz : C.chart.symm z = x := C.chart.left_inv hx
  have hFAt : DifferentiableAt ℝ f (C.chart.symm z) := by
    rw [hxz]
    exact ((hf.mono C.source_subset).contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hVAt : DifferentiableAt ℝ C.chart.symm z :=
    (C.smooth_inverse.contDiffAt (C.chart.open_target.mem_nhds hz)).differentiableAt (by norm_num)
  have hEq : (f ∘ C.chart.symm) =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [C.chart.open_target.mem_nhds hz] with p hp
    have h := C.chart.right_inv hp
    rw [C.forward_coordinates _ (C.chart.map_target hp)] at h
    exact congrArg Prod.snd h
  have hDeriv := (hFAt.hasFDerivAt.comp z hVAt.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq hEq)
  rw [hxz] at hDeriv
  refine ⟨C.source_subset hx, fun t => ?_⟩
  exact ⟨fderiv ℝ C.chart.symm z (0, t), congrArg (fun M : (𝔼[m] × 𝔼[k]) →L[ℝ] 𝔼[k] => M (0, t)) hDeriv⟩

/-- An open cover by actual regular charts has a disjoint Borel refinement indexed by the naturals.

Math Workspace anchor: h-b68fd9ede9ceb271
-/
theorem regular_vector_coarea_chart_partition
    (hf : ContDiffOn ℝ 1 f U)
    (hCov : ∀ x ∈ vectorCoareaRegularPoints f U, ∃ C : RegularVectorCoareaChart m f U, x ∈ C.chart.source)
    (hNonempty : (vectorCoareaRegularPoints f U).Nonempty) :
    ∃ C : ℕ → RegularVectorCoareaChart m f U, ∃ B : ℕ → Set 𝔼[d],
      (⋃ n, B n) = vectorCoareaRegularPoints f U ∧ Pairwise (Disjoint on B) ∧
      (∀ n, MeasurableSet (B n)) ∧ ∀ n, B n ⊆ (C n).chart.source := by
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨C₀, _⟩ := hCov x hx
  letI : Nonempty (RegularVectorCoareaChart m f U) := ⟨C₀⟩
  let V (C : RegularVectorCoareaChart m f U) := C.chart.source
  have hCover : vectorCoareaRegularPoints f U ⊆ ⋃ C, V C := by
    intro p hp
    obtain ⟨C, hC⟩ := hCov p hp
    exact mem_iUnion.2 ⟨C, hC⟩
  obtain ⟨C, hSeq⟩ := IsLindelof.indexed_countable_subcover
    (HereditarilyLindelofSpace.isLindelof (vectorCoareaRegularPoints f U)) V (fun c => c.chart.open_source) hCover
  let W (n : ℕ) := V (C n)
  refine ⟨C, disjointed W, ?_, disjoint_disjointed W, ?_, disjointed_subset W⟩
  · rw [iUnion_disjointed]
    exact subset_antisymm (iUnion_subset fun n => (C n).source_subset_regular hf) hSeq
  · intro n
    rw [disjointed_eq_inter_compl]
    have hm (i : ℕ) : MeasurableSet (W i) := (C i).chart.open_source.measurableSet
    exact (hm n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hm i).compl)

private theorem measurable_vector_fiber_inter (hU : IsOpen U) (hf : ContinuousOn f U)
    {S : Set 𝔼[d]} (hS : MeasurableSet S) (hSU : S ⊆ U) (t : 𝔼[k]) :
    MeasurableSet (S ∩ f ⁻¹' {t}) := by
  classical
  let F := U.piecewise f (fun _ => 0)
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const hU.measurableSet
  have hEq : S ∩ f ⁻¹' {t} = S ∩ F ⁻¹' {t} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, F, piecewise_eq_of_mem U f (fun _ => 0) (hSU hx.1)] using hx.2⟩
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, F, piecewise_eq_of_mem U f (fun _ => 0) (hSU hx.1)] using hx.2⟩
  rw [hEq]
  exact hS.inter (hF (measurableSet_singleton t))

/-- Coarea on the actual noncritical set follows from a regular chart at every
noncritical point. The true fiber profile is Borel for every nonnegative Borel weight.

Math Workspace anchor: h-b68fd9ede9ceb271
-/
theorem regular_vector_coarea_of_chart_cover (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hCov : ∀ x ∈ vectorCoareaRegularPoints f U, ∃ C : RegularVectorCoareaChart m f U, x ∈ C.chart.source)
    {g : 𝔼[d] → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t : 𝔼[k] => ∫⁻ x in vectorCoareaRegularPoints f U ∩ f ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[d])) ∧
    (∫⁻ x in vectorCoareaRegularPoints f U, g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ t : 𝔼[k], ∫⁻ x in vectorCoareaRegularPoints f U ∩ f ⁻¹' {t}, g x
        ∂(normalizedHausdorffMeasure m : Measure 𝔼[d]) := by
  let R := vectorCoareaRegularPoints f U
  let fiber (A : Set 𝔼[d]) (t : 𝔼[k]) :=
    ∫⁻ x in A ∩ f ⁻¹' {t}, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[d])
  let weight (x : 𝔼[d]) := g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))
  change Measurable (fiber R) ∧ (∫⁻ x in R, weight x) = ∫⁻ t, fiber R t
  by_cases hR : R.Nonempty
  · obtain ⟨C, B, hCover, hDisj, hB, hBC⟩ := regular_vector_coarea_chart_partition hf hCov hR
    have hLocal (n : ℕ) : Measurable (fiber (B n)) ∧
        (∫⁻ x in B n, weight x) = ∫⁻ t, fiber (B n) t :=
      local_regular_vector_coarea (C n).preserves_volume (C n).forward_coordinates
        (hf.mono (C n).source_subset) (C n).smooth_inverse (C n).derivative_ratio (hB n) (hBC n) hg
    have hFiber : fiber R = fun t => ∑' n, fiber (B n) t := by
      funext t
      change ∫⁻ x in R ∩ f ⁻¹' {t}, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[d]) = _
      rw [show R = ⋃ n, B n from hCover.symm, iUnion_inter]
      exact lintegral_iUnion
        (fun n => measurable_vector_fiber_inter hU hf.continuousOn (hB n) ((hBC n).trans (C n).source_subset) t)
        (fun _ _ hij => (hDisj hij).mono inter_subset_left inter_subset_left) g
    refine ⟨?_, ?_⟩
    · rw [hFiber]
      exact Measurable.ennreal_tsum fun n => (hLocal n).1
    · calc
        ∫⁻ x in R, weight x = ∑' n, ∫⁻ x in B n, weight x := by
          rw [show R = ⋃ n, B n from hCover.symm]
          exact lintegral_iUnion hB hDisj weight
        _ = ∑' n, ∫⁻ t, fiber (B n) t := tsum_congr fun n => (hLocal n).2
        _ = ∫⁻ t, (∑' n, fiber (B n) t) := (lintegral_tsum fun n => (hLocal n).1.aemeasurable).symm
        _ = ∫⁻ t, fiber R t := by rw [hFiber]
  · have hEmpty : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    simp [hEmpty, fiber]

end MathLibrary.GeometricMeasureTheory
