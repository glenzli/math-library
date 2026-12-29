import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.RegularScalarChartPartition
import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.LocalRegularCoarea

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set Function
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Weighted scalar coarea on the entire noncritical set, with a Borel
profile given by the actual normalized Hausdorff integral on each fiber.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem scalarCoarea_regular {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {g : 𝔼[m+1] → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t : ℝ => ∫⁻ x in scalarRegularPoints u U ∩ u ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) ∧
    (∫⁻ x in scalarRegularPoints u U, g x * ENNReal.ofReal ‖∇ u x‖ ∂volume) =
      ∫⁻ t : ℝ, (∫⁻ x in scalarRegularPoints u U ∩ u ⁻¹' {t}, g x
        ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) ∂volume := by
  let R := scalarRegularPoints u U
  let fiber (A : Set 𝔼[m+1]) (t : ℝ) :=
    ∫⁻ x in A ∩ u ⁻¹' {t}, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])
  let weight (x : 𝔼[m+1]) := g x * ENNReal.ofReal ‖∇ u x‖
  change Measurable (fiber R) ∧ (∫⁻ x in R, weight x ∂volume) = ∫⁻ t, fiber R t ∂volume
  by_cases hR : R.Nonempty
  · obtain ⟨C, B, hCover, hDisj, hB, hBC⟩ := scalarRegularPoints_exists_chart_partition hU hu hR
    have hCoverR : (⋃ n, B n) = R := hCover
    have hLocal (n : ℕ) : Measurable (fiber (B n)) ∧
        (∫⁻ x in B n, weight x ∂volume) = ∫⁻ t, fiber (B n) t ∂volume :=
      (C n).local_regular_coarea (hB n) (hBC n) hg
    have hFiber : fiber R = fun t => ∑' n, fiber (B n) t := by
      funext t
      rw [← hCoverR]
      exact scalarLevel_lintegral_iUnion hU hu.continuousOn B hB
        (fun n => (hBC n).trans (C n).source_subset) hDisj g (normalizedHausdorffMeasure m) t
    refine ⟨?_, ?_⟩
    · rw [hFiber]
      exact Measurable.ennreal_tsum fun n => (hLocal n).1
    · calc
        ∫⁻ x in R, weight x ∂volume = ∑' n, ∫⁻ x in B n, weight x ∂volume := by
          rw [← hCoverR]
          exact lintegral_iUnion hB hDisj weight
        _ = ∑' n, ∫⁻ t, fiber (B n) t ∂volume :=
          tsum_congr fun n => (hLocal n).2
        _ = ∫⁻ t, (∑' n, fiber (B n) t) ∂volume :=
          (lintegral_tsum fun n => (hLocal n).1.aemeasurable).symm
        _ = ∫⁻ t, fiber R t ∂volume := by rw [hFiber]
  · have hEmpty : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    simp [hEmpty, fiber]

/-- A nonnegative Borel weight defined only on the open domain admits a
Borel extension that preserves every original weight value.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem scalarCoarea_extend_domain_weight {d : ℕ} {U : Set 𝔼[d]} (hU : IsOpen U)
    {g : U → ℝ≥0∞} (hg : Measurable g) :
    ∃ G : 𝔼[d] → ℝ≥0∞, Measurable G ∧ ∀ x : U, G x = g x := by
  obtain ⟨G, hG, hEq⟩ := MeasurableEmbedding.exists_measurable_extend
    (MeasurableEmbedding.subtype_coe hU.measurableSet) hg (fun _ => ⟨0⟩)
  exact ⟨G, hG, fun x => congrFun hEq x⟩

end MathLibrary.GeometricMeasureTheory
