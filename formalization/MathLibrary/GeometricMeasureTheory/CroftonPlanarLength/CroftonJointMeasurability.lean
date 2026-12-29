import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonCompactCounting
import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonCompactApproximation
import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonNullSweep
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem measurable_crofton_count_compact {K : Set Plane} (hK : IsCompact K) :
    Measurable (fun p : ℝ × ℝ => crofton_count K (crofton_normal p.1) p.2) := by
  exact measurable_compact_level_count hK continuous_crofton_projection_normal

/-- For an increasing sequence of sets, each actual line has the supremum
of the intersection counts of the constituent sets. -/
theorem crofton_count_iUnion_nat {K : ℕ → Set Plane} (hK : Monotone K) (u : Plane) (t : ℝ) :
    crofton_count (⋃ n, K n) u t = ⨆ n, crofton_count (K n) u t := by
  have hFiber : crofton_line_fiber (⋃ n, K n) u t = ⋃ n, crofton_line_fiber (K n) u t := by
    ext x
    simp only [crofton_line_fiber, mem_setOf_eq, mem_iUnion, exists_and_right]
  have hMono : Monotone (fun n => crofton_line_fiber (K n) u t) :=
    fun _ _ hn _ hx => ⟨hK hn hx.1, hx.2⟩
  simp only [crofton_count, hFiber, encard_iUnion_nat_of_monotone _ hMono, ENat.toENNReal_iSup]

/-- Joint Borel measurability up to a product null set holds for every Borel
set with sigma-finite one-dimensional Hausdorff measure. -/
theorem aemeasurable_crofton_count_of_sigmaFinite {E : Set Plane} (hE : MeasurableSet E)
    [SigmaFinite ((μH[1] : Measure Plane).restrict E)] :
    AEMeasurable (fun p : ℝ × ℝ => crofton_count E (crofton_normal p.1) p.2)
      crofton_joint_parameter_measure := by
  obtain ⟨Q, hMono, hCompact, hSubset, hNull₀⟩ :=
    crofton_exists_monotone_compact_approximation ((μH[1] : Measure Plane).restrict E) hE
  let P := ⋃ n, Q n
  have hPMeas : MeasurableSet P := MeasurableSet.iUnion fun n => (hCompact n).measurableSet
  have hPSub : P ⊆ E := iUnion_subset hSubset
  have hNull : μH[1] (E \ P) = 0 := by
    rwa [Measure.restrict_apply (hE.diff hPMeas), inter_eq_left.mpr diff_subset] at hNull₀
  have hMeas : Measurable (fun p : ℝ × ℝ => crofton_count P (crofton_normal p.1) p.2) := by
    simpa only [P, crofton_count_iUnion_nat hMono] using
      (Measurable.iSup fun n => measurable_crofton_count_compact (hCompact n))
  have hAvoid : ∀ᵐ p ∂crofton_joint_parameter_measure, p ∉ crofton_swept_parameters (E \ P) :=
    measure_eq_zero_iff_ae_notMem.1 (crofton_null_sweep hNull)
  apply hMeas.aemeasurable.congr
  filter_upwards [hAvoid] with p hp
  have hEqual : crofton_line_fiber P (crofton_normal p.1) p.2 =
      crofton_line_fiber E (crofton_normal p.1) p.2 := by
    ext x
    constructor
    · rintro ⟨hxP, hxLevel⟩
      exact ⟨hPSub hxP, hxLevel⟩
    · rintro ⟨hxE, hxLevel⟩
      refine ⟨?_, hxLevel⟩
      by_contra hxP
      exact hp ⟨x, ⟨hxE, hxP⟩, hxLevel⟩
  simp only [crofton_count, hEqual]

/-- The almost-everywhere measurable form used for product measure
integration of the actual Crofton count. -/
theorem aemeasurable_crofton_count {E : Set Plane} (hE : MeasurableSet E)
    [IsLocallyFiniteMeasure ((μH[1] : Measure Plane).restrict E)] :
    AEMeasurable (fun p : ℝ × ℝ => crofton_count E (crofton_normal p.1) p.2)
      crofton_joint_parameter_measure :=
  aemeasurable_crofton_count_of_sigmaFinite hE

/-- The actual line-intersection count is jointly measurable in the
completion of the half-open angle and offset product measure.

Math Workspace anchor: h-a51efe941aa2e50c
-/
theorem crofton_count_jointly_measurable {E : Set Plane} (hE : MeasurableSet E)
    (hLoc : ∀ K : Set Plane, IsCompact K → normalizedHausdorffMeasure 1 (E ∩ K) < ∞) :
    @Measurable (NullMeasurableSpace (ℝ × ℝ) crofton_joint_parameter_measure) ℝ≥0∞ _ _
      (fun p : ℝ × ℝ => crofton_count E (crofton_normal p.1) p.2) := by
  letI : IsFiniteMeasureOnCompacts ((μH[1] : Measure Plane).restrict E) :=
    ⟨fun K hK => by
      rw [Measure.restrict_apply hK.measurableSet, inter_comm]
      simpa only [normalizedHausdorffMeasure_one_eq_hausdorffMeasure] using hLoc K hK⟩
  exact (aemeasurable_crofton_count hE).nullMeasurable.measurable'

end MathLibrary.GeometricMeasureTheory
