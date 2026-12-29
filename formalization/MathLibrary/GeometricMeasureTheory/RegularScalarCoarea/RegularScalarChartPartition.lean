import MathLibrary.GeometricMeasureTheory.ScalarLevelSets.ScalarLevelSetCharts
import Mathlib.Order.Disjointed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Compactness.Lindelof

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set Function
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Regular points of a real-valued function on its given open domain.

Math Workspace anchor: h-f11a1f69f2344198
-/
def scalarRegularPoints {d : ℕ} (u : 𝔼[d] → ℝ) (U : Set 𝔼[d]) : Set 𝔼[d] :=
  {x ∈ U | ∇ u x ≠ 0}

private theorem scalarLevelChart_source_subset_regular {m : ℕ} {u : 𝔼[m+1] → ℝ}
    {U : Set 𝔼[m+1]} (C : ScalarLevelSetChart u U) :
    C.chart.source ⊆ scalarRegularPoints u U := by
  intro x hx
  refine ⟨C.source_subset hx, ?_⟩
  intro h
  exact C.pivot_nonzero x hx (by simp [h])

/-- The entire regular set is the union of the actual source neighborhoods
of the local scalar level-coordinate charts.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem scalarRegularPoints_eq_iUnion_charts {m : ℕ} {u : 𝔼[m+1] → ℝ}
    {U : Set 𝔼[m+1]} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    scalarRegularPoints u U = ⋃ C : ScalarLevelSetChart u U, C.chart.source := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨C, hxC⟩ := exists_scalarLevelSetChart hU hu hx.1 hx.2
    exact mem_iUnion.2 ⟨C, hxC⟩
  · exact iUnion_subset scalarLevelChart_source_subset_regular

/-- The set of regular points is open in the full Euclidean ambient space.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem isOpen_scalarRegularPoints {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    IsOpen (scalarRegularPoints u U) := by
  rw [scalarRegularPoints_eq_iUnion_charts hU hu]
  exact isOpen_iUnion fun C => C.chart.open_source

/-- On a nonempty regular set the actual charts admit a countable Borel
partition, with each piece contained in its original chart source.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem scalarRegularPoints_exists_chart_partition {m : ℕ} {u : 𝔼[m+1] → ℝ}
    {U : Set 𝔼[m+1]} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hR : (scalarRegularPoints u U).Nonempty) :
    ∃ C : ℕ → ScalarLevelSetChart u U, ∃ B : ℕ → Set 𝔼[m+1],
      (⋃ n, B n) = scalarRegularPoints u U ∧ Pairwise (Disjoint on B) ∧
      (∀ n, MeasurableSet (B n)) ∧ ∀ n, B n ⊆ (C n).chart.source := by
  obtain ⟨x, hx⟩ := hR
  obtain ⟨C₀, _⟩ := exists_scalarLevelSetChart hU hu hx.1 hx.2
  letI : Nonempty (ScalarLevelSetChart u U) := ⟨C₀⟩
  let V (C : ScalarLevelSetChart u U) := C.chart.source
  have hC : scalarRegularPoints u U ⊆ ⋃ C, V C :=
    le_of_eq (scalarRegularPoints_eq_iUnion_charts hU hu)
  obtain ⟨C, hCov⟩ := IsLindelof.indexed_countable_subcover
    (HereditarilyLindelofSpace.isLindelof (scalarRegularPoints u U)) V (fun c => c.chart.open_source) hC
  let W (n : ℕ) := V (C n)
  refine ⟨C, disjointed W, ?_, disjoint_disjointed W, ?_, disjointed_subset W⟩
  · rw [iUnion_disjointed]
    exact subset_antisymm (iUnion_subset fun n => scalarLevelChart_source_subset_regular (C n)) hCov
  · intro n
    rw [disjointed_eq_inter_compl]
    have hm (i : ℕ) : MeasurableSet (W i) := (C i).chart.open_source.measurableSet
    exact (hm n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hm i).compl)

/-- Intersecting a Borel subset of the open function domain with an
actual level set preserves Borel measurability.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem scalarLevel_inter_measurableSet {d : ℕ} {u : 𝔼[d] → ℝ} {S U : Set 𝔼[d]}
    (hU : IsOpen U) (hu : ContinuousOn u U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (t : ℝ) : MeasurableSet (S ∩ u ⁻¹' {t}) := by
  classical
  let f := U.piecewise u (fun _ => 0)
  have hf : Measurable f := hu.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  have hInter : S ∩ u ⁻¹' {t} = S ∩ f ⁻¹' {t} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, f, piecewise_eq_of_mem U u (fun _ => 0) (hSU hx.1)] using hx.2⟩
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, f, piecewise_eq_of_mem U u (fun _ => 0) (hSU hx.1)] using hx.2⟩
  rw [hInter]
  exact hS.inter (hf (measurableSet_singleton t))

/-- A Borel partition remains disjoint at each fixed height, and the
sum of its fiber integrals is the fiber integral over the union.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem scalarLevel_lintegral_iUnion {d : ℕ} {u : 𝔼[d] → ℝ} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hu : ContinuousOn u U) (B : ℕ → Set 𝔼[d])
    (hB : ∀ n, MeasurableSet (B n)) (hBU : ∀ n, B n ⊆ U) (hd : Pairwise (Disjoint on B))
    (g : 𝔼[d] → ℝ≥0∞) (ν : Measure 𝔼[d]) (t : ℝ) :
    ∫⁻ x in (⋃ n, B n) ∩ u ⁻¹' {t}, g x ∂ν =
      ∑' n, ∫⁻ x in B n ∩ u ⁻¹' {t}, g x ∂ν := by
  rw [iUnion_inter]
  exact lintegral_iUnion (fun n => scalarLevel_inter_measurableSet hU hu (hB n) (hBU n) t)
    (fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left) g

end MathLibrary.GeometricMeasureTheory
