import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalChartArea

/-! # Finiteness of normalized area on compact embedded hypersurfaces -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

private theorem short_normal_chart_closedBall_area_lt_top
    {m : ℕ} {M : Set E[m]} {ν : M → E[m]} {x : M}
    (c : ShortNormalEmbeddedChart m M ν x) (hM : MeasurableSet M) {r : ℝ}
    (hSub : closedBall c.center r ⊆ c.coordinates.source) :
    (normalizedHausdorffMeasure m : Measure M) (c.coordinates '' closedBall c.center r) < ∞ := by
  let B : Set P[m] := closedBall c.center r
  have hArea := short_normal_chart_area_weighted c hM
    (S := B) isClosed_closedBall.measurableSet hSub (g := fun _ => 1) measurable_const
  simp only [setLIntegral_one, one_mul] at hArea
  rw [hArea]
  let J (u : P[m]) : ℝ := rectangular_gram_jacobian (fderiv ℝ c.position u)
  have hContinuous : ContinuousOn J B := (continuous_areaGramJacobian m (m + 1)).comp_continuousOn
    ((c.smoothOn.continuousOn_fderiv_of_isOpen c.coordinates.open_source (by norm_num)).mono hSub)
  obtain ⟨C, hBound⟩ := (isCompact_closedBall c.center r).exists_bound_of_continuousOn hContinuous
  calc
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal C := by
      refine setLIntegral_mono measurable_const fun u hu => ENNReal.ofReal_le_ofReal ?_
      exact (le_abs_self (J u)).trans (by simpa only [Real.norm_eq_abs] using hBound u hu)
    _ = ENNReal.ofReal C * volume B := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- A compact hypersurface covered by genuine regular embedded charts has
finite normalized Hausdorff area for its inherited metric. -/
theorem short_normal_finite_area {m : ℕ} {M : Set E[m]} {ν : M → E[m]}
    (hM : IsCompact M) (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x)) :
    (normalizedHausdorffMeasure m : Measure M) univ < ∞ := by
  classical
  let μ : Measure M := normalizedHausdorffMeasure m
  have hNeighborhood (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ μ U < ∞ := by
    obtain ⟨c⟩ := charts x
    obtain ⟨r, hr, hSub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (c.coordinates.open_source.mem_nhds c.center_mem)
    let U : Set M := c.coordinates '' ball c.center r
    have hOpen : IsOpen U := c.coordinates.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hSub)
    have hHere : x ∈ U := ⟨c.center, mem_ball_self hr, c.center_eq⟩
    have hFinite : μ U < ∞ :=
      (measure_mono (image_mono ball_subset_closedBall)).trans_lt
        (short_normal_chart_closedBall_area_lt_top c hM.isClosed.measurableSet hSub)
    exact ⟨U, hOpen, hHere, hFinite⟩
  choose U hOpen hEach hFinite using hNeighborhood
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have hCover : (univ : Set M) ⊆ ⋃ x : M, U x := fun x _ => mem_iUnion.mpr ⟨x, hEach x⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  calc
    μ univ ≤ μ (⋃ x ∈ I, U x) := measure_mono hI
    _ ≤ ∑ x ∈ I, μ (U x) := measure_biUnion_finset_le I U
    _ < ∞ := ENNReal.sum_lt_top.mpr fun x _ => hFinite x

end MathLibrary.GeometricMeasureTheory
