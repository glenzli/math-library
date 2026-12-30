import MathLibrary.FunctionalAnalysis.CompactOperatorCriteria
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The source's bounded input sequence condition is exactly ordinary
boundedness of its range in the actual normed input space. -/
theorem compactOperator_sequence_bounded_iff (u : ℕ → X) :
    Bornology.IsBounded (range u) ↔ ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
  simp only [Set.range_subset_iff, mem_closedBall, dist_zero_right]

/-- The actual compact-operator sequential criterion, without assuming
either space complete. The reverse approximate closure points at positive
radius 1/(n+1) and use a strictly increasing subsequence.
Math Workspace anchor: h-a0f5b80fa203ba9e 序列判据 -/
theorem compactOperator_iff_boundedSequence (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔ ∀ u : ℕ → X, Bornology.IsBounded (range u) →
      ∃ y : Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => T (u (φ n))) atTop (𝓝 y) := by
  classical
  constructor
  · intro hT u hu
    have hc : IsCompact (closure (T '' range u)) :=
      IsCompactOperator.isCompact_closure_image_of_bounded
        (f := T.toLinearMap) hT hu
    obtain ⟨y,_,φ,hφ,hy⟩ := hc.isSeqCompact (x := fun n => T (u n))
      (fun n => subset_closure ⟨u n,mem_range_self n,rfl⟩)
    exact ⟨y,φ,hφ,hy⟩
  · intro h
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall
      T.toLinearMap (r := 1) zero_lt_one).mpr
    apply IsSeqCompact.isCompact
    intro v hv
    have ha (n : ℕ) : ∃ x : X, x ∈ closedBall 0 1 ∧
        dist (v n) (T x) < 1 / ((n:ℝ)+1) := by
      obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hv n)
        (1/((n:ℝ)+1)) (by positivity)
      exact ⟨x,hx,hy⟩
    choose u hu hd using ha
    have hb : Bornology.IsBounded (range u) :=
      Metric.isBounded_closedBall.subset (range_subset_iff.mpr hu)
    obtain ⟨y,φ,hφ,hlim⟩ := h u hb
    have ht : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hdist : Tendsto (fun n => dist (T (u (φ n))) (v (φ n))) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      · intro n
        exact dist_nonneg
      · intro n
        change dist (T (u (φ n))) (v (φ n)) ≤ 1/((φ n:ℝ)+1)
        rw [dist_comm]
        exact (hd (φ n)).le
    have hy := hlim.congr_dist hdist
    refine ⟨y,?_,φ,hφ,hy⟩
    exact isClosed_closure.mem_of_tendsto hy (Eventually.of_forall fun n => hv (φ n))

/-- The norm-limit theorem is already standard Mathlib; the original
finite-rank corollary uses the preceding actual finite-rank criterion.
Math Workspace anchor: h-fbbacd9e82af7434 紧算子的算子范数极限 -/
theorem compactOperator_normLimit [CompleteSpace Y] (T : X →L[𝕜] Y)
    (F : ℕ → X →L[𝕜] Y) (hlim : Tendsto (fun n => ‖F n - T‖) atTop (𝓝 0)) :
    ((∀ n, IsCompactOperator (F n)) → IsCompactOperator T) ∧
    ((∀ n, FiniteDimensional 𝕜 (LinearMap.range (F n).toLinearMap)) → IsCompactOperator T) := by
  have ht : Tendsto F atTop (𝓝 T) := tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  have hk (h : ∀ n, IsCompactOperator (F n)) : IsCompactOperator T :=
    isCompactOperator_of_tendsto ht (Eventually.of_forall h)
  exact ⟨hk, fun h => hk fun n => finiteRank_isCompactOperator (F n) (h n)⟩

end MathLibrary.FunctionalAnalysis
