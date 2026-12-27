import MathLibrary.Analysis.MetricCurveLength

namespace MathLibrary.Analysis

open Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- A finite strictly increasing partition of a closed interval including its endpoints.
The partition of a singleton has zero segments. -/
structure MetricCurveGrid (a b : ℝ) where
  segmentCount : ℕ
  node : ℕ → ℝ
  ordered : StrictMonoOn node (Iic segmentCount)
  mem_interval : ∀ i ∈ Iic segmentCount, node i ∈ Icc a b
  first : node 0 = a
  last : node segmentCount = b

namespace MetricCurveGrid

variable {a b : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- The largest gap between neighbors, with mesh zero for a grid with no segments. -/
def mesh (grid : MetricCurveGrid a b) : ℝ :=
  ↑((Finset.range grid.segmentCount).sup fun i => nndist (grid.node (i + 1)) (grid.node i))

/-- The length of the polygonal sampling, defined using only distances. -/
def polygonalLength (grid : MetricCurveGrid a b) (γ : ℝ → X) : ℝ :=
  ∑ i ∈ Finset.range grid.segmentCount, dist (γ (grid.node (i + 1))) (γ (grid.node i))

private theorem dist_nodes_le_mesh (grid : MetricCurveGrid a b) {i : ℕ}
    (hi : i < grid.segmentCount) : dist (grid.node (i + 1)) (grid.node i) ≤ grid.mesh := by
  exact_mod_cast (Finset.le_sup (f := fun i => nndist (grid.node (i + 1)) (grid.node i))
    (Finset.mem_range.mpr hi))

private theorem exists_node_ge (grid : MetricCurveGrid a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ i ≤ grid.segmentCount, x ≤ grid.node i := by
  refine ⟨grid.segmentCount, le_rfl, ?_⟩
  simpa only [grid.last] using hx.2

private def ceilingIndex (grid : MetricCurveGrid a b) (x : ℝ) : ℕ := by
  classical
  exact if hx : x ∈ Icc a b then Nat.find (grid.exists_node_ge hx) else 0

private theorem ceilingIndex_spec (grid : MetricCurveGrid a b) {x : ℝ} (hx : x ∈ Icc a b) :
    grid.ceilingIndex x ≤ grid.segmentCount ∧ x ≤ grid.node (grid.ceilingIndex x) := by
  classical
  simpa only [ceilingIndex, dif_pos hx] using Nat.find_spec (grid.exists_node_ge hx)

private theorem ceilingIndex_le_of_le_node (grid : MetricCurveGrid a b) {x : ℝ}
    (hx : x ∈ Icc a b) {i : ℕ} (hi : i ≤ grid.segmentCount) (hxi : x ≤ grid.node i) :
    grid.ceilingIndex x ≤ i := by
  classical
  rw [ceilingIndex, dif_pos hx]
  exact Nat.find_min' (grid.exists_node_ge hx) ⟨hi, hxi⟩

private theorem ceilingIndex_monotoneOn (grid : MetricCurveGrid a b) :
    MonotoneOn grid.ceilingIndex (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨hi, hnode⟩ := grid.ceilingIndex_spec hy
  exact grid.ceilingIndex_le_of_le_node hx hi (hxy.trans hnode)

private theorem dist_ceilingNode_le_mesh (grid : MetricCurveGrid a b) {x : ℝ}
    (hx : x ∈ Icc a b) : dist (grid.node (grid.ceilingIndex x)) x ≤ grid.mesh := by
  obtain ⟨hi, hnode⟩ := grid.ceilingIndex_spec hx
  cases hindex : grid.ceilingIndex x with
  | zero =>
      have hEq : grid.node 0 = x := by
        refine le_antisymm (grid.first.trans_le hx.1) ?_
        simpa only [hindex] using hnode
      rw [hEq, dist_self]
      exact NNReal.coe_nonneg _
  | succ j =>
      have hj : j < grid.segmentCount := by omega
      have hjx : grid.node j < x := lt_of_not_ge fun h => by
        have hle := grid.ceilingIndex_le_of_le_node hx hj.le h
        omega
      have hxj : x ≤ grid.node (j + 1) := by
        simpa only [hindex, Nat.succ_eq_add_one] using hnode
      calc
        dist (grid.node (j + 1)) x = grid.node (j + 1) - x := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxj)]
        _ ≤ grid.node (j + 1) - grid.node j := sub_le_sub_left hjx.le _
        _ = dist (grid.node (j + 1)) (grid.node j) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hjx.le.trans hxj))]
        _ ≤ grid.mesh := grid.dist_nodes_le_mesh hj

private theorem polygonalLength_le_variation (grid : MetricCurveGrid a b) (γ : ℝ → X) :
    ENNReal.ofReal (grid.polygonalLength γ) ≤ eVariationOn γ (Icc a b) := by
  rw [eVariationOn_eq_metric_endpoint_partition_sums]
  exact le_iSup_of_le ⟨grid.segmentCount, grid.node, grid.ordered, grid.mem_interval,
    grid.first, grid.last⟩ le_rfl

private theorem sum_projected_dist_le (grid reference : MetricCurveGrid a b) (γ : ℝ → X) :
    (∑ j ∈ Finset.range reference.segmentCount,
      dist (γ (grid.node (grid.ceilingIndex (reference.node (j + 1)))))
        (γ (grid.node (grid.ceilingIndex (reference.node j))))) ≤ grid.polygonalLength γ := by
  let index (j : ℕ) := grid.ceilingIndex (reference.node j)
  let step (j : ℕ) := dist (γ (grid.node (j + 1))) (γ (grid.node j))
  have hmonotone : MonotoneOn index (Iic reference.segmentCount) := by
    intro i hi j hj hij
    exact grid.ceilingIndex_monotoneOn (reference.mem_interval i hi) (reference.mem_interval j hj)
      (reference.ordered.monotoneOn hi hj hij)
  have hnext (j : ℕ) (hj : j ∈ Finset.range reference.segmentCount) : index j ≤ index (j + 1) := by
    have hlt := Finset.mem_range.mp hj
    exact hmonotone hlt.le hlt (Nat.le_succ _)
  have hfirstlast : index 0 ≤ index reference.segmentCount :=
    hmonotone (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr le_rfl) (Nat.zero_le _)
  have hlast : index reference.segmentCount ≤ grid.segmentCount :=
    (grid.ceilingIndex_spec (reference.mem_interval _ (mem_Iic.mpr le_rfl))).1
  calc
    _ ≤ ∑ j ∈ Finset.range reference.segmentCount, ∑ i ∈ Finset.Ico (index j) (index (j + 1)), step i := by
      refine Finset.sum_le_sum fun j hj => ?_
      simpa only [index, step, Function.comp_apply, dist_comm] using
        dist_le_Ico_sum_dist (γ ∘ grid.node) (hnext j hj)
    _ = ∑ i ∈ Finset.range (index reference.segmentCount), step i -
        ∑ i ∈ Finset.range (index 0), step i := by
      calc
        _ = ∑ j ∈ Finset.range reference.segmentCount,
            ((∑ i ∈ Finset.range (index (j + 1)), step i) -
              ∑ i ∈ Finset.range (index j), step i) :=
          Finset.sum_congr rfl fun j hj => Finset.sum_Ico_eq_sub step (hnext j hj)
        _ = _ := Finset.sum_range_sub (fun j => ∑ i ∈ Finset.range (index j), step i)
          reference.segmentCount
    _ = ∑ i ∈ Finset.Ico (index 0) (index reference.segmentCount), step i :=
      (Finset.sum_Ico_eq_sub step hfirstlast).symm
    _ ≤ grid.polygonalLength γ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hlast)
      · intro i _ _
        exact dist_nonneg

/-- For every continuous metric curve on a closed interval, the polygonal sums of
any family of endpoint grids with mesh tending to zero converge to the extended
length. The limit may be infinite, and the grids may have unrelated nodes.

Math Workspace anchor: h-03081badfd25eabf Convergence of polygonal length as the mesh tends to zero.
-/
theorem tendsto_polygonalLength_of_mesh_tendsto_zero {ι : Type*} {l : Filter ι}
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc a b)) (grids : ι → MetricCurveGrid a b)
    (hFine : Tendsto (fun i => (grids i).mesh) l (𝓝 0)) :
    Tendsto (fun i => ENNReal.ofReal ((grids i).polygonalLength γ)) l
      (𝓝 (eVariationOn γ (Icc a b))) := by
  have hUniform := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  have hProjection (x : ℝ) (hx : x ∈ Icc a b) :
      Tendsto (fun i => γ ((grids i).node ((grids i).ceilingIndex x))) l (𝓝 (γ x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
    filter_upwards [(tendsto_order.mp hFine).2 δ hδ] with i hi
    exact hclose _ ((grids i).mem_interval _ ((grids i).ceilingIndex_spec hx).1) _ hx
      (((grids i).dist_ceilingNode_le_mesh hx).trans_lt hi)
  rw [tendsto_order]
  constructor
  · intro r hr
    rw [eVariationOn_eq_metric_endpoint_partition_sums] at hr
    obtain ⟨⟨n, u, hmono, hmem, hfirst, hlast⟩, href⟩ := lt_iSup_iff.mp hr
    let reference : MetricCurveGrid a b := ⟨n, u, hmono, hmem, hfirst, hlast⟩
    have hReference : r < ENNReal.ofReal (reference.polygonalLength γ) := href
    have hProjected : Tendsto (fun i => ∑ j ∈ Finset.range reference.segmentCount,
        dist (γ ((grids i).node ((grids i).ceilingIndex (reference.node (j + 1)))))
          (γ ((grids i).node ((grids i).ceilingIndex (reference.node j))))) l
        (𝓝 (reference.polygonalLength γ)) := by
      refine tendsto_finset_sum _ fun j hj => ?_
      have hlt := Finset.mem_range.mp hj
      exact (hProjection _ (reference.mem_interval _ hlt)).dist
        (hProjection _ (reference.mem_interval _ hlt.le))
    exact ((ENNReal.tendsto_ofReal hProjected).eventually_const_lt hReference).mono fun i hi =>
      hi.trans_le (ENNReal.ofReal_le_ofReal ((grids i).sum_projected_dist_le reference γ))
  · intro r hr
    exact Filter.Eventually.of_forall fun i =>
      ((grids i).polygonalLength_le_variation γ).trans_lt hr

end MetricCurveGrid
end
end MathLibrary.Analysis
