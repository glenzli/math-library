import MathLibrary.GeometricMeasureTheory.CompactFrostman.DyadicFrostmanGeometry
import MathLibrary.GeometricMeasureTheory.CompactFrostman.FinitePartitionAtomicMeasure
import MathLibrary.GeometricMeasureTheory.CompactFrostman.FrostmanCapacityLower

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

private theorem exists_partition_node_at_depth {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ q.cell) {j N : ℕ} (hj : j ≤ N) :
    ∃ p : PartitionNode (Fin d → Fin 2) N, partitionNodeDepth N p = j ∧
      x ∈ ((DyadicEuclideanCube.partition s).label N q p).cell := by
  induction j generalizing N q with
  | zero =>
    refine ⟨partitionRoot _ N,?_ ,?_⟩
    · cases N <;> rfl
    · simpa only [FinitePartition.label_root] using hx
  | succ j ih =>
    cases N with
    | zero => omega
    | succ N =>
      obtain ⟨i,hi⟩ := mem_iUnion.1 (q.cell_eq_iUnion_child ▸ hx)
      obtain ⟨p,hP,hMem⟩ := ih (q.child i) hi (Nat.le_of_succ_le_succ hj)
      exact ⟨partitionBelow i p,by simp only [partitionBelow,partitionNodeDepth,hP],hMem⟩

private theorem nodeCapacity_le_weight_of_label {I : Type} [Fintype I] {L X : Type*}
    (T : FinitePartition I L X) (E : Set X) (N : ℕ) (q : L) (p : PartitionNode I N) :
    T.nodeCapacity E N q p ≤ T.weight (T.label N q p) := by
  classical
  induction N generalizing q with
  | zero =>
    change T.capacity E 0 q ≤ T.weight q
    rw [FinitePartition.capacity]
    split
    · exact le_rfl
    · exact T.weight_nonneg q
  | succ N ih =>
    change Unit ⊕ (I × PartitionNode I N) at p
    rcases p with ⟨⟩ | ⟨i,u⟩
    · exact min_le_left _ _
    · exact ih (T.child q i) u

/-- At a finite depth a prescribed mass below the capacity is realized
on the actual set with the power-of-side bound at every dyadic cell.

Math Workspace anchor: h-4d74a853257db385
-/
theorem exists_dyadic_measure_at_depth {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hCapacity : M ≤ (DyadicEuclideanCube.partition s).capacity E N q) :
    ∃ ν : Measure E, ν univ = ENNReal.ofReal M ∧
      ∀ p : PartitionNode (Fin d → Fin 2) N,
        ν (Subtype.val ⁻¹' ((DyadicEuclideanCube.partition s).label N q p).cell) ≤
          ENNReal.ofReal (((DyadicEuclideanCube.partition s).label N q p).side^s) := by
  let T := DyadicEuclideanCube.partition (d := d) s
  obtain ⟨m,hmRoot,hm⟩ := T.exists_feasibleMass E N q hM hCapacity
  obtain ⟨ν,hMass,_,hNodes⟩ := T.exists_measure_of_feasibleMass
    (fun cube => cube.measurableSet_cell) E N q hm
  refine ⟨ν,hMass.trans (congrArg ENNReal.ofReal hmRoot),?_⟩
  intro p
  change ν (Subtype.val ⁻¹' T.cell (T.label N q p)) ≤ ENNReal.ofReal (T.weight (T.label N q p))
  rw [hNodes p]
  exact ENNReal.ofReal_le_ofReal
    ((T.feasibleMass_bounds E N q hm p).2.trans (nodeCapacity_le_weight_of_label T E N q p))

/-- Once the finite tree is deep enough, a closed ball is covered by
at most three occupied half-open cells per coordinate at the chosen level.

Math Workspace anchor: h-4d74a853257db385
-/
theorem dyadic_measure_closedBall_bound_at_level {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ q.cell) (ν : Measure E) {j N : ℕ}
    (hj : j ≤ N) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : r ≤ q.side*(2⁻¹ : ℝ)^j)
    (hCells : ∀ p : PartitionNode (Fin d → Fin 2) N,
      ν (Subtype.val ⁻¹' ((DyadicEuclideanCube.partition s).label N q p).cell) ≤
        ENNReal.ofReal (((DyadicEuclideanCube.partition s).label N q p).side^s)) :
    ν (Subtype.val ⁻¹' closedBall x r) ≤ ENNReal.ofReal ((3 : ℝ)^d*(q.side*(2⁻¹ : ℝ)^j)^s) := by
  classical
  let ℓ := q.side*(2⁻¹ : ℝ)^j
  have hℓ : 0 < ℓ := mul_pos q.side_pos (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) _)
  let T := DyadicEuclideanCube.partition (d := d) s
  let G := occupiedGridIndices ℓ (closedBall (x-q.origin) r)
  letI : Fintype G := (finite_occupiedGridIndices hℓ isBounded_closedBall).fintype
  let gridCube (k : Fin d → ℤ) : DyadicEuclideanCube d := ⟨q.origin,ℓ,hℓ,k⟩
  have hSide (p : PartitionNode (Fin d → Fin 2) N) (hp : partitionNodeDepth N p = j) :
      (T.label N q p).side = ℓ := by
    change ((DyadicEuclideanCube.partition s).label N q p).side = _
    rw [dyadic_side_at_node,hp]
  have hOrigin (p : PartitionNode (Fin d → Fin 2) N) : (T.label N q p).origin = q.origin :=
    (congrArg DyadicEuclideanCube.origin (dyadicSubcube_eq_label s q ⟨N,p⟩)).symm.trans
      (dyadicSubcube_origin q ⟨N,p⟩)
  have hCover : (Subtype.val ⁻¹' closedBall x r : Set E) ⊆
      ⋃ k : G, Subtype.val ⁻¹' (gridCube k).cell := by
    intro z hz
    let k := halfOpenGridIndex ℓ ((z : EuclideanSpace ℝ (Fin d))-q.origin)
    have hBall : (z : EuclideanSpace ℝ (Fin d))-q.origin ∈ closedBall (x-q.origin) r := by
      rw [mem_closedBall,dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
      exact mem_closedBall.1 hz
    have hk : k ∈ G := by
      change k ∈ occupiedGridIndices ℓ _
      rw [occupiedGridIndices_eq_image hℓ]
      exact mem_image_of_mem _ hBall
    refine mem_iUnion.2 ⟨⟨k,hk⟩,?_⟩
    exact (mem_dyadicEuclideanCube_iff_gridIndex _).2 rfl
  have hEach (k : G) : ν (Subtype.val ⁻¹' (gridCube k).cell) ≤ ENNReal.ofReal (ℓ^s) := by
    by_cases hNode : ∃ p : PartitionNode (Fin d → Fin 2) N,
        partitionNodeDepth N p = j ∧ (T.label N q p).index = k
    · obtain ⟨p,hDepth,hIndex⟩ := hNode
      have hEq : (gridCube k).cell = (T.label N q p).cell := by
        ext z
        rw [mem_dyadicEuclideanCube_iff_gridIndex,mem_dyadicEuclideanCube_iff_gridIndex,
          hSide p hDepth,hOrigin p,hIndex]
      rw [hEq,← hSide p hDepth]
      exact hCells p
    · have hEmpty : (Subtype.val ⁻¹' (gridCube k).cell : Set E) = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro z hz
        obtain ⟨p,hDepth,hp⟩ := exists_partition_node_at_depth s q (hE z.2) hj
        have hIndex := (mem_dyadicEuclideanCube_iff_gridIndex (T.label N q p)).1 hp
        rw [hSide p hDepth,hOrigin p] at hIndex
        exact hNode ⟨p,hDepth,hIndex.symm.trans ((mem_dyadicEuclideanCube_iff_gridIndex _).1 hz)⟩
      rw [hEmpty,measure_empty]
      exact zero_le _
  have hCard : Fintype.card G ≤ 3^d := by
    rw [← Nat.card_eq_fintype_card]
    exact gridCoverCount_closedBall_le_three_pow hℓ hr (x-q.origin)
  calc
    _ ≤ ν (⋃ k : G, Subtype.val ⁻¹' (gridCube k).cell) := measure_mono hCover
    _ ≤ ∑' k : G, ν (Subtype.val ⁻¹' (gridCube k).cell) := measure_iUnion_le _
    _ ≤ ∑' _ : G, ENNReal.ofReal (ℓ^s) := ENNReal.tsum_le_tsum hEach
    _ = ENNReal.ofReal ((Fintype.card G : ℝ)*ℓ^s) := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (Real.rpow_nonneg hℓ.le _))

end MathLibrary.GeometricMeasureTheory
