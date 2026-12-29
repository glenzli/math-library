import MathLibrary.GeometricMeasureTheory.DyadicCapacity.DyadicEuclideanCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set Filter
open scoped BigOperators Topology

private theorem exists_depth_node_containing {d : ℕ} (s : ℝ) (n : ℕ)
    (q : DyadicEuclideanCube d) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ q.cell) :
    ∃ p : PartitionNode (Fin d → Fin 2) n,
      partitionNodeDepth n p = n ∧ x ∈ ((DyadicEuclideanCube.partition s).label n q p).cell := by
  induction n generalizing q with
  | zero => exact ⟨(),rfl,hx⟩
  | succ n ih =>
    have hUnion : x ∈ ⋃ i : Fin d → Fin 2, (q.child i).cell :=
      q.cell_eq_iUnion_child ▸ hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hUnion
    obtain ⟨p,hp,hxP⟩ := ih (q.child i) hi
    refine ⟨partitionBelow i p,?_ ,hxP⟩
    change partitionNodeDepth n p+1 = n+1
    rw [hp]

/-- A finite list of sample points can be covered by at most one true
depth-n cell per sample. -/
theorem dyadic_capacity_le_sample_count {d k : ℕ} (s : ℝ) (n : ℕ)
    (q : DyadicEuclideanCube d) (pts : Fin k → EuclideanSpace ℝ (Fin d))
    (hPts : range pts ⊆ q.cell) :
    (DyadicEuclideanCube.partition s).capacity (range pts) n q ≤
      (k : ℝ) * (q.side * (2⁻¹ : ℝ)^n)^s := by
  classical
  let T := DyadicEuclideanCube.partition (d := d) s
  choose p hDepth hMem using fun i => exists_depth_node_containing s n q (pts i)
    (hPts (mem_range_self i))
  let V := Finset.univ.image p
  let pick (v : PartitionNode (Fin d → Fin 2) n) := decide (v ∈ V)
  have hCover : T.IsCover (range pts) n q pick := by
    intro x hx
    obtain ⟨i,rfl⟩ := hx.1
    refine ⟨p i,?_ ,hMem i⟩
    simp [pick,V]
  have hTerm (v) (hv : v ∈ V) : T.weight (T.label n q v) = (q.side * (2⁻¹ : ℝ)^n)^s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hv
    change ((T.label n q (p i)).side)^s = _
    rw [dyadic_side_at_node,hDepth i]
  let value (v : PartitionNode (Fin d → Fin 2) n) :=
    if pick v then T.weight (T.label n q v) else 0
  have hRestrict : (∑ v ∈ V, value v) = ∑ v, value v := by
    refine Finset.sum_subset (Finset.subset_univ V) ?_
    intro v _ hv
    simp [value,pick,hv]
  have hCard : V.card ≤ k := by
    dsimp [V]
    exact Finset.card_image_le.trans_eq (by simp)
  calc
    _ ≤ T.cost n q pick := T.capacity_le_cost_of_cover _ n q pick hCover
    _ = ∑ v ∈ V, value v := hRestrict.symm
    _ = ∑ _v ∈ V, (q.side * (2⁻¹ : ℝ)^n)^s :=
      Finset.sum_congr rfl (fun v hv => by simp [value,pick,hv,hTerm v hv])
    _ = (V.card : ℝ) * (q.side * (2⁻¹ : ℝ)^n)^s := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
      (Real.rpow_nonneg (mul_nonneg q.side_pos.le (pow_nonneg (by norm_num) _)) _)

def coarseCapacityUnitRoot : DyadicEuclideanCube 1 :=
  { origin := 0, side := 1, side_pos := zero_lt_one, index := fun _ => 0 }

/-- The exact four sample points, located at the midpoints of the depth-two leaves. -/
noncomputable def coarseCapacitySample (i : Fin 4) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => (2*(i.val : ℝ)+1)/8)

private theorem samples_in_root : range coarseCapacitySample ⊆ coarseCapacityUnitRoot.cell := by
  rintro _ ⟨i,rfl⟩
  refine ⟨coarseCapacitySample i,?_ ,by change (0 : EuclideanSpace ℝ (Fin 1))+_ = _; exact zero_add _⟩
  fin_cases i <;> intro j <;> norm_num [coarseCapacitySample,coarseCapacityUnitRoot,halfOpenGridCell]

private theorem sample_grandchildren_occupied (i j : Fin 1 → Fin 2) :
    (range coarseCapacitySample ∩ ((coarseCapacityUnitRoot.child i).child j).cell).Nonempty := by
  let k : Fin 4 := ⟨2*(i 0).val + (j 0).val, by
    have hi := (i 0).isLt
    have hj := (j 0).isLt
    omega⟩
  refine ⟨coarseCapacitySample k,mem_range_self k,
    ⟨coarseCapacitySample k,?_ ,?_⟩⟩
  · intro u
    have hu : u=0 := Subsingleton.elim _ _
    subst u
    simp only [coarseCapacityUnitRoot,DyadicEuclideanCube.child,coarseCapacitySample,
      mem_Ico,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_zero,
      WithLp.ofLp_toLp,k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    constructor <;> linarith
  · change (0 : EuclideanSpace ℝ (Fin 1)) + coarseCapacitySample k = _
    exact zero_add _

private theorem sample_leaf_capacity (i j : Fin 1 → Fin 2) :
    (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 0
      ((coarseCapacityUnitRoot.child i).child j) = 1/2 := by
  have hOcc : (range coarseCapacitySample ∩
      (DyadicEuclideanCube.partition (1/2)).cell ((coarseCapacityUnitRoot.child i).child j)).Nonempty :=
    sample_grandchildren_occupied i j
  rw [FinitePartition.capacity,if_pos hOcc]
  change ((1 : ℝ)/2/2)^(1/2 : ℝ) = 1/2
  rw [show (1 : ℝ)/2/2 = (1/2)^2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]

private theorem sample_middle_capacity (i : Fin 1 → Fin 2) :
    (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 1
      (coarseCapacityUnitRoot.child i) = Real.sqrt (1/2) := by
  rw [FinitePartition.capacity]
  change min (((1 : ℝ)/2)^(1/2 : ℝ))
    (∑ j, (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 0
      ((coarseCapacityUnitRoot.child i).child j)) = _
  simp_rw [sample_leaf_capacity]
  rw [Finset.sum_const,nsmul_eq_mul,← Real.sqrt_eq_rpow]
  have hCount : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
  rw [Finset.card_univ,hCount]
  have hOne : (2 : ℝ) * (1/2) = 1 := by norm_num
  rw [Nat.cast_ofNat,hOne,min_eq_left (Real.sqrt_le_one.2 (by norm_num))]

/-- Positive coarse capacity at depth two for the actual four samples.

Math Workspace anchor: h-c7dffc3334e9c8cc
-/
theorem coarseCapacitySample_depthTwo :
    (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 2 coarseCapacityUnitRoot = 1 := by
  rw [FinitePartition.capacity]
  change min ((1 : ℝ)^(1/2 : ℝ))
    (∑ i, (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 1
      (coarseCapacityUnitRoot.child i)) = 1
  simp_rw [sample_middle_capacity]
  rw [Real.one_rpow,Finset.sum_const,nsmul_eq_mul]
  have hCount : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
  have hMid : (1/2 : ℝ) ≤ Real.sqrt (1/2) :=
    (Real.le_sqrt (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))).2
      (by norm_num)
  rw [Finset.card_univ,hCount,Nat.cast_ofNat,min_eq_left (by linarith only [hMid])]

/-- The depth-two leaves and their parents have exactly the local
capacities given in the four-point example.

Math Workspace anchor: h-c7dffc3334e9c8cc
-/
theorem coarseCapacitySample_inner_levels :
    (∀ i j, (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 0
      ((coarseCapacityUnitRoot.child i).child j) = 1/2) ∧
    ∀ i, (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) 1
      (coarseCapacityUnitRoot.child i) = 1 / Real.sqrt 2 := by
  refine ⟨sample_leaf_capacity,fun i => ?_⟩
  rw [sample_middle_capacity,Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),Real.sqrt_one]

/-- At depth n, the four actual samples give the bound 4·2^(-n/2).

Math Workspace anchor: h-c7dffc3334e9c8cc
-/
theorem coarseCapacitySample_depth_bound (n : ℕ) :
    (DyadicEuclideanCube.partition (1/2)).capacity (range coarseCapacitySample) n coarseCapacityUnitRoot ≤
      4 * ((2⁻¹ : ℝ)^n)^(1/2 : ℝ) := by
  simpa [coarseCapacityUnitRoot] using
    dyadic_capacity_le_sample_count (1/2) n coarseCapacityUnitRoot coarseCapacitySample samples_in_root

/-- Math Workspace anchor: h-c7dffc3334e9c8cc
-/
theorem tendsto_coarseCapacitySample_depth_zero :
    Tendsto (fun n : ℕ => (DyadicEuclideanCube.partition (1/2)).capacity
      (range coarseCapacitySample) n coarseCapacityUnitRoot) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n : ℕ => (2⁻¹ : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hPowHalf : Tendsto (fun n : ℕ => ((2⁻¹ : ℝ)^n)^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1/2) (Or.inr (by norm_num))).tendsto.comp hPow
  have hUpper : Tendsto (fun n : ℕ => 4 * ((2⁻¹ : ℝ)^n)^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPowHalf.const_mul 4
  exact tendsto_const_nhds.squeeze' hUpper
    (Eventually.of_forall fun n =>
      (DyadicEuclideanCube.partition (1/2)).capacity_nonneg _ n coarseCapacityUnitRoot)
    (Eventually.of_forall coarseCapacitySample_depth_bound)

end MathLibrary.GeometricMeasureTheory
