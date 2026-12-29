import MathLibrary.GeometricMeasureTheory.DyadicCoarseCapacity.DyadicCoarseCapacity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace MathLibrary.GeometricMeasureTheory

open Set
open scoped BigOperators

private def childBitEquiv : (Fin 1 → Fin 2) ≃ Fin 2 where
  toFun := fun i => i 0
  invFun := fun b _ => b
  left_inv i := funext fun j => congrArg i (Subsingleton.elim 0 j)
  right_inv _ := rfl

private theorem sum_two_dyadic_children (f : (Fin 1 → Fin 2) → ℝ) :
    (∑ i, f i) = f (fun _ => 0) + f (fun _ => 1) := by
  calc
    (∑ i, f i) = ∑ b : Fin 2, f (fun _ => b) :=
      Fintype.sum_equiv childBitEquiv f (fun b => f (fun _ => b)) fun i =>
        congrArg f (childBitEquiv.left_inv i).symm
    _ = _ := Fin.sum_univ_two _

private theorem dyadic_child_cases (i : Fin 1 → Fin 2) :
    i = (fun _ => 0) ∨ i = (fun _ => 1) := by
  have h : i 0 = 0 ∨ i 0 = 1 := by
    generalize i 0 = b
    fin_cases b <;> simp
  rcases h with h | h
  · exact Or.inl (funext fun j => (congrArg i (Subsingleton.elim j 0)).trans h)
  · exact Or.inr (funext fun j => (congrArg i (Subsingleton.elim j 0)).trans h)

/-- Only the third leaf of the actual depth-two half-open unit dyadic
interval is unoccupied.

Math Workspace anchor: h-8d0bcead13c4c061
-/
def dyadicThirdLeafOnlyEmpty (E : Set (EuclideanSpace ℝ (Fin 1))) : Prop :=
  ∀ i j : Fin 1 → Fin 2,
    (E ∩ ((coarseCapacityUnitRoot.child i).child j).cell).Nonempty ↔
      ¬(i 0 = 1 ∧ j 0 = 0)

private theorem half_le_sqrt_half : (1/2 : ℝ) ≤ Real.sqrt (1/2) :=
  (Real.le_sqrt (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))).2
    (by norm_num)

/-- From left to right, the four exact leaf capacities are 1/2, 1/2, 0, 1/2.

Math Workspace anchor: h-8d0bcead13c4c061
-/
theorem dyadicThreeLeaf_leafCapacity {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : dyadicThirdLeafOnlyEmpty E) (i j : Fin 1 → Fin 2) :
    (DyadicEuclideanCube.partition (1/2)).capacity E 0
      ((coarseCapacityUnitRoot.child i).child j) =
      if i 0 = 1 ∧ j 0 = 0 then 0 else 1/2 := by
  have hocc : (E ∩ (DyadicEuclideanCube.partition (1/2)).cell
      ((coarseCapacityUnitRoot.child i).child j)).Nonempty ↔ ¬(i 0 = 1 ∧ j 0 = 0) :=
    hE i j
  rw [FinitePartition.capacity,hocc]
  by_cases h : i 0 = 1 ∧ j 0 = 0
  · simp [h]
  · rw [if_pos h, if_neg h]
    change ((1 : ℝ)/2/2)^(1/2 : ℝ) = 1/2
    rw [show (1 : ℝ)/2/2 = (1/2)^2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]

private theorem dyadicThreeLeaf_middleCapacity_sqrt {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : dyadicThirdLeafOnlyEmpty E) (i : Fin 1 → Fin 2) :
    (DyadicEuclideanCube.partition (1/2)).capacity E 1 (coarseCapacityUnitRoot.child i) =
      if i 0 = 0 then Real.sqrt (1/2) else 1/2 := by
  rw [FinitePartition.capacity]
  change min (((1 : ℝ)/2)^(1/2 : ℝ))
    (∑ j, (DyadicEuclideanCube.partition (1/2)).capacity E 0
      ((coarseCapacityUnitRoot.child i).child j)) = _
  rw [← Real.sqrt_eq_rpow, sum_two_dyadic_children, dyadicThreeLeaf_leafCapacity hE,
    dyadicThreeLeaf_leafCapacity hE]
  rcases dyadic_child_cases i with rfl | rfl
  · change min (Real.sqrt (1/2)) ((1/2 : ℝ) + 1/2) = Real.sqrt (1/2)
    rw [show ((1/2 : ℝ) + 1/2) = 1 by norm_num,
      min_eq_left (Real.sqrt_le_one.2 (by norm_num : (1/2 : ℝ) ≤ 1))]
  · change min (Real.sqrt (1/2)) (0 + 1/2) = 1/2
    rw [zero_add,min_eq_right half_le_sqrt_half]

/-- The left half has capacity 1/√2, the right half 1/2, and the root 1.

Math Workspace anchor: h-8d0bcead13c4c061
-/
theorem dyadicThreeLeaf_innerCapacity {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : dyadicThirdLeafOnlyEmpty E) :
    (∀ i : Fin 1 → Fin 2,
       (DyadicEuclideanCube.partition (1/2)).capacity E 1 (coarseCapacityUnitRoot.child i) =
         if i 0 = 0 then 1 / Real.sqrt 2 else 1/2) ∧
    (DyadicEuclideanCube.partition (1/2)).capacity E 2 coarseCapacityUnitRoot = 1 := by
  refine ⟨fun i => ?_,?_⟩
  · rw [dyadicThreeLeaf_middleCapacity_sqrt hE,Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one]
  · rw [FinitePartition.capacity]
    change min ((1 : ℝ)^(1/2 : ℝ))
      (∑ i, (DyadicEuclideanCube.partition (1/2)).capacity E 1 (coarseCapacityUnitRoot.child i)) = 1
    rw [Real.one_rpow,sum_two_dyadic_children,dyadicThreeLeaf_middleCapacity_sqrt hE,
      dyadicThreeLeaf_middleCapacity_sqrt hE]
    change min 1 (Real.sqrt (1/2) + 1/2) = 1
    exact min_eq_left (by linarith only [half_le_sqrt_half])

/-- The exercise's exact table, with root mass 1, half-interval masses
2/3 and 1/3, and leaf masses 1/3, 1/3, 0, 1/3.

Math Workspace anchor: h-8d0bcead13c4c061
-/
noncomputable def dyadicThreeLeafMass : PartitionNode (Fin 1 → Fin 2) 2 → ℝ
  | Sum.inl _ => 1
  | Sum.inr (i,Sum.inl _) => if i 0 = 0 then 2/3 else 1/3
  | Sum.inr (i,Sum.inr (j,_)) => if i 0 = 1 ∧ j 0 = 0 then 0 else 1/3

/-- The explicit table is feasible and its root mass attains capacity.

Math Workspace anchor: h-8d0bcead13c4c061
-/
theorem dyadicThreeLeafMass_feasible_optimal {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : dyadicThirdLeafOnlyEmpty E) :
    (DyadicEuclideanCube.partition (1/2)).FeasibleMass E 2
      coarseCapacityUnitRoot dyadicThreeLeafMass ∧
    dyadicThreeLeafMass (partitionRoot _ 2) =
      (DyadicEuclideanCube.partition (1/2)).capacity E 2 coarseCapacityUnitRoot := by
  have hRoot := (dyadicThreeLeaf_innerCapacity hE).2
  refine ⟨⟨⟨by norm_num [partitionRoot,dyadicThreeLeafMass],
      by rw [hRoot]; exact le_rfl⟩, ?_, ?_⟩, ?_⟩
  · change (1 : ℝ) = ∑ i : Fin 1 → Fin 2, if i 0 = 0 then 2/3 else 1/3
    rw [sum_two_dyadic_children]
    norm_num
  · intro i
    refine ⟨⟨?_,?_⟩, ?_, ?_⟩
    · change 0 ≤ if i 0 = 0 then (2/3 : ℝ) else 1/3
      split <;> norm_num
    · change (if i 0 = 0 then (2/3 : ℝ) else 1/3) ≤
        (DyadicEuclideanCube.partition (1/2)).capacity E 1 (coarseCapacityUnitRoot.child i)
      rw [dyadicThreeLeaf_middleCapacity_sqrt hE]
      split
      · exact (Real.le_sqrt (by norm_num : 0 ≤ (2/3 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))).2
          (by norm_num)
      · norm_num
    · change (if i 0 = 0 then (2/3 : ℝ) else 1/3) =
        ∑ j : Fin 1 → Fin 2, if i 0 = 1 ∧ j 0 = 0 then 0 else 1/3
      rw [sum_two_dyadic_children]
      rcases dyadic_child_cases i with rfl | rfl <;> norm_num
    · intro j
      change (0 ≤ if i 0 = 1 ∧ j 0 = 0 then (0 : ℝ) else 1/3) ∧
        (if i 0 = 1 ∧ j 0 = 0 then (0 : ℝ) else 1/3) ≤
          (DyadicEuclideanCube.partition (1/2)).capacity E 0
            ((coarseCapacityUnitRoot.child i).child j)
      rw [dyadicThreeLeaf_leafCapacity hE]
      split <;> norm_num
  · rw [hRoot]
    rfl

end MathLibrary.GeometricMeasureTheory
