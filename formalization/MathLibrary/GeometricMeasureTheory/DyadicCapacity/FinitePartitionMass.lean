import MathLibrary.GeometricMeasureTheory.DyadicCapacity.FinitePartitionCover
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MathLibrary.GeometricMeasureTheory.FinitePartition

open Set
open scoped BigOperators

variable {I : Type} [Fintype I] {L X : Type*}

private def belowMass {n : ℕ} (m : PartitionNode I (n+1) → ℝ) (i : I) :
    PartitionNode I n → ℝ :=
  fun p => m (partitionBelow i p)

/-- A feasible mass table bounds every node's mass by its capacity and is
conservative at each internal node. -/
def FeasibleMass (T : FinitePartition I L X) (E : Set X) :
    (n : ℕ) → L → (PartitionNode I n → ℝ) → Prop
  | 0,q,m =>
    0 ≤ m (partitionRoot I 0) ∧ m (partitionRoot I 0) ≤ T.capacity E 0 q
  | n+1,q,m =>
    (0 ≤ m (partitionRoot I (n+1)) ∧ m (partitionRoot I (n+1)) ≤ T.capacity E (n+1) q) ∧
      m (partitionRoot I (n+1)) = ∑ i, belowMass m i (partitionRoot I n) ∧
      ∀ i, FeasibleMass T E n (T.child q i) (belowMass m i)

/-- Unoccupied nodes have capacity zero at every allowed depth. -/
theorem capacity_eq_zero_of_not_nonempty (T : FinitePartition I L X) (E : Set X)
    (n : ℕ) (q : L) (hq : ¬ (E ∩ T.cell q).Nonempty) : T.capacity E n q = 0 := by
  classical
  induction n generalizing q with
  | zero => simp only [capacity,if_neg hq]
  | succ n ih =>
    have hEach (i : I) : T.capacity E n (T.child q i) = 0 := by
      apply ih
      rintro ⟨x,hxE,hxi⟩
      have hxq : x ∈ T.cell q := by
        rw [T.partition q]
        exact mem_iUnion.2 ⟨i,hxi⟩
      exact hq ⟨x,hxE,hxq⟩
    simp only [capacity,hEach,Finset.sum_const_zero,min_eq_right (T.weight_nonneg q)]

private theorem finite_children_mass (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    {M : ℝ} (hM : 0 ≤ M) (hCap : M ≤ ∑ i, c i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ c i) ∧ ∑ i, w i = M := by
  let S := ∑ i, c i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hc i
  let w (i : I) := M/S*c i
  have hRatio : M/S ≤ 1 := by
    rcases eq_or_lt_of_le hS with hZero|hPos
    · have heq : S=0 := hZero.symm
      simp [heq]
    · exact (div_le_one hPos).2 hCap
  refine ⟨w,fun i => ⟨mul_nonneg (div_nonneg hM hS) (hc i),
       by simpa only [one_mul] using mul_le_mul_of_nonneg_right hRatio (hc i)⟩,?_⟩
  change ∑ i, M/S*c i = M
  rw [← Finset.mul_sum]
  change M/S*S = M
  rcases eq_or_ne S 0 with hZero|hPos
  · have hM0 : M = 0 := le_antisymm (hCap.trans_eq hZero) hM
    simp [hM0]
  · exact div_mul_cancel₀ M hPos

/-- A nonnegative root mass bounded by capacity extends to a conservative
mass table on the whole finite partition tree. -/
theorem exists_feasibleMass (T : FinitePartition I L X) (E : Set X) (n : ℕ)
    (q : L) {M : ℝ} (hM : 0 ≤ M) (hCap : M ≤ T.capacity E n q) :
    ∃ m, m (partitionRoot I n) = M ∧ T.FeasibleMass E n q m := by
  classical
  induction n generalizing q M with
  | zero => exact ⟨fun _ => M,rfl,hM,hCap⟩
  | succ n ih =>
    have hChildren : M ≤ ∑ i, T.capacity E n (T.child q i) :=
      hCap.trans (min_le_right _ _)
    obtain ⟨w,hw,hSum⟩ :=
      finite_children_mass (fun i => T.capacity E n (T.child q i))
        (fun i => T.capacity_nonneg E n (T.child q i)) hM hChildren
    choose masses hRoots hFeasible using fun i => ih (T.child q i) (hw i).1 (hw i).2
    let mass : PartitionNode I (n+1) → ℝ
      | Sum.inl _ => M
      | Sum.inr (i,p) => masses i p
    refine ⟨mass,rfl,⟨hM,hCap⟩,?_,?_⟩
    · change M = ∑ i, masses i (partitionRoot I n)
      simp only [hRoots,hSum]
    · intro i
      exact hFeasible i

/-- The capacity directly attached to an actual node with its remaining depth. -/
noncomputable def nodeCapacity (T : FinitePartition I L X) (E : Set X) :
    (n : ℕ) → L → PartitionNode I n → ℝ
  | 0,q,_ => T.capacity E 0 q
  | n+1,q,Sum.inl _ => T.capacity E (n+1) q
  | n+1,q,Sum.inr (i,p) => nodeCapacity T E n (T.child q i) p

theorem feasibleMass_bounds (T : FinitePartition I L X) (E : Set X)
    (n : ℕ) (q : L) {m : PartitionNode I n → ℝ} (hm : T.FeasibleMass E n q m)
    (p : PartitionNode I n) : 0 ≤ m p ∧ m p ≤ T.nodeCapacity E n q p := by
  induction n generalizing q with
  | zero => cases p; exact hm
  | succ n ih =>
    change Unit ⊕ (I × PartitionNode I n) at p
    rcases p with ⟨⟩|⟨i,u⟩
    · exact hm.1
    · exact ih (T.child q i) (hm.2.2 i) u

theorem feasibleMass_eq_zero_of_unoccupied (T : FinitePartition I L X) (E : Set X)
    (n : ℕ) (q : L) {m : PartitionNode I n → ℝ} (hm : T.FeasibleMass E n q m)
    (p : PartitionNode I n) (hp : ¬ (E ∩ T.cell (T.label n q p)).Nonempty) : m p = 0 := by
  induction n generalizing q with
  | zero =>
    cases p
    exact le_antisymm (hm.2.trans_eq (T.capacity_eq_zero_of_not_nonempty E 0 q hp)) hm.1
  | succ n ih =>
    change Unit ⊕ (I × PartitionNode I n) at p
    rcases p with ⟨⟩|⟨i,u⟩
    · exact le_antisymm (hm.1.2.trans_eq (T.capacity_eq_zero_of_not_nonempty E (n+1) q hp)) hm.1.1
    · exact ih (T.child q i) (hm.2.2 i) u hp

end MathLibrary.GeometricMeasureTheory.FinitePartition
