import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice

namespace MathLibrary.GeometricMeasureTheory

open Set
open scoped BigOperators

/-- Nodes at depths at most n of the full finite I-branching tree. -/
def PartitionNode (I : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ (I × PartitionNode I n)

instance {I : Type} [Fintype I] (n : ℕ) : Fintype (PartitionNode I n) := by
  induction n with
  | zero =>
    change Fintype Unit
    infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (Unit ⊕ (I × PartitionNode I n))
    infer_instance

def partitionRoot (I : Type) : (n : ℕ) → PartitionNode I n
  | 0 => ()
  | _+1 => Sum.inl ()

def partitionBelow {I : Type} {n : ℕ} (i : I) (p : PartitionNode I n) : PartitionNode I (n+1) :=
  Sum.inr (i,p)

/-- Every actual parent set is partitioned by its children. The abstract
induction below is instantiated by half-open dyadic Euclidean cubes. -/
structure FinitePartition (I : Type) (L X : Type*) where
  cell : L → Set X
  child : L → I → L
  weight : L → ℝ
  weight_nonneg : ∀ q, 0 ≤ weight q
  partition : ∀ q, cell q = ⋃ i, cell (child q i)
  disjoint : ∀ q, Pairwise (fun i j => Disjoint (cell (child q i)) (cell (child q j)))

namespace FinitePartition

variable {I : Type} {L X : Type*} (T : FinitePartition I L X)

def label (T : FinitePartition I L X) : (n : ℕ) → L → PartitionNode I n → L
  | 0,q,_ => q
  | _+1,q,Sum.inl _ => q
  | n+1,q,Sum.inr (i,p) => label T n (T.child q i) p

@[simp] theorem label_root (n : ℕ) (q : L) : T.label n q (partitionRoot I n) = q := by
  cases n <;> rfl

@[simp] theorem label_below {n : ℕ} (q : L) (i : I) (p : PartitionNode I n) :
    T.label (n+1) q (partitionBelow i p) = T.label n (T.child q i) p :=
  rfl

private theorem child_subset (q : L) (i : I) : T.cell (T.child q i) ⊆ T.cell q := by
  intro x hx
  rw [T.partition]
  exact mem_iUnion.2 ⟨i,hx⟩

theorem node_subset (n : ℕ) (q : L) (p : PartitionNode I n) :
    T.cell (T.label n q p) ⊆ T.cell q := by
  induction n generalizing q with
  | zero => exact Subset.rfl
  | succ n ih =>
    change Unit ⊕ (I × PartitionNode I n) at p
    rcases p with p|⟨i,v⟩
    · exact Subset.rfl
    · exact (ih (T.child q i) v).trans (T.child_subset q i)

variable [Fintype I] (E : Set X)

open Classical in
/-- The exact bottom-up capacity recurrence. -/
noncomputable def capacity (T : FinitePartition I L X) (E : Set X) : ℕ → L → ℝ
  | 0,q => if (E ∩ T.cell q).Nonempty then T.weight q else 0
  | n+1,q => min (T.weight q) (∑ i, capacity T E n (T.child q i))

theorem capacity_nonneg (n : ℕ) (q : L) : 0 ≤ T.capacity E n q := by
  induction n generalizing q with
  | zero =>
    classical
    simp only [capacity]
    split
    · exact T.weight_nonneg q
    · exact le_rfl
  | succ n ih =>
    exact le_min (T.weight_nonneg q) (Finset.sum_nonneg fun i _ => ih (T.child q i))

def IsCover (n : ℕ) (q : L) (pick : PartitionNode I n → Bool) : Prop :=
  ∀ x ∈ E ∩ T.cell q, ∃ p, pick p = true ∧ x ∈ T.cell (T.label n q p)

noncomputable def cost (n : ℕ) (q : L) (pick : PartitionNode I n → Bool) : ℝ :=
  ∑ p, if pick p then T.weight (T.label n q p) else 0

private def subtreePick {n : ℕ} (pick : PartitionNode I (n+1) → Bool) (i : I) :
    PartitionNode I n → Bool :=
  fun p => pick (partitionBelow i p)

private theorem cost_nonneg {n : ℕ} (q : L) (pick : PartitionNode I n → Bool) :
    0 ≤ T.cost n q pick := by
  apply Finset.sum_nonneg
  intro p _
  split
  · exact T.weight_nonneg _
  · exact le_rfl

private theorem cost_succ {n : ℕ} (q : L) (pick : PartitionNode I (n+1) → Bool) :
    T.cost (n+1) q pick = (if pick (partitionRoot I (n+1)) then T.weight q else 0) +
      ∑ i, T.cost n (T.child q i) (subtreePick pick i) := by
  unfold cost
  change (∑ p : Unit ⊕ (I × PartitionNode I n), if pick p then T.weight (T.label (n+1) q p) else 0) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,partitionRoot,subtreePick,partitionBelow,label]
  rfl

omit [Fintype I] in
private theorem cover_subtree {n : ℕ} {q : L} {pick : PartitionNode I (n+1) → Bool}
    (hCover : T.IsCover E (n+1) q pick) (hRoot : pick (partitionRoot I (n+1)) = false)
    (i : I) : T.IsCover E n (T.child q i) (subtreePick pick i) := by
  classical
  intro x hx
  obtain ⟨p,hPick,hxP⟩ := hCover x ⟨hx.1,T.child_subset q i hx.2⟩
  change Unit ⊕ (I × PartitionNode I n) at p
  rcases p with p|⟨j,u⟩
  · cases p
    change pick (partitionRoot I (n+1)) = true at hPick
    simp [hRoot] at hPick
  · change x ∈ T.cell (T.label n (T.child q j) u) at hxP
    have hxj := T.node_subset n (T.child q j) u hxP
    have hij : i=j := by
      by_contra hne
      exact (Set.disjoint_left.1 (T.disjoint q hne)) hx.2 hxj
    subst j
    exact ⟨u,hPick,hxP⟩

private theorem cost_zero (q : L) (pick : PartitionNode I 0 → Bool) :
    T.cost 0 q pick = if pick () then T.weight q else 0 := by
  change (∑ p : Unit, if pick p then T.weight q else 0) = _
  simp only [Fintype.sum_unique]

/-- A capacity is a lower bound for each finite selection that covers the
intersection of the parent with E. -/
theorem capacity_le_cost_of_cover (n : ℕ) (q : L) (pick : PartitionNode I n → Bool)
    (hCover : T.IsCover E n q pick) : T.capacity E n q ≤ T.cost n q pick := by
  classical
  induction n generalizing q with
  | zero =>
    by_cases hOcc : (E ∩ T.cell q).Nonempty
    · obtain ⟨x,hx⟩ := hOcc
      obtain ⟨p,hPick,_⟩ := hCover x hx
      cases p
      rw [T.cost_zero,capacity,if_pos (show (E ∩ T.cell q).Nonempty from ⟨x,hx⟩),hPick]
      exact le_rfl
    · simpa only [capacity,if_neg hOcc] using T.cost_nonneg q pick
  | succ n ih =>
    rw [T.cost_succ,capacity]
    cases h : pick (partitionRoot I (n+1))
    · simp only [Bool.false_eq_true,ite_false,zero_add]
      exact (min_le_right _ _).trans (Finset.sum_le_sum fun i _ =>
        ih (T.child q i) _ (T.cover_subtree E hCover h i))
    · simp only [ite_true]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => T.cost_nonneg (T.child q i) (subtreePick pick i)))

/-- The recurrence is attained by a real finite cover of the occupied part. -/
theorem exists_cover_cost_eq_capacity (n : ℕ) (q : L) :
    ∃ pick, T.IsCover E n q pick ∧ T.cost n q pick = T.capacity E n q := by
  classical
  induction n generalizing q with
  | zero =>
    by_cases h : (E ∩ T.cell q).Nonempty
    · refine ⟨fun _ => true, fun x hx => ⟨(),rfl,hx.2⟩,?_⟩
      rw [T.cost_zero,capacity,if_pos h]
      rfl
    · refine ⟨fun _ => false, fun x hx => False.elim (h ⟨x,hx⟩),?_⟩
      rw [T.cost_zero,capacity,if_neg h]
      rfl
  | succ n ih =>
    by_cases hChoice : T.weight q ≤ ∑ i, T.capacity E n (T.child q i)
    · let pick : PartitionNode I (n+1) → Bool
        | Sum.inl _ => true
        | Sum.inr _ => false
      refine ⟨pick, fun x hx => ⟨partitionRoot I (n+1),rfl,?_⟩,?_⟩
      · simpa only [label_root] using hx.2
      · have hChildren (i : I) : T.cost n (T.child q i) (subtreePick pick i) = 0 := by
          unfold cost
          simp [subtreePick,partitionBelow,pick]
        rw [T.cost_succ,capacity,min_eq_left hChoice]
        simp [partitionRoot,pick,hChildren]
    · choose picks covers optimal using fun i => ih (T.child q i)
      let pick : PartitionNode I (n+1) → Bool
        | Sum.inl _ => false
        | Sum.inr (i,p) => picks i p
      refine ⟨pick,?_,?_⟩
      · intro x hx
        have hxU : x ∈ ⋃ i, T.cell (T.child q i) := T.partition q ▸ hx.2
        obtain ⟨i,hxi⟩ := mem_iUnion.1 hxU
        obtain ⟨p,hp,hpx⟩ := covers i x ⟨hx.1,hxi⟩
        exact ⟨partitionBelow i p,hp,hpx⟩
      · rw [T.cost_succ,capacity,min_eq_right (le_of_not_ge hChoice)]
        simp only [partitionRoot,pick,Bool.false_eq_true,ite_false,zero_add]
        exact Finset.sum_congr rfl (fun i _ => optimal i)

end FinitePartition
end MathLibrary.GeometricMeasureTheory
