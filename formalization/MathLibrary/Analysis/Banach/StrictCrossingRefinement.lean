import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.Analysis

open Set
open scoped BigOperators ENNReal

/-- Count consecutive pairs among nodes zero through n that strictly
straddle the given level. -/
noncomputable def strict_crossing_count (v : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℕ∞ :=
  ({i : ℕ | i < n ∧ y ∈ uIoo (v i) (v (i + 1))}).encard

/-- The finite crossing count agrees with the sum of the open-interval
indicators used in the crossing integral. -/
theorem toENNReal_strict_crossing_count (v : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    (strict_crossing_count v n y).toENNReal =
      ∑ i ∈ Finset.range n, (uIoo (v i) (v (i + 1))).indicator (1 : ℝ → ℝ≥0∞) y := by
  classical
  let crosses (i : ℕ) := y ∈ uIoo (v i) (v (i + 1))
  let edges : Finset ℕ := (Finset.range n).filter crosses
  have edgeSet : {i : ℕ | i < n ∧ y ∈ uIoo (v i) (v (i + 1))} = (edges : Set ℕ) := by
    ext i
    simp [edges, crosses]
  rw [strict_crossing_count, edgeSet, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  calc
    (edges.card : ℝ≥0∞) = ∑ i ∈ edges, (1 : ℝ≥0∞) := by simp
    _ = ∑ i ∈ Finset.range n, (uIoo (v i) (v (i + 1))).indicator (1 : ℝ → ℝ≥0∞) y := by
      change (∑ i ∈ (Finset.range n).filter crosses, (1 : ℝ≥0∞)) = _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : y ∈ uIoo (v i) (v (i + 1)) <;> simp [h]

private theorem injective_points_in_ordered_cells {α : Type*} [Preorder α]
    {indices : Set ℕ} {u : ℕ → α} {n : ℕ} (hu : MonotoneOn u (Iic n))
    (hIndex : ∀ i : indices, i.val < n) {p : indices → α}
    (hp : ∀ i : indices, p i ∈ Ico (u i.val) (u (i.val + 1))) :
    Function.Injective p := by
  have orderedPoints (i j : indices) (hij : i.val < j.val) : p i < p j := by
    have endOrder : u (i.val + 1) ≤ u j.val :=
      hu (Nat.succ_le_of_lt (hIndex i)) (hIndex j).le (Nat.succ_le_of_lt hij)
    exact (hp i).2.trans_le (endOrder.trans (hp j).1)
  intro i j h
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact ((orderedPoints i j hij).ne h).elim
  · exact hij
  · exact ((orderedPoints j i hij).ne h.symm).elim

/-- The strict crossing count of an increasing grid of a continuous function
is bounded by the possibly infinite number of points in the level fiber. -/
theorem strict_crossing_count_le_fiber_encard {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {u : ℕ → ℝ} {n : ℕ}
    (hu : StrictMonoOn u (Iic n)) (hNodes : ∀ i ∈ Iic n, u i ∈ Icc a b) (y : ℝ) :
    strict_crossing_count (f ∘ u) n y ≤ ({t ∈ Icc a b | f t = y}).encard := by
  classical
  let edges : Set ℕ := {i : ℕ | i < n ∧ y ∈ uIoo (f (u i)) (f (u (i + 1)))}
  have leftNode (i : edges) : i.val ∈ Iic n := i.property.1.le
  have rightNode (i : edges) : i.val + 1 ∈ Iic n := Nat.succ_le_of_lt i.property.1
  have intervalInside (i : edges) : Icc (u i.val) (u (i.val + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (hNodes _ (leftNode i)).1 (hNodes _ (rightNode i)).2
  have hasPreimage (i : edges) : ∃ t ∈ Ioo (u i.val) (u (i.val + 1)), f t = y := by
    have timeOrder : u i.val ≤ u (i.val + 1) :=
      hu.monotoneOn (leftNode i) (rightNode i) (Nat.le_succ _)
    have hContinuous := hf.mono (intervalInside i)
    have hCross := i.property.2
    rw [uIoo_eq_union, mem_union] at hCross
    rcases hCross with hRise | hFall
    · exact intermediate_value_Ioo timeOrder hContinuous hRise
    · exact intermediate_value_Ioo' timeOrder hContinuous hFall
  choose preimage hCell hValue using hasPreimage
  have injectivePreimage : Function.Injective preimage :=
    injective_points_in_ordered_cells hu.monotoneOn (fun i : edges => i.property.1)
      (fun i => ⟨(hCell i).1.le, (hCell i).2⟩)
  let embed : edges ↪ {t ∈ Icc a b | f t = y} :=
    ⟨fun i => ⟨preimage i, intervalInside i (Ioo_subset_Icc_self (hCell i)), hValue i⟩,
      fun _ _ h => injectivePreimage (congrArg Subtype.val h)⟩
  exact embed.encard_le

private theorem strict_crossing_in_divided_edge {x m z y : ℝ}
    (hCross : y ∈ uIoo x z) (hMiddle : m ≠ y) :
    y ∈ uIoo x m ∨ y ∈ uIoo m z := by
  rw [uIoo_eq_union, mem_union] at hCross
  rcases hCross with hRise | hFall
  · rcases lt_or_gt_of_ne hMiddle with hLow | hHigh
    · exact Or.inr (mem_uIoo_of_lt hLow hRise.2)
    · exact Or.inl (mem_uIoo_of_lt hRise.1 hHigh)
  · rcases lt_or_gt_of_ne hMiddle with hLow | hHigh
    · exact Or.inl (mem_uIoo_of_gt hLow hFall.2)
    · exact Or.inr (mem_uIoo_of_gt hFall.1 hHigh)

private theorem exists_crossing_edge_between {v : ℕ → ℝ} {a b : ℕ} {y : ℝ}
    (hab : a ≤ b) (hCross : y ∈ uIoo (v a) (v b))
    (hAvoid : ∀ i ∈ Icc a b, v i ≠ y) :
    ∃ i ∈ Ico a b, y ∈ uIoo (v i) (v (i + 1)) := by
  induction b with
  | zero =>
    have haZero := Nat.eq_zero_of_le_zero hab
    subst a
    simp at hCross
  | succ b ih =>
    by_cases ha : a ≤ b
    · have middleAvoids := hAvoid b ⟨ha, Nat.le_succ b⟩
      rcases strict_crossing_in_divided_edge hCross middleAvoids with hStart | hLast
      · obtain ⟨i, hi, hEdge⟩ :=
          ih ha hStart (fun i hi => hAvoid i ⟨hi.1, hi.2.trans (Nat.le_succ b)⟩)
        exact ⟨i, ⟨hi.1, hi.2.trans (Nat.lt_succ_self b)⟩, hEdge⟩
      · exact ⟨b, ⟨ha, Nat.lt_succ_self b⟩, hLast⟩
    · have haLast : a = b + 1 :=
        le_antisymm hab (Nat.succ_le_of_lt (lt_of_not_ge ha))
      subst a
      simp at hCross

/-- In an ordered refinement, each coarse crossing has a distinct fine
crossing in its block if the level is absent from all fine nodes. -/
theorem strict_crossing_count_le_ordered_refinement {v : ℕ → ℝ} {n m : ℕ}
    {j : ℕ → ℕ} (hj : StrictMonoOn j (Iic n)) (hBounds : ∀ i ∈ Iic n, j i ≤ m)
    {y : ℝ} (hAvoid : ∀ i ∈ Iic m, v i ≠ y) :
    strict_crossing_count (v ∘ j) n y ≤ strict_crossing_count v m y := by
  classical
  let coarse : Set ℕ := {i : ℕ | i < n ∧ y ∈ uIoo (v (j i)) (v (j (i + 1)))}
  let fine : Set ℕ := {i : ℕ | i < m ∧ y ∈ uIoo (v i) (v (i + 1))}
  have rightNode (i : coarse) : i.val + 1 ∈ Iic n := Nat.succ_le_of_lt i.property.1
  have hasFineEdge (i : coarse) :
      ∃ p ∈ Ico (j i.val) (j (i.val + 1)), y ∈ uIoo (v p) (v (p + 1)) := by
    have hOrder := hj.monotoneOn (mem_Iic.mpr i.property.1.le) (rightNode i) (Nat.le_succ _)
    exact exists_crossing_edge_between hOrder i.property.2
      (fun p hp => hAvoid p (hp.2.trans (hBounds _ (rightNode i))))
  choose fineEdge hBlock hCross using hasFineEdge
  have injectiveEdge : Function.Injective fineEdge :=
    injective_points_in_ordered_cells hj.monotoneOn (fun i : coarse => i.property.1) hBlock
  let embed : coarse ↪ fine :=
    ⟨fun i => ⟨fineEdge i, (hBlock i).2.trans_le (hBounds _ (rightNode i)), hCross i⟩,
      fun _ _ h => injectiveEdge (congrArg Subtype.val h)⟩
  exact embed.encard_le

end MathLibrary.Analysis
