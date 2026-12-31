import MathLibrary.Combinatorics.WeightedCuts.Undirected
import Mathlib.Tactic.Linarith

/-! # Compatible minimum cuts across disjoint certified sides -/

set_option autoImplicit false
set_option warningAsError true

open Finset

namespace MathLibrary.Combinatorics.WeightedCuts

variable {V : Type*} [DecidableEq V]

/-- Put every vertex of the block on the side containing its certified endpoint. -/
def repair_side (B X : Finset V) (t : V) : Finset V :=
  if t ∈ X then X ∪ B else X \ B

/-- Membership outside the repaired block is preserved.

Math Workspace anchor: h-1b7e4bc8d797a889 -/
theorem repair_side_agrees_outside {B X : Finset V} {x : V} (hx : x ∉ B) (t : V) :
    x ∈ repair_side B X t ↔ x ∈ X := by
  by_cases ht : t ∈ X
  · rw [repair_side, if_pos ht, mem_union, or_iff_left hx]
  · rw [repair_side, if_neg ht, mem_sdiff, and_iff_left hx]

/-- The repaired cut puts the entire block on one side.

Math Workspace anchor: h-1b7e4bc8d797a889 -/
theorem repair_side_whole (B X : Finset V) (t : V) :
    B ⊆ repair_side B X t ∨ Disjoint B (repair_side B X t) := by
  by_cases ht : t ∈ X
  · rw [repair_side, if_pos ht]
    exact Or.inl (fun _ hx => mem_union.mpr (Or.inr hx))
  · rw [repair_side, if_neg ht]
    exact Or.inr (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)

namespace Capacity

variable [Fintype V] (c : Capacity V)

/-- A nonempty proper block whose capacity is a minimum cut value between
an actual vertex outside it and an actual vertex inside it. -/
def MinimumCutBlock (B : Finset V) : Prop :=
  ∃ (s t : V) (hst : s ≠ t), s ∉ B ∧ t ∈ B ∧ c.cut B = c.min_cut hst

private theorem minimum_cut_inter_le {s t : V} {hst : s ≠ t} {C X : Finset V}
    (hC : c.IsMinimumCut hst C) (ht : t ∉ X) :
    c.cut (C ∩ X) ≤ c.cut X := by
  have lower : c.cut C ≤ c.cut (C ∪ X) := by
    rw [hC.2.2]
    exact c.min_cut_le_cut hst (mem_union.mpr (Or.inl hC.1))
      (fun htUnion => (mem_union.mp htUnion).elim hC.2.1 ht)
  have submodular := c.cut_submodular C X
  linarith

/-- Applying the block repair to an oriented minimum cut preserves its optimality.

Math Workspace anchor: h-1b7e4bc8d797a889 -/
theorem repair_minimum_cut {u v s t : V} {huv : u ≠ v} {hst : s ≠ t} {B X : Finset V}
    (hB : c.IsMinimumCut hst Bᶜ) (hu : u ∉ B) (hv : v ∉ B)
    (hX : c.IsMinimumCut huv X) :
    c.IsMinimumCut huv (repair_side B X t) := by
  have huRepair : u ∈ repair_side B X t := (repair_side_agrees_outside hu t).mpr hX.1
  have hvRepair : v ∉ repair_side B X t := fun h =>
    hX.2.1 ((repair_side_agrees_outside hv t).mp h)
  have upper : c.cut (repair_side B X t) ≤ c.cut X := by
    by_cases ht : t ∈ X
    · have hrepaired : repair_side B X t = (Bᶜ ∩ Xᶜ)ᶜ := by
        rw [repair_side, if_pos ht, compl_inter, compl_compl, compl_compl, union_comm]
      rw [hrepaired, c.cut_compl]
      have hle := c.minimum_cut_inter_le hB (X := Xᶜ) (notMem_compl.mpr ht)
      rwa [c.cut_compl] at hle
    · have hrepaired : repair_side B X t = Bᶜ ∩ X := by
        rw [repair_side, if_neg ht, sdiff_eq_inter_compl, inter_comm]
      rw [hrepaired]
      exact c.minimum_cut_inter_le hB ht
  exact ⟨huRepair, hvRepair, le_antisymm (upper.trans_eq hX.2.2)
    (c.min_cut_le_cut huv huRepair hvRepair)⟩

/-- Successively repair all blocks, preserving the memberships outside their union.

Math Workspace anchor: h-1b7e4bc8d797a889 -/
theorem refine_min_cut_compatible {u v : V} {huv : u ≠ v} (blocks : List (Finset V))
    (hdisjoint : blocks.Pairwise Disjoint)
    (houtside : ∀ B ∈ blocks, u ∉ B ∧ v ∉ B)
    (hblocks : ∀ B ∈ blocks, c.MinimumCutBlock B)
    {X : Finset V} (hX : c.IsMinimumCut huv X) :
    ∃ Y : Finset V, c.IsMinimumCut huv Y ∧
      (∀ B ∈ blocks, B ⊆ Y ∨ Disjoint B Y) ∧
      ∀ x, (∀ B ∈ blocks, x ∉ B) → (x ∈ Y ↔ x ∈ X) := by
  induction blocks generalizing X with
  | nil => exact ⟨X, hX, by simp, fun _ _ => Iff.rfl⟩
  | cons B blocks ih =>
      have hHead : B ∈ B :: blocks := List.mem_cons_self
      obtain ⟨hDisjointHead, hDisjointTail⟩ := List.pairwise_cons.mp hdisjoint
      obtain ⟨s, t, hst, hs, ht, hcap⟩ := hblocks B hHead
      have hB : c.IsMinimumCut hst Bᶜ :=
        ⟨mem_compl.mpr hs, notMem_compl.mpr ht, (c.cut_compl B).trans hcap⟩
      let Z := repair_side B X t
      have hZ : c.IsMinimumCut huv Z :=
        c.repair_minimum_cut hB (houtside B hHead).1 (houtside B hHead).2 hX
      obtain ⟨Y, hY, hWhole, hAgree⟩ := ih hDisjointTail
        (fun A hA => houtside A (List.mem_cons_of_mem _ hA))
        (fun A hA => hblocks A (List.mem_cons_of_mem _ hA)) hZ
      refine ⟨Y, hY, ?_, ?_⟩
      · intro A hA
        rcases List.mem_cons.mp hA with hEq | hTail
        · subst A
          have agreeOnBlock {x : V} (hx : x ∈ B) : x ∈ Y ↔ x ∈ Z :=
            hAgree x (fun C hC => disjoint_left.mp (hDisjointHead C hC) hx)
          rcases repair_side_whole B X t with h | h
          · exact Or.inl (fun _ hx => (agreeOnBlock hx).mpr (h hx))
          · exact Or.inr (disjoint_left.mpr fun _ hx hy =>
              disjoint_left.mp h hx ((agreeOnBlock hx).mp hy))
        · exact hWhole A hTail
      · intro x hout
        exact (hAgree x (fun A hA => hout A (List.mem_cons_of_mem _ hA))).trans
          (repair_side_agrees_outside (hout B hHead) t)

/-- There is an actual minimum cut separating the specified pair and placing
every certified block entirely on one side.

Math Workspace anchor: h-1b7e4bc8d797a889 -/
theorem exists_min_cut_compatible {u v : V} (huv : u ≠ v) (blocks : List (Finset V))
    (hdisjoint : blocks.Pairwise Disjoint)
    (houtside : ∀ B ∈ blocks, u ∉ B ∧ v ∉ B)
    (hblocks : ∀ B ∈ blocks, c.MinimumCutBlock B) :
    ∃ Y : Finset V, c.IsMinimumCut huv Y ∧ ∀ B ∈ blocks, B ⊆ Y ∨ Disjoint B Y := by
  obtain ⟨X, hu, hv, hcut⟩ := c.min_cut_exists huv
  obtain ⟨Y, hY, hWhole, _⟩ := c.refine_min_cut_compatible blocks hdisjoint houtside hblocks
    ⟨hu, hv, hcut⟩
  exact ⟨Y, hY, hWhole⟩

end Capacity
end MathLibrary.Combinatorics.WeightedCuts
