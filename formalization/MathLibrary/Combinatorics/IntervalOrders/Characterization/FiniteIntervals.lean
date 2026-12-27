import MathLibrary.Combinatorics.OrderDimension.CriticalPairs.Realizers
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The finite interval-order characterization

The distinct strict predecessor sets of an interval order form a chain.
Nonnested predecessor sets expose exactly two independent two-point chains.
Conversely, nested predecessor sets give closed intervals with half-integral ends.
-/

namespace MathLibrary.Combinatorics.IntervalOrders

open MathLibrary.Combinatorics.OrderDimension (Incomparable)

universe u

variable {P : Type u} [PartialOrder P]

/-- The set of strict predecessors of a point of the original poset. -/
def strictPred (x : P) : Set P := {a | a < x}

/-- All strict predecessor sets are comparable by inclusion, with equality allowed. -/
def NestedPredecessors (P : Type u) [PartialOrder P] : Prop :=
  ∀ x y : P, strictPred x ⊆ strictPred y ∨ strictPred y ⊆ strictPred x

/-- A representation by real closed intervals, with strict separation as the comparison. -/
structure IntervalModel (P : Type u) [PartialOrder P] where
  left : P → ℝ
  right : P → ℝ
  valid : ∀ x, left x ≤ right x
  lt_iff : ∀ x y, x < y ↔ right x < left y

/-- Two induced two-point chains. All four cross-chain pairs are incomparable. -/
structure TwoPlusTwo (P : Type u) [PartialOrder P] where
  a : P
  x : P
  b : P
  y : P
  left_chain : a < x
  right_chain : b < y
  bottom_bottom : Incomparable a b
  bottom_top : Incomparable a y
  top_bottom : Incomparable x b
  top_top : Incomparable x y

/-- Compare left endpoints to compare the predecessor sets. -/
theorem IntervalModel.nestedPredecessors (model : IntervalModel P) : NestedPredecessors P := by
  have contained {x y : P} (h : model.left x ≤ model.left y) : strictPred x ⊆ strictPred y := by
    intro a ha
    exact (model.lt_iff a y).2 (((model.lt_iff a x).1 ha).trans_le h)
  intro x y
  exact (le_total (model.left x) (model.left y)).imp contained contained

/-- The predecessor sets form a chain exactly when there is no induced `2+2`. -/
theorem nestedPredecessors_iff_no_twoPlusTwo :
    NestedPredecessors P ↔ ¬ Nonempty (TwoPlusTwo P) := by
  classical
  constructor
  · rintro nested ⟨t⟩
    rcases nested t.x t.y with xy | yx
    · exact t.bottom_top.1 ((show t.a < t.y from xy t.left_chain).le)
    · exact t.top_bottom.2 ((show t.b < t.x from yx t.right_chain).le)
  · intro noTwo x y
    by_contra notNested
    obtain ⟨a, hax, hnay⟩ := Set.not_subset.mp (fun included => notNested (Or.inl included))
    obtain ⟨b, hby, hnbx⟩ := Set.not_subset.mp (fun included => notNested (Or.inr included))
    change a < x at hax
    change b < y at hby
    change ¬ a < y at hnay
    change ¬ b < x at hnbx
    refine noTwo ⟨⟨a, x, b, y, hax, hby, ?_, ?_, ?_, ?_⟩⟩
    · exact ⟨fun hab => hnay (hab.trans_lt hby), fun hba => hnbx (hba.trans_lt hax)⟩
    · refine ⟨fun hay => ?_, fun hya => hnbx ((hby.trans_le hya).trans hax)⟩
      rcases lt_or_eq_of_le hay with strict | equal
      · exact hnay strict
      · exact hnbx (hby.trans (equal ▸ hax))
    · refine ⟨fun hxb => hnay ((hax.trans_le hxb).trans hby), fun hbx => ?_⟩
      rcases lt_or_eq_of_le hbx with strict | equal
      · exact hnbx strict
      · exact hnay ((equal.symm ▸ hax).trans hby)
    · exact ⟨fun hxy => hnay (hax.trans_le hxy), fun hyx => hnbx (hby.trans_le hyx)⟩

/-- Use the sizes of the nested predecessor sets as increasing labels, with a half-unit gap
before the smallest label of a predecessor set containing the point. -/
theorem intervalModel_of_nestedPredecessors [Finite P] (nested : NestedPredecessors P) :
    Nonempty (IntervalModel P) := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  let preds (x : P) := Finset.univ.filter (fun a : P => a < x)
  let size (x : P) := (preds x).card
  have memPreds {a x : P} : a ∈ preds x ↔ a < x := by simp [preds]
  have size_lt_of_lt {x y : P} (h : x < y) : size x < size y := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => memPreds.2 ((memPreds.1 ha).trans h), ?_⟩
    intro equal
    have hxy : x ∈ preds y := memPreds.2 h
    exact lt_irrefl x (memPreds.1 (equal.symm ▸ hxy))
  have nested_of_size_le {x y : P} (h : size x ≤ size y) : preds x ⊆ preds y := by
    rcases nested x y with xy | yx
    · exact fun a ha => memPreds.2 (xy (memPreds.1 ha))
    · have reversed : preds y ⊆ preds x := fun a ha => memPreds.2 (yx (memPreds.1 ha))
      have equal := Finset.eq_of_subset_of_card_le reversed h
      exact equal.symm.subset
  let first (x : P) :=
    if h : ∃ i, ∃ y : P, x < y ∧ size y = i then Nat.find h else Fintype.card P + 1
  have size_lt_first (x : P) : size x < first x := by
    unfold first
    split
    · rename_i witness
      obtain ⟨y, hxy, index⟩ := Nat.find_spec witness
      rw [← index]
      exact size_lt_of_lt hxy
    · exact Nat.lt_succ_of_le (Finset.card_le_univ (preds x))
  have lt_iff_first_le (x y : P) : x < y ↔ first x ≤ size y := by
    unfold first
    split
    · rename_i witness
      refine ⟨fun h => Nat.find_min' witness ⟨y, h, rfl⟩, ?_⟩
      intro h
      obtain ⟨z, hxz, index⟩ := Nat.find_spec witness
      rw [← index] at h
      exact memPreds.1 (nested_of_size_le h (memPreds.2 hxz))
    · rename_i noWitness
      exact ⟨fun h => (noWitness ⟨size y, y, h, rfl⟩).elim,
        fun h => (Nat.not_succ_le_self _ (h.trans (Finset.card_le_univ (preds y)))).elim⟩
  refine ⟨⟨fun x => (size x : ℝ), fun x => (first x : ℝ) - 1 / 2, ?_, ?_⟩⟩
  · intro x
    have hs : (size x : ℝ) + 1 ≤ (first x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (size_lt_first x)
    linarith
  · intro x y
    rw [lt_iff_first_le]
    constructor
    · intro h
      have hs : (first x : ℝ) ≤ (size y : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      by_contra notLe
      have hs : (size y : ℝ) + 1 ≤ (first x : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge notLe)
      linarith

/-- Theorem 35.2, interval model versus nested strict predecessor sets. -/
theorem intervalModel_iff_nestedPredecessors [Finite P] :
    Nonempty (IntervalModel P) ↔ NestedPredecessors P :=
  ⟨fun ⟨model⟩ => model.nestedPredecessors, intervalModel_of_nestedPredecessors⟩

/-- Theorem 35.2, interval model versus absence of the induced obstruction. -/
theorem intervalModel_iff_no_twoPlusTwo [Finite P] :
    Nonempty (IntervalModel P) ↔ ¬ Nonempty (TwoPlusTwo P) :=
  intervalModel_iff_nestedPredecessors.trans nestedPredecessors_iff_no_twoPlusTwo

end MathLibrary.Combinatorics.IntervalOrders
