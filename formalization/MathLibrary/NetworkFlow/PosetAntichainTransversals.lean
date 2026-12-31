import MathLibrary.Combinatorics.ChainDecompositions.Dilworth.WidthPartitions

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.PosetChains

open MathLibrary.Combinatorics.ChainDecompositions.Dilworth

/-- Exercise 12.5, every block of a minimum chain partition contains exactly one point of
any specified maximum antichain.

Math Workspace anchor: h-b5e622a43faba03f -/
theorem optimal_chain_partition_meets_maximum_antichain_once {P : Type*} [Fintype P] [PartialOrder P]
    {k : ℕ} (D : ChainPartition (Finset.univ : Finset P) k)
    (hmin : IsLeast {j : ℕ | Nonempty (ChainPartition (Finset.univ : Finset P) j)} k)
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hmax : ∀ B : Finset P, IsAntichain (· ≤ ·) (B : Set P) → B.card ≤ A.card) (i : Fin k) :
    ∃! x, x ∈ A ∧ x ∈ D.block i := by
  have hwidth : width (Finset.univ : Finset P) = k := le_antisymm D.chain_count_ge_width
    (hmin.2 (exists_chain_partition Finset.univ))
  obtain ⟨B, _, hb, hcard⟩ := exists_width_antichain (Finset.univ : Finset P)
  have hAk : A.card = k := le_antisymm ((card_antichain_le_width (Finset.subset_univ A) hA).trans_eq hwidth)
    ((hcard.trans hwidth).symm.trans_le (hmax B hb))
  exact D.antichain_intersects_once (Finset.subset_univ A) hA hAk i

namespace DiamondExample

/-- The book's diamond order, with minimum `a`, maximum `d`, and incomparable `b`,`c`. -/
inductive Point
  | a | b | c | d
  deriving DecidableEq

open Point

instance : Fintype Point where
  elems := {a, b, c, d}
  complete v := by cases v <;> decide

private def weak (x y : Point) : Prop := x = y ∨ x = a ∨ y = d

private instance : DecidableRel weak := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ x = a ∨ y = d))

instance : PartialOrder Point where
  le := weak
  le_refl x := Or.inl rfl
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel ((· ≤ ·) : Point → Point → Prop) :=
  fun x y => inferInstanceAs (Decidable (weak x y))

def viaB : ChainPartition (Finset.univ : Finset Point) 2 where
  label x := if x.val = c then 1 else 0
  fiber_chain := by decide
  onto := by decide

def viaC : ChainPartition (Finset.univ : Finset Point) 2 where
  label x := if x.val = b then 1 else 0
  fiber_chain := by decide
  onto := by decide

def middleAntichain : Finset Point := {b, c}

theorem middle_antichain : IsAntichain (· ≤ ·) (middleAntichain : Set Point) := by
  change ∀ x : Point, x ∈ middleAntichain → ∀ y : Point, y ∈ middleAntichain → x ≠ y → ¬ x ≤ y
  decide

/-- The two partitions in the answer have exactly the stated blocks. -/
theorem two_partition_blocks : viaB.block 0 = {a, b, d} ∧ viaB.block 1 = {c} ∧
    viaC.block 0 = {a, c, d} ∧ viaC.block 1 = {b} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> cases x <;>
    simp [ChainPartition.mem_block, viaB, viaC]

/-- Exercise 12.5, two distinct optimal diamond partitions both meet the same fixed maximum antichain.

Math Workspace anchor: h-176e6c29e3ee9a96 -/
theorem two_distinct_minimum_partitions :
    IsLeast {k : ℕ | Nonempty (ChainPartition (Finset.univ : Finset Point) k)} 2 ∧ viaB ≠ viaC ∧
      ∀ i : Fin 2, (∃! x, x ∈ middleAntichain ∧ x ∈ viaB.block i) ∧
        (∃! x, x ∈ middleAntichain ∧ x ∈ viaC.block i) := by
  have hacard : middleAntichain.card = 2 := by decide
  have hwidth : width (Finset.univ : Finset Point) = 2 := by
    apply le_antisymm viaB.chain_count_ge_width
    rw [← hacard]
    exact card_antichain_le_width (Finset.subset_univ _) middle_antichain
  have hleast : IsLeast {k : ℕ | Nonempty (ChainPartition (Finset.univ : Finset Point) k)} 2 := by
    rw [← hwidth]
    exact (dilworth (Finset.univ : Finset Point)).1
  refine ⟨hleast, ?_, fun i => ?_⟩
  · intro h
    have hi := congrArg (fun D : ChainPartition (Finset.univ : Finset Point) 2 =>
      D.label ⟨b, Finset.mem_univ b⟩) h
    change (0 : Fin 2) = 1 at hi
    exact Fin.zero_ne_one hi
  · exact ⟨viaB.antichain_intersects_once (Finset.subset_univ _) middle_antichain hacard i,
      viaC.antichain_intersects_once (Finset.subset_univ _) middle_antichain hacard i⟩

end DiamondExample

end MathLibrary.NetworkFlow.PosetChains
