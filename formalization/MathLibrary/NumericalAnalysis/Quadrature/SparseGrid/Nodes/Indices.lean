import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! # The total-level truncation and its shells -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

/-- The sum of the levels in the coordinate directions. -/
def totalLevel {d : ℕ} (level : Fin d → ℕ) : ℕ := ∑ i, level i

/-- All d-dimensional indices of total level at most L. -/
def levelIndices (d L : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => range (L + 1))).filter (fun level => totalLevel level ≤ L)

@[simp]
theorem mem_levelIndices {d L : ℕ} {level : Fin d → ℕ} :
    level ∈ levelIndices d L ↔ totalLevel level ≤ L := by
  simp only [levelIndices, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro i
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (level j)) (mem_univ i)).trans h

/-- The total-level shell, using the standard finite antidiagonal. -/
def levelShell (d m : ℕ) : Finset (Fin d → ℕ) := Finset.Nat.antidiagonalTuple d m

@[simp]
theorem mem_levelShell {d m : ℕ} {level : Fin d → ℕ} :
    level ∈ levelShell d m ↔ totalLevel level = m :=
  Finset.Nat.mem_antidiagonalTuple

theorem levelShell_disjoint (d : ℕ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (levelShell d a) (levelShell d b) := by
  rw [Finset.disjoint_left]
  intro level ha hb
  exact hab ((mem_levelShell.mp ha).symm.trans (mem_levelShell.mp hb))

theorem levelIndices_by_shell (d L : ℕ) :
    levelIndices d L = (range (L + 1)).biUnion (levelShell d) := by
  ext level
  simp only [mem_levelIndices, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_levelShell]
  exact ⟨fun h => ⟨totalLevel level, h, rfl⟩, fun ⟨m, h, eq⟩ => eq.symm ▸ h⟩

theorem sum_levelIndices_by_shell {R : Type*} [AddCommMonoid R] {d L : ℕ}
    (f : (Fin d → ℕ) → R) :
    ∑ level ∈ levelIndices d L, f level =
      ∑ m ∈ range (L + 1), ∑ level ∈ levelShell d m, f level := by
  rw [levelIndices_by_shell, Finset.sum_biUnion]
  exact fun _ _ _ _ h => levelShell_disjoint d h

private theorem multiset_card_level {d : ℕ} (level : Fin d → ℕ) :
    Multiset.card (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm level)) = totalLevel level := by
  classical
  rw [Finsupp.card_toMultiset, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  simp [totalLevel]

/-- Math Workspace anchor: h-a242bfbf3d2afc69
The fixed-total shells have the book's exact stars-and-bars size. -/
theorem levelShell_card (d m : ℕ) : (levelShell (d + 1) m).card = (m + d).choose d := by
  classical
  let equiv : (Fin (d + 1) → ℕ) ≃ Multiset (Fin (d + 1)) :=
    Finsupp.equivFunOnFinite.symm.trans (Multiset.toFinsupp.symm.toEquiv)
  let e : (levelShell (d + 1) m) ≃ Sym (Fin (d + 1)) m := {
    toFun a := ⟨equiv a.1, (multiset_card_level a.1).trans (mem_levelShell.mp a.2)⟩
    invFun s := ⟨equiv.symm s.1, mem_levelShell.mpr ((multiset_card_level _).symm.trans (by
      change Multiset.card (equiv (equiv.symm s.1)) = m
      rw [equiv.apply_symm_apply]
      exact s.2))⟩
    left_inv := fun a => Subtype.ext (equiv.symm_apply_apply a.1)
    right_inv := fun s => Subtype.ext (equiv.apply_symm_apply s.1) }
  have counts := Fintype.card_congr e
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin,
    show d + 1 + m - 1 = m + d by omega, Nat.choose_symm_add] at counts
  exact counts

/-- A shell is bounded by the free choices of all coordinates other than the first. -/
theorem levelShell_card_bound (d m : ℕ) : (levelShell (d + 1) m).card ≤ (m + 1) ^ d := by
  classical
  let box := Fintype.piFinset (fun _ : Fin d => range (m + 1))
  have maps : ∀ l ∈ levelShell (d + 1) m, Fin.tail l ∈ box := by
    intro l hl
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have hm := mem_levelShell.mp hl
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (l j)) (mem_univ i.succ)
    exact Nat.lt_succ_of_le (h.trans_eq hm)
  have injective : Set.InjOn (fun l : Fin (d + 1) → ℕ => Fin.tail l) ↑(levelShell (d + 1) m) := by
    intro a ha b hb e
    have h₁ := mem_levelShell.mp ha
    have h₂ := mem_levelShell.mp hb
    unfold totalLevel at h₁ h₂
    rw [Fin.sum_univ_succ a] at h₁
    rw [Fin.sum_univ_succ b] at h₂
    change a 0 + ∑ i, Fin.tail a i = m at h₁
    change b 0 + ∑ i, Fin.tail b i = m at h₂
    change Fin.tail a = Fin.tail b at e
    rw [e] at h₁
    funext i
    refine Fin.cases ?_ (fun j => congrFun e j) i
    omega
  have h := Finset.card_le_card_of_injOn (fun l : Fin (d + 1) → ℕ => Fin.tail l) maps injective
  simpa [box, Fintype.card_piFinset] using h

end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
