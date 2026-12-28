import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Counting cofinite reverse fibers

A finite collection of cofinite reverse fibers has a common point. A
uniform bound on the size of forward fibers therefore bounds how many
reverse fibers can be cofinite.
-/

set_option autoImplicit false

namespace MathLibrary.ModelTheory

/-- If every forward fiber has at most `d` points, at most `d` reverse fibers
can be cofinite in the infinite second domain.

Math Workspace anchor: h-921189c40cf1a6a5 -/
theorem cofinite_reverse_fibers_encard_le {A B : Type*} [Infinite B] (R : A → B → Prop)
    (d : ℕ) (bound : ∀ b : B, ({a : A | R a b} : Set A).encard ≤ d) :
    ({a : A | ({b : B | ¬ R a b} : Set B).Finite} : Set A).encard ≤ d := by
  classical
  let exceptional : Set A := {a | ({b : B | ¬ R a b} : Set B).Finite}
  change exceptional.encard ≤ _
  by_contra! tooMany
  have extra : ((d + 1 : ℕ) : ℕ∞) ≤ exceptional.encard := by
    rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.coe_ne_top d)]
    exact tooMany
  obtain ⟨chosen, exceptionalChosen, count⟩ := Set.exists_subset_encard_eq extra
  have chosenFinite : chosen.Finite := Set.finite_of_encard_eq_coe count
  letI := chosenFinite.to_subtype
  have excluded : (⋃ a : chosen, {b : B | ¬ R a.val b}).Finite :=
    Set.finite_iUnion (fun a : chosen => exceptionalChosen a.property)
  obtain ⟨b, outside⟩ := excluded.exists_notMem
  have inside : chosen ⊆ {a : A | R a b} := by
    intro a ha
    by_contra notRelated
    exact outside (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, notRelated⟩)
  have comparison := (Set.encard_le_encard inside).trans (bound b)
  rw [count, Nat.cast_le] at comparison
  exact Nat.not_succ_le_self d comparison

end MathLibrary.ModelTheory
