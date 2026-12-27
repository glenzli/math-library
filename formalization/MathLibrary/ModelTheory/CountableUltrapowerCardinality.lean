import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The size of a nonprincipal ultrapower of a countably infinite set

Finite binary words can be coded in the carrier. Distinct infinite words
have different prefix codes at all sufficiently large indices.
-/

set_option autoImplicit false

open Filter
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u

private abbrev BinaryWords := Σ n : ℕ, Fin n → Bool

private noncomputable def binaryWordEmbedding (A : Type u) [Infinite A] :
    BinaryWords ↪ A := by
  classical
  let code := exists_injective_nat BinaryWords
  exact (Function.Embedding.mk (Classical.choose code) (Classical.choose_spec code)).trans
    (Infinite.natEmbedding A)

/-- Prefix codes inject infinite binary sequences into the nonprincipal ultrapower. -/
noncomputable def infiniteBinarySequencesIntoUltrapower (A : Type u) [Infinite A]
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    (ℕ → Bool) ↪ (U : Filter ℕ).Product (fun _ => A) where
  toFun bits := (↑(fun n => binaryWordEmbedding A ⟨n, bits ∘ Fin.val⟩) :
    (U : Filter ℕ).Product (fun _ => A))
  inj' := by
    intro x y equal
    funext j
    have sameCode : ∀ᶠ n : ℕ in U,
        binaryWordEmbedding A ⟨n, x ∘ Fin.val⟩ = binaryWordEmbedding A ⟨n, y ∘ Fin.val⟩ :=
      Quotient.exact' equal
    have tail : ∀ᶠ n : ℕ in U, j+1 ≤ n := by
      apply hU
      rw [Nat.cofinite_eq_atTop]
      exact eventually_ge_atTop (j+1)
    have sameBit : ∀ᶠ _n : ℕ in U, x j = y j := by
      filter_upwards [sameCode, tail] with n same hn
      have sameWord := (binaryWordEmbedding A).injective same
      have prefixes : (x ∘ (Fin.val : Fin n → ℕ)) = (y ∘ Fin.val) := by
        exact eq_of_heq (Sigma.mk.inj_iff.mp sameWord).2
      exact congrFun prefixes ⟨j,hn⟩
    exact eventually_const.mp sameBit

/-- Math Workspace anchor: h-25390a9a1c1fb8db (Cardinality continuum).
The ultrapower of a countably infinite carrier over the naturals has cardinality continuum. -/
theorem countable_ultrapower_cardinality (A : Type u) [Infinite A] [Countable A]
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    #((U : Filter ℕ).Product (fun _ => A)) = 𝔠 := by
  let P := (U : Filter ℕ).Product (fun _ => A)
  let b := infiniteBinarySequencesIntoUltrapower A hU
  have inj : Function.Injective (fun x : ULift.{u} (ℕ → Bool) => b x.down) :=
    fun _ _ equal => ULift.ext _ _ (b.injective equal)
  have lower := Cardinal.mk_le_of_injective inj
  have wordCard : #(ULift.{u} (ℕ → Bool)) = 𝔠 := by
    rw [Cardinal.mk_uLift, Cardinal.mk_arrow]
    simp [Cardinal.two_power_aleph0]
  have countablePower : #(ℕ → A) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_eq_aleph0 A]
    simp [Cardinal.aleph0_power_aleph0]
  have upper : #P ≤ #(ℕ → A) := Cardinal.mk_quotient_le
  exact le_antisymm (upper.trans_eq countablePower) (wordCard ▸ lower)

end MathLibrary.ModelTheory
