import MathLibrary.ModelTheory.StrongMinimalUniformFiniteness
import Mathlib.ModelTheory.ElementaryMaps

/-!
# An elementary embedding preserves a finite unary fiber

Exact finite cardinality is expressible using the two consecutive
first-order witness thresholds. Therefore the image of the old fiber
exhausts the new one.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w z

variable {L : Language.{u,v}} {M : Type w} {N : Type z}
variable [L.Structure M] [L.Structure N] {n : ℕ}

/-- The induced embedding of solution subtypes at the transported parameters. -/
def elementaryUnaryFiberEmbedding (e : M ↪ₑ[L] N) (φ : L.BoundedFormula (Fin n) 1)
    (a : Fin n → M) : UnarySolutions φ a ↪ UnarySolutions φ (e ∘ a) :=
  ⟨fun x => ⟨e x.val, (e.map_boundedFormula φ a (fun _ => x.val)).mpr x.property⟩,
    fun _ _ same => Subtype.ext (e.injective (congrArg Subtype.val same))⟩

/-- If the old fiber is finite, the transported fiber is finite with the
same cardinality and every one of its elements comes from the old fiber.

Math Workspace anchor: h-ade8dfa147095e11 -/
theorem elementary_unary_fiber_finite_and_bijective (e : M ↪ₑ[L] N)
    (φ : L.BoundedFormula (Fin n) 1) (a : Fin n → M) (finite : Finite (UnarySolutions φ a)) :
    Finite (UnarySolutions φ (e ∘ a)) ∧
      Nat.card (UnarySolutions φ (e ∘ a)) = Nat.card (UnarySolutions φ a) ∧
      Function.Bijective (elementaryUnaryFiberEmbedding e φ a) := by
  classical
  letI := finite
  letI := Fintype.ofFinite (UnarySolutions φ a)
  let k := Fintype.card (UnarySolutions φ a)
  have noExtra : ¬ Nonempty (Fin (k + 1) ↪ UnarySolutions φ (e ∘ a)) := by
    intro extra
    have big := (realizes_at_least_unary_witnesses φ (e ∘ a) (k + 1)).mpr extra
    have small := (e.map_formula (atLeastUnaryWitnesses φ (k + 1)) a).mp big
    obtain ⟨witnesses⟩ := (realizes_at_least_unary_witnesses φ a (k + 1)).mp small
    have card := Fintype.card_le_of_injective witnesses witnesses.injective
    exact Nat.not_succ_le_self k (by simpa only [Fintype.card_fin] using card)
  have largerFinite : Finite (UnarySolutions φ (e ∘ a)) := by
    by_contra notFinite
    letI := not_finite_iff_infinite.mp notFinite
    let intoNat : Fin (k + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    exact noExtra ⟨intoNat.trans (Infinite.natEmbedding _)⟩
  letI := largerFinite
  letI := Fintype.ofFinite (UnarySolutions φ (e ∘ a))
  have upper : Nat.card (UnarySolutions φ (e ∘ a)) ≤ Nat.card (UnarySolutions φ a) := by
    simp only [Nat.card_eq_fintype_card]
    by_contra! tooLarge
    exact noExtra ⟨(Fin.castLEEmb tooLarge).trans (Fintype.equivFin _).symm.toEmbedding⟩
  let fiberMap := elementaryUnaryFiberEmbedding e φ a
  have bijective := fiberMap.injective.bijective_of_nat_card_le upper
  exact ⟨largerFinite, (Nat.card_eq_of_bijective fiberMap bijective).symm, bijective⟩

end MathLibrary.ModelTheory
