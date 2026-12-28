import MathLibrary.ModelTheory.StrongMinimalUniformFiniteness

/-!
# A first-order cutoff for unary fibers

Conjoining a formula with the negation of the next witness threshold
preserves each small fiber and discards each fiber above the cutoff.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {n : ℕ}

private theorem card_le_iff_no_embedding {X : Type w} (d : ℕ) :
    ENat.card X ≤ d ↔ ¬ Nonempty (Fin (d + 1) ↪ X) := by
  classical
  constructor
  · rintro bound ⟨e⟩
    have size := (ENat.card_le_card_of_injective e.injective).trans bound
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at size
    exact Nat.not_succ_le_self d size
  · intro notEnough
    by_cases finite : Finite X
    · letI := finite
      letI := Fintype.ofFinite X
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_le]
      by_contra! tooLarge
      exact notEnough ⟨(Fin.castLEEmb tooLarge).trans (Fintype.equivFin _).symm.toEmbedding⟩
    · letI := not_finite_iff_infinite.mp finite
      let e : Fin (d + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      exact (notEnough ⟨e.trans (Infinite.natEmbedding X)⟩).elim

/-- Keep the solutions only at parameters where there are at most `d` of them. -/
noncomputable def cappedUnaryFormula (φ : L.BoundedFormula (Fin n) 1) (d : ℕ) :
    L.BoundedFormula (Fin n) 1 :=
  φ ⊓ ((atLeastUnaryWitnesses φ (d + 1)).liftAt 1 0).not

theorem realizes_capped_unary_formula (φ : L.BoundedFormula (Fin n) 1)
    (d : ℕ) (a : Fin n → M) (x : M) :
    (cappedUnaryFormula φ d).Realize a (fun _ => x) ↔
      φ.Realize a (fun _ => x) ∧ ENat.card (UnarySolutions φ a) ≤ d := by
  rw [cappedUnaryFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_liftAt_one_self]
  have empty : (fun _ : Fin 1 => x) ∘ Fin.castSucc = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [empty]
  change (φ.Realize a (fun _ => x) ∧ ¬ (atLeastUnaryWitnesses φ (d + 1)).Realize a) ↔ _
  rw [realizes_at_least_unary_witnesses, card_le_iff_no_embedding]

/-- Every retained fiber meets the claimed cardinal bound.

Math Workspace anchor: h-7ece6bd4e74eac84 -/
theorem capped_unary_formula_card_le (φ : L.BoundedFormula (Fin n) 1)
    (d : ℕ) (a : Fin n → M) : ENat.card (UnarySolutions (cappedUnaryFormula φ d) a) ≤ d := by
  by_cases bound : ENat.card (UnarySolutions φ a) ≤ d
  · let f (x : UnarySolutions (cappedUnaryFormula φ d) a) : UnarySolutions φ a :=
      ⟨x.val, ((realizes_capped_unary_formula φ d a x.val).mp x.property).1⟩
    have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun z : UnarySolutions φ a => z.val) eq)
    exact (ENat.card_le_card_of_injective inj).trans bound
  · letI : IsEmpty (UnarySolutions (cappedUnaryFormula φ d) a) :=
      ⟨fun x => bound ((realizes_capped_unary_formula φ d a x.val).mp x.property).2⟩
    simp [ENat.card]

end MathLibrary.ModelTheory
