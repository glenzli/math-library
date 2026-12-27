import MathLibrary.ModelTheory.LosTarskiPreservation

/-!
# Model completeness and the Robinson criterion

Existential reflection lets us use preservation on the negation of each
existential formula. Induction on formulas then supplies existential
equivalents for arbitrary formulas.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w z

variable {L : Language.{u,v}}

/-- Model completeness asks that each embedding between models be elementary. -/
def ModelComplete (T : L.Theory) : Prop :=
  ∀ (A B : Theory.ModelType.{u,v,max u v} T) (e : A ↪[L] B),
    ∃ j : A ↪ₑ[L] B, ∀ a : A, j a = e a

/-- Every embedding between models reflects existential formulas on old parameters. -/
def ReflectsExistentialFormulas (T : L.Theory) : Prop :=
  ∀ (A B : Theory.ModelType.{u,v,max u v} T) (e : A ↪[L] B)
    {α : Type} {n : ℕ} (φ : L.BoundedFormula α n), φ.IsExistential →
    ∀ (a : α → A) (xs : Fin n → A), φ.Realize (e ∘ a) (e ∘ xs) → φ.Realize a xs

/-- Each formula has an existential equivalent in all models of the theory. -/
def HasExistentialEquivalents (T : L.Theory) : Prop :=
  ∀ {α : Type} {n : ℕ} (φ : L.BoundedFormula α n),
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧ T ⊨ᵇ φ.iff θ

private theorem existential_relabel {α β : Type} {m n : ℕ}
    {φ : L.BoundedFormula α m} (ex : φ.IsExistential) (f : α → β ⊕ Fin n) :
    (φ.relabel f).IsExistential := by
  induction ex with
  | of_isQF h => exact (h.relabel f).isExistential
  | ex _ ih => simpa only [BoundedFormula.relabel_ex] using ih.ex

private theorem negate_existential_modulo_theory {T : L.Theory}
    (reflect : ReflectsExistentialFormulas T) {α : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (ex : φ.IsExistential) :
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧ T ⊨ᵇ φ.not.iff θ := by
  have preserves : PreservedByExtensions T φ.toFormula.not := by
    intro A B e a h
    simp only [Formula.realize_not, BoundedFormula.realize_toFormula] at h ⊢
    exact fun truth => h (reflect A B e φ ex (a ∘ Sum.inl) (a ∘ Sum.inr) truth)
  obtain ⟨ψ, exψ, agrees⟩ := (los_tarski_extension_preservation T φ.toFormula.not).mp preserves
  let θ : L.BoundedFormula α n := BoundedFormula.relabel (id : α ⊕ Fin n → α ⊕ Fin n) ψ
  refine ⟨θ, existential_relabel exψ id, fun M a xs => ?_⟩
  have realized := Formula.realize_iff.mp (agrees.realize_formula M (v := Sum.elim a xs))
  simp only [Formula.realize_not, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
    Sum.elim_comp_inr] at realized
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_not]
  have substituents : θ.Realize a xs ↔ ψ.Realize (Sum.elim a xs) := by
    simp [θ, BoundedFormula.realize_relabel, Formula.Realize]
    rw [Subsingleton.elim (xs ∘ Fin.natAdd n) (default : Fin 0 → M)]
  exact realized.trans substituents.symm

theorem ModelComplete.reflects_existential {T : L.Theory} (complete : ModelComplete T) :
    ReflectsExistentialFormulas T := by
  intro A B e α n φ ex a xs truth
  obtain ⟨j, agrees⟩ := complete A B e
  have he : (j : A → B) = e := funext agrees
  apply (j.map_boundedFormula φ a xs).mp
  rw [he]
  exact truth

theorem ReflectsExistentialFormulas.existential_equivalents {T : L.Theory}
    (reflect : ReflectsExistentialFormulas T) : HasExistentialEquivalents T := by
  classical
  intro α n φ
  induction φ with
  | falsum =>
    exact ⟨_, BoundedFormula.isQF_bot.isExistential, fun _ _ _ => BoundedFormula.realize_iff.mpr Iff.rfl⟩
  | equal t₁ t₂ =>
    exact ⟨_, (BoundedFormula.IsAtomic.equal t₁ t₂).isExistential,
      fun _ _ _ => BoundedFormula.realize_iff.mpr Iff.rfl⟩
  | rel r ts =>
    exact ⟨_, (BoundedFormula.IsAtomic.rel r ts).isExistential,
      fun _ _ _ => BoundedFormula.realize_iff.mpr Iff.rfl⟩
  | imp p q hp hq =>
    obtain ⟨p', ep, p_eq⟩ := hp
    obtain ⟨q', eq, q_eq⟩ := hq
    obtain ⟨notp, en, neg_eq⟩ := negate_existential_modulo_theory reflect ep
    obtain ⟨θ, eθ, disj⟩ := existential_disjunction_equivalent en eq
    refine ⟨θ, eθ, fun M a xs => ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_imp, disj M a xs, BoundedFormula.realize_sup,
      ← BoundedFormula.realize_iff.mp (neg_eq M a xs),
      BoundedFormula.realize_not, ← BoundedFormula.realize_iff.mp (p_eq M a xs),
      ← BoundedFormula.realize_iff.mp (q_eq M a xs)]
    tauto
  | all p hp =>
    obtain ⟨p', ep, p_eq⟩ := hp
    obtain ⟨notp, en, neg_eq⟩ := negate_existential_modulo_theory reflect ep
    obtain ⟨θ, eθ, outer_eq⟩ := negate_existential_modulo_theory reflect en.ex
    refine ⟨θ, eθ, fun M a xs => ?_⟩
    have inner (x : M) : notp.Realize a (Fin.snoc xs x) ↔ ¬ p.Realize a (Fin.snoc xs x) := by
      rw [← BoundedFormula.realize_iff.mp (neg_eq M a (Fin.snoc xs x)),
        BoundedFormula.realize_not, ← BoundedFormula.realize_iff.mp (p_eq M a (Fin.snoc xs x))]
    rw [BoundedFormula.realize_iff, ← BoundedFormula.realize_iff.mp (outer_eq M a xs),
      BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_all]
    simp_rw [inner, not_exists, not_not]

/-- Existential equivalents give elementary embeddings in arbitrary model universes. -/
theorem HasExistentialEquivalents.elementary_embedding {T : L.Theory}
    (equiv : HasExistentialEquivalents T)
    {A : Type w} {B : Type z} [L.Structure A] [L.Structure B]
    [Nonempty A] [Nonempty B] [A ⊨ T] [B ⊨ T]
    (e : A ↪[L] B) : ∃ j : A ↪ₑ[L] B, ∀ a : A, j a = e a := by
  classical
  have upward (n : ℕ) (φ : L.Formula (Fin n)) (a : Fin n → A) :
      φ.Realize a → φ.Realize (e ∘ a) := by
    obtain ⟨θ, ex, agrees⟩ := equiv φ
    intro truth
    have small := (Formula.realize_iff.mp (agrees.realize_formula A)).mp truth
    have preserved := ex.realize_embedding e (v := a) (xs := default)
    rw [Unique.eq_default (e ∘ (default : Fin 0 → A))] at preserved
    exact (Formula.realize_iff.mp (agrees.realize_formula B)).mpr (preserved small)
  refine ⟨⟨e, fun {n} φ a => ⟨?_, upward n φ a⟩⟩, fun _ => rfl⟩
  intro truth
  by_contra failure
  have negated : φ.not.Realize a := Formula.realize_not.mpr failure
  exact (Formula.realize_not.mp (upward n φ.not a negated)) truth

/-- Math Workspace anchor: h-7a50c1eafec110a3 (Robinson 判据).
Robinson's criterion in the form of three equivalent conditions. -/
theorem model_complete_iff_exists_reflection_and_equivalents (T : L.Theory) :
    (ModelComplete T ↔ ReflectsExistentialFormulas T) ∧
      (ReflectsExistentialFormulas T ↔ HasExistentialEquivalents T) := by
  have back : HasExistentialEquivalents T → ModelComplete T :=
    fun equiv _ _ e => equiv.elementary_embedding e
  exact ⟨⟨ModelComplete.reflects_existential, fun h => back h.existential_equivalents⟩,
    ⟨ReflectsExistentialFormulas.existential_equivalents, fun h => (back h).reflects_existential⟩⟩

end MathLibrary.ModelTheory
