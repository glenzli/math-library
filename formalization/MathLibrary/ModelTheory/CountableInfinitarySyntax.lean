import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementaryMaps

/-!
# Countably infinitary formulas with finitely many free variables

Each node has at most countably many children. A quantifier binds the final
slot of a finite assignment.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w t

/-- Well-founded syntax for formulas of countable infinitary logic. -/
inductive CountableInfinitaryFormula (L : Language.{u,v}) : ℕ → Type (max u v)
  | truth {n : ℕ} : CountableInfinitaryFormula L n
  | falsehood {n : ℕ} : CountableInfinitaryFormula L n
  | quantifierFree {n : ℕ} (φ : L.Formula (Fin n)) (qf : φ.IsQF) : CountableInfinitaryFormula L n
  | neg {n : ℕ} (φ : CountableInfinitaryFormula L n) : CountableInfinitaryFormula L n
  | both {n : ℕ} (φ ψ : CountableInfinitaryFormula L n) : CountableInfinitaryFormula L n
  | implies {n : ℕ} (φ ψ : CountableInfinitaryFormula L n) : CountableInfinitaryFormula L n
  | countableAnd {n : ℕ} (formulas : ℕ → CountableInfinitaryFormula L n) :
      CountableInfinitaryFormula L n
  | countableOr {n : ℕ} (formulas : ℕ → CountableInfinitaryFormula L n) :
      CountableInfinitaryFormula L n
  | all {n : ℕ} (φ : CountableInfinitaryFormula L (n + 1)) : CountableInfinitaryFormula L n
  | ex {n : ℕ} (φ : CountableInfinitaryFormula L (n + 1)) : CountableInfinitaryFormula L n

namespace CountableInfinitaryFormula

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

/-- The usual Tarski realization relation for the infinitary syntax. -/
def Realize : ∀ {n : ℕ}, CountableInfinitaryFormula L n → (Fin n → M) → Prop
  | _, truth, _ => True
  | _, falsehood, _ => False
  | _, quantifierFree φ _, a => φ.Realize a
  | _, neg φ, a => ¬ Realize φ a
  | _, both φ ψ, a => Realize φ a ∧ Realize ψ a
  | _, implies φ ψ, a => Realize φ a → Realize ψ a
  | _, countableAnd formulas, a => ∀ i, Realize (formulas i) a
  | _, countableOr formulas, a => ∃ i, Realize (formulas i) a
  | _, all φ, a => ∀ x, Realize φ (Fin.snoc a x)
  | _, ex φ, a => ∃ x, Realize φ (Fin.snoc a x)

/-- The conjunction indexed by an arbitrary countable type. Unused natural
number codes are filled by truth. -/
noncomputable def conjunction {ι : Type t} [Countable ι] {n : ℕ}
    (formulas : ι → CountableInfinitaryFormula L n) : CountableInfinitaryFormula L n :=
  letI := Encodable.ofCountable ι
  countableAnd (fun k => ((Encodable.decode (α := ι) k).map formulas).getD truth)

/-- The disjunction indexed by an arbitrary countable type. Unused natural
number codes are filled by falsehood. -/
noncomputable def disjunction {ι : Type t} [Countable ι] {n : ℕ}
    (formulas : ι → CountableInfinitaryFormula L n) : CountableInfinitaryFormula L n :=
  letI := Encodable.ofCountable ι
  countableOr (fun k => ((Encodable.decode (α := ι) k).map formulas).getD falsehood)

theorem realizes_conjunction {ι : Type t} [Countable ι] {n : ℕ}
    (formulas : ι → CountableInfinitaryFormula L n) (a : Fin n → M) :
    (conjunction formulas).Realize a ↔ ∀ i, (formulas i).Realize a := by
  letI := Encodable.ofCountable ι
  change (∀ k, (((Encodable.decode (α := ι) k).map formulas).getD truth).Realize a) ↔ _
  constructor
  · intro all i
    simpa only [Encodable.encodek, Option.map_some, Option.getD_some] using all (Encodable.encode i)
  · intro all k
    cases decoded : Encodable.decode (α := ι) k with
    | none => exact True.intro
    | some i => exact all i

theorem realizes_disjunction {ι : Type t} [Countable ι] {n : ℕ}
    (formulas : ι → CountableInfinitaryFormula L n) (a : Fin n → M) :
    (disjunction formulas).Realize a ↔ ∃ i, (formulas i).Realize a := by
  letI := Encodable.ofCountable ι
  change (∃ k, (((Encodable.decode (α := ι) k).map formulas).getD falsehood).Realize a) ↔ _
  constructor
  · rintro ⟨k, fact⟩
    cases decoded : Encodable.decode (α := ι) k with
    | none =>
      rw [decoded] at fact
      exact False.elim fact
    | some i =>
      rw [decoded] at fact
      exact ⟨i, fact⟩
  · rintro ⟨i, fact⟩
    exact ⟨Encodable.encode i, by simpa only [Encodable.encodek, Option.map_some, Option.getD_some]⟩

/-- Universally close the finitely many free slots of a formula. -/
def universalClosure : ∀ {n : ℕ}, CountableInfinitaryFormula L n → CountableInfinitaryFormula L 0
  | 0, φ => φ
  | _ + 1, φ => universalClosure (all φ)

theorem realizes_universal_closure {n : ℕ} (φ : CountableInfinitaryFormula L n) :
    (universalClosure φ).Realize (default : Fin 0 → M) ↔ ∀ a : Fin n → M, φ.Realize a := by
  induction n with
  | zero =>
    exact ⟨fun fact a => (Unique.eq_default a).symm ▸ fact, fun all => all default⟩
  | succ n ih =>
    rw [universalClosure, ih]
    change (∀ (initial : Fin n → M) (x : M), φ.Realize (Fin.snoc initial x)) ↔ _
    refine ⟨fun h a => ?_, fun h xs x => h (Fin.snoc xs x)⟩
    have witness := h (Fin.init a) (a (Fin.last n))
    rwa [Fin.snoc_init_self] at witness

/-- Language isomorphisms preserve all well-founded formulas in the syntax. -/
theorem realizes_equiv {N : Type t} [L.Structure N] (e : M ≃[L] N) {n : ℕ}
    (φ : CountableInfinitaryFormula L n) :
    ∀ a : Fin n → M, φ.Realize a ↔ φ.Realize (e ∘ a) := by
  induction φ with
  | truth => intro a; exact Iff.rfl
  | falsehood => intro a; exact Iff.rfl
  | quantifierFree p _ => intro a; exact (e.toElementaryEmbedding.map_formula p a).symm
  | neg p ih => intro a; exact (ih a).not
  | both p q hp hq => intro a; exact and_congr (hp a) (hq a)
  | implies p q hp hq => intro a; exact imp_congr (hp a) (hq a)
  | countableAnd ps ih => intro a; exact forall_congr' (fun i => ih i a)
  | countableOr ps ih => intro a; exact exists_congr (fun i => ih i a)
  | all p ih =>
    intro a
    change (∀ x, p.Realize (Fin.snoc a x)) ↔ ∀ y, p.Realize (Fin.snoc (e ∘ a) y)
    constructor
    · intro all y
      have witness := (ih (Fin.snoc a (e.symm y))).mp (all (e.symm y))
      rwa [Fin.comp_snoc, e.apply_symm_apply] at witness
    · intro all x
      apply (ih (Fin.snoc a x)).mpr
      rw [Fin.comp_snoc]
      exact all (e x)
  | ex p ih =>
    intro a
    change (∃ x, p.Realize (Fin.snoc a x)) ↔ ∃ y, p.Realize (Fin.snoc (e ∘ a) y)
    constructor
    · rintro ⟨x, fact⟩
      have witness := (ih (Fin.snoc a x)).mp fact
      rw [Fin.comp_snoc] at witness
      exact ⟨e x, witness⟩
    · rintro ⟨y, fact⟩
      refine ⟨e.symm y, (ih _).mpr ?_⟩
      rwa [Fin.comp_snoc, e.apply_symm_apply]

end CountableInfinitaryFormula

end MathLibrary.ModelTheory
