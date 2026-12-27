import MathLibrary.ModelTheory.GraphNeighborhoods
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fintype.Sigma

/-!
# A sentence characterizing a finite structure

Each element of the source carrier labels one existential variable. The
sentence states that their values are distinct and exhaustive and gives all
entries of the function and relation tables.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z

private abbrev FunctionEntries (L : Language.{u,v}) (A : Type w) :=
  Σ s : (Σ n, L.Functions n), Fin s.1 → A

private abbrev RelationEntries (L : Language.{u,v}) (A : Type w) :=
  Σ s : (Σ n, L.Relations n), Fin s.1 → A

private local instance finiteDependentEntries {I : Type u} {T : I → Type w}
    [Finite I] [∀ i, Finite (T i)] : Finite (Σ i, T i) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  letI (i : I) : Fintype (T i) := Fintype.ofFinite (T i)
  exact Finite.of_fintype _

private def namedVariable {L : Language.{u,v}} {A : Type w} (a : A) : L.Term (Empty ⊕ A) :=
  .var (Sum.inr a)

private noncomputable def enumerateAll {L : Language.{u,v}} (A : Type w) [Finite A] :
    L.Formula (Empty ⊕ A) :=
  Formula.iAlls Unit (Formula.iSup fun a : A =>
    (Term.var (Sum.inr ())).equal (Term.var (Sum.inl (Sum.inr a))))

private theorem realize_enumerateAll {L : Language.{u,v}} {A : Type w} {B : Type z}
    [Finite A] [L.Structure B] (values : A → B) :
    (enumerateAll (L := L) A).Realize (Sum.elim default values) ↔ Function.Surjective values := by
  simp only [enumerateAll, Formula.realize_iAlls, Formula.realize_iSup, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h b
    obtain ⟨a, equation⟩ := h (fun _ => b)
    exact ⟨a,equation.symm⟩
  · intro h b
    obtain ⟨a, equation⟩ := h (b ())
    exact ⟨a,equation.symm⟩

private noncomputable def functionsTable (L : Language.{u,v}) (A : Type w)
    [L.Structure A] [Finite A] [Finite (Σ n, L.Functions n)] : L.Formula (Empty ⊕ A) :=
  Formula.iInf fun entry : FunctionEntries L A =>
    (Term.func entry.1.2 (namedVariable ∘ entry.2)).equal
      (namedVariable (Structure.funMap entry.1.2 entry.2))

private theorem realize_functionsTable {L : Language.{u,v}} {A : Type w} {B : Type z}
    [L.Structure A] [L.Structure B] [Finite A] [Finite (Σ n, L.Functions n)] (values : A → B) :
    (functionsTable L A).Realize (Sum.elim default values) ↔
      ∀ {n : ℕ} (f : L.Functions n) (xs : Fin n → A),
        values (Structure.funMap f xs) = Structure.funMap f (values ∘ xs) := by
  simp only [functionsTable, Formula.realize_iInf, Formula.realize_equal, namedVariable,
    Term.realize_func, Term.realize_var, Function.comp_apply, Sum.elim_inr]
  constructor
  · intro table n f xs
    exact (table ⟨⟨n,f⟩,xs⟩).symm
  · rintro preserves ⟨⟨n,f⟩,xs⟩
    exact (preserves f xs).symm

private noncomputable def relationsTable (L : Language.{u,v}) (A : Type w)
    [L.Structure A] [Finite A] [Finite (Σ n, L.Relations n)] : L.Formula (Empty ⊕ A) := by
  classical
  exact Formula.iInf fun entry : RelationEntries L A =>
    let atom := entry.1.2.formula (namedVariable ∘ entry.2)
    if Structure.RelMap entry.1.2 entry.2 then atom else atom.not

private theorem realize_relationsTable {L : Language.{u,v}} {A : Type w} {B : Type z}
    [L.Structure A] [L.Structure B] [Finite A] [Finite (Σ n, L.Relations n)] (values : A → B) :
    (relationsTable L A).Realize (Sum.elim default values) ↔
      ∀ {n : ℕ} (r : L.Relations n) (xs : Fin n → A),
        Structure.RelMap r (values ∘ xs) ↔ Structure.RelMap r xs := by
  classical
  simp only [relationsTable, Formula.realize_iInf]
  constructor
  · intro table n r xs
    have applies := table ⟨⟨n,r⟩,xs⟩
    by_cases truth : Structure.RelMap r xs
    · simp only [if_pos truth, Formula.realize_rel, namedVariable, Function.comp_apply,
        Term.realize_var, Sum.elim_inr] at applies
      exact iff_of_true applies truth
    · simp only [if_neg truth, Formula.realize_not, Formula.realize_rel, namedVariable,
        Function.comp_apply, Term.realize_var, Sum.elim_inr] at applies
      exact iff_of_false applies truth
  · rintro preserves ⟨⟨n,r⟩,xs⟩
    by_cases truth : Structure.RelMap r xs
    · simp only [if_pos truth, Formula.realize_rel, namedVariable,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      exact (preserves r xs).mpr truth
    · simp only [if_neg truth, Formula.realize_not, Formula.realize_rel, namedVariable,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      exact fun contrary => truth ((preserves r xs).mp contrary)

/-- Math Workspace anchor: h-a29b93ea41b77a9a (Characteristic finite-structure sentence).
A single first-order sentence whose models are exactly the copies of the finite structure. -/
noncomputable def finiteCharacteristicSentence (L : Language.{u,v}) (A : Type w)
    [L.Structure A] [Finite A] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    L.Sentence :=
  Formula.iExs A (((distinctTermValues namedVariable ⊓ enumerateAll A) ⊓
    functionsTable L A) ⊓ relationsTable L A)

theorem realize_finiteCharacteristicSentence {L : Language.{u,v}} {A : Type w} {B : Type z}
    [L.Structure A] [L.Structure B] [Finite A] [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] :
    B ⊨ finiteCharacteristicSentence L A ↔ Nonempty (A ≃[L] B) := by
  classical
  simp only [finiteCharacteristicSentence, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_inf, realize_distinctTermValues, namedVariable, Term.realize_var,
    Sum.elim_inr, realize_enumerateAll, realize_functionsTable, realize_relationsTable]
  constructor
  · rintro ⟨values,⟨⟨injective,surjective⟩,functions⟩,relations⟩
    exact ⟨⟨Equiv.ofBijective values ⟨injective,surjective⟩, @functions, @relations⟩⟩
  · rintro ⟨e⟩
    exact ⟨e, ⟨⟨e.injective,e.surjective⟩, @e.map_fun'⟩, @e.map_rel'⟩

/-- Elementary equivalence to a finite structure in a finite language gives an isomorphism. -/
theorem finite_isomorphic_of_elementarilyEquivalent {L : Language.{u,v}} {A : Type w} {B : Type z}
    [L.Structure A] [L.Structure B] [Finite A] [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] (equivalent : A ≅[L] B) : Nonempty (A ≃[L] B) := by
  have original : A ⊨ finiteCharacteristicSentence L A :=
    realize_finiteCharacteristicSentence.mpr ⟨Language.Equiv.refl L A⟩
  exact realize_finiteCharacteristicSentence.mp
    ((elementarilyEquivalent_iff.mp equivalent _).mp original)

end MathLibrary.ModelTheory
