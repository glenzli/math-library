import MathLibrary.ModelTheory.EquivalenceClassCounting
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# A direct countable sentence for the structure with one class of each size

The sentence asserts that the binary relation is an equivalence relation,
requires one class of each positive finite size, and requires every class
to have positive finite size.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

open CountableInfinitaryFormula

private def equivalenceAxioms : CountableInfinitaryFormula Language.graph 0 :=
  both (all (classAtom 0 0))
    (both (all (all (implies (classAtom 0 1) (classAtom 1 0))))
      (all (all (all (implies (both (classAtom 0 1) (classAtom 1 2)) (classAtom 0 2))))))

private def uniqueClassOfSize (m : ℕ) : CountableInfinitaryFormula Language.graph 0 :=
  ex (both (exactClassSizeFormula 0 m)
    (all (implies (exactClassSizeFormula 1 m) (classAtom 0 1))))

/-- There is exactly one class of each nonzero finite size, and every class
has finite size. -/
def finiteClassScottSentence : CountableInfinitaryFormula Language.graph 0 :=
  both equivalenceAxioms
    (both (countableAnd (fun j => uniqueClassOfSize (j + 1)))
      (all (countableOr (fun j => exactClassSizeFormula 0 (j + 1)))))

private theorem realizes_equivalence_axioms {M : Type} [Language.graph.Structure M] :
    equivalenceAxioms.Realize (default : Fin 0 → M) ↔ Equivalence (ClassRel (M := M)) := by
  simp only [equivalenceAxioms, Realize, realizes_class_atom, Fin.snoc]
  change ((∀ x : M, ClassRel x x) ∧
    (∀ x y : M, ClassRel x y → ClassRel y x) ∧
    (∀ x y z : M, ClassRel x y ∧ ClassRel y z → ClassRel x z)) ↔ _
  exact ⟨fun h => ⟨h.1, fun e => h.2.1 _ _ e, fun e f => h.2.2 _ _ _ ⟨e, f⟩⟩,
    fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ ef => h.trans ef.1 ef.2⟩⟩

private theorem realizes_unique_class_of_size {M : Type} [Language.graph.Structure M] (m : ℕ) :
    (uniqueClassOfSize m).Realize (default : Fin 0 → M) ↔
      ∃ x : M, HasClassSize x m ∧ ∀ y, HasClassSize y m → ClassRel x y := by
  simp only [uniqueClassOfSize, Realize, realizes_class_atom, realizes_exact_class_size_formula, Fin.snoc]
  change (∃ x : M, HasClassSize x m ∧ ∀ y, HasClassSize y m → ClassRel x y) ↔ _
  rfl

theorem realizes_finite_class_scott_sentence_iff {M : Type} [Language.graph.Structure M] :
    finiteClassScottSentence.Realize (default : Fin 0 → M) ↔
      Equivalence (ClassRel (M := M)) ∧
        (∀ j : ℕ, ∃ x : M, HasClassSize x (j + 1) ∧ ∀ y, HasClassSize y (j + 1) → ClassRel x y) ∧
        (∀ x : M, ∃ j : ℕ, HasClassSize x (j + 1)) := by
  change equivalenceAxioms.Realize (default : Fin 0 → M) ∧
    (∀ j : ℕ, (uniqueClassOfSize (j + 1)).Realize (default : Fin 0 → M)) ∧
    (∀ x : M, ∃ j : ℕ, (exactClassSizeFormula 0 (j + 1)).Realize (Fin.snoc default x)) ↔ _
  simp only [realizes_equivalence_axioms, realizes_unique_class_of_size, realizes_exact_class_size_formula]
  rfl

private noncomputable def originalClassEquiv (x : FiniteClassVertices) :
    Fin (x.1 + 1) ≃ {y : FiniteClassVertices // ClassRel x y} := by
  let into (i : Fin (x.1 + 1)) : {y : FiniteClassVertices // ClassRel x y} := ⟨⟨x.1,i⟩, rfl⟩
  refine _root_.Equiv.ofBijective into ⟨?_, ?_⟩
  · intro i j same
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val same)).2
  · rintro ⟨⟨j, v⟩, same⟩
    change x.1 = j at same
    subst j
    exact ⟨v, rfl⟩

theorem finite_class_example_realizes_its_sentence :
    finiteClassScottSentence.Realize (default : Fin 0 → FiniteClassVertices) := by
  apply realizes_finite_class_scott_sentence_iff.mpr
  refine ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, fun x => ⟨x.1, ⟨originalClassEquiv x⟩⟩⟩
  intro j
  let center : FiniteClassVertices := ⟨j, 0⟩
  refine ⟨center, ⟨originalClassEquiv center⟩, ?_⟩
  intro y hasSize
  obtain ⟨e⟩ := hasSize
  have sameCard := Nat.card_congr (e.trans (originalClassEquiv y).symm)
  have size : j + 1 = y.1 + 1 := by simpa only [Nat.card_fin] using sameCard
  exact Nat.succ.inj size

private def equiv_between_related_fibers {M : Type} [Language.graph.Structure M]
    (equivalence : Equivalence (ClassRel (M := M))) {x y : M} (rel : ClassRel x y) :
    {z : M // ClassRel x z} ≃ {z : M // ClassRel y z} where
  toFun z := ⟨z.val, equivalence.trans (equivalence.symm rel) z.property⟩
  invFun z := ⟨z.val, equivalence.trans rel z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-3f672d797882f330 (有限类与额外的无限类).
The explicit finite-class axiomatization determines the original
equivalence-relation structure, in comparison structures of any size. -/
theorem finite_class_scott_sentence_characterizes {M : Type} [Language.graph.Structure M] :
    finiteClassScottSentence.Realize (default : Fin 0 → M) ↔
      Nonempty (FiniteClassVertices ≃[Language.graph] M) := by
  classical
  constructor
  · intro model
    obtain ⟨isEquivalence, representatives, everyFinite⟩ :=
      realizes_finite_class_scott_sentence_iff.mp model
    choose center centerSize unique using representatives
    let listClass (j : ℕ) := Classical.choice (centerSize j)
    let image (x : FiniteClassVertices) : M := (listClass x.1 x.2).val
    have member (x : FiniteClassVertices) : ClassRel (center x.1) (image x) :=
      (listClass x.1 x.2).property
    have reflects (x y : FiniteClassVertices) : ClassRel (image x) (image y) ↔ x.1 = y.1 := by
      constructor
      · intro near
        have centerNear := isEquivalence.trans (member x)
          (isEquivalence.trans near (isEquivalence.symm (member y)))
        have cards := Nat.card_congr ((listClass x.1).trans
          ((equiv_between_related_fibers isEquivalence centerNear).trans (listClass y.1).symm))
        have equalSizes : x.1 + 1 = y.1 + 1 := by simpa only [Nat.card_fin] using cards
        exact Nat.succ.inj equalSizes
      · intro labels
        have atY : ClassRel (center x.1) (image y) := labels.symm ▸ member y
        exact isEquivalence.trans (isEquivalence.symm (member x)) atY
    have inj : Function.Injective image := by
      rintro ⟨i, x⟩ ⟨j, y⟩ same
      have tag := (reflects ⟨i, x⟩ ⟨j, y⟩).mp (same ▸ isEquivalence.refl _)
      change i = j at tag
      subst j
      exact congrArg (Sigma.mk i) ((listClass i).injective (Subtype.ext same))
    have surj : Function.Surjective image := by
      intro x
      obtain ⟨j, size⟩ := everyFinite x
      have related := unique j x size
      obtain ⟨i, found⟩ := (listClass j).surjective ⟨x, related⟩
      exact ⟨⟨j, i⟩, congrArg Subtype.val found⟩
    refine ⟨⟨_root_.Equiv.ofBijective image ⟨inj, surj⟩, ?_, ?_⟩⟩
    · intro _ op _
      exact Empty.elim op
    · intro n r xs
      cases r
      change Structure.RelMap adj (image ∘ xs) ↔ (xs 0).1 = (xs 1).1
      have tuple : image ∘ xs = ![image (xs 0), image (xs 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [tuple]
      exact reflects (xs 0) (xs 1)
  · rintro ⟨equiv⟩
    have model := (realizes_equiv equiv finiteClassScottSentence
      (default : Fin 0 → FiniteClassVertices)).mp finite_class_example_realizes_its_sentence
    rwa [Unique.eq_default (equiv ∘ (default : Fin 0 → FiniteClassVertices))] at model

end MathLibrary.ModelTheory
