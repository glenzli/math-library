import MathLibrary.ModelTheory.RobinsonCriterion
import Mathlib.ModelTheory.Order

/-!
# Theory completeness and model completeness

Doubling the integer order creates an existential witness between the images
of consecutive integers. A one-point theory with a free unary predicate
has only isomorphisms as embeddings while its predicate can have either truth
value.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private local instance {M : Type w} [LE M] : Language.order.OrderedStructure M :=
  ⟨fun _ => Iff.rfl⟩

/-- The formula with two endpoint parameters asserting an element strictly between them. -/
def openIntervalNonemptyFormula : Language.order.Formula (Fin 2) :=
  let lower : Language.order.Term (Fin 2 ⊕ Fin 1) := .var (.inl 0)
  let upper : Language.order.Term (Fin 2 ⊕ Fin 1) := .var (.inl 1)
  let point : Language.order.Term (Fin 2 ⊕ Fin 1) := .var (.inr 0)
  (lower.lt point ⊓ point.lt upper).ex

theorem realize_openIntervalNonemptyFormula {M : Type w} [Preorder M]
    (a : Fin 2 → M) :
    openIntervalNonemptyFormula.Realize a ↔ ∃ x : M, a 0 < x ∧ x < a 1 := by
  simp [openIntervalNonemptyFormula, Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero]

/-- The integer self-embedding sends each integer to twice itself. -/
def doubledIntegerEmbedding : ℤ ↪[Language.order] ℤ :=
  let f : ℤ ↪o ℤ := OrderEmbedding.ofStrictMono (2 * ·) (fun i j less => by
    change 2 * i < 2 * j
    omega)
  { toEmbedding := f.toEmbedding
    map_fun' := fun {_} op => Empty.elim op
    map_rel' := fun {_} r _ => by
      cases r
      exact f.le_iff_le }

/-- Math Workspace anchor: h-cce9558dfa4f0d77 (两种完备性互不推出).
Consecutive integers acquire an intermediate witness under the doubling map. -/
theorem integer_order_theory_complete_but_not_model_complete :
    (Language.order.completeTheory ℤ).IsComplete ∧
      ¬ ModelComplete (Language.order.completeTheory ℤ) := by
  refine ⟨Language.completeTheory.isComplete _ _, ?_⟩
  intro modelComplete
  let A := Theory.ModelType.of (Language.order.completeTheory ℤ) ℤ
  obtain ⟨j, agrees⟩ := modelComplete A A doubledIntegerEmbedding
  let a : Fin 2 → ℤ := ![0, 1]
  have added : openIntervalNonemptyFormula.Realize (doubledIntegerEmbedding ∘ a) := by
    apply (realize_openIntervalNonemptyFormula _).mpr
    refine ⟨1, ?_, ?_⟩
    · change (0 : ℤ) < 1
      decide
    · change (1 : ℤ) < 2
      decide
  have equality : (j : ℤ → ℤ) = doubledIntegerEmbedding := funext agrees
  have transferred := (j.map_formula openIntervalNonemptyFormula a).mp (equality.symm ▸ added)
  obtain ⟨x, hx, hy⟩ := (realize_openIntervalNonemptyFormula a).mp transferred
  change (0 : ℤ) < x at hx
  change x < (1 : ℤ) at hy
  omega

/-- The sentence saying any two domain elements are equal. Models are nonempty. -/
def onePointSentence (L : Language.{u,v}) : L.Sentence :=
  let first : L.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let second : L.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  (first.bdEqual second).all.all

theorem realizes_onePointSentence (L : Language.{u,v}) {M : Type w} [L.Structure M] :
    M ⊨ onePointSentence L ↔ Subsingleton M := by
  change (∀ x y : M, x = y) ↔ Subsingleton M
  exact ⟨fun eq => ⟨eq⟩, fun h => h.elim⟩

theorem onePoint_theory_model_complete (L : Language.{u,v}) :
    ModelComplete ({onePointSentence L} : L.Theory) := by
  classical
  intro A B f
  have bOne : B ⊨ onePointSentence L :=
    B.is_model.realize_of_mem _ (Set.mem_singleton _)
  have sub := (realizes_onePointSentence L).mp bOne
  have surj : Function.Surjective f :=
    fun b => ⟨Classical.choice (inferInstance : Nonempty A), sub.elim _ b⟩
  let e : A ≃[L] B :=
    { _root_.Equiv.ofBijective f ⟨f.injective, surj⟩ with
      map_fun' := f.map_fun
      map_rel' := f.map_rel }
  exact ⟨e.toElementaryEmbedding, fun _ => rfl⟩

/-- The language with equality and one unary predicate. -/
def onePredicateLanguage : Language :=
  { Functions := fun _ => Empty
    Relations := fun n => PLift (n = 1) }

@[reducible]
private def onePredicateStructure (M : Type) (truth : Prop) : onePredicateLanguage.Structure M :=
  { funMap := fun {_} symbol => Empty.elim symbol
    RelMap := fun {_} _ _ => truth }

private def predicateHasPoint : onePredicateLanguage.Sentence :=
  (Relations.boundedFormula₁ (L := onePredicateLanguage) ⟨rfl⟩ (.var (.inr 0))).ex

/-- Math Workspace anchor: h-cce9558dfa4f0d77 (两种完备性互不推出).
The singleton-domain theory with an unconstrained unary predicate is
model complete and has models giving opposite truth values to one sentence. -/
theorem onePoint_unary_theory_model_complete_but_incomplete :
    ModelComplete ({onePointSentence onePredicateLanguage} : onePredicateLanguage.Theory) ∧
      ¬ ({onePointSentence onePredicateLanguage} : onePredicateLanguage.Theory).IsComplete := by
  refine ⟨onePoint_theory_model_complete _, ?_⟩
  intro complete
  rcases complete.2 predicateHasPoint with trueInAll | falseInAll
  · letI := onePredicateStructure Unit False
    haveI : Unit ⊨ ({onePointSentence onePredicateLanguage} : onePredicateLanguage.Theory) :=
      ⟨fun _ member => by
        obtain rfl := Set.mem_singleton_iff.mp member
        exact (realizes_onePointSentence _).mpr inferInstance⟩
    have falseWitness := trueInAll.realize_sentence Unit
    rw [predicateHasPoint, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at falseWitness
    obtain ⟨_, impossible⟩ := falseWitness
    exact impossible
  · letI := onePredicateStructure Unit True
    haveI : Unit ⊨ ({onePointSentence onePredicateLanguage} : onePredicateLanguage.Theory) :=
      ⟨fun _ member => by
        obtain rfl := Set.mem_singleton_iff.mp member
        exact (realizes_onePointSentence _).mpr inferInstance⟩
    have notAll := (Sentence.realize_not _).mp (falseInAll.realize_sentence Unit)
    apply notAll
    rw [predicateHasPoint, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨(), trivial⟩

end MathLibrary.ModelTheory
