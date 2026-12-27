import Mathlib.ModelTheory.Order
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Set.Infinite

/-!
# Density is neither extension-preserved nor substructure-preserved

The two-point suborder of the rationals loses density. In the other
direction just one new point, immediately above zero, creates a gap.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v

private local instance {M : Type u} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private local instance {M : Type u} [LE M] : Language.order.OrderedStructure M :=
  ⟨fun _ => Iff.rfl⟩

/-- The old rational points have second coordinate zero. The only additional
point is the second copy of zero. -/
def RationalsWithPointAboveZero :=
  {x : ℚ ×ₗ Fin 2 // (ofLex x).2 = 0 ∨ (ofLex x).1 = 0}

instance : LinearOrder RationalsWithPointAboveZero := inferInstanceAs (LinearOrder (Subtype _))

/-- The old rational order embeds into the order with the additional point. -/
def rationalEmbeddingWithNewPoint : ℚ ↪o RationalsWithPointAboveZero :=
  OrderEmbedding.ofStrictMono (fun q => ⟨toLex (q,0), Or.inl rfl⟩) (fun _ _ lt =>
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt))

/-- The points zero and its new upper copy form a gap. -/
theorem rational_extension_adjacent_points :
    ∃ a b : RationalsWithPointAboveZero, a < b ∧ ¬ ∃ c, a < c ∧ c < b := by
  let a : RationalsWithPointAboveZero := ⟨toLex (0,0),Or.inl rfl⟩
  let b : RationalsWithPointAboveZero := ⟨toLex (0,1),Or.inr rfl⟩
  have ab : a < b := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,by decide⟩)
  refine ⟨a,b,ab,?_⟩
  rintro ⟨c,ac,cb⟩
  let coords := ofLex c.val
  change (toLex ((0 : ℚ),(0 : Fin 2)) : ℚ ×ₗ Fin 2) < toLex coords at ac
  change toLex coords < (toLex ((0 : ℚ),(1 : Fin 2)) : ℚ ×ₗ Fin 2) at cb
  rcases Prod.Lex.toLex_lt_toLex.mp ac with low | ⟨coordA,sideA⟩
  · rcases Prod.Lex.toLex_lt_toLex.mp cb with high | ⟨coordB,_⟩
    · exact low.asymm high
    · exact low.ne coordB.symm
  · rcases Prod.Lex.toLex_lt_toLex.mp cb with high | ⟨_,sideB⟩
    · exact high.ne coordA.symm
    · have lowVal : 0 < coords.2.val := sideA
      have highVal : coords.2.val < 1 := sideB
      omega

/-- Restricting the rational order to zero and one leaves a two-point gap. -/
def twoPointOrderIntoRationals : Fin 2 ↪o ℚ :=
  OrderEmbedding.ofStrictMono (fun i => (i.val : ℚ)) (fun _ _ less => Nat.cast_lt.mpr less)

theorem two_point_order_has_gap : ¬ DenselyOrdered (Fin 2) := by
  intro dense
  letI := dense
  obtain ⟨x,low,high⟩ := exists_between (by decide : (0 : Fin 2) < 1)
  have lowVal : 0 < x.val := low
  have highVal : x.val < 1 := high
  omega

private def firstOrderOrderEmbedding {A : Type u} {B : Type v}
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) : A ↪[Language.order] B :=
  { toEmbedding := f.toEmbedding
    map_fun' := fun {_} op => Empty.elim op
    map_rel' := fun {_} r v => by
      cases r
      exact f.le_iff_le }

private theorem existential_sentence_of_order_embedding {A : Type u} {B : Type v}
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) {φ : Language.order.Sentence}
    (ex : φ.IsExistential) (truth : A ⊨ φ) : B ⊨ φ := by
  let e := firstOrderOrderEmbedding f
  have transfer := ex.realize_embedding e (v := default) (xs := default)
  rw [Unique.eq_default (e ∘ (default : Empty → A)), Unique.eq_default (e ∘ (default : Fin 0 → A))]
    at transfer
  exact transfer truth

private theorem universal_sentence_of_order_embedding {A : Type u} {B : Type v}
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) {φ : Language.order.Sentence}
    (all : φ.IsUniversal) (truth : B ⊨ φ) : A ⊨ φ := by
  let e := firstOrderOrderEmbedding f
  have transfer := all.realize_embedding e (v := default) (xs := default)
  rw [Unique.eq_default (e ∘ (default : Empty → A)), Unique.eq_default (e ∘ (default : Fin 0 → A))]
    at transfer
  exact transfer truth

/-- Semantic equivalence over the class of nonempty linear orders. -/
def EquivalentOnLinearOrders (φ ψ : Language.order.Sentence) : Prop :=
  ∀ (M : Type) [LinearOrder M] [Nonempty M], M ⊨ φ ↔ M ⊨ ψ

/-- Math Workspace anchor: h-3e3cdfb10e32a24d (稠密性的两个反例).
The two order embeddings rule out existential and universal equivalents of density. -/
theorem density_not_equivalent_to_existential_or_universal :
    (¬ ∃ φ : Language.order.Sentence, φ.IsExistential ∧ EquivalentOnLinearOrders Language.order.denselyOrderedSentence φ) ∧
      (¬ ∃ φ : Language.order.Sentence, φ.IsUniversal ∧ EquivalentOnLinearOrders Language.order.denselyOrderedSentence φ) := by
  have rationals : ℚ ⊨ Language.order.denselyOrderedSentence := Language.realize_denselyOrdered
  have notPair : ¬ (Fin 2) ⊨ Language.order.denselyOrderedSentence :=
    fun h => two_point_order_has_gap (Language.realize_denselyOrdered_iff.mp h)
  letI : Nonempty RationalsWithPointAboveZero := ⟨rationalEmbeddingWithNewPoint 0⟩
  have notExtended : ¬ RationalsWithPointAboveZero ⊨ Language.order.denselyOrderedSentence := by
    intro dense
    letI := Language.realize_denselyOrdered_iff.mp dense
    obtain ⟨a,b,less,absent⟩ := rational_extension_adjacent_points
    exact absent (exists_between less)
  constructor
  · rintro ⟨φ,ex,agrees⟩
    exact notExtended ((agrees _).mpr
      (existential_sentence_of_order_embedding rationalEmbeddingWithNewPoint ex ((agrees ℚ).mp rationals)))
  · rintro ⟨φ,all,agrees⟩
    exact notPair ((agrees _).mpr
      (universal_sentence_of_order_embedding twoPointOrderIntoRationals all ((agrees ℚ).mp rationals)))

private def strictOrder {n : ℕ} (x y : Language.order.Term (Empty ⊕ Fin n)) :
    Language.order.BoundedFormula Empty n :=
  (y.le x).not

/-- The matrix for the universal-universal-existential density sentence. -/
def densityPrenexMatrix : Language.order.BoundedFormula Empty 3 :=
  let x : Language.order.Term (Empty ⊕ Fin 3) := .var (Sum.inr 0)
  let y : Language.order.Term (Empty ⊕ Fin 3) := .var (Sum.inr 1)
  let z : Language.order.Term (Empty ⊕ Fin 3) := .var (Sum.inr 2)
  (strictOrder x y).not ⊔ ((strictOrder x z) ⊓ (strictOrder z y))

theorem densityPrenexMatrix_isQF : densityPrenexMatrix.IsQF :=
  ((BoundedFormula.IsAtomic.rel _ _).isQF.not.not).sup
    (((BoundedFormula.IsAtomic.rel _ _).isQF.not).inf ((BoundedFormula.IsAtomic.rel _ _).isQF.not))

/-- The three quantifiers in this displayed density formula are universal, universal, existential. -/
def densityForallForallExists : Language.order.Sentence :=
  densityPrenexMatrix.ex.all.all

/-- Math Workspace anchor: h-3e3cdfb10e32a24d (稠密性的两个反例).
The displayed prenex formula is equivalent to order density. -/
theorem density_prenex_iff {M : Type u} [LinearOrder M] :
    M ⊨ densityForallForallExists ↔ DenselyOrdered M := by
  have actual :
      M ⊨ densityForallForallExists ↔ ∀ x y : M, ∃ z : M, (¬ x < y) ∨ x < z ∧ z < y := by
    simp only [densityForallForallExists, densityPrenexMatrix, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, strictOrder, BoundedFormula.realize_not, Term.realize_le,
      Term.realize_var, Sum.elim_inr, not_le, Fin.snoc]
    rfl
  rw [actual]
  constructor
  · intro all
    exact ⟨fun x y less => by
      obtain ⟨z, no | both⟩ := all x y
      · exact (no less).elim
      · exact ⟨z,both⟩⟩
  · intro dense
    letI := dense
    intro x y
    by_cases xy : x < y
    · obtain ⟨z,xz,zy⟩ := exists_between xy
      exact ⟨z,Or.inr ⟨xz,zy⟩⟩
    · exact ⟨x,Or.inl xy⟩

end MathLibrary.ModelTheory
