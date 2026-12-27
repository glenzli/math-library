import MathLibrary.ModelTheory.ModelCompanionUniqueness
import MathLibrary.ModelTheory.DenseOrderTypes
import MathLibrary.ModelTheory.CompletenessCounterexamples
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# The model companion of linear orders

A rational fiber over each old point makes a linear order dense and removes
endpoints. An embedding between dense orders without endpoints is elementary
by matching the finite order type of each proposed quantifier witness.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

private theorem matching_order_witness {A : Type u} {B : Type v} {ι : Type w}
    [LinearOrder A] [DenselyOrdered A] [NoBotOrder A] [NoTopOrder A] [Nonempty A]
    [LinearOrder B] [Fintype ι] (f : A ↪o B) (a : ι → A) (b : B) :
    ∃ x : A, SameOrderType (Sum.elim (f ∘ a) (fun _ : Unit => b))
      (Sum.elim (f ∘ a) (fun _ : Unit => f x)) := by
  classical
  by_cases existing : ∃ i, f (a i) = b
  · obtain ⟨i, same⟩ := existing
    exact ⟨a i, by rw [same]; intro _ _; rfl⟩
  let low := (Finset.univ.filter (fun i => f (a i) < b)).image a
  let high := (Finset.univ.filter (fun i => b < f (a i))).image a
  have cross (x : A) (xLow : x ∈ low) (y : A) (yHigh : y ∈ high) : x < y := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp xLow
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp yHigh
    exact f.lt_iff_lt.mp ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2)
  obtain ⟨x, above, below⟩ := exists_between_finsets low high cross
  have cmp (i : ι) : (f (a i) ≤ b ↔ f (a i) ≤ f x) ∧ (b ≤ f (a i) ↔ f x ≤ f (a i)) := by
    rcases lt_or_gt_of_ne (fun h => existing ⟨i,h⟩) with less | greater
    · have mem : a i ∈ low :=
        Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, less⟩)
      have moved := f.lt_iff_lt.mpr (above _ mem)
      exact ⟨iff_of_true less.le moved.le, iff_of_false less.not_ge moved.not_ge⟩
    · have mem : a i ∈ high :=
        Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, greater⟩)
      have moved := f.lt_iff_lt.mpr (below _ mem)
      exact ⟨iff_of_false greater.not_ge moved.not_ge, iff_of_true greater.le moved.le⟩
  refine ⟨x, ?_⟩
  intro l r
  cases l with
  | inl i =>
    cases r with
    | inl j => rfl
    | inr point => exact (cmp i).1
  | inr point =>
    cases r with
    | inl i => exact (cmp i).2
    | inr other => exact iff_of_true le_rfl le_rfl

private theorem order_structure_eq_canonical {M : Type u} [LE M]
    [source : Language.order.Structure M] [Language.order.OrderedStructure M] :
    Language.orderStructure M = source := by
  apply Language.Structure.ext
  · funext n symbol _
    exact Empty.elim symbol
  · funext n symbol xs
    cases symbol
    exact propext (Language.OrderedStructure.relMap_leSymb xs).symm

/-- A first-order embedding of dense linear orders without endpoints is elementary. -/
noncomputable def dense_order_embedding_is_elementary
    {A : Type u} {B : Type v} [Language.order.Structure A] [structureB : Language.order.Structure B]
    [A ⊨ Language.order.dlo] [B ⊨ Language.order.dlo] [Nonempty A] [Nonempty B]
    (e : A ↪[Language.order] B) : A ↪ₑ[Language.order] B := by
  classical
  letI := Language.order.linearOrderOfModels A
  letI := Language.order.linearOrderOfModels B
  letI := Language.order.denselyOrdered_of_dlo A
  letI := Language.order.denselyOrdered_of_dlo B
  letI := Language.order.noBotOrder_of_dlo A
  letI := Language.order.noBotOrder_of_dlo B
  letI := Language.order.noTopOrder_of_dlo A
  letI := Language.order.noTopOrder_of_dlo B
  let f : A ↪o B := OrderEmbedding.ofStrictMono e (Language.HomClass.strictMono e)
  apply e.toElementaryEmbedding
  intro n p xs witness holds
  let a : Empty ⊕ Fin n → A := Sum.elim default xs
  obtain ⟨x, same⟩ := matching_order_witness f a witness
  have parameters : Sum.elim (default : Empty → B) (e ∘ xs) = f ∘ a := by
    funext i
    cases i with
    | inl i => exact i.elim
    | inr i => rfl
  have assignments :
      SameOrderType (Sum.elim (default : Empty → B) (Fin.snoc (e ∘ xs) witness))
        (Sum.elim default (Fin.snoc (e ∘ xs) (e x))) := by
    apply SameOrderType.snoc
    rw [parameters]
    exact same
  have canonicalAgrees : Language.orderStructure B = structureB := order_structure_eq_canonical
  have hasCanonicalStructure :
      @BoundedFormula.Realize Language.order B (Language.orderStructure B) Empty (n + 1)
        p default (Fin.snoc (e ∘ xs) witness) := by
    rw [canonicalAgrees]
    exact holds
  have changed := (realize_bounded_formula_of_same_order_type p assignments).mp hasCanonicalStructure
  change @BoundedFormula.Realize Language.order B (Language.orderStructure B) Empty (n + 1)
    p default (Fin.snoc (e ∘ xs) (e x)) at changed
  rw [canonicalAgrees] at changed
  exact ⟨x, changed⟩

theorem dense_linear_order_theory_model_complete : ModelComplete Language.order.dlo :=
  fun _ _ e => ⟨dense_order_embedding_is_elementary e, fun _ => rfl⟩

section RationalFibers

private local instance {M : Type u} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private local instance {M : Type u} [LE M] : Language.order.OrderedStructure M :=
  ⟨fun _ => Iff.rfl⟩

/-- Each old point sits at zero in a fiber indexed by that point. -/
def orderEmbeddingIntoRationalFibers (A : Type u) [LinearOrder A] : A ↪o A ×ₗ ℚ :=
  OrderEmbedding.ofStrictMono (fun a => toLex (a, 0))
    (fun _ _ less => Prod.Lex.toLex_lt_toLex.mpr (Or.inl less))

private theorem dense_rational_fibers (A : Type u) [LinearOrder A] : DenselyOrdered (A ×ₗ ℚ) := by
  constructor
  intro p q less
  let a := ofLex p
  let b := ofLex q
  change toLex a < toLex b at less
  rcases Prod.Lex.toLex_lt_toLex.mp less with cross | ⟨same, within⟩
  · obtain ⟨r, hr⟩ := exists_gt a.2
    exact ⟨toLex (a.1, r), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hr⟩),
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl cross)⟩
  · obtain ⟨r, lower, upper⟩ := exists_between within
    exact ⟨toLex (a.1, r), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, lower⟩),
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨same, upper⟩)⟩

private theorem no_top_rational_fibers (A : Type u) [LinearOrder A] : NoTopOrder (A ×ₗ ℚ) := by
  constructor
  intro p
  let a := ofLex p
  obtain ⟨r, hr⟩ := exists_gt a.2
  have less : p < (toLex (a.1, r) : A ×ₗ ℚ) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hr⟩)
  exact ⟨toLex (a.1, r), less.not_ge⟩

private theorem no_bot_rational_fibers (A : Type u) [LinearOrder A] : NoBotOrder (A ×ₗ ℚ) := by
  constructor
  intro p
  let a := ofLex p
  obtain ⟨r, hr⟩ := exists_lt a.2
  have less : (toLex (a.1, r) : A ×ₗ ℚ) < p :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hr⟩)
  exact ⟨toLex (a.1, r), less.not_ge⟩

theorem rational_fibers_model_dlo (A : Type u) [LinearOrder A] :
    (A ×ₗ ℚ) ⊨ Language.order.dlo := by
  letI := dense_rational_fibers A
  letI := no_top_rational_fibers A
  letI := no_bot_rational_fibers A
  infer_instance

/-- Math Workspace anchor: h-59ee4b662f257d16 (线序的模型伴侣). -/
theorem dense_linear_orders_model_companion :
    ModelCompanion Language.order.linearOrderTheory Language.order.dlo := by
  refine ⟨dense_linear_order_theory_model_complete, ?_, ?_⟩
  · intro A
    classical
    letI := Language.order.linearOrderOfModels A
    letI : (A ×ₗ ℚ) ⊨ Language.order.dlo := rational_fibers_model_dlo A
    letI : Nonempty (A ×ₗ ℚ) := ⟨toLex (Classical.choice (inferInstance : Nonempty A), 0)⟩
    let B := Theory.ModelType.of Language.order.dlo (A ×ₗ ℚ)
    exact ⟨B, ⟨StrongHomClass.toEmbedding (orderEmbeddingIntoRationalFibers A)⟩⟩
  · intro A
    exact ⟨Theory.ModelType.of Language.order.linearOrderTheory (A : Type), ⟨Embedding.refl _ _⟩⟩

/-- Existential truth with a finite tuple of old parameters is reflected by every
linear-order extension. -/
def ExistentiallyClosedLinearOrder (A : Type u) [LinearOrder A] : Prop :=
  ∀ (B : Type u) [LinearOrder B] (e : A ↪o B) {n : ℕ}
    (φ : Language.order.Formula (Fin n)), φ.IsExistential →
      ∀ (a : Fin n → A), φ.Realize (e ∘ a) → φ.Realize a

private def endpointWitness (above : Bool) : Language.order.Formula (Fin 1) :=
  let param : Language.order.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
  let point : Language.order.Term (Fin 1 ⊕ Fin 1) := .var (.inr 0)
  (if above then param.lt point else point.lt param).ex

private theorem order_lt_isQF {α : Type u} {n : ℕ}
    (x y : Language.order.Term (α ⊕ Fin n)) : (x.lt y).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF.not

private theorem endpointWitness_isExistential (above : Bool) : (endpointWitness above).IsExistential := by
  cases above <;> exact (order_lt_isQF _ _).isExistential.ex

private theorem realize_upper_witness {M : Type u} [LinearOrder M] (a : Fin 1 → M) :
    (endpointWitness true).Realize a ↔ ∃ x : M, a 0 < x := by
  simp [endpointWitness, Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero]

private theorem realize_lower_witness {M : Type u} [LinearOrder M] (a : Fin 1 → M) :
    (endpointWitness false).Realize a ↔ ∃ x : M, x < a 0 := by
  simp [endpointWitness, Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero]

/-- Math Workspace anchor: h-59ee4b662f257d16 (线序的模型伴侣). -/
theorem existentially_closed_linear_order_iff (A : Type u) [LinearOrder A] [Nonempty A] :
    ExistentiallyClosedLinearOrder A ↔ DenselyOrdered A ∧ NoBotOrder A ∧ NoTopOrder A := by
  constructor
  · intro reflects
    let B := A ×ₗ ℚ
    let f := orderEmbeddingIntoRationalFibers A
    letI := dense_rational_fibers A
    letI := no_top_rational_fibers A
    letI := no_bot_rational_fibers A
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro x y less
      let a : Fin 2 → A := ![x, y]
      have intervalExists : openIntervalNonemptyFormula.IsExistential :=
        ((order_lt_isQF _ _).inf (order_lt_isQF _ _)).isExistential.ex
      have ext : openIntervalNonemptyFormula.Realize (f ∘ a) :=
        (realize_openIntervalNonemptyFormula _).mpr (exists_between (f.lt_iff_lt.mpr less))
      exact (realize_openIntervalNonemptyFormula a).mp
        (reflects B f openIntervalNonemptyFormula intervalExists a ext)
    · intro x
      let a : Fin 1 → A := fun _ => x
      have ext := (realize_lower_witness (f ∘ a)).mpr (exists_lt (f x))
      obtain ⟨y, low⟩ := (realize_lower_witness a).mp
        (reflects B f (endpointWitness false) (endpointWitness_isExistential false) a ext)
      exact ⟨y, low.not_ge⟩
    · intro x
      let a : Fin 1 → A := fun _ => x
      have ext := (realize_upper_witness (f ∘ a)).mpr (exists_gt (f x))
      obtain ⟨y, high⟩ := (realize_upper_witness a).mp
        (reflects B f (endpointWitness true) (endpointWitness_isExistential true) a ext)
      exact ⟨y, high.not_ge⟩
  · rintro ⟨dense, noBot, noTop⟩ B _ e n φ ex a truth
    letI : DenselyOrdered A := dense
    letI : NoBotOrder A := noBot
    letI : NoTopOrder A := noTop
    letI : (B ×ₗ ℚ) ⊨ Language.order.dlo := rational_fibers_model_dlo B
    letI : Nonempty (B ×ₗ ℚ) := ⟨toLex (e (Classical.choice (inferInstance : Nonempty A)), 0)⟩
    let f : B ↪[Language.order] B ×ₗ ℚ :=
      StrongHomClass.toEmbedding (orderEmbeddingIntoRationalFibers B)
    let e' : A ↪[Language.order] B := StrongHomClass.toEmbedding e
    let elementary := dense_order_embedding_is_elementary (f.comp e')
    have transfer := ex.realize_embedding f (v := e ∘ a) (xs := default)
    rw [Unique.eq_default (f ∘ (default : Fin 0 → B))] at transfer
    exact (elementary.map_formula φ a).mp (transfer truth)

/-- Math Workspace anchor: h-edb95dc83eb9b8d6 (两类词典序中间点).
The two selected intermediate points exhibit the two cases of the lexicographic order. -/
theorem rational_fiber_exercise_witnesses :
    (toLex ((0 : Fin 3), (5 : ℚ)) < toLex ((0 : Fin 3), (6 : ℚ)) ∧
      toLex ((0 : Fin 3), (6 : ℚ)) < toLex ((1 : Fin 3), (-7 : ℚ))) ∧
    (toLex ((2 : Fin 3), (1 : ℚ)) < toLex ((2 : Fin 3), (3 / 2 : ℚ)) ∧
      toLex ((2 : Fin 3), (3 / 2 : ℚ)) < toLex ((2 : Fin 3), (2 : ℚ))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by norm_num⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide))
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by norm_num⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by norm_num⟩)

/-- Math Workspace anchor: h-9ebba67c6097bc19 (整数间隙的存在见证). -/
theorem integer_rational_fiber_embedding_creates_interval_witness :
    ¬ openIntervalNonemptyFormula.Realize (![0, 1] : Fin 2 → ℤ) ∧
      openIntervalNonemptyFormula.Realize (orderEmbeddingIntoRationalFibers ℤ ∘ ![0, 1]) := by
  constructor
  · intro truth
    obtain ⟨x, hx, hy⟩ := (realize_openIntervalNonemptyFormula _).mp truth
    change (0 : ℤ) < x at hx
    change x < (1 : ℤ) at hy
    omega
  · apply (realize_openIntervalNonemptyFormula _).mpr
    have lower : toLex ((0 : ℤ), (0 : ℚ)) < toLex ((0 : ℤ), (1 : ℚ)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by decide⟩)
    have upper : toLex ((0 : ℤ), (1 : ℚ)) < toLex ((1 : ℤ), (0 : ℚ)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide))
    exact ⟨toLex (0, 1), lower, upper⟩

/-- Math Workspace anchor: h-9ebba67c6097bc19 (整数间隙的存在见证). -/
theorem linear_order_theory_not_model_complete : ¬ ModelComplete Language.order.linearOrderTheory := by
  intro complete
  let A := Theory.ModelType.of Language.order.linearOrderTheory ℤ
  let B := Theory.ModelType.of Language.order.linearOrderTheory (ℤ ×ₗ ℚ)
  let e : A ↪[Language.order] B := StrongHomClass.toEmbedding (orderEmbeddingIntoRationalFibers ℤ)
  obtain ⟨j, agrees⟩ := complete A B e
  have h : (j : ℤ → ℤ ×ₗ ℚ) = e := funext agrees
  let a : Fin 2 → ℤ := ![0, 1]
  have truth : openIntervalNonemptyFormula.Realize (j ∘ a) := by
    rw [h]
    exact integer_rational_fiber_embedding_creates_interval_witness.2
  exact integer_rational_fiber_embedding_creates_interval_witness.1
    ((j.map_formula openIntervalNonemptyFormula a).mp truth)

end RationalFibers

end MathLibrary.ModelTheory
