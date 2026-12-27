import MathLibrary.ModelTheory.FiniteRealization
import Mathlib.ModelTheory.Order
import Mathlib.Data.Int.LeastGreatest

/-!
# Integer cuts and nonstandard natural-number orders

In the order language, strict order is the formula defining the strict part of
the unique order relation. Named constants designate elements of the old model.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language CategoryTheory

namespace MathLibrary.ModelTheory

universe u v

private local instance namedOrderIsOrdered (M : Type u) : Language.order[[M]].IsOrdered :=
  ⟨Sum.inl leSymb⟩

private local instance namedOrderOrderedStructure {M : Type u} {N : Type v}
    [LE N] [Language.order.Structure N] [Language.order.OrderedStructure N]
    [Language.order[[M]].Structure N] [(Language.order.lhomWithConstants M).IsExpansionOn N] :
    Language.order[[M]].OrderedStructure N := by
  constructor
  intro x
  change Structure.RelMap ((Language.order.lhomWithConstants M).onRelation leSymb) x ↔ _
  rw [(Language.order.lhomWithConstants M).map_onRelation]
  exact relMap_leSymb (L := Language.order) x

private local instance integerStructure : Language.order.Structure ℤ := orderStructure ℤ
private local instance integerOrderedStructure : Language.order.OrderedStructure ℤ :=
  ⟨fun _ => Iff.rfl⟩

private local instance naturalStructure : Language.order.Structure ℕ := orderStructure ℕ
private local instance naturalOrderedStructure : Language.order.OrderedStructure ℕ :=
  ⟨fun _ => Iff.rfl⟩

private def aboveName {M : Type u} (a : M) : Language.order[[M]].BoundedFormula Empty 1 :=
  (Language.order.con a).term.lt (Term.var (Sum.inr 0))

private def belowName {M : Type u} (b : M) : Language.order[[M]].BoundedFormula Empty 1 :=
  (Term.var (Sum.inr 0)).lt (Language.order.con b).term

private theorem realize_aboveName {M : Type u} {N : Type v}
    [Preorder N] [Language.order.Structure N] [Language.order.OrderedStructure N]
    [Language.order[[M]].Structure N] [(Language.order.lhomWithConstants M).IsExpansionOn N]
    (a : M) (x : N) :
    (aboveName a).Realize default (fun _ => x) ↔
      constantMap (L := Language.order[[M]]) (M := N) (Language.order.con a) < x := by
  simp [aboveName, Term.realize_lt]

private theorem realize_belowName {M : Type u} {N : Type v}
    [Preorder N] [Language.order.Structure N] [Language.order.OrderedStructure N]
    [Language.order[[M]].Structure N] [(Language.order.lhomWithConstants M).IsExpansionOn N]
    (b : M) (x : N) :
    (belowName b).Realize default (fun _ => x) ↔
      x < constantMap (L := Language.order[[M]]) (M := N) (Language.order.con b) := by
  simp [belowName, Term.realize_lt]

private def cutClause {A B : Set ℤ} : A ⊕ B → Language.order[[ℤ]].BoundedFormula Empty 1
  | .inl a => aboveName a.val
  | .inr b => belowName b.val

/-- The one-variable type requesting all strict lower and upper bounds in the two sets. -/
def integerCut (A B : Set ℤ) : Set (Language.order[[ℤ]].BoundedFormula Empty 1) :=
  Set.range (cutClause (A := A) (B := B))

private theorem integer_between_sets {A B : Set ℤ}
    (gap : ∀ a ∈ A, ∀ b ∈ B, a + 1 < b)
    (upper : BddAbove A) (lower : BddBelow B) :
    ∃ x : ℤ, (∀ a ∈ A, a < x) ∧ (∀ b ∈ B, x < b) := by
  by_cases hA : A.Nonempty
  · obtain ⟨maximum, belongs, dominates⟩ := Int.exists_greatest_of_bdd upper hA
    exact ⟨maximum + 1, fun a ha => by linarith [dominates a ha], gap maximum belongs⟩
  · obtain ⟨b, bound⟩ := lower
    refine ⟨b - 1, fun a ha => (hA ⟨a, ha⟩).elim, ?_⟩
    intro x hx
    have : b ≤ x := bound hx
    omega

/-- Each pair of opposing bounds must leave an integer strictly between them. -/
theorem integerCut_finitelyRealizable_iff (A B : Set ℤ) :
    FinitelyRealizable ℤ (integerCut A B) ↔ ∀ a ∈ A, ∀ b ∈ B, a + 1 < b := by
  classical
  constructor
  · intro finite a ha b hb
    let lo : integerCut A B := ⟨aboveName a, ⟨Sum.inl ⟨a, ha⟩, rfl⟩⟩
    let hi : integerCut A B := ⟨belowName b, ⟨Sum.inr ⟨b, hb⟩, rfl⟩⟩
    obtain ⟨x, hx⟩ := finite {lo, hi}
    have loholds := (realize_aboveName a x).mp (hx lo (by simp))
    have hiholds := (realize_belowName b x).mp (hx hi (by simp))
    change a < x at loholds
    change x < b at hiholds
    omega
  · intro gap Γ
    choose chooseBound hbound using fun φ : Γ => φ.val.property
    let chosen := Set.range chooseBound
    let lows : Set ℤ := Subtype.val '' (Sum.inl ⁻¹' chosen : Set A)
    let highs : Set ℤ := Subtype.val '' (Sum.inr ⁻¹' chosen : Set B)
    have finiteChosen : chosen.Finite := Set.finite_range chooseBound
    have finiteLows : lows.Finite := (finiteChosen.preimage Sum.inl_injective.injOn).image _
    have finiteHighs : highs.Finite := (finiteChosen.preimage Sum.inr_injective.injOn).image _
    have lows_subset : lows ⊆ A := by
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have highs_subset : highs ⊆ B := by
      rintro _ ⟨b, _, rfl⟩
      exact b.property
    obtain ⟨x, xLower, xUpper⟩ := integer_between_sets
      (fun a ha b hb => gap a (lows_subset ha) b (highs_subset hb))
      finiteLows.bddAbove finiteHighs.bddBelow
    refine ⟨x, fun φ hφ => ?_⟩
    let i : Γ := ⟨φ, hφ⟩
    have same : cutClause (chooseBound i) = φ.val := hbound i
    rw [← same]
    cases selected : chooseBound i with
    | inl a =>
      exact (realize_aboveName a.val x).mpr (xLower a.val ⟨a, ⟨i, selected⟩, rfl⟩)
    | inr b =>
      exact (realize_belowName b.val x).mpr (xUpper b.val ⟨b, ⟨i, selected⟩, rfl⟩)

/-- Math Workspace anchor: h-7412ad5f4f82dec9 (Integer cuts in an extension).
An elementary extension of the pure integer order realizes exactly the cuts
whose opposing bounds leave an integer between them. -/
theorem integerCut_realizable_in_elementaryExtension_iff (A B : Set ℤ) :
    (∃ (N : Bundled (Language.order.Structure : Type → Type))
      (e : ℤ ↪ₑ[Language.order] N) (order : LinearOrder N) (x : N),
      letI := order
      Language.order.OrderedStructure N ∧
        (∀ a ∈ A, e a < x) ∧ (∀ b ∈ B, x < e b)) ↔
      ∀ a ∈ A, ∀ b ∈ B, a + 1 < b := by
  classical
  rw [← integerCut_finitelyRealizable_iff]
  constructor
  · rintro ⟨N, e, order, x, agrees, lowers, uppers⟩
    letI := order
    letI := agrees
    letI : (constantsOn ℤ).Structure N := constantsOn.structure e
    apply finitelyRealizable_of_realization_along e (b := x)
    rintro φ ⟨(a | b), rfl⟩
    · exact (realize_aboveName a.val x).mpr (lowers a.val a.property)
    · exact (realize_belowName b.val x).mpr (uppers b.val b.property)
  · intro finite
    obtain ⟨N, namedEmbedding, x, realizes, oldNames, elementaryReduct⟩ :=
      (finitelyRealizable_named_iff_exists ℤ (integerCut A B)).mp finite
    let i := Language.order.lhomWithConstants ℤ
    letI : Language.order.Structure N := i.reduct N
    letI : i.IsExpansionOn N := LHom.isExpansionOn_reduct i N
    obtain ⟨e, e_eq⟩ := elementaryReduct
    haveI : N ⊨ Language.order.linearOrderTheory :=
      (e.theory_model_iff Language.order.linearOrderTheory).mp inferInstance
    letI order := Language.order.linearOrderOfModels N
    have agrees : Language.order.OrderedStructure N := by
      change @Language.OrderedStructure Language.order N _ (Language.order.leOfStructure N) _
      infer_instance
    have lower : ∀ a ∈ A, e a < x := by
      intro a belongs
      rw [e_eq, oldNames]
      exact (realize_aboveName a x).mp (realizes (aboveName a) ⟨Sum.inl ⟨a, belongs⟩, rfl⟩)
    have upper : ∀ b ∈ B, x < e b := by
      intro b belongs
      rw [e_eq, oldNames]
      exact (realize_belowName b x).mp (realizes (belowName b) ⟨Sum.inr ⟨b, belongs⟩, rfl⟩)
    exact ⟨Bundled.of N, e, order, x, agrees, lower, upper⟩

/-- Math Workspace anchor: h-7412ad5f4f82dec9 (Integer cuts in the old order).
A common old witness exists precisely when the gap condition and both one-sided
boundedness conditions hold. An empty side imposes neither a gap nor a bound. -/
theorem integerCut_realizable_iff (A B : Set ℤ) :
    (∃ x : ℤ, RealizesUnaryFamily (integerCut A B) x) ↔
      (∀ a ∈ A, ∀ b ∈ B, a + 1 < b) ∧ BddAbove A ∧ BddBelow B := by
  constructor
  · rintro ⟨x, realizes⟩
    have allLower (a : ℤ) (ha : a ∈ A) : a < x :=
      (realize_aboveName a x).mp (realizes (aboveName a) ⟨Sum.inl ⟨a, ha⟩, rfl⟩)
    have allUpper (b : ℤ) (hb : b ∈ B) : x < b :=
      (realize_belowName b x).mp (realizes (belowName b) ⟨Sum.inr ⟨b, hb⟩, rfl⟩)
    refine ⟨fun a ha b hb => ?_, ⟨x, fun a ha => (allLower a ha).le⟩,
      ⟨x, fun b hb => (allUpper b hb).le⟩⟩
    have ha' := allLower a ha
    have hb' := allUpper b hb
    omega
  · rintro ⟨gap, upper, lower⟩
    obtain ⟨x, xLower, xUpper⟩ := integer_between_sets gap upper lower
    refine ⟨x, ?_⟩
    rintro φ ⟨(a | b), rfl⟩
    · exact (realize_aboveName a.val x).mpr (xLower a.val a.property)
    · exact (realize_belowName b.val x).mpr (xUpper b.val b.property)

/-- The condition that a point realizes all old natural-number lower bounds. -/
def naturalUpperType : Set (Language.order[[ℕ]].BoundedFormula Empty 1) :=
  Set.range aboveName

private theorem naturalUpperType_finitelyRealizable : FinitelyRealizable ℕ naturalUpperType := by
  classical
  intro Γ
  choose n hn using fun φ : Γ => φ.val.property
  let x := Finset.univ.sup n + 1
  refine ⟨x, fun φ belongs => ?_⟩
  let i : Γ := ⟨φ, belongs⟩
  have chosen : aboveName (n i) = φ.val := hn i
  rw [← chosen]
  apply (realize_aboveName (n i) x).mpr
  exact Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))

/-- Every finite set of old bounds has a natural witness, while the whole type
has none in the original order. -/
theorem naturalUpperType_finite_not_realizable :
    FinitelyRealizable ℕ naturalUpperType ∧ ¬ ∃ x : ℕ, RealizesUnaryFamily naturalUpperType x := by
  refine ⟨naturalUpperType_finitelyRealizable, ?_⟩
  rintro ⟨x, realizes⟩
  have impossible := (realize_aboveName x x).mp (realizes (aboveName x) ⟨x, rfl⟩)
  exact (lt_irrefl x) impossible

private noncomputable def belowOldCovered (n : ℕ) : Language.order.BoundedFormula ℕ 0 :=
  let x : Language.order.Term (ℕ ⊕ Fin 1) := .var (Sum.inr 0)
  ((x.lt (.var (Sum.inl n))).imp
    (BoundedFormula.iSup fun i : Fin n => BoundedFormula.equal x (.var (Sum.inl i.val)))).all

private theorem realize_belowOldCovered {N : Type v} [Preorder N] [Language.order.Structure N]
    [Language.order.OrderedStructure N] (n : ℕ) (values : ℕ → N) :
    (belowOldCovered n).Realize values default ↔
      ∀ y : N, y < values n → ∃ i : Fin n, y = values i.val := by
  simp [belowOldCovered, BoundedFormula.realize_all, BoundedFormula.Realize,
    Term.realize_lt, Fin.snoc_zero]

private def belowPair (j : Fin 2) : Language.order.Term (Empty ⊕ Fin 2) := .var (Sum.inr j)
private def belowTriple (j : Fin 3) : Language.order.Term (Empty ⊕ Fin 3) := .var (Sum.inr j)

private def immediatePredecessorSentence : Language.order.Sentence :=
  let between := (belowTriple 1).lt (belowTriple 2) ⊓ (belowTriple 2).lt (belowTriple 0)
  (((belowPair 1).lt (belowPair 0)).ex.imp
    (((belowPair 1).lt (belowPair 0)) ⊓ between.ex.not).ex).all

private theorem realize_immediatePredecessorSentence {N : Type v} [Preorder N]
    [Language.order.Structure N] [Language.order.OrderedStructure N] :
    N ⊨ immediatePredecessorSentence ↔
      ∀ t : N, (∃ u : N, u < t) → ∃ s : N, s < t ∧ ¬ ∃ z : N, s < z ∧ z < t := by
  simp [immediatePredecessorSentence, belowPair, belowTriple, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_lt, Fin.snoc]

/-- Math Workspace anchor: h-83069b3067798078 (Nonstandard natural-number order).
The natural-number order has a proper elementary end extension. Each new point
is greater than every old point and has a smaller new point. -/
theorem exists_nonstandard_natural_order :
    ∃ (N : Bundled (Language.order.Structure : Type → Type))
      (e : ℕ ↪ₑ[Language.order] N) (order : LinearOrder N) (b : N),
      letI := order
      Language.order.OrderedStructure N ∧
        (∀ n, e n < b) ∧
        (∀ (n : ℕ) (y : N), y < e n → y ∈ Set.range e) ∧
        (∀ y ∉ (Set.range e : Set N), ∃ z ∉ (Set.range e : Set N), z < y) ∧
        ¬ Nonempty (N ≃o ℕ) := by
  classical
  obtain ⟨N, namedEmbedding, b, hb, oldNames, elementaryReduct⟩ :=
    (finitelyRealizable_named_iff_exists ℕ naturalUpperType).mp
      naturalUpperType_finite_not_realizable.1
  let i := Language.order.lhomWithConstants ℕ
  letI : Language.order.Structure N := i.reduct N
  letI : i.IsExpansionOn N := LHom.isExpansionOn_reduct i N
  obtain ⟨e, e_eq⟩ := elementaryReduct
  haveI : N ⊨ Language.order.linearOrderTheory :=
    (e.theory_model_iff Language.order.linearOrderTheory).mp inferInstance
  letI order := Language.order.linearOrderOfModels N
  have agrees : Language.order.OrderedStructure N := by
    change @Language.OrderedStructure Language.order N _ (Language.order.leOfStructure N) _
    infer_instance
  have above : ∀ n : ℕ, e n < b := by
    intro n
    have hl := (realize_aboveName n b).mp (hb (aboveName n) ⟨n, rfl⟩)
    rw [e_eq, oldNames]
    exact hl
  have initial (n : ℕ) (y : N) (below : y < e n) : y ∈ Set.range e := by
    have old := (realize_belowOldCovered n id).mpr (fun a ha => ⟨⟨a, ha⟩, rfl⟩)
    have lifted := (e.map_boundedFormula (belowOldCovered n) id default).mpr old
    rw [Unique.eq_default (e ∘ (default : Fin 0 → ℕ))] at lifted
    obtain ⟨j, hj⟩ := (realize_belowOldCovered n (e ∘ id)).mp lifted y below
    exact ⟨j.val, hj.symm⟩
  have monotone_e : StrictMono e := HomClass.strictMono e
  have noLeast (y : N) (hy : y ∉ Set.range e) : ∃ z ∉ (Set.range e : Set N), z < y := by
    have oldBelow (n : ℕ) : e n < y := by
      rcases lt_trichotomy (e n) y with below | equal | above
      · exact below
      · exact (hy ⟨n, equal⟩).elim
      · exact (hy (initial n y above)).elim
    have oldPred : ℕ ⊨ immediatePredecessorSentence := realize_immediatePredecessorSentence.mpr
      (fun t ⟨u, hu⟩ => ⟨t-1, by omega, fun ⟨z, hz, ht⟩ => by omega⟩)
    have newPred := realize_immediatePredecessorSentence.mp
      ((e.map_sentence immediatePredecessorSentence).mp oldPred)
    obtain ⟨z, hz, noGap⟩ := newPred y ⟨e 0, oldBelow 0⟩
    refine ⟨z, ?_, hz⟩
    rintro ⟨n, equal⟩
    exact noGap ⟨e (n+1), equal ▸ monotone_e (Nat.lt_succ_self n), oldBelow (n+1)⟩
  have notIso : ¬ Nonempty (N ≃o ℕ) := by
    rintro ⟨iso⟩
    have monotone_composite := iso.strictMono.comp monotone_e
    have id_le := monotone_composite.id_le (iso b)
    exact (not_lt_of_ge id_le) (iso.strictMono (above (iso b)))
  exact ⟨Bundled.of N, e, order, b, agrees, above, initial, noLeast, notIso⟩

end MathLibrary.ModelTheory
