import MathLibrary.ModelTheory.SaturatedOrderCuts
import Mathlib.ModelTheory.Definability

/-!
# Order types in a dense linear order

For a finite tuple, all first-order truth in the pure order language is
determined by the pairwise comparisons. The quantifier step extends the
comparison pattern using an existing point or a finite cut.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w

/-- Assignments have the same order type when their pairwise weak comparisons agree. -/
def SameOrderType {ι : Type u} {M : Type w} [LE M] (a b : ι → M) : Prop :=
  ∀ i j, a i ≤ a j ↔ b i ≤ b j

theorem SameOrderType.symm {ι : Type u} {M : Type w} [LE M] {a b : ι → M}
    (h : SameOrderType a b) : SameOrderType b a :=
  fun i j => (h i j).symm

theorem SameOrderType.comp {ι : Type u} {κ : Type v} {M : Type w} [LE M] {a b : ι → M}
    (h : SameOrderType a b) (f : κ → ι) : SameOrderType (a ∘ f) (b ∘ f) :=
  fun i j => h (f i) (f j)

theorem SameOrderType.eq_iff {ι : Type u} {M : Type w} [LinearOrder M] {a b : ι → M}
    (h : SameOrderType a b) (i j : ι) : a i = a j ↔ b i = b j := by
  simp only [le_antisymm_iff, h i j, h j i]

theorem SameOrderType.lt_iff {ι : Type u} {M : Type w} [LinearOrder M] {a b : ι → M}
    (h : SameOrderType a b) (i j : ι) : a i < a j ↔ b i < b j := by
  simp only [lt_iff_le_not_ge, h i j, h j i]

/-- Any extension of one finite comparison pattern by one element is matched on the other side. -/
theorem SameOrderType.exists_extend {ι : Type u} {M : Type w} [Finite ι]
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    {a b : ι → M} (h : SameOrderType a b) (x : M) :
    ∃ y : M, SameOrderType (Sum.elim a (fun _ : Unit => x)) (Sum.elim b (fun _ : Unit => y)) := by
  classical
  by_cases already : ∃ i, a i = x
  · obtain ⟨i,rfl⟩ := already
    refine ⟨b i, fun j k => ?_⟩
    cases j <;> cases k
    · exact h _ _
    · exact h _ i
    · exact h i _
    · exact h i i
  · letI : Fintype ι := Fintype.ofFinite ι
    let below := (Finset.univ.filter (fun j => a j < x)).image b
    let above := (Finset.univ.filter (fun j => x < a j)).image b
    have separated (s : M) (hs : s ∈ below) (t : M) (ht : t ∈ above) : s < t := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
      exact (h.lt_iff j k).mp ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2)
    obtain ⟨y, higher, lower⟩ := exists_between_finsets below above separated
    have matchedBelow (i : ι) (hi : a i < x) : b i < y :=
      higher (b i) (Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    have matchedAbove (i : ι) (hi : x < a i) : y < b i :=
      lower (b i) (Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    have below_iff (i : ι) : a i ≤ x ↔ b i ≤ y := by
      rcases lt_or_gt_of_ne (fun eq => already ⟨i,eq⟩) with hi | hi
      · exact iff_of_true hi.le (matchedBelow i hi).le
      · exact iff_of_false hi.not_ge (matchedAbove i hi).not_ge
    have above_iff (i : ι) : x ≤ a i ↔ y ≤ b i := by
      rcases lt_or_gt_of_ne (fun eq => already ⟨i,eq⟩) with hi | hi
      · exact iff_of_false hi.not_ge (matchedBelow i hi).not_ge
      · exact iff_of_true hi.le (matchedAbove i hi).le
    refine ⟨y, fun i j => ?_⟩
    cases i <;> cases j
    · exact h _ _
    · exact below_iff _
    · exact above_iff _
    · exact iff_of_true le_rfl le_rfl

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private def variableOfOrderTerm {α : Type u} : Language.order.Term α → α
  | .var i => i
  | .func f _ => (show Empty from f).elim

private theorem realize_variableOfOrderTerm {α : Type u} {M : Type w}
    [LE M] (t : Language.order.Term α) (a : α → M) :
    t.realize a = a (variableOfOrderTerm t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact (show Empty from f).elim

private def separateLastSlot {α : Type u} {n : ℕ} :
    α ⊕ Fin (n+1) → (α ⊕ Fin n) ⊕ Unit :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Fin.snoc (Sum.inl ∘ Sum.inr) (Sum.inr ()))

private theorem compose_separateLastSlot {α : Type u} {M : Type w} {n : ℕ}
    (a : α → M) (xs : Fin n → M) (x : M) :
    (Sum.elim (Sum.elim a xs) (fun _ : Unit => x)) ∘ separateLastSlot =
      Sum.elim a (Fin.snoc xs x) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr j =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [separateLastSlot, Fin.snoc_last]
    · simp [separateLastSlot, Fin.snoc_castSucc]

/-- Appending the last slot preserves the comparison type of two extended assignments. -/
theorem SameOrderType.snoc {α : Type u} {M : Type w} [LE M] {n : ℕ}
    {a b : α → M} {xs ys : Fin n → M} {x y : M}
    (h : SameOrderType (Sum.elim (Sum.elim a xs) (fun _ : Unit => x))
      (Sum.elim (Sum.elim b ys) (fun _ : Unit => y))) :
    SameOrderType (Sum.elim a (Fin.snoc xs x)) (Sum.elim b (Fin.snoc ys y)) := by
  have comparison := h.comp separateLastSlot
  rwa [compose_separateLastSlot, compose_separateLastSlot] at comparison

/-- Math Workspace anchor: h-8e29d2d089f106be (Order-type invariance for all formulas).
Truth of every pure-order formula is invariant under the order type of its finite assignment. -/
theorem realize_bounded_formula_of_same_order_type {α : Type u} [Finite α] {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    {n : ℕ} (φ : Language.order.BoundedFormula α n) {a b : α → M} {xs ys : Fin n → M}
    (compares : SameOrderType (Sum.elim a xs) (Sum.elim b ys)) :
    φ.Realize a xs ↔ φ.Realize b ys := by
  induction φ with
  | falsum => rfl
  | equal s t =>
    simp only [BoundedFormula.Realize, realize_variableOfOrderTerm]
    exact compares.eq_iff _ _
  | rel R ts =>
    cases R
    change ((ts 0).realize (Sum.elim a xs) ≤ (ts 1).realize (Sum.elim a xs)) ↔
      ((ts 0).realize (Sum.elim b ys) ≤ (ts 1).realize (Sum.elim b ys))
    simp only [realize_variableOfOrderTerm]
    exact compares _ _
  | imp p q ihp ihq =>
    simp only [BoundedFormula.Realize, ihp compares, ihq compares]
  | all p ih =>
    change (∀ x, p.Realize a (Fin.snoc xs x)) ↔ ∀ y, p.Realize b (Fin.snoc ys y)
    constructor
    · intro all y
      obtain ⟨x, extension⟩ := compares.symm.exists_extend y
      have snocComparison := extension.symm.comp separateLastSlot
      rw [compose_separateLastSlot, compose_separateLastSlot] at snocComparison
      exact (ih snocComparison).mp (all x)
    · intro all x
      obtain ⟨y, extension⟩ := compares.exists_extend x
      have snocComparison := extension.comp separateLastSlot
      rw [compose_separateLastSlot, compose_separateLastSlot] at snocComparison
      exact (ih snocComparison).mpr (all y)

/-- A definable subset of a fixed finite power is constant on parameter-relative order types. -/
theorem definable_mem_iff_of_same_order_type {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    {P : Set M} (finite : P.Finite) {α : Type u} [Finite α] {s : Set (α → M)}
    (definable : P.Definable Language.order s) {a b : α → M}
    (same : SameOrderType (Sum.elim Subtype.val a : P ⊕ α → M) (Sum.elim Subtype.val b)) :
    a ∈ s ↔ b ∈ s := by
  letI : Finite P := finite
  obtain ⟨φ,rfl⟩ := Set.definable_iff_exists_formula_sum.mp definable
  apply realize_bounded_formula_of_same_order_type φ
  have sameExtra := same.comp (Sum.elim id (Fin.elim0 : Fin 0 → P ⊕ α))
  have identify (f : P ⊕ α → M) :
      f ∘ Sum.elim id (Fin.elim0 : Fin 0 → P ⊕ α) = Sum.elim f default := by
    funext i
    cases i with
    | inl _ => rfl
    | inr i => exact Fin.elim0 i
  simpa only [identify] using sameExtra

end MathLibrary.ModelTheory
