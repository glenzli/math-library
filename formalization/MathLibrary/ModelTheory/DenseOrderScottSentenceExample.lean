import MathLibrary.ModelTheory.ScottSentenceConstruction
import MathLibrary.ModelTheory.SaturatedOrderCuts
import Mathlib.Analysis.Real.Cardinality

/-!
# The rational Scott sentence also has a real model

A finite order type in a dense order without endpoints admits every one-point
extension consistent with its cuts. Rank zero therefore suffices both in the
rationals and when comparing rationals with reals.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Ordinal

namespace MathLibrary.ModelTheory

universe u

private local instance (M : Type) [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private local instance : Countable Language.order.Symbols := by
  let inject (s : Language.order.Symbols) : Unit := ()
  have unique (a b : Language.order.Symbols) : a = b := by
    rcases a with ⟨n,f⟩ | ⟨n,r⟩
    · exact Empty.elim f
    rcases b with ⟨m,f⟩ | ⟨m,s⟩
    · exact Empty.elim f
    cases r
    cases s
    rfl
  exact Function.Injective.countable (f := inject) (fun _ _ _ => unique _ _)

private def orderTermVariable {α : Type u} : Language.order.Term α → α
  | .var i => i
  | .func symbol _ => Empty.elim symbol

private theorem realize_order_term {M : Type} [LE M] {α : Type u} (t : Language.order.Term α) (a : α → M) :
    t.realize a = a (orderTermVariable t) := by
  cases t with
  | var _ => rfl
  | func symbol _ => exact Empty.elim symbol

private theorem order_qf_realize {A B : Type} [LinearOrder A] [LinearOrder B]
    {α : Type u} {n : ℕ} {φ : Language.order.BoundedFormula α n} (qf : φ.IsQF)
    (a : α → A) (b : α → B) (xs : Fin n → A) (ys : Fin n → B)
    (pattern : ∀ i j, Sum.elim a xs i ≤ Sum.elim a xs j ↔ Sum.elim b ys i ≤ Sum.elim b ys j) :
    φ.Realize a xs ↔ φ.Realize b ys := by
  induction qf with
  | falsum => rfl
  | of_isAtomic atom =>
    cases atom with
    | equal s t =>
      change s.realize (Sum.elim a xs) = t.realize (Sum.elim a xs) ↔
        s.realize (Sum.elim b ys) = t.realize (Sum.elim b ys)
      simp only [realize_order_term]
      constructor
      · intro eq
        exact le_antisymm ((pattern _ _).mp eq.le) ((pattern _ _).mp eq.ge)
      · intro eq
        exact le_antisymm ((pattern _ _).mpr eq.le) ((pattern _ _).mpr eq.ge)
    | rel r terms =>
      cases r
      change (terms 0).realize (Sum.elim a xs) ≤ (terms 1).realize (Sum.elim a xs) ↔
        (terms 0).realize (Sum.elim b ys) ≤ (terms 1).realize (Sum.elim b ys)
      simp only [realize_order_term]
      exact pattern _ _
  | imp _ _ hp hq => exact imp_congr hp hq

private theorem order_rank_zero_iff {A B : Type} [LinearOrder A] [LinearOrder B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := Language.order) 0 a b ↔ ∀ i j, a i ≤ a j ↔ b i ≤ b j := by
  rw [back_and_forth_zero_iff]
  constructor
  · intro agreement i j
    let t : Language.order.Term (Fin n) := .var i
    let s : Language.order.Term (Fin n) := .var j
    have fact := agreement (leSymb.formula₂ t s) (BoundedFormula.IsAtomic.rel _ _).isQF
    simpa [t, s, Formula.realize_rel₂, Term.realize_var] using fact
  · intro data φ qf
    apply order_qf_realize qf a b default default
    rintro (i | i) (j | j)
    · exact data i j
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

private theorem order_pattern_extends {A B : Type} [LinearOrder A] [LinearOrder B]
    [DenselyOrdered B] [NoBotOrder B] [NoTopOrder B] [Nonempty B] {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} (order : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (x : A) :
    ∃ y : B, ∀ i j : Fin (n + 1), (Fin.snoc a x : Fin (n + 1) → A) i ≤ (Fin.snoc a x : Fin (n + 1) → A) j ↔ (Fin.snoc b y : Fin (n + 1) → B) i ≤ (Fin.snoc b y : Fin (n + 1) → B) j := by
  classical
  have assembly {y : B} (cmp : ∀ i, (a i ≤ x ↔ b i ≤ y) ∧ (x ≤ a i ↔ y ≤ b i)) :
      ∀ i j : Fin (n + 1), (Fin.snoc a x : Fin (n + 1) → A) i ≤ (Fin.snoc a x : Fin (n + 1) → A) j ↔ (Fin.snoc b y : Fin (n + 1) → B) i ≤ (Fin.snoc b y : Fin (n + 1) → B) j := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (cmp j).2
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (cmp i).1
      · simpa only [Fin.snoc_castSucc] using order i j
  by_cases repeats : ∃ i, a i = x
  · obtain ⟨j, rfl⟩ := repeats
    exact ⟨b j, assembly (fun i => ⟨order i j, order j i⟩)⟩
  have strict (i j : Fin n) : a i < a j ↔ b i < b j := by
    simp only [lt_iff_le_not_ge, order]
  let lower := (Finset.univ.filter (fun i => a i < x)).image b
  let upper := (Finset.univ.filter (fun i => x < a i)).image b
  have cross (l : B) (hl : l ∈ lower) (u : B) (hu : u ∈ upper) : l < u := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (strict i j).mp ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2)
  obtain ⟨y, hlo, hhi⟩ := exists_between_finsets lower upper cross
  refine ⟨y, assembly fun i => ?_⟩
  rcases lt_or_gt_of_ne (fun eq => repeats ⟨i, eq⟩) with lowerI | upperI
  · have mem : b i ∈ lower :=
      Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lowerI⟩)
    exact ⟨iff_of_true lowerI.le (hlo _ mem).le, iff_of_false lowerI.not_ge (hlo _ mem).not_ge⟩
  · have mem : b i ∈ upper :=
      Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, upperI⟩)
    exact ⟨iff_of_false upperI.not_ge (hhi _ mem).not_ge, iff_of_true upperI.le (hhi _ mem).le⟩

/-- Math Workspace anchor: h-7453e7f3232f64d5 (有理序的 Scott 句也接受实序).
Order type matching in dense endpoint-free orders survives an additional
point in either structure. -/
theorem dense_orders_rank_zero_stable {A B : Type} [LinearOrder A] [LinearOrder B]
    [DenselyOrdered A] [NoBotOrder A] [NoTopOrder A] [Nonempty A]
    [DenselyOrdered B] [NoBotOrder B] [NoTopOrder B] [Nonempty B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := Language.order) 0 a b ↔
      BackAndForthMatches (L := Language.order) (Order.succ 0) a b := by
  refine ⟨?_, fun h => h.mono (Order.le_succ _)⟩
  intro initial
  have data := (order_rank_zero_iff a b).mp initial
  refine (back_and_forth_successor_iff 0 a b).mpr ⟨initial.quantifierFree, ?_, ?_⟩
  · intro x
    obtain ⟨y, agreement⟩ := order_pattern_extends data x
    exact ⟨y, (order_rank_zero_iff _ _).mpr agreement⟩
  · intro y
    obtain ⟨x, agreement⟩ := order_pattern_extends (fun i j => (data i j).symm) y
    exact ⟨x, (order_rank_zero_iff _ _).mpr (fun i j => (agreement i j).symm)⟩

/-- Math Workspace anchor: h-7453e7f3232f64d5 (有理序的 Scott 句也接受实序).
The rank-zero Scott sentence of the rational order holds in the
uncountable real order. -/
theorem rational_order_rank_zero_scott_sentence_holds_in_reals :
    (scottSentenceAtRank (L := Language.order) ℚ 0 (Ordinal.omega_pos 1)).Realize
      (default : Fin 0 → ℝ) ∧ Uncountable ℝ := by
  have realized : (scottSentenceAtRank (L := Language.order) ℚ 0 (Ordinal.omega_pos 1)).Realize
      (@default (Fin 0 → ℝ) Unique.instInhabited) := by
    apply (realizes_scott_sentence_at_rank_iff 0 (Ordinal.omega_pos 1)).mpr
    refine ⟨(order_rank_zero_iff _ _).mpr (fun i => Fin.elim0 i), ?_⟩
    intro n a b initial
    exact (dense_orders_rank_zero_stable a b).mp initial
  have same : (@default (Fin 0 → ℝ) Unique.instInhabited) = (default : Fin 0 → ℝ) :=
    Subsingleton.elim _ _
  exact ⟨same ▸ realized, inferInstance⟩

end MathLibrary.ModelTheory
