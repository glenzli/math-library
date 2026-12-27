import MathLibrary.ModelTheory.CountableTupleOrbits
import MathLibrary.ModelTheory.DenseOrderTypes
import Mathlib.Data.Rat.Cast.Order

/-!
# The natural order at finite ranks and at omega

Finite ranks have only finitely many tuple types in the linear-order
language. At omega, a point's finite initial segment makes that point
recognizable. These two facts rule out uniform finite stabilization.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Ordinal Structure
open scoped Ordinal

namespace MathLibrary.ModelTheory

private local instance (M : Type) [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private local instance (M : Type) [LE M] : Language.order.OrderedStructure M :=
  ⟨fun _ => Iff.rfl⟩

private theorem agreement_reflects_nat_le {n : ℕ} {a b : Fin n → ℕ}
    (qf : QuantifierFreeTupleAgreement (L := Language.order) a b) (i j : Fin n) :
    a i ≤ a j ↔ b i ≤ b j := by
  let x : Language.order.Term (Fin n) := .var i
  let y : Language.order.Term (Fin n) := .var j
  simpa only [Formula.realize_rel₂, Term.realize_var, relMap_leSymb, x, y] using
    qf (leSymb.formula₂ x y) (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem move_below_nat_coordinate {rank : Ordinal.{0}} {n : ℕ} {a b : Fin n → ℕ}
    (i : Fin n) (smaller : a i < b i)
    (agreement : BackAndForthMatches (L := Language.order) (Order.succ rank) a b) :
    ∃ x : ℕ, x < a i ∧ BackAndForthMatches (L := Language.order) rank
      (Fin.snoc a x) (Fin.snoc b (b i - 1)) := by
  obtain ⟨x, next⟩ := ((back_and_forth_successor_iff rank a b).mp agreement).2.2 (b i - 1)
  have compare := agreement_reflects_nat_le next.quantifierFree i.castSucc (Fin.last n)
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at compare
  exact ⟨x, Nat.lt_of_not_ge (fun le => by have bad := compare.mp le; omega), next⟩

private theorem small_coordinate_cannot_match_larger (k : ℕ) {n : ℕ} {a b : Fin n → ℕ}
    (i : Fin n) (small : a i ≤ k) (smaller : a i < b i) :
    ¬ BackAndForthMatches (L := Language.order) ((k + 1 : ℕ) : Ordinal.{0}) a b := by
  induction k generalizing n with
  | zero =>
    intro agreement
    rw [Nat.cast_succ, ← Order.succ_eq_add_one] at agreement
    obtain ⟨x, below, _⟩ := move_below_nat_coordinate i smaller agreement
    omega
  | succ k ih =>
    intro agreement
    rw [Nat.cast_succ, ← Order.succ_eq_add_one] at agreement
    obtain ⟨x, below, next⟩ := move_below_nat_coordinate i smaller agreement
    have low : (Fin.snoc a x : Fin (n + 1) → ℕ) (Fin.last n) ≤ k := by
      rw [Fin.snoc_last]
      omega
    have strict : (Fin.snoc a x : Fin (n + 1) → ℕ) (Fin.last n) <
        (Fin.snoc b (b i - 1) : Fin (n + 1) → ℕ) (Fin.last n) := by
      rw [Fin.snoc_last, Fin.snoc_last]
      omega
    exact ih (Fin.last n) low strict next

private theorem nat_order_matching_symm (rank : Ordinal.{0}) {n : ℕ} (a b : Fin n → ℕ) :
    BackAndForthMatches (L := Language.order) rank a b →
      BackAndForthMatches (L := Language.order) rank b a := by
  induction rank using Ordinal.lt_wf.induction generalizing n with
  | h rank ih =>
    intro agreement
    have data := (back_and_forth_unfold rank a b).mp agreement
    refine (back_and_forth_unfold rank b a).mpr ⟨fun φ qf => (data.1 φ qf).symm, ?_⟩
    intro β less
    constructor
    · intro y
      obtain ⟨x, next⟩ := (data.2 β less).2 y
      exact ⟨x, ih β less _ _ next⟩
    · intro x
      obtain ⟨y, next⟩ := (data.2 β less).1 x
      exact ⟨y, ih β less _ _ next⟩

/-- Math Workspace anchor: h-8f31cb407a32fe99 (自然数序的有限层与极限层).
No two different natural-number tuples match at the limit rank omega. -/
theorem natural_order_matches_at_omega_iff_equal {n : ℕ} (a b : Fin n → ℕ) :
    BackAndForthMatches (L := Language.order) ω a b ↔ a = b := by
  refine ⟨?_, ?_⟩
  · intro agreement
    funext i
    by_contra diff
    rcases lt_or_gt_of_ne diff with left | right
    · have test := agreement.mono (Ordinal.natCast_lt_omega0 (a i + 1)).le
      exact (small_coordinate_cannot_match_larger (a i) i le_rfl left) test
    · have test := (nat_order_matching_symm ω a b agreement).mono
        (Ordinal.natCast_lt_omega0 (b i + 1)).le
      exact (small_coordinate_cannot_match_larger (b i) i le_rfl right) test
  · rintro rfl
    have same := back_and_forth_of_equiv (Language.Equiv.refl Language.order ℕ) ω a
    exact same

private def comparisonCode {n : ℕ} (a : Fin n → ℕ) : Fin n → Fin n → Bool :=
  fun i j => decide (a i ≤ a j)

private theorem rank_zero_matches_of_comparison_code {n : ℕ} {a b : Fin n → ℕ}
    (data : comparisonCode a = comparisonCode b) :
    BackAndForthMatches (L := Language.order) 0 a b := by
  apply (back_and_forth_zero_iff a b).mpr
  intro φ qf
  let f : ℕ ↪o ℚ := OrderEmbedding.ofStrictMono (fun r => (r : ℚ))
    (fun _ _ h => Nat.cast_lt.mpr h)
  let e : ℕ ↪[Language.order] ℚ := StrongHomClass.toEmbedding f
  have bothData : SameOrderType (Sum.elim (e ∘ a) (default : Fin 0 → ℚ))
      (Sum.elim (e ∘ b) (default : Fin 0 → ℚ)) := by
    rintro (i | i) (j | j)
    · change f (a i) ≤ f (a j) ↔ f (b i) ≤ f (b j)
      rw [f.le_iff_le, f.le_iff_le]
      have comparison := congrFun (congrFun data i) j
      simpa only [comparisonCode, decide_eq_decide] using comparison
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  have invariant := realize_bounded_formula_of_same_order_type φ bothData
  have transferred (xs : Fin n → ℕ) :
      BoundedFormula.Realize φ (e ∘ xs) (default : Fin 0 → ℚ) ↔
        BoundedFormula.Realize φ xs (@default (Fin 0 → ℕ) Unique.instInhabited) := by
    have fact := qf.realize_embedding e (v := xs)
      (xs := (@default (Fin 0 → ℕ) Unique.instInhabited))
    have same : e ∘ (@default (Fin 0 → ℕ) Unique.instInhabited) = (default : Fin 0 → ℚ) :=
      Subsingleton.elim _ _
    exact same ▸ fact
  change BoundedFormula.Realize φ a (@default (Fin 0 → ℕ) Unique.instInhabited) ↔
    BoundedFormula.Realize φ b (@default (Fin 0 → ℕ) Unique.instInhabited)
  exact (transferred a).symm.trans (invariant.trans (transferred b))

private def NaturalOrderTypeCode (n : ℕ) : ℕ → Type
  | 0 => Fin n → Fin n → Bool
  | k + 1 => (Fin n → Fin n → Bool) × Set (NaturalOrderTypeCode (n + 1) k)

private instance finite_natural_order_type_code (n k : ℕ) : Finite (NaturalOrderTypeCode n k) := by
  induction k generalizing n with
  | zero => exact inferInstanceAs (Finite (Fin n → Fin n → Bool))
  | succ k ih =>
    letI := ih (n + 1)
    exact inferInstanceAs (Finite ((Fin n → Fin n → Bool) × Set (NaturalOrderTypeCode (n + 1) k)))

private noncomputable def naturalOrderTypeCode :
    ∀ k {n : ℕ}, (Fin n → ℕ) → NaturalOrderTypeCode n k
  | 0, _, a => comparisonCode a
  | k + 1, _, a => (comparisonCode a, Set.range (fun x : ℕ => naturalOrderTypeCode k (Fin.snoc a x)))

private theorem same_natural_order_type_code_implies_match (k : ℕ) {n : ℕ} {a b : Fin n → ℕ}
    (same : naturalOrderTypeCode k a = naturalOrderTypeCode k b) :
    BackAndForthMatches (L := Language.order) (k : Ordinal.{0}) a b := by
  induction k generalizing n with
  | zero => exact rank_zero_matches_of_comparison_code same
  | succ k ih =>
    change (comparisonCode a, Set.range (fun x : ℕ => naturalOrderTypeCode k (Fin.snoc a x))) =
      (comparisonCode b, Set.range (fun y : ℕ => naturalOrderTypeCode k (Fin.snoc b y))) at same
    have initial := rank_zero_matches_of_comparison_code (congrArg Prod.fst same)
    have continuations :
        Set.range (fun x : ℕ => naturalOrderTypeCode k (Fin.snoc a x)) =
          Set.range (fun y : ℕ => naturalOrderTypeCode k (Fin.snoc b y)) := congrArg Prod.snd same
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    refine (back_and_forth_successor_iff _ a b).mpr ⟨initial.quantifierFree, ?_, ?_⟩
    · intro x
      have left : naturalOrderTypeCode k (Fin.snoc a x) ∈
          Set.range (fun y : ℕ => naturalOrderTypeCode k (Fin.snoc b y)) := by
        rw [← continuations]
        exact ⟨x, rfl⟩
      obtain ⟨y, eq⟩ := left
      exact ⟨y, ih eq.symm⟩
    · intro y
      have right : naturalOrderTypeCode k (Fin.snoc b y) ∈
          Set.range (fun x : ℕ => naturalOrderTypeCode k (Fin.snoc a x)) := by
        rw [continuations]
        exact ⟨y, rfl⟩
      obtain ⟨x, eq⟩ := right
      exact ⟨x, ih eq⟩

/-- At each finite rank, two distinct singletons in the natural order match. -/
theorem natural_order_distinct_singletons_match_at_each_finite_rank (k : ℕ) :
    ∃ x y : ℕ, x ≠ y ∧
      BackAndForthMatches (L := Language.order) (k : Ordinal.{0})
        (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) := by
  classical
  let code (x : ℕ) := naturalOrderTypeCode k (fun _ : Fin 1 => x)
  have notInjective : ¬ Function.Injective code := fun inj =>
    (Finite.not_infinite (Finite.of_injective code inj)) (inferInstance : Infinite ℕ)
  unfold Function.Injective at notInjective
  push Not at notInjective
  obtain ⟨x, y, equal, diff⟩ := notInjective
  exact ⟨x, y, diff, same_natural_order_type_code_implies_match k equal⟩

/-- Math Workspace anchor: h-8f31cb407a32fe99 (自然数序的有限层与极限层).
There is no common finite successor-stable rank in the natural order. -/
theorem natural_order_no_uniform_finite_stable_rank (k : ℕ) :
    ¬ ∀ {n : ℕ} (a b : Fin n → ℕ), BackAndForthMatches (L := Language.order) (k : Ordinal.{0}) a b ↔
      BackAndForthMatches (L := Language.order) (Order.succ (k : Ordinal.{0})) a b := by
  intro stable
  obtain ⟨x, y, different, initial⟩ :=
    natural_order_distinct_singletons_match_at_each_finite_rank k
  let R (n : ℕ) (a b : Fin n → ℕ) := BackAndForthMatches (L := Language.order) (k : Ordinal.{0}) a b
  have ext (n : ℕ) (a b : Fin n → ℕ) (agrees : R n a b) :=
    ((back_and_forth_successor_iff (k : Ordinal.{0}) a b).mp ((stable a b).mp agrees)).2
  obtain ⟨e, carries⟩ := equiv_of_countable_back_and_forth_family R
    (fun h => h.quantifierFree) (fun {n} {a b} h => (ext n a b h).1)
    (fun {n} {a b} h => (ext n a b h).2) initial
  have high := back_and_forth_of_equiv e ω (fun _ : Fin 1 => x)
  have map_eq : e ∘ (fun _ : Fin 1 => x) = (fun _ : Fin 1 => y) := funext carries
  rw [map_eq] at high
  exact different (congrFun ((natural_order_matches_at_omega_iff_equal _ _).mp high) (0 : Fin 1))

end MathLibrary.ModelTheory
