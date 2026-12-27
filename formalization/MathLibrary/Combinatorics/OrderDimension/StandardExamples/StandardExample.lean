import MathLibrary.Combinatorics.OrderDimension.CriticalPairs.Realizers
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Preorder.Chain

namespace MathLibrary.Combinatorics.OrderDimension.StandardExamples

open Finset

/-- The two disjoint, individually labeled levels of the standard example. -/
inductive Vertex (n : ℕ)
  | lower : Fin n → Vertex n
  | upper : Fin n → Vertex n
  deriving DecidableEq

open Vertex
variable {n : ℕ}

private def level_sum : Vertex n ≃ (Fin n ⊕ Fin n) where
  toFun
    | lower i => Sum.inl i
    | upper i => Sum.inr i
  invFun
    | Sum.inl i => lower i
    | Sum.inr i => upper i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (Vertex n) := Fintype.ofEquiv (Fin n ⊕ Fin n) level_sum.symm

theorem vertex_card : Fintype.card (Vertex n) = 2 * n := by
  rw [Fintype.card_congr level_sum, Fintype.card_sum, Fintype.card_fin, Nat.two_mul]

private def standard_le : Vertex n → Vertex n → Prop
  | lower i, lower j => i = j
  | lower i, upper j => i ≠ j
  | upper _, lower _ => False
  | upper i, upper j => i = j

instance : PartialOrder (Vertex n) where
  le := standard_le
  le_refl x := by cases x <;> rfl
  le_trans x y z xy yz := by cases x <;> cases y <;> cases z <;> simp_all [standard_le]
  le_antisymm x y xy yx := by cases x <;> cases y <;> simp_all [standard_le]

@[simp] theorem lower_le_lower {i j : Fin n} : lower i ≤ lower j ↔ i = j := Iff.rfl
@[simp] theorem upper_le_upper {i j : Fin n} : upper i ≤ upper j ↔ i = j := Iff.rfl
@[simp] theorem lower_le_upper {i j : Fin n} : lower i ≤ upper j ↔ i ≠ j := Iff.rfl
@[simp] theorem not_upper_le_lower {i j : Fin n} : ¬ upper i ≤ lower j := id

/-- The strict comparisons are exactly the off-diagonal lower-to-upper pairs. -/
theorem strict_comparison {x y : Vertex n} :
    x < y ↔ ∃ i j : Fin n, x = lower i ∧ y = upper j ∧ i ≠ j := by
  cases x <;> cases y <;> simp [lt_iff_le_not_ge, eq_comm]

/-- Each diagonal is a critical pair because its lower endpoint has no strict predecessors
and its upper endpoint has no strict successors. -/
theorem diagonal_critical (i : Fin n) : CriticalPair (lower i) (upper i) := by
  refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
  · intro z before
    obtain ⟨_, _, _, equal, _⟩ := strict_comparison.mp before
    cases equal
  · intro z after
    obtain ⟨_, _, equal, _, _⟩ := strict_comparison.mp after
    cases equal

/-- The two cross comparisons give the alternating two-cycle for distinct diagonals. -/
theorem diagonals_alternate {i j : Fin n} (different : i ≠ j) :
    lower i ≤ upper j ∧ lower j ≤ upper i :=
  ⟨lower_le_upper.mpr different, lower_le_upper.mpr different.symm⟩

/-- A linear extension can reverse at most one diagonal. -/
theorem single_diagonal_reversal (E : ExtensionOrder (Vertex n)) {i j : Fin n}
    (hi : E.Reverses (lower i) (upper i)) (hj : E.Reverses (lower j) (upper j)) : i = j := by
  by_contra different
  have crossed := diagonals_alternate different
  exact hi.2 (E.trans (E.extends_le crossed.1) (E.trans hj.1 (E.extends_le crossed.2)))

/-- A realizer has a distinct extension for each diagonal that it must reverse. -/
theorem realizer_card_lower_bound {I : Type*} [Fintype I] (family : I → ExtensionOrder (Vertex n))
    (realizes : Realizes family) : n ≤ Fintype.card I := by
  classical
  have reverser (i : Fin n) : ∃ t : I, (family t).Reverses (lower i) (upper i) := by
    have notAll : ¬ ∀ t, (family t).rel (lower i) (upper i) := by
      intro all
      exact (diagonal_critical i).1.1 ((realizes (lower i) (upper i)).mpr all)
    obtain ⟨t, absent⟩ := not_forall.mp notAll
    exact ⟨t, ((family t).total (lower i) (upper i)).resolve_left absent, absent⟩
  choose extensionAt reversesAt using reverser
  have injective : Function.Injective extensionAt := by
    intro i j same
    exact single_diagonal_reversal (family (extensionAt i)) (reversesAt i) (same.symm ▸ reversesAt j)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective extensionAt injective

/-- The rank keys put other lower points first, then the designated upper and lower
points, and then the other upper points. Within each outer block, the indices increase. -/
def rank (focus : Fin n) : Vertex n → ℕ
  | lower j => if j = focus then n + 1 else j.val
  | upper j => if j = focus then n else n + 2 + j.val

private theorem rank_injective (i : Fin n) : Function.Injective (rank i) := by
  intro x y equal
  cases x with
  | lower a =>
    cases y with
    | lower b =>
      simp only [rank] at equal
      split_ifs at equal with ha hb
      · rw [ha, hb]
      · have bound := b.isLt
        omega
      · have bound := a.isLt
        omega
      · exact congrArg lower (Fin.ext equal)
    | upper b =>
      have bound := a.isLt
      simp only [rank] at equal
      split_ifs at equal <;> omega
  | upper a =>
    cases y with
    | lower b =>
      have bound := b.isLt
      simp only [rank] at equal
      split_ifs at equal <;> omega
    | upper b =>
      simp only [rank] at equal
      split_ifs at equal with ha hb
      · rw [ha, hb]
      · omega
      · omega
      · exact congrArg upper (Fin.ext (by omega))

private theorem rank_monotone (i : Fin n) : Monotone (rank i) := by
  intro x y ordered
  cases x with
  | lower a =>
    cases y with
    | lower b =>
      obtain rfl := lower_le_lower.mp ordered
      rfl
    | upper b =>
      have different := lower_le_upper.mp ordered
      have bound := a.isLt
      simp only [rank]
      split_ifs with ha hb
      · exact (different (ha.trans hb.symm)).elim
      · omega
      · omega
      · omega
  | upper a =>
    cases y with
    | lower b => exact (not_upper_le_lower ordered).elim
    | upper b =>
      obtain rfl := upper_le_upper.mp ordered
      rfl

/-- The three successive block separators of the extension at this focus. -/
theorem rank_four_blocks (i : Fin n) :
    (∀ j ≠ i, rank i (lower j) < rank i (upper i)) ∧
    rank i (upper i) < rank i (lower i) ∧
    (∀ j ≠ i, rank i (lower i) < rank i (upper j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j different
    simp [rank, different]
  · simp [rank]
  · intro j different
    have focus_rank : rank i (lower i) = n + 1 := by simp [rank]
    rw [focus_rank]
    simp only [rank, if_neg different]
    omega

/-- The concrete linear extension of the standard example at the designated index. -/
def extension (i : Fin n) : ExtensionOrder (Vertex n) where
  rel x y := rank i x ≤ rank i y
  extends_le h := rank_monotone i h
  trans := Nat.le_trans
  antisymm h h' := rank_injective i (Nat.le_antisymm h h')
  total x y := Nat.le_total (rank i x) (rank i y)

@[simp] theorem extension_rel {i : Fin n} {x y : Vertex n} :
    (extension i).rel x y ↔ rank i x ≤ rank i y := Iff.rfl

private theorem another_index (hn : 2 ≤ n) (i : Fin n) : ∃ j, j ≠ i := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  by_cases same : zero = i
  · refine ⟨one, fun other => ?_⟩
    have impossible : 1 = 0 := congrArg Fin.val (other.trans same.symm)
    omega
  · exact ⟨zero, same⟩

/-- The intersection of the displayed extensions is exactly the original order.
Each orientation of each incomparable pair is checked on the actual extensions. -/
theorem extension_realizes (hn : 2 ≤ n) : Realizes (extension (n := n)) := by
  intro x y
  refine ⟨fun h i => (extension i).extends_le h, ?_⟩
  intro all
  simp only [extension_rel] at all
  cases x with
  | lower a =>
    cases y with
    | lower b =>
      apply lower_le_lower.mpr
      by_contra different
      have ahead := (rank_four_blocks a).1 b (Ne.symm different)
      have between := (rank_four_blocks a).2.1
      exact (not_le_of_gt (ahead.trans between)) (all a)
    | upper b =>
      apply lower_le_upper.mpr
      intro same
      subst b
      exact (not_le_of_gt (rank_four_blocks a).2.1) (all a)
  | upper a =>
    cases y with
    | lower b =>
      exfalso
      by_cases different : b ≠ a
      · exact (not_le_of_gt ((rank_four_blocks a).1 b different)) (all a)
      · have equal := not_ne_iff.mp different
        subst b
        obtain ⟨i, differs⟩ := another_index hn a
        have first := (rank_four_blocks i).1 a differs.symm
        have middle := (rank_four_blocks i).2.1
        have last := (rank_four_blocks i).2.2 a differs.symm
        exact (not_le_of_gt (first.trans (middle.trans last))) (all i)
    | upper b =>
      apply upper_le_upper.mpr
      by_contra different
      have middle := (rank_four_blocks b).2.1
      have last := (rank_four_blocks b).2.2 a different
      exact (not_le_of_gt (middle.trans last)) (all b)

/-- The least positive number of linear extensions realizing the standard example is `n`. -/
theorem dimension_exact (hn : 2 ≤ n) :
    IsLeast {d : ℕ | 0 < d ∧ ∃ family : Fin d → ExtensionOrder (Vertex n), Realizes family} n := by
  refine ⟨⟨by omega, extension, extension_realizes hn⟩, ?_⟩
  rintro d ⟨_, family, realizes⟩
  simpa only [Fintype.card_fin] using realizer_card_lower_bound family realizes

private def layer : Vertex n → Bool
  | lower _ => false
  | upper _ => true

private theorem equal_of_same_layer_le {x y : Vertex n}
    (same : layer x = layer y) (le : x ≤ y) : x = y := by
  cases x <;> cases y <;> simp_all [layer]

/-- A chain can contain at most one point of each of the two levels. -/
theorem chain_card_le_two (chain : Finset (Vertex n))
    (ordered : IsChain (· ≤ ·) (chain : Set (Vertex n))) : chain.card ≤ 2 := by
  have inj : Set.InjOn layer (chain : Set (Vertex n)) := by
    intro x hx y hy same
    exact (ordered.total hx hy).elim (equal_of_same_layer_le same)
      (fun h => (equal_of_same_layer_le same.symm h).symm)
  rw [← card_image_of_injOn inj]
  exact (card_le_card (subset_univ _)).trans (by decide)

private theorem lower_ne_upper (i j : Fin n) : lower i ≠ upper j := by
  intro equal
  cases equal

/-- The upper height bound is attained by an actual comparable pair. -/
theorem height_two (hn : 2 ≤ n) :
    (∀ chain : Finset (Vertex n), IsChain (· ≤ ·) (chain : Set (Vertex n)) → chain.card ≤ 2) ∧
    ∃ chain : Finset (Vertex n), IsChain (· ≤ ·) (chain : Set (Vertex n)) ∧ chain.card = 2 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have different : i ≠ j := by
    intro equal
    have impossible : 0 = 1 := congrArg Fin.val equal
    omega
  refine ⟨chain_card_le_two, ⟨{lower i, upper j}, ?_, card_pair (lower_ne_upper i j)⟩⟩
  intro x hx y hy distinct
  have hx' : x = lower i ∨ x = upper j := by simpa using hx
  have hy' : y = lower i ∨ y = upper j := by simpa using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact (distinct rfl).elim
  · exact Or.inl (lower_le_upper.mpr different)
  · exact Or.inr (lower_le_upper.mpr different)
  · exact (distinct rfl).elim

end MathLibrary.Combinatorics.OrderDimension.StandardExamples
