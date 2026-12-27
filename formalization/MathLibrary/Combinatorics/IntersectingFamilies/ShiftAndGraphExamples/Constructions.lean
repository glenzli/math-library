import MathLibrary.Combinatorics.IntersectingFamilies.EKREquality.Classification
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace MathLibrary.Combinatorics.IntersectingFamilies.ShiftAndGraphExamples

open Finset ReverseShifting
open scoped FinsetFamily

/-! The textbook label `a` is represented by the element with value `a - 1` in `Fin n`. -/

private theorem six_label_branch_bound {P : Finset (Finset (Fin 7))} {k : ℕ}
    (hk : k ≤ 3) (avoid : ∀ A ∈ P, Fin.last 6 ∉ A)
    (uniform : (P : Set (Finset (Fin 7))).Sized k)
    (intersecting : (P : Set (Finset (Fin 7))).Intersecting) : P.card ≤ (5 : ℕ).choose (k - 1) := by
  let Q := ShiftedStars.pullBack (n := 6) P
  let up : Finset (Fin 6) → Finset (Fin 7) := fun A => A.map Fin.castSuccEmb
  have member (B : Finset (Fin 6)) : B ∈ Q ↔ up B ∈ P := by
    change B ∈ univ.filter (fun A => up A ∈ P) ↔ up B ∈ P
    simp
  have cover : Q.image up = P := by
    ext A
    constructor
    · rintro h
      obtain ⟨B, hB, rfl⟩ := mem_image.mp h
      exact (member B).mp hB
    · intro hA
      let B := (univ : Finset (Fin 6)).filter (fun x => x.castSucc ∈ A)
      have hB : up B = A := by
        ext x
        refine Fin.lastCases ?_ (fun y => ?_) x
        · have not_mapped : Fin.last 6 ∉ up B := by
            intro h
            obtain ⟨y, _, equ⟩ := mem_map.mp h
            exact Fin.castSucc_ne_last y equ
          exact iff_of_false not_mapped (avoid A hA)
        · change Fin.castSuccEmb y ∈ B.map Fin.castSuccEmb ↔ y.castSucc ∈ A
          rw [mem_map' Fin.castSuccEmb]
          simp [B]
      exact mem_image.mpr ⟨B, (member B).mpr (hB.symm ▸ hA), hB⟩
  have uniform_Q : (Q : Set (Finset (Fin 6))).Sized k := by
    intro A hA
    simpa only [up, card_map] using uniform ((member A).mp hA)
  have intersecting_Q : (Q : Set (Finset (Fin 6))).Intersecting := by
    intro A hA B hB disjoint
    exact intersecting ((member A).mp hA) ((member B).mp hB)
      ((disjoint_map Fin.castSuccEmb).mpr disjoint)
  rw [← cover, card_image_of_injective _ (map_injective Fin.castSuccEmb)]
  exact erdos_ko_rado intersecting_Q uniform_Q hk

/-- The two branch bounds add to the extremal size, so both branches attain their
respective bounds after deleting the seventh label. -/
theorem seven_label_branch_sizes {F : Finset (Finset (Fin 7))}
    (uniform : (F : Set (Finset (Fin 7))).Sized 3)
    (intersecting : (F : Set (Finset (Fin 7))).Intersecting)
    (shifted : ShiftPreservation.IsShifted F) (extremal : F.card = (6 : ℕ).choose 2) :
    (without_last F (Fin.last 6)).card = 10 ∧ (erase_last F (Fin.last 6)).card = 5 := by
  have closed : DownwardShiftClosed F := by
    intro i j ordered A hA hj hi
    exact (ShiftPreservation.shifted_iff_replacement_closed.mp shifted) i j ordered A hA hi hj
  obtain ⟨without_intersecting, erased_intersecting⟩ :=
    last_label_split_intersecting uniform (by decide) (by decide) intersecting closed (Fin.last 6)
      (fun x hx => lt_of_le_of_ne (Fin.le_last x) hx)
  obtain ⟨without_size, erased_size⟩ := last_label_split_sizes uniform (Fin.last 6)
  have without_bound := six_label_branch_bound (k := 3) (by decide)
    (fun A hA => (without_size A hA).1) (fun A hA => (without_size A hA).2) without_intersecting
  have erased_bound := six_label_branch_bound (k := 2) (by decide)
    (fun A hA => (erased_size A hA).1) (fun A hA => (erased_size A hA).2) erased_intersecting
  have total := last_label_split_card F (Fin.last 6)
  rw [extremal] at total
  change (without_last F (Fin.last 6)).card + (erase_last F (Fin.last 6)).card = 15 at total
  change (without_last F (Fin.last 6)).card ≤ 10 at without_bound
  change (erase_last F (Fin.last 6)).card ≤ 5 at erased_bound
  omega

/-- The erased branch containing the full first-label pair star forces the triple
with labels 1, 3, and 7 into the family. That triple excludes labels 2, 4, and 6. -/
theorem seven_label_disjoint_witness {F : Finset (Finset (Fin 7))}
    (intersecting : (F : Set (Finset (Fin 7))).Intersecting)
    (erased_star : ∀ A : Finset (Fin 7), Fin.last 6 ∉ A → A.card = 2 → 0 ∈ A →
      A ∈ erase_last F (Fin.last 6)) :
    ({0, 2, 6} : Finset (Fin 7)) ∈ F ∧
      Disjoint ({0, 2, 6} : Finset (Fin 7)) {1, 3, 5} ∧
      ({1, 3, 5} : Finset (Fin 7)) ∉ without_last F (Fin.last 6) := by
  have erased := erased_star {0, 2} (by decide) (by decide) (by decide)
  have witness := (mem_erase_last.mp erased).2
  have actual : ({0, 2, 6} : Finset (Fin 7)) ∈ F := by
    convert witness using 1
    decide
  have disjoint : Disjoint ({0, 2, 6} : Finset (Fin 7)) {1, 3, 5} := by decide
  exact ⟨actual, disjoint, fun h => intersecting actual (mem_without_last.mp h).1 disjoint⟩

private theorem five_star_shift (c : Fin 5) :
    𝓒 ({0} : Finset (Fin 5)) {1} (uniform_star 2 c) =
      uniform_star 2 (if c = 1 then 0 else c) :=
  (by decide : ∀ c : Fin 5, 𝓒 ({0} : Finset (Fin 5)) {1} (uniform_star 2 c) =
    uniform_star 2 (if c = 1 then 0 else c)) c

private theorem five_star_center_injective :
    Function.Injective (uniform_star 2 : Fin 5 → Finset (Finset (Fin 5))) :=
  (by decide : ∀ a b : Fin 5, uniform_star 2 a = uniform_star 2 b → a = b)

/-- The three candidate stars have concrete outputs under the singleton shift.
The second star moves to the first, while the first and third are fixed. -/
theorem five_star_shift_values :
    𝓒 ({0} : Finset (Fin 5)) {1} (uniform_star 2 (0 : Fin 5)) = uniform_star 2 (0 : Fin 5) ∧
    𝓒 ({0} : Finset (Fin 5)) {1} (uniform_star 2 (1 : Fin 5)) = uniform_star 2 (0 : Fin 5) ∧
    𝓒 ({0} : Finset (Fin 5)) {1} (uniform_star 2 (2 : Fin 5)) = uniform_star 2 (2 : Fin 5) := by
  decide

/-- The second star keeps the double-label pair and genuinely moves the remaining
three pairs. The third star's sole candidate target is already present. -/
theorem five_star_candidate_moves :
    ((uniform_star 2 (1 : Fin 5)).filter (fun A =>
        UV.compress ({0} : Finset (Fin 5)) {1} A ∉ uniform_star 2 (1 : Fin 5))) =
        {({1, 2} : Finset (Fin 5)), {1, 3}, {1, 4}} ∧
    ((uniform_star 2 (2 : Fin 5)).filter (fun A => UV.compress ({0} : Finset (Fin 5)) {1} A ≠ A)) =
        {({1, 2} : Finset (Fin 5))} ∧
    UV.compress ({0} : Finset (Fin 5)) {1} {1, 2} = {0, 2} ∧
    ({0, 2} : Finset (Fin 5)) ∈ uniform_star 2 (2 : Fin 5) := by
  decide

/-- In the five-label pair problem the first output star has exactly two possible
preimages, the second has none, and the third has exactly one. -/
theorem five_reverse_shift_classification {F : Finset (Finset (Fin 5))}
    (uniform : (F : Set (Finset (Fin 5))).Sized 2)
    (intersecting : (F : Set (Finset (Fin 5))).Intersecting) :
    let output := 𝓒 ({0} : Finset (Fin 5)) {1} F
    (output = uniform_star 2 (0 : Fin 5) ↔ F = uniform_star 2 (0 : Fin 5) ∨
        F = uniform_star 2 (1 : Fin 5)) ∧
    output ≠ uniform_star 2 (1 : Fin 5) ∧
    (output = uniform_star 2 (2 : Fin 5) ↔ F = uniform_star 2 (2 : Fin 5)) := by
  dsimp only
  have original {c : Fin 5} (h : 𝓒 ({0} : Finset (Fin 5)) {1} F = uniform_star 2 c) :
      ∃ d : Fin 5, F = uniform_star 2 d ∧ (if d = 1 then 0 else d) = c := by
    obtain ⟨d, hd⟩ := star_of_singleton_compression (by decide) (by decide) (by decide)
      (fun A hA => uniform hA) intersecting h
    refine ⟨d, hd, five_star_center_injective ?_⟩
    rw [← five_star_shift d, ← hd, h]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨d, hf, hd⟩ := original h
    by_cases is_second : d = 1
    · exact Or.inr (is_second ▸ hf)
    · have is_first : d = 0 := by simpa only [if_neg is_second] using hd
      exact Or.inl (is_first ▸ hf)
  · rintro (rfl | rfl)
    · exact five_star_shift_values.1
    · exact five_star_shift_values.2.1
  · intro h
    obtain ⟨d, _, hd⟩ := original h
    split at hd
    · contradiction
    · contradiction
  · intro h
    obtain ⟨d, hf, hd⟩ := original h
    split at hd
    · contradiction
    · exact hd ▸ hf
  · rintro rfl
    exact five_star_shift_values.2.2

/-- The vertex type used by the existing disjointness graph at subset size two. -/
abbrev PairVertex (n : ℕ) := {A : Finset (Fin n) // A.card = 2}

def pair_vertex {n : ℕ} (x y : Fin n) (different : x ≠ y) : PairVertex n :=
  ⟨{x, y}, by rw [card_insert_of_notMem (mem_singleton.not.mpr different), card_singleton]⟩

abbrev pair_graph (n : ℕ) : SimpleGraph (PairVertex n) :=
  disjointness_graph (Fin n) 2 (by decide)

private def five_first : PairVertex 5 := pair_vertex 0 1 (by decide)
private def five_middle : PairVertex 5 := pair_vertex 3 4 (by decide)
private def five_last : PairVertex 5 := pair_vertex 0 2 (by decide)

/-- The actual two-edge walk with the textbook's middle vertex on five labels. -/
def five_pair_path : (pair_graph 5).Walk five_first five_last :=
  .cons (show (pair_graph 5).Adj five_first five_middle from by
    change Disjoint ({0, 1} : Finset (Fin 5)) {3, 4}
    decide)
    (.cons (show (pair_graph 5).Adj five_middle five_last from by
      change Disjoint ({3, 4} : Finset (Fin 5)) {0, 2}
      decide) .nil)

theorem five_pair_path_spec :
    five_pair_path.length = 2 ∧ five_pair_path.IsPath ∧
      five_pair_path.support.map Subtype.val = ([{0, 1}, {3, 4}, {0, 2}] : List (Finset (Fin 5))) := by
  refine ⟨rfl, ?_, rfl⟩
  rw [SimpleGraph.Walk.isPath_def]
  decide

/-- Complementation on two-element vertices of the four-label graph. -/
def complement_vertex (A : PairVertex 4) : PairVertex 4 :=
  ⟨(A : Finset (Fin 4))ᶜ, by rw [card_compl, A.property]; decide⟩

private theorem complement_vertex_twice (A : PairVertex 4) :
    complement_vertex (complement_vertex A) = A :=
  Subtype.ext (compl_compl A.val)

theorem four_pair_adjacent_iff (A B : PairVertex 4) :
    (pair_graph 4).Adj A B ↔ B = complement_vertex A := by
  change Disjoint A.val B.val ↔ B = complement_vertex A
  rw [ComplementaryBoundary.disjoint_iff_eq_compl (by decide) A.property B.property]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- No walk in the four-label graph leaves its complementary pair. -/
theorem four_pair_reachable_iff {A B : PairVertex 4} :
    (pair_graph 4).Reachable A B ↔ B = A ∨ B = complement_vertex A := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => exact Or.inl rfl
    | @cons x y z edge tail ih =>
      have neighbor := (four_pair_adjacent_iff x y).mp edge
      rcases ih with same | paired
      · exact Or.inr (same.trans neighbor)
      · exact Or.inl (paired.trans (neighbor ▸ complement_vertex_twice x))
  · rintro (rfl | rfl)
    · exact SimpleGraph.Reachable.rfl
    · exact ((four_pair_adjacent_iff _ _).mpr rfl).reachable

/-- The six vertices give exactly the three complementary-edge components. -/
theorem four_pair_components :
    (univ : Finset (PairVertex 4)).image (fun A => ({A, complement_vertex A} : Finset (PairVertex 4))) =
      {({pair_vertex 0 1 (by decide), pair_vertex 2 3 (by decide)} : Finset (PairVertex 4)),
       {pair_vertex 0 2 (by decide), pair_vertex 1 3 (by decide)},
       {pair_vertex 0 3 (by decide), pair_vertex 1 2 (by decide)}} := by
  decide

theorem four_pair_component_count :
    ((univ : Finset (PairVertex 4)).image (fun A => ({A, complement_vertex A} : Finset (PairVertex 4)))).card = 3 := by
  rw [four_pair_components]
  decide

/-- Replacing one element in the four-label example leaves only one possible
element outside the union, and the two vertices lie in different components. -/
theorem four_pair_replacement_obstruction :
    ((univ : Finset (Fin 4)) \ (({0, 1} : Finset (Fin 4)) ∪ {0, 2})).card = 1 ∧
      ¬ (pair_graph 4).Reachable (pair_vertex 0 1 (by decide)) (pair_vertex 0 2 (by decide)) ∧
      ¬ ∃ W : PairVertex 4, (pair_graph 4).Adj (pair_vertex 0 1 (by decide)) W ∧
        (pair_graph 4).Adj W (pair_vertex 0 2 (by decide)) := by
  have separate :
      ¬ (pair_graph 4).Reachable (pair_vertex 0 1 (by decide)) (pair_vertex 0 2 (by decide)) := by
    rw [four_pair_reachable_iff]
    decide
  refine ⟨by decide, separate, ?_⟩
  rintro ⟨W, first, second⟩
  exact separate (first.reachable.trans second.reachable)

end MathLibrary.Combinatorics.IntersectingFamilies.ShiftAndGraphExamples
