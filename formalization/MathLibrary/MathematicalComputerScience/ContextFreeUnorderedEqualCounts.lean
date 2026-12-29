import MathLibrary.MathematicalComputerScience.ContextFreeTripleBlocks
import MathLibrary.MathematicalComputerScience.ContextFreeDFAIntersection
import Mathlib.Data.List.Sort

/-! The unordered equal-count language reduced by a real three-phase DFA. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

def orderedThreeBlockLanguage : Language (Fin 3) := {word | ∃ i j k : ℕ, word = threeBlockWord i j k}

def unorderedEqualCounts : Language (Fin 3) :=
  {word | word.count 0 = word.count 1 ∧ word.count 1 = word.count 2}

def orderedThreeDFA : DFA (Fin 3) (Option (Fin 3)) where
  step
    | none, _ => none
    | some lower, letter => if lower ≤ letter then some letter else none
  start := some 0
  accept := {state | ∃ last, state = some last}

private theorem ordered_dfa_dead (word : List (Fin 3)) : orderedThreeDFA.evalFrom none word = none := by
  induction word with
  | nil => rfl
  | cons a tail ih => exact ih

theorem ordered_dfa_passes_from (lower : Fin 3) (word : List (Fin 3)) :
    (∃ last, orderedThreeDFA.evalFrom (some lower) word = some last) ↔
      word.Pairwise (· ≤ ·) ∧ ∀ letter ∈ word, lower ≤ letter := by
  induction word generalizing lower with
  | nil => exact ⟨fun _ => ⟨.nil,by simp⟩,fun _ => ⟨lower,rfl⟩⟩
  | cons head tail ih =>
    by_cases allows : lower ≤ head
    · have step : orderedThreeDFA.step (some lower) head = some head := if_pos allows
      simp only [DFA.evalFrom_cons,step,ih,List.pairwise_cons]
      constructor
      · rintro ⟨sorted,afterHead⟩
        refine ⟨⟨afterHead,sorted⟩,?_⟩
        intro letter present
        rcases List.mem_cons.mp present with rfl | present
        · exact allows
        · exact allows.trans (afterHead _ present)
      · rintro ⟨⟨afterHead,sorted⟩,_⟩
        exact ⟨sorted,afterHead⟩
    · have step : orderedThreeDFA.step (some lower) head = none := if_neg allows
      simp only [DFA.evalFrom_cons,step,ordered_dfa_dead]
      constructor
      · rintro ⟨_,impossible⟩
        cases impossible
      · rintro ⟨_,bounded⟩
        exact (allows (bounded head (List.mem_cons_self ..))).elim

private theorem three_block_sorted (i j k : ℕ) : (threeBlockWord i j k).Pairwise (· ≤ ·) := by
  simp [threeBlockWord,List.pairwise_append,List.mem_replicate]

theorem ordered_three_block_iff_sorted (word : List (Fin 3)) :
    word ∈ orderedThreeBlockLanguage ↔ word.Pairwise (· ≤ ·) := by
  constructor
  · rintro ⟨i,j,k,rfl⟩
    exact three_block_sorted i j k
  · intro sorted
    let p := word.count 0
    let q := word.count 1
    let r := word.count 2
    have same : word.Perm (threeBlockWord p q r) := by
      apply List.perm_iff_count.mpr
      intro letter
      fin_cases letter
      · exact (three_block_count_first p q r).symm
      · exact (three_block_count_middle p q r).symm
      · exact (three_block_count_last p q r).symm
    exact ⟨p,q,r,same.eq_of_pairwise' sorted (three_block_sorted p q r)⟩

/-- Math Workspace anchor: h-671496db9fd561b8 (ordered_three_dfa_exact). -/
theorem ordered_three_dfa_exact : orderedThreeDFA.accepts = orderedThreeBlockLanguage := by
  ext word
  rw [ordered_three_block_iff_sorted,DFA.mem_accepts]
  change (∃ last, orderedThreeDFA.evalFrom (some 0) word = some last) ↔ word.Pairwise (· ≤ ·)
  rw [ordered_dfa_passes_from]
  exact ⟨And.left,fun h => ⟨h,fun _ _ => Fin.zero_le _⟩⟩

/-- Math Workspace anchor: h-671496db9fd561b8 (unordered_counts_intersect_ordered). -/
theorem unordered_counts_intersect_ordered :
    unorderedEqualCounts ⊓ orderedThreeBlockLanguage = equalTripleBlocks := by
  ext word
  change (word ∈ unorderedEqualCounts ∧ word ∈ orderedThreeBlockLanguage) ↔ word ∈ equalTripleBlocks
  constructor
  · rintro ⟨counts,⟨i,j,k,rfl⟩⟩
    change (threeBlockWord i j k).count 0 = (threeBlockWord i j k).count 1 ∧
      (threeBlockWord i j k).count 1 = (threeBlockWord i j k).count 2 at counts
    rw [three_block_count_first,three_block_count_middle,three_block_count_last] at counts
    obtain ⟨rfl,rfl⟩ := counts
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨(three_block_count_first i i i).trans (three_block_count_middle i i i).symm,
      (three_block_count_middle i i i).trans (three_block_count_last i i i).symm⟩,⟨i,i,i,rfl⟩⟩

/-- Math Workspace anchor: h-671496db9fd561b8 (unordered_equal_counts_not_generated). -/
theorem unordered_equal_counts_not_generated (g : ContextFreeGrammar (Fin 3)) [Finite g.NT] :
    g.language ≠ unorderedEqualCounts := by
  intro equality
  obtain ⟨product,productFinite,language⟩ := finite_grammar_intersection_dfa g orderedThreeDFA
  letI : Finite product.NT := productFinite
  rw [equality,ordered_three_dfa_exact,unordered_counts_intersect_ordered] at language
  exact equal_triple_blocks_not_generated product language

end MathLibrary.MathematicalComputerScience.ContextFree
