import MathLibrary.MathematicalComputerScience.ContextFreePumpingTheorem
import Mathlib.Tactic.FinCases

/-! Pumping down cannot preserve the two crossed matches. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

def fourBlockWord (first second third fourth : ℕ) : List (Fin 4) :=
  List.replicate first 0 ++ List.replicate second 1 ++ List.replicate third 2 ++ List.replicate fourth 3

def crossedBlockLanguage : Language (Fin 4) :=
  {word | ∃ i j : ℕ, word = fourBlockWord i j i j}

def crossedMate (letter : Fin 4) : Fin 4 := letter + 2

theorem crossed_block_counts {word : List (Fin 4)} (member : word ∈ crossedBlockLanguage)
    (letter : Fin 4) : word.count letter = word.count (crossedMate letter) := by
  obtain ⟨i,j,rfl⟩ := member
  fin_cases letter <;> simp [fourBlockWord,crossedMate,List.count_append,List.count_replicate, show
    (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl,
    show (2 : Fin 4) + 2 = 0 from rfl, show (3 : Fin 4) + 2 = 1 from rfl]

private theorem all_four_block_counts (p : ℕ) (letter : Fin 4) :
    (fourBlockWord p p p p).count letter = p := by
  fin_cases letter <;> simp [fourBlockWord,List.count_append,List.count_replicate]

private theorem four_block_word_sorted (p : ℕ) : (fourBlockWord p p p p).Pairwise (· ≤ ·) := by
  simp [fourBlockWord,List.pairwise_append,List.mem_replicate]
  rintro _ _ (⟨_,rfl⟩ | ⟨_,rfl⟩) <;> decide

private theorem crossed_mates_gap : ∀ letter : Fin 4,
    letter.val + 1 < (crossedMate letter).val ∨ (crossedMate letter).val + 1 < letter.val := by decide

theorem short_sorted_factor_separation {A : Type} [LinearOrder A] {p : ℕ}
    {full before segment after : List A} (split : full = before ++ segment ++ after)
    (sorted : full.Pairwise (· ≤ ·)) (short : segment.length ≤ p)
    {low mid high : A} (lowLt : low < mid) (highGt : mid < high)
    (count : full.count mid = p) (lowHere : low ∈ segment) (highHere : high ∈ segment) : False := by
  obtain ⟨firstSorted,_,lastOrder⟩ := List.pairwise_append.mp (split ▸ sorted)
  have firstOrder := (List.pairwise_append.mp firstSorted).2.2
  have absentBefore : mid ∉ before := fun member => (not_le_of_gt lowLt) (firstOrder mid member low lowHere)
  have absentAfter : mid ∉ after :=
    fun member => (not_le_of_gt highGt) (lastOrder high (List.mem_append_right _ highHere) mid member)
  rw [split,List.count_append,List.count_append,
    List.count_eq_zero_of_not_mem absentBefore,List.count_eq_zero_of_not_mem absentAfter,Nat.zero_add,Nat.add_zero] at count
  have countBound : segment.count mid ≤ segment.length := List.count_le_length
  have exactLength : segment.count mid = segment.length := by omega
  exact (ne_of_gt lowLt) (List.count_eq_length.mp exactLength low lowHere)

/-- Math Workspace anchor: h-21036f629866e2a7 (short_four_block_factor_only_adjacent). -/
theorem short_four_block_factor_only_adjacent {p : ℕ} {before segment after : List (Fin 4)}
    (split : fourBlockWord p p p p = before ++ segment ++ after)
    (short : segment.length ≤ p) {low high : Fin 4} (lowHere : low ∈ segment) (highHere : high ∈ segment) :
    high.val ≤ low.val + 1 := by
  by_contra! far
  have between : ∀ left right : Fin 4, left.val + 1 < right.val →
      ∃ mid : Fin 4, left < mid ∧ mid < right := by decide
  obtain ⟨mid,left,right⟩ := between low high far
  exact short_sorted_factor_separation split (four_block_word_sorted p) short left right
    (all_four_block_counts p mid) lowHere highHere

theorem short_crossed_factor_omits_mate {p : ℕ} {before segment after : List (Fin 4)}
    (split : fourBlockWord p p p p = before ++ segment ++ after)
    (short : segment.length ≤ p) {letter : Fin 4} (here : letter ∈ segment) : crossedMate letter ∉ segment := by
  intro mateHere
  rcases crossed_mates_gap letter with gap | gap
  · exact (Nat.not_le_of_gt gap) (short_four_block_factor_only_adjacent split short here mateHere)
  · exact (Nat.not_le_of_gt gap) (short_four_block_factor_only_adjacent split short mateHere here)

theorem crossed_language_never_pumps (p : ℕ) : ¬ CFLPumpsAt crossedBlockLanguage p := by
  intro pumping
  have accepts : fourBlockWord p p p p ∈ crossedBlockLanguage := ⟨p,p,rfl⟩
  have long : p ≤ (fourBlockWord p p p p).length := by
    simp only [fourBlockWord,List.length_append,List.length_replicate]
    omega
  obtain ⟨u,v,x,y,z,cut,pumped⟩ := pumping.2 _ accepts long
  have removedNonempty : v ++ y ≠ [] := List.ne_nil_of_length_pos cut.positiveRemoved
  obtain ⟨letter,removed⟩ := List.exists_mem_of_ne_nil (v ++ y) removedNonempty
  have here : letter ∈ v ++ x ++ y := by
    simp only [List.mem_append] at removed ⊢
    tauto
  have boundSplit : fourBlockWord p p p p = u ++ (v ++ x ++ y) ++ z := by
    simpa only [List.append_assoc] using cut.splits
  have noMate := short_crossed_factor_omits_mate boundSplit cut.localBound here
  simp only [List.mem_append,not_or] at noMate
  have remains : u ++ x ++ z ∈ crossedBlockLanguage := by
    simpa only [word_power_zero,List.append_nil] using pumped 0
  have equal := crossed_block_counts remains letter
  have oldLetter := all_four_block_counts p letter
  have oldMate := all_four_block_counts p (crossedMate letter)
  rw [cut.splits] at oldLetter oldMate
  simp only [List.count_append,
    List.count_eq_zero_of_not_mem noMate.1.1,List.count_eq_zero_of_not_mem noMate.2] at oldMate
  have loses := List.count_pos_iff.mpr removed
  simp only [List.count_append] at oldLetter loses equal
  omega

/-- Math Workspace anchor: h-21036f629866e2a7 (crossed_language_not_generated). -/
theorem crossed_language_not_generated (g : ContextFreeGrammar (Fin 4)) [Finite g.NT] :
    g.language ≠ crossedBlockLanguage := by
  intro equality
  obtain ⟨p,pumping⟩ := finite_context_free_pumps g
  rw [equality] at pumping
  exact crossed_language_never_pumps p pumping

end MathLibrary.MathematicalComputerScience.ContextFree
