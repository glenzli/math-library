import MathLibrary.MathematicalComputerScience.ContextFreeCrossedBlocks

/-! The sorted word with all three counts equal fails every CFL pumping bound. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

def threeBlockWord (a b c : ℕ) : List (Fin 3) := List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

def equalTripleBlocks : Language (Fin 3) := {word | ∃ n : ℕ, word = threeBlockWord n n n}

theorem three_block_count_first (a b c : ℕ) : (threeBlockWord a b c).count 0 = a := by
  simp [threeBlockWord,List.count_append,List.count_replicate]

theorem three_block_count_middle (a b c : ℕ) : (threeBlockWord a b c).count 1 = b := by
  simp [threeBlockWord,List.count_append,List.count_replicate]

theorem three_block_count_last (a b c : ℕ) : (threeBlockWord a b c).count 2 = c := by
  simp [threeBlockWord,List.count_append,List.count_replicate]

private theorem all_equal_triple_counts (n : ℕ) (x : Fin 3) : (threeBlockWord n n n).count x = n := by
  fin_cases x <;> simp [threeBlockWord,List.count_append,List.count_replicate]

/-- Math Workspace anchor: h-8d81ef0b2f9427a9 (equal_triple_blocks_never_pump). -/
theorem equal_triple_blocks_never_pump (p : ℕ) : ¬ CFLPumpsAt equalTripleBlocks p := by
  intro pumping
  have long : p ≤ (threeBlockWord p p p).length := by
    simp only [threeBlockWord,List.length_append,List.length_replicate]
    omega
  obtain ⟨u,v,x,y,z,cut,pumped⟩ := pumping.2 _ ⟨p,rfl⟩ long
  have sorted : (threeBlockWord p p p).Pairwise (· ≤ ·) := by
    simp [threeBlockWord,List.pairwise_append,List.mem_replicate]
  have split : threeBlockWord p p p = u ++ (v ++ x ++ y) ++ z := by
    simpa only [List.append_assoc] using cut.splits
  have oneAbsent : ∃ letter : Fin 3, letter ∉ v ++ x ++ y := by
    by_cases first : (0 : Fin 3) ∈ v ++ x ++ y
    · refine ⟨2,?_⟩
      intro last
      exact short_sorted_factor_separation split sorted cut.localBound (mid := 1) (by decide) (by decide)
        (three_block_count_middle p p p) first last
    · exact ⟨0,first⟩
  obtain ⟨kept,keptAbsent⟩ := oneAbsent
  simp only [List.mem_append,not_or] at keptAbsent
  have keptAll := all_equal_triple_counts p kept
  rw [cut.splits] at keptAll
  simp only [List.count_append,List.count_eq_zero_of_not_mem keptAbsent.1.1,
    List.count_eq_zero_of_not_mem keptAbsent.2,Nat.add_zero] at keptAll
  obtain ⟨lost,taken⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos cut.positiveRemoved)
  have lostAll := all_equal_triple_counts p lost
  rw [cut.splits] at lostAll
  simp only [List.count_append] at lostAll
  have someLost := List.count_pos_iff.mpr taken
  rw [List.count_append] at someLost
  have remains : u ++ x ++ z ∈ equalTripleBlocks := by
    simpa only [word_power_zero,List.append_nil] using pumped 0
  obtain ⟨n,result⟩ := remains
  have retained : (u ++ x ++ z).count kept = n := result ▸ all_equal_triple_counts n kept
  have reduced : (u ++ x ++ z).count lost = n := result ▸ all_equal_triple_counts n lost
  simp only [List.count_append] at retained reduced
  omega

/-- Math Workspace anchor: h-8d81ef0b2f9427a9 (equal_triple_blocks_not_generated). -/
theorem equal_triple_blocks_not_generated (g : ContextFreeGrammar (Fin 3)) [Finite g.NT] :
    g.language ≠ equalTripleBlocks := by
  intro equality
  obtain ⟨p,pumps⟩ := finite_context_free_pumps g
  rw [equality] at pumps
  exact equal_triple_blocks_never_pump p pumps

end MathLibrary.MathematicalComputerScience.ContextFree
