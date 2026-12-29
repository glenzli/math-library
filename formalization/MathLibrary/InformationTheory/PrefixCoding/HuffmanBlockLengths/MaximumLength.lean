import MathLibrary.InformationTheory.PrefixCoding.HuffmanExamples.Traces

/-!
# Mean and maximum length in the five-symbol Huffman example
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.HuffmanBlockLengths

open HuffmanExamples (GreedyTrace)

/-- The weights of the five symbols in the textbook's order. -/
def fiveWeights : Fin 5 → ℕ := ![8, 5, 4, 2, 1]

private def rightPair : FullTree (Fin 5) := .fork (.leaf 3) (.leaf 4)
private def rightThree : FullTree (Fin 5) := .fork (.leaf 2) rightPair
private def rightFour : FullTree (Fin 5) := .fork (.leaf 1) rightThree

/-- The Huffman tree producing 0, 10, 110, 1110, and 1111. -/
def fiveSymbolTree : FullTree (Fin 5) := .fork (.leaf 0) rightFour

/-- Five distinct words selected from the eight available three-bit words. -/
def fixedThree : Fin 5 → List Bool :=
  ![[false, false, false], [false, false, true], [false, true, false],
    [false, true, true], [true, false, false]]

/-- Singleton trees for the five labels before any merge. -/
def startingForest : List (FullTree (Fin 5)) := [.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4]

private theorem five_trace : GreedyTrace fiveWeights startingForest fiveSymbolTree [3, 7, 12, 20] := by
  refine .join (left := .leaf 3) (right := .leaf 4) (rest := [.leaf 0, .leaf 1, .leaf 2]) ?_ ?_ ?_
  · exact @List.perm_append_comm (FullTree (Fin 5)) [.leaf 0, .leaf 1, .leaf 2] [.leaf 3, .leaf 4]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain rfl | rfl | rfl := ht <;> decide
  · refine .join (left := .leaf 2) (right := rightPair) (rest := [.leaf 0, .leaf 1]) ?_ ?_ ?_
    · exact List.perm_append_comm (l₁ := [rightPair, .leaf 0, .leaf 1]) (l₂ := [.leaf 2])
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain rfl | rfl := ht <;> decide
    · refine .join (left := .leaf 1) (right := rightThree) (rest := [.leaf 0]) ?_ ?_ ?_
      · exact List.perm_append_comm (l₁ := [rightThree, .leaf 0]) (l₂ := [.leaf 1])
      · intro t ht
        obtain rfl := List.mem_singleton.mp ht
        decide
      · refine .join (left := .leaf 0) (right := rightFour) (rest := []) ?_ ?_ (.done _)
        · exact List.perm_append_comm (l₁ := [rightFour]) (l₂ := [.leaf 0])
        · simp

/-- The maximum word length over the five source labels. -/
def maxWordLength (code : Fin 5 → List Bool) : ℕ :=
  Finset.univ.sup fun i => (code i).length

/-- Mean bit length under the normalised five-symbol weights. -/
noncomputable def meanLength (code : Fin 5 → List Bool) : ℝ :=
  (∑ i, (fiveWeights i : ℝ) * (code i).length) / (∑ i, (fiveWeights i : ℝ))

/-- A five-symbol binary prefix code must have a word of at least three bits. -/
theorem three_le_maxWordLength (code : Fin 5 → List Bool)
    (hprefix : IsPrefixCodeOn Finset.univ code) : 3 ≤ maxWordLength code := by
  by_contra! hshort
  have hlength (i : Fin 5) : (code i).length ≤ 2 := by
    have hle : (code i).length ≤ maxWordLength code :=
      Finset.le_sup (f := fun i => (code i).length) (Finset.mem_univ i)
    omega
  have hK := (kraft_binary Finset.univ (fun i => (code i).length)).mp
    ⟨code, fun _ _ => rfl, hprefix⟩
  have hbound : (5 / 4 : ℝ) ≤ kraftSum Finset.univ (fun i => (code i).length) := calc
    (5 / 4 : ℝ) = ∑ _ : Fin 5, (1 / 4 : ℝ) := by norm_num [Fin.sum_univ_succ]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcases : (code i).length = 0 ∨ (code i).length = 1 ∨ (code i).length = 2 := by
        have := hlength i
        omega
      rcases hcases with hi | hi | hi <;> norm_num [hi]
  have : (5 / 4 : ℝ) ≤ 1 := hbound.trans hK
  norm_num at this

/-- The five Huffman words in the textbook's order. -/
theorem five_symbol_words (i : Fin 5) :
    fiveSymbolTree.word i =
      (![[false], [true, false], [true, true, false], [true, true, true, false],
        [true, true, true, true]] : Fin 5 → List Bool) i := by
  fin_cases i <;> decide

private theorem huffman_lengths (i : Fin 5) :
    (fiveSymbolTree.word i).length = (![1, 2, 3, 4, 4] : Fin 5 → ℕ) i := by
  fin_cases i <;> decide

private theorem fixed_lengths (i : Fin 5) : (fixedThree i).length = 3 := by
  fin_cases i <;> decide

/-- Math Workspace anchor: #h-256e085a72096848

The five-symbol Huffman and fixed-length codes have mean lengths 21/10 and 3.
Their longest words have lengths 4 and 3. The fixed-length code attains the
smallest possible maximum word length over all binary prefix codes.
-/
theorem five_symbol_length_comparison :
    GreedyTrace fiveWeights startingForest fiveSymbolTree [3, 7, 12, 20] ∧
      IsPrefixCodeOn Finset.univ fiveSymbolTree.word ∧ IsPrefixCodeOn Finset.univ fixedThree ∧
      meanLength fiveSymbolTree.word = 21 / 10 ∧ meanLength fixedThree = 3 ∧
      maxWordLength fiveSymbolTree.word = 4 ∧ maxWordLength fixedThree = 3 ∧
      meanLength fixedThree - meanLength fiveSymbolTree.word = 9 / 10 ∧
      maxWordLength fiveSymbolTree.word - maxWordLength fixedThree = 1 ∧
      ∀ other, IsPrefixCodeOn Finset.univ other → maxWordLength fixedThree ≤ maxWordLength other := by
  have ht : fiveSymbolTree.Encodes (Finset.univ : Finset (Fin 5)) := by unfold FullTree.Encodes; decide
  have hp : IsPrefixCodeOn Finset.univ fiveSymbolTree.word :=
    fun _ hi _ hj hij => ht.not_prefix_word hi hj hij
  have hfixed : IsPrefixCodeOn Finset.univ fixedThree := by
    intro i _ j _
    fin_cases i <;> fin_cases j <;> decide
  have hm : meanLength fiveSymbolTree.word = 21 / 10 := by
    simp only [meanLength, huffman_lengths]
    norm_num [fiveWeights, Fin.sum_univ_succ]
  have hf : meanLength fixedThree = 3 := by
    simp only [meanLength, fixed_lengths]
    norm_num [fiveWeights, Fin.sum_univ_succ]
  have hmax : maxWordLength fiveSymbolTree.word = 4 := by decide
  have hfmax : maxWordLength fixedThree = 3 := by decide
  refine ⟨five_trace, hp, hfixed, hm, hf, hmax, hfmax, ?_, ?_, ?_⟩
  · rw [hm, hf]
    norm_num
  · rw [hmax, hfmax]
  · intro other hother
    rw [hfmax]
    exact three_le_maxWordLength other hother

end MathLibrary.InformationTheory.PrefixCoding.HuffmanBlockLengths
