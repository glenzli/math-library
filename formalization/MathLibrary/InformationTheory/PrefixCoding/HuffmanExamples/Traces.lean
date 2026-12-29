import MathLibrary.InformationTheory.PrefixCoding.Kraft
import MathLibrary.InformationTheory.PrefixCoding.WeightedTrees.Stability

/-!
# Four-symbol Huffman examples

The recorded merge steps construct actual labelled trees. In these four-symbol
instances the Kraft bound gives an independent optimality certificate against
all binary prefix codes.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.HuffmanExamples

/-- Total integer weight of the leaves below a node. -/
def mass {α : Type*} (w : α → ℕ) : FullTree α → ℕ
  | .leaf a => w a
  | .fork left right => mass w left + mass w right

/-- Each merge selects two trees whose weights are at most every remaining weight.
The two selected trees can be given either left/right orientation. -/
inductive GreedyTrace {α : Type*} (w : α → ℕ) :
    List (FullTree α) → FullTree α → List ℕ → Prop where
  | done (t : FullTree α) : GreedyTrace w [t] t []
  | join {forest rest : List (FullTree α)} {left right result : FullTree α} {costs : List ℕ}
      (partition : forest.Perm (left :: right :: rest))
      (minima : ∀ t ∈ rest, mass w left ≤ mass w t ∧ mass w right ≤ mass w t)
      (after : GreedyTrace w (.fork left right :: rest) result costs) :
      GreedyTrace w forest result ((mass w left + mass w right) :: costs)

/-- The initial singleton trees in the source's label order. -/
def singletonForest : List (FullTree (Fin 4)) := [.leaf 0, .leaf 1, .leaf 2, .leaf 3]

private def lastPair : FullTree (Fin 4) := .fork (.leaf 2) (.leaf 3)
private def firstPair : FullTree (Fin 4) := .fork (.leaf 0) (.leaf 1)
private def lastThree : FullTree (Fin 4) := .fork (.leaf 1) lastPair

/-- The tree with codewords 0, 10, 110, 111. -/
def skewTree : FullTree (Fin 4) := .fork (.leaf 0) lastThree

/-- The tree with all four words having length two. -/
def balancedTree : FullTree (Fin 4) := .fork firstPair lastPair

private theorem skew_trace (w : Fin 4 → ℕ)
    (least : (w 2 ≤ w 0 ∧ w 3 ≤ w 0) ∧ (w 2 ≤ w 1 ∧ w 3 ≤ w 1))
    (next : w 1 ≤ w 0 ∧ w 2 + w 3 ≤ w 0) :
    GreedyTrace w singletonForest skewTree
      [w 2 + w 3, w 1 + (w 2 + w 3), w 0 + (w 1 + (w 2 + w 3))] := by
  refine .join (left := .leaf 2) (right := .leaf 3) (rest := [.leaf 0, .leaf 1]) ?_ ?_ ?_
  · exact @List.perm_append_comm (FullTree (Fin 4)) [.leaf 0, .leaf 1] [.leaf 2, .leaf 3]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain rfl | rfl := ht
    · exact least.1
    · exact least.2
  · refine .join (left := .leaf 1) (right := lastPair) (rest := [.leaf 0]) ?_ ?_ ?_
    · exact List.perm_append_comm (l₁ := [lastPair, .leaf 0]) (l₂ := [.leaf 1])
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact next
    · refine .join (left := .leaf 0) (right := lastThree) (rest := []) ?_ ?_ (.done _)
      · exact List.perm_append_comm (l₁ := [lastThree]) (l₂ := [.leaf 0])
      · simp

private def decreasingWeights : Fin 4 → ℕ := ![4, 3, 2, 1]
private def tiedWeights : Fin 4 → ℕ := ![2, 2, 1, 1]

private theorem balanced_tied_trace : GreedyTrace tiedWeights singletonForest balancedTree [2, 4, 6] := by
  refine .join (left := .leaf 2) (right := .leaf 3) (rest := [.leaf 0, .leaf 1]) ?_ ?_ ?_
  · exact @List.perm_append_comm (FullTree (Fin 4)) [.leaf 0, .leaf 1] [.leaf 2, .leaf 3]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain rfl | rfl := ht <;> decide
  · refine .join (left := .leaf 0) (right := .leaf 1) (rest := [lastPair]) ?_ ?_ ?_
    · exact List.perm_append_comm (l₁ := [lastPair]) (l₂ := [.leaf 0, .leaf 1])
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      decide
    · refine .join (left := firstPair) (right := lastPair) (rest := []) (.refl _) ?_ (.done _)
      simp

noncomputable section

/-- Unnormalised weighted length of an arbitrary four-symbol binary code. -/
def weightedBits (w : Fin 4 → ℝ) (code : Fin 4 → List Bool) : ℝ :=
  ∑ i, w i * (code i).length

private theorem proper_kraft_sum_lt {len : Fin 4 → ℕ} (h : kraftSum Finset.univ len ≤ 1)
    (s : Finset (Fin 4)) (hs : s.card < 4) :
    kraftSum s len < 1 := by
  have hcard : s.card < (Finset.univ : Finset (Fin 4)).card := by simpa using hs
  obtain ⟨i, hi, his⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  unfold kraftSum at h ⊢
  exact (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) hi his
    (show 0 < (1 / 2 : ℝ) ^ len i by positivity) (fun j _ _ => by positivity)).trans_le h

private theorem all_lengths_pos {len : Fin 4 → ℕ} (h : kraftSum Finset.univ len ≤ 1)
    (i : Fin 4) : 1 ≤ len i := by
  by_contra! hi
  have hi0 : len i = 0 := by omega
  have hh := proper_kraft_sum_lt h {i} (by simp)
  norm_num [kraftSum, hi0] at hh

private theorem short_leaf_unique {len : Fin 4 → ℕ} (h : kraftSum Finset.univ len ≤ 1)
    {a b : Fin 4} (hab : b ≠ a) (ha : len a = 1) : 2 ≤ len b := by
  by_contra! hi
  have hb : len b = 1 := by have := all_lengths_pos h b; omega
  have hn : a ∉ ({b} : Finset (Fin 4)) := by simpa using hab.symm
  have hh := proper_kraft_sum_lt h {a, b} (by simp [hn])
  norm_num [kraftSum, Finset.sum_insert hn, ha, hb] at hh

private theorem only_one_second_leaf {len : Fin 4 → ℕ} (h : kraftSum Finset.univ len ≤ 1)
    {a b c : Fin 4} (ha : len a = 1) (hb : len b = 2)
    (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) : 3 ≤ len c := by
  by_contra! hsmall
  have hc : len c = 2 := by have := short_leaf_unique h hac ha; omega
  have han : a ∉ ({b, c} : Finset (Fin 4)) := by simp [hab.symm, hac.symm]
  have hbn : b ∉ ({c} : Finset (Fin 4)) := by simpa using hbc.symm
  have hh := proper_kraft_sum_lt h {a, b, c} (by simp [han, hbn])
  norm_num [kraftSum, Finset.sum_insert han, Finset.sum_insert hbn, ha, hb, hc] at hh

private theorem second_leaf_bound {len : Fin 4 → ℕ} (h : kraftSum Finset.univ len ≤ 1)
    {a : Fin 4} (ha : len a = 1) :
    ∃ b : Fin 4, b ≠ a ∧ 2 ≤ len b ∧ ∀ c, c ≠ a → c ≠ b → 3 ≤ len c := by
  by_cases hex : ∃ b, len b = 2
  · obtain ⟨b, hb⟩ := hex
    have hab : b ≠ a := by intro hba; subst b; omega
    exact ⟨b, hab, hb.ge, fun c hca hcb => only_one_second_leaf h ha hb hab hca hcb⟩
  · obtain ⟨b, hab⟩ := exists_ne a
    refine ⟨b, hab, short_leaf_unique h hab ha, fun c hca _ => ?_⟩
    by_contra! hc
    have htwo : len c = 2 := by have := short_leaf_unique h hca ha; omega
    exact hex ⟨c, htwo⟩

private theorem lower_bound_four (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (bound : ℝ) (hall : bound ≤ 2 * ∑ i, w i)
    (hmixed : ∀ a b, b ≠ a → bound ≤ 3 * (∑ i, w i) - (2 * w a + w b))
    (code : Fin 4 → List Bool) (hprefix : IsPrefixCodeOn Finset.univ code) :
    bound ≤ weightedBits w code := by
  let len := fun i => (code i).length
  have hK := (kraft_binary Finset.univ len).mp ⟨code, fun _ _ => rfl, hprefix⟩
  by_cases hlong : ∀ a, 2 ≤ len a
  · calc
      bound ≤ 2 * ∑ i, w i := hall
      _ = ∑ i, w i * 2 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ weightedBits w code := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hlong i) (hw i)
  · obtain ⟨a, ha⟩ := not_forall.mp hlong
    have ha1 : len a = 1 := by have := all_lengths_pos hK a; omega
    obtain ⟨b, hba, hb, hdeep⟩ := second_leaf_bound hK ha1
    let baseline (i : Fin 4) : ℝ := 3 - (if i = a then 2 else 0) - (if i = b then 1 else 0)
    have hpoint (i : Fin 4) : baseline i ≤ (len i : ℝ) := by
      by_cases hia : i = a
      · subst i
        norm_num [baseline, hba.symm, ha1]
      · by_cases hib : i = b
        · subst i
          have hb' : (2 : ℝ) ≤ len b := by exact_mod_cast hb
          norm_num [baseline, hba, hb']
        · have hc' : (3 : ℝ) ≤ len i := by exact_mod_cast hdeep i hia hib
          norm_num [baseline, hia, hib, hc']
    have hsum : (∑ i, w i * baseline i) = 3 * (∑ i, w i) - (2 * w a + w b) := by
      simp_rw [baseline, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul]
      simp
      ring
    calc
      bound ≤ 3 * (∑ i, w i) - (2 * w a + w b) := hmixed a b hba
      _ = ∑ i, w i * baseline i := hsum.symm
      _ ≤ weightedBits w code :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i)

private theorem skew_words (i : Fin 4) :
    skewTree.word i =
      (![[false], [true, false], [true, true, false], [true, true, true]] :
        Fin 4 → List Bool) i := by
  fin_cases i <;> decide

private theorem skew_lengths (i : Fin 4) :
    (skewTree.word i).length = (![1, 2, 3, 3] : Fin 4 → ℕ) i := by
  fin_cases i <;> decide

private theorem balanced_lengths (i : Fin 4) :
    (balancedTree.word i).length = 2 := by
  fin_cases i <;> decide

private theorem skew_prefix : IsPrefixCodeOn Finset.univ skewTree.word := by
  have h : skewTree.Encodes (Finset.univ : Finset (Fin 4)) := by unfold FullTree.Encodes; decide
  exact fun _ hi _ hj hij => h.not_prefix_word hi hj hij

private theorem balanced_prefix : IsPrefixCodeOn Finset.univ balancedTree.word := by
  have h : balancedTree.Encodes (Finset.univ : Finset (Fin 4)) := by unfold FullTree.Encodes; decide
  exact fun _ hi _ hj hij => h.not_prefix_word hi hj hij

/-- Math Workspace anchor: #h-804f011270efad50

For weights (4,3,2,1), the merges have weights (3,6,10), produce the stated
codewords, and achieve the minimum average length 19/10.
-/
theorem decreasing_weight_example :
    let weights : Fin 4 → ℕ := ![4, 3, 2, 1]
    let w : Fin 4 → ℝ := fun i => weights i
    GreedyTrace weights singletonForest skewTree [3, 6, 10] ∧
      (∀ i, skewTree.word i =
        (![[false], [true, false], [true, true, false], [true, true, true]] :
          Fin 4 → List Bool) i) ∧
      IsPrefixCodeOn Finset.univ skewTree.word ∧
      weightedBits w skewTree.word = 19 ∧
      weightedBits w skewTree.word / (∑ i, w i) = 19 / 10 ∧
      ∀ code, IsPrefixCodeOn Finset.univ code → weightedBits w skewTree.word ≤ weightedBits w code := by
  let w : Fin 4 → ℝ := fun i => decreasingWeights i
  have htrace : GreedyTrace decreasingWeights singletonForest skewTree [3, 6, 10] :=
    skew_trace decreasingWeights (by decide) (by decide)
  have hweight : weightedBits w skewTree.word = 19 := by
    simp only [weightedBits, skew_lengths]
    norm_num [w, decreasingWeights, Fin.sum_univ_succ]
  have hmean : weightedBits w skewTree.word / (∑ i, w i) = 19 / 10 := by
    rw [hweight]
    norm_num [w, decreasingWeights, Fin.sum_univ_succ]
  have hlower (code : Fin 4 → List Bool) (h : IsPrefixCodeOn Finset.univ code) :
      weightedBits w skewTree.word ≤ weightedBits w code := by
    rw [hweight]
    refine lower_bound_four w (fun i => Nat.cast_nonneg (decreasingWeights i)) 19 ?_ ?_ code h
    · norm_num [w, decreasingWeights, Fin.sum_univ_succ]
    · intro a b hab
      fin_cases a <;> fin_cases b
      all_goals first | contradiction | norm_num [w, decreasingWeights, Fin.sum_univ_succ]
  exact ⟨htrace, skew_words, skew_prefix, hweight, hmean, hlower⟩

/-- Math Workspace anchor: #h-4da15078f6feb930

For weights (2,2,1,1), two legal resolutions of the tie produce the distinct
length profiles (2,2,2,2) and (1,2,3,3). Both are optimal with mean length two.
-/
theorem tied_weight_examples :
    let weights : Fin 4 → ℕ := ![2, 2, 1, 1]
    let w : Fin 4 → ℝ := fun i => weights i
    GreedyTrace weights singletonForest balancedTree [2, 4, 6] ∧
      GreedyTrace weights singletonForest skewTree [2, 4, 6] ∧
      (∀ i, (balancedTree.word i).length = 2) ∧
      (∀ i, (skewTree.word i).length = (![1, 2, 3, 3] : Fin 4 → ℕ) i) ∧
      IsPrefixCodeOn Finset.univ balancedTree.word ∧
      IsPrefixCodeOn Finset.univ skewTree.word ∧
      weightedBits w balancedTree.word = 12 ∧ weightedBits w skewTree.word = 12 ∧
      weightedBits w balancedTree.word / (∑ i, w i) = 2 ∧
      weightedBits w skewTree.word / (∑ i, w i) = 2 ∧
      ∀ code, IsPrefixCodeOn Finset.univ code → 12 ≤ weightedBits w code := by
  let w : Fin 4 → ℝ := fun i => tiedWeights i
  have htrace : GreedyTrace tiedWeights singletonForest skewTree [2, 4, 6] :=
    skew_trace tiedWeights (by decide) (by decide)
  have hbalanced : weightedBits w balancedTree.word = 12 := by
    simp only [weightedBits, balanced_lengths]
    norm_num [w, tiedWeights, Fin.sum_univ_succ]
  have hskew : weightedBits w skewTree.word = 12 := by
    simp only [weightedBits, skew_lengths]
    norm_num [w, tiedWeights, Fin.sum_univ_succ]
  have htotal : (∑ i, w i) = 6 := by norm_num [w, tiedWeights, Fin.sum_univ_succ]
  have hmean_balanced : weightedBits w balancedTree.word / (∑ i, w i) = 2 := by
    rw [hbalanced, htotal]
    norm_num
  have hmean_skew : weightedBits w skewTree.word / (∑ i, w i) = 2 := by
    rw [hskew, htotal]
    norm_num
  have hlower (code : Fin 4 → List Bool) (h : IsPrefixCodeOn Finset.univ code) :
      12 ≤ weightedBits w code := by
    refine lower_bound_four w (fun i => Nat.cast_nonneg (tiedWeights i)) 12 ?_ ?_ code h
    · rw [htotal]
      norm_num
    · intro a b hab
      rw [htotal]
      fin_cases a <;> fin_cases b
      all_goals first | contradiction | norm_num [w, tiedWeights]
  exact ⟨balanced_tied_trace, htrace, balanced_lengths, skew_lengths, balanced_prefix, skew_prefix,
    hbalanced, hskew, hmean_balanced, hmean_skew, hlower⟩

end

end MathLibrary.InformationTheory.PrefixCoding.HuffmanExamples
