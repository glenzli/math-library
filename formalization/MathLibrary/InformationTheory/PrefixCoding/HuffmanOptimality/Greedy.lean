import MathLibrary.InformationTheory.PrefixCoding.HuffmanOptimality.SiblingExchange

/-!
# Huffman optimality

A greedy step joins two least-weight components of a forest. The proof compares
the completed tree against any full binary tree of the component weights:
move the selected two weights into a deepest sibling pair in the comparator,
contract them, and apply the inductive bound to the remaining merges.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.HuffmanOptimality

open FullTree

variable {α : Type*}

/-- A Huffman trace on a forest of labelled binary trees with real weights.
Each selected component must have weight no greater than any unselected
component. Both orientations and all tie choices are allowed. -/
inductive HuffmanTrace (w : α → ℝ) : List (FullTree α) → FullTree α → Prop where
  | done (t : FullTree α) : HuffmanTrace w [t] t
  | join {forest rest : List (FullTree α)} {l r t : FullTree α}
      (partition : forest.Perm (l :: r :: rest))
      (minima : ∀ other ∈ rest, l.totalWeight w ≤ other.totalWeight w ∧
          r.totalWeight w ≤ other.totalWeight w)
      (next : HuffmanTrace w ((l.fork r) :: rest) t) :
      HuffmanTrace w forest t

/-- The label multiset of an entire forest. -/
def forestLeaves (forest : List (FullTree α)) : Multiset α :=
  (forest.map FullTree.leafBag).sum

/-- The multiset of the components' weights. -/
noncomputable def forestWeights (w : α → ℝ) (forest : List (FullTree α)) : Multiset ℝ :=
  forest.map (fun t => t.totalWeight w)

/-- The cost already incurred inside the individual components. -/
noncomputable def forestCost (w : α → ℝ) (forest : List (FullTree α)) : ℝ :=
  (forest.map fun t => t.costAt w 0).sum

theorem HuffmanTrace.preserves_leaves {w : α → ℝ} {forest : List (FullTree α)} {t : FullTree α}
    (trace : HuffmanTrace w forest t) : t.leafBag = forestLeaves forest := by
  induction trace with
  | done t => simp [forestLeaves]
  | @join forest rest l r t hperm _ _ ih =>
    change t.leafBag = (forest.map FullTree.leafBag).sum
    rw [(hperm.map FullTree.leafBag).sum_eq]
    simpa [forestLeaves, add_assoc] using ih

private theorem forestWeights_perm (w : α → ℝ) {l r : List (FullTree α)} (h : l.Perm r) :
    forestWeights w l = forestWeights w r :=
  Multiset.coe_eq_coe.mpr (h.map (fun t => t.totalWeight w))

private theorem forestCost_perm (w : α → ℝ) {l r : List (FullTree α)} (h : l.Perm r) :
    forestCost w l = forestCost w r := by
  unfold forestCost
  exact (h.map (fun t => t.costAt w 0)).sum_eq

/-- A completed greedy trace costs no more than the starting cost plus the
cost of any full tree that uses the component weights as its leaves. -/
theorem HuffmanTrace.cost_le_comparator {w : α → ℝ} {forest : List (FullTree α)}
    {t : FullTree α} (trace : HuffmanTrace w forest t)
    (comparison : FullTree ℝ) (hcomp : comparison.leafBag = forestWeights w forest) :
    t.costAt w 0 ≤ forestCost w forest + comparison.costAt id 0 := by
  induction trace generalizing comparison with
  | done t =>
    cases comparison with
    | leaf x => simp [forestCost, costAt]
    | fork l r =>
      have hc := congrArg Multiset.card hcomp
      have hl := l.labels_length_pos
      have hr := r.labels_length_pos
      simp [forestWeights, leafBag, labels] at hc
      omega
  | @join forest rest l r t hperm hmin _ ih =>
    let a := l.totalWeight w
    let b := r.totalWeight w
    let tail := forestWeights w rest
    have hweights : comparison.leafBag = {a} + ({b} + tail) := by
      rw [hcomp, forestWeights_perm w hperm]
      rfl
    have hsmall : ∀ q ∈ tail, a ≤ q ∧ b ≤ q := by
      intro q hq
      obtain ⟨other, ho, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hq)
      exact hmin other ho
    obtain ⟨c, hb, hbetter, _⟩ :=
      deepest_siblings_for_two_minima comparison id a b tail hweights hsmall
    have hc : c.outside = tail := by
      rw [hweights] at hb
      simp only [Context.leafBag_fill, siblings, leafBag_fork, leafBag_leaf, add_assoc] at hb
      exact add_left_cancel (add_left_cancel hb)
    let reduced := c.fill (.leaf (a + b))
    have hreduced : reduced.leafBag = forestWeights w (l.fork r :: rest) := by
      simp [reduced, forestWeights, hc, tail, a, b]
    have hstep := ih reduced hreduced
    have hcontract := contract_siblings_cost c a b (a + b) id rfl
    have hcost : forestCost w (l.fork r :: rest) = forestCost w forest + (a + b) := by
      rw [forestCost_perm w hperm]
      simp only [forestCost, List.map_cons, List.sum_cons, costAt_root_fork, a, b]
      ring
    change (c.fill (siblings a b)).costAt id 0 = reduced.costAt id 0 + (a + b) at hcontract
    rw [hcost] at hstep
    linarith

private theorem remove_minimum {γ : Type*} (f : γ → ℝ) (xs : List γ) (hne : xs ≠ []) :
    ∃ a rest, xs.Perm (a :: rest) ∧ ∀ b ∈ rest, f a ≤ f b := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons first tail ih =>
    by_cases hnil : tail = []
    · subst tail
      exact ⟨first, [], .refl _, by simp⟩
    · obtain ⟨m, rest, hperm, hmin⟩ := ih hnil
      rcases le_total (f first) (f m) with hfm | hmf
      · refine ⟨first, m :: rest, hperm.cons first, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfm
        · exact hfm.trans (hmin _ hx)
      · refine ⟨m, first :: rest, (hperm.cons first).trans (.swap _ _ _), ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hmf
        · exact hmin _ hx

/-- Every finite nonempty forest admits a complete greedy merge trace. -/
theorem exists_trace (w : α → ℝ) (forest : List (FullTree α)) (hne : forest ≠ []) :
    ∃ t, HuffmanTrace w forest t := by
  obtain ⟨l, rest, hperm, hl⟩ := remove_minimum (fun t : FullTree α => t.totalWeight w) forest hne
  by_cases hn : rest = []
  · subst rest
    obtain rfl := List.perm_singleton.mp hperm
    exact ⟨l, .done l⟩
  · obtain ⟨r, tail, hp, hr⟩ := remove_minimum (fun t : FullTree α => t.totalWeight w) rest hn
    have hpart := hperm.trans (hp.cons l)
    have hlength := hpart.length_eq
    have hdec : (l.fork r :: tail).length < forest.length := by
      simp only [List.length_cons] at hlength ⊢
      omega
    obtain ⟨t, ht⟩ := exists_trace w (l.fork r :: tail) (by simp)
    exact ⟨t, .join hpart (fun x hx =>
      ⟨hl x (hp.mem_iff.mpr (List.mem_cons_of_mem _ hx)), hr x hx⟩) ht⟩
termination_by forest.length
decreasing_by exact hdec

/-- The forest of singleton trees in any fixed enumeration of the source labels. -/
noncomputable def singletonTrees (s : Finset α) : List (FullTree α) :=
  s.toList.map FullTree.leaf

private theorem singletonLeaves (as : List α) :
    forestLeaves (as.map FullTree.leaf) = (as : Multiset α) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    change (FullTree.leaf a).leafBag + forestLeaves (rest.map FullTree.leaf) = _
    simp [ih, Multiset.singleton_add]

private theorem singletonCost (w : α → ℝ) (as : List α) :
    forestCost w (as.map FullTree.leaf) = 0 := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    change (FullTree.leaf a).costAt w 0 + forestCost w (rest.map FullTree.leaf) = 0
    simp [costAt, ih]

private theorem singletonWeights (w : α → ℝ) (as : List α) :
    forestWeights w (as.map FullTree.leaf) = (as : Multiset α).map w := by
  simp [forestWeights, List.map_map, Function.comp_def]

private theorem encodes_of_singleton_trace [DecidableEq α] {w : α → ℝ} {s : Finset α}
    {t : FullTree α} (ht : HuffmanTrace w (singletonTrees s) t) : t.Encodes s := by
  have hb := ht.preserves_leaves
  rw [singletonTrees, singletonLeaves] at hb
  have hp : t.labels.Perm s.toList := Multiset.coe_eq_coe.mp hb
  refine ⟨hp.nodup_iff.mpr (Finset.nodup_toList s), ?_⟩
  ext a
  simpa using (hp.mem_iff (a := a))

/-- Math Workspace anchor: #h-16140f6837e35fba

Every Huffman trace started from the distinct labels of a finite alphabet
returns a valid binary prefix code of minimum weighted length among all
binary prefix codes on those labels. The statement permits all tie choices.
-/
theorem huffman_optimal [DecidableEq α] {w : α → ℝ} {s : Finset α} (hs : s.Nonempty)
    (hw : ∀ a ∈ s, 0 ≤ w a) {t : FullTree α}
    (trace : HuffmanTrace w (singletonTrees s) t) :
    t.Encodes s ∧ IsPrefixCodeOn s t.word ∧
      ∀ code, IsPrefixCodeOn s code → t.cost s w ≤ prefixCost s w code := by
  have ht := encodes_of_singleton_trace trace
  refine ⟨ht, fun _ ha _ hb hab => ht.not_prefix_word ha hb hab, ?_⟩
  intro code hp
  obtain ⟨other, ho, hlen⟩ := compress_prefix_code hs hp
  have hb : (other.relabel w).leafBag = forestWeights w (singletonTrees s) := by
    have hperm : other.labels.Perm s.toList := by
      rw [← ho.2]
      exact (List.toFinset_toList ho.1).symm
    rw [leafBag_relabel, singletonTrees, singletonWeights]
    exact congrArg (fun bs : Multiset α => bs.map w) (Multiset.coe_eq_coe.mpr hperm)
  have hbest := trace.cost_le_comparator (other.relabel w) hb
  rw [ht.costAt_root, singletonTrees, singletonCost, zero_add, costAt_relabel,
    Function.id_comp, ho.costAt_root] at hbest
  exact hbest.trans (cost_le_prefixCost hw hlen)

/-- Dividing all weights by the same factor divides the weighted length by
that factor. -/
theorem prefixCost_div [DecidableEq α] (s : Finset α) (w : α → ℝ)
    (scale : ℝ) (code : α → List Bool) :
    prefixCost s (fun a => w a / scale) code = prefixCost s w code / scale := by
  simp only [prefixCost, div_eq_mul_inv]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- With positive weights, the same tree minimises mean length after normalising
the weights to a probability vector. -/
theorem huffman_normalised_optimal [DecidableEq α] {w : α → ℝ} {s : Finset α}
    (hs : s.Nonempty) (hw : ∀ a ∈ s, 0 < w a) {t : FullTree α}
    (trace : HuffmanTrace w (singletonTrees s) t) (code : α → List Bool)
    (hc : IsPrefixCodeOn s code) :
    let p a := w a / (∑ b ∈ s, w b)
    prefixCost s p t.word ≤ prefixCost s p code := by
  dsimp only
  simp only [prefixCost_div]
  apply div_le_div_of_nonneg_right _ (Finset.sum_pos hw hs).le
  exact (huffman_optimal hs (fun a ha => (hw a ha).le) trace).2.2 code hc

/-- Huffman's construction attains the minimum, starting from any nonempty
finite source alphabet. -/
theorem exists_huffman_optimal [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∃ t : FullTree α, HuffmanTrace w (singletonTrees s) t ∧ t.Encodes s ∧
      IsPrefixCodeOn s t.word ∧
      ∀ code, IsPrefixCodeOn s code → t.cost s w ≤ prefixCost s w code := by
  have hne : singletonTrees s ≠ [] := by
    intro h0
    have hcard := congrArg List.length h0
    simp [singletonTrees] at hcard
    exact hs.ne_empty hcard
  obtain ⟨t, htrace⟩ := exists_trace w (singletonTrees s) hne
  exact ⟨t, htrace, huffman_optimal hs hw htrace⟩

end MathLibrary.InformationTheory.PrefixCoding.HuffmanOptimality
