import MathLibrary.InformationTheory.PrefixCoding.HuffmanOptimality.Greedy

/-!
# The depth profile of a uniform optimal prefix tree

Replace a deepest sibling pair by one leaf, and split a shortest leaf to put
back the removed label. If the two depths differ by at least two, the total
length drops. Kraft equality then determines both multiplicities.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.FullTree

variable {α : Type*} [DecidableEq α]

theorem Encodes.word_length_le_height {t : FullTree α} {s : Finset α}
    (ht : t.Encodes s) {a : α} (ha : a ∈ s) : (t.word a).length ≤ t.height := by
  obtain ⟨c, hc⟩ := Context.exists_of_mem_leafBag (t := t) (ht.mem_labels.mpr ha)
  have hl := c.leafAt_fill (LeafAt.root (a := a))
  rw [hc] at hl
  rw [hl.word_length ht.1]
  exact hl.depth_le_height

/-- Merging a deepest pair and splitting a shallower leaf produces a cheaper
tree whenever its depth is at least two below the deepest leaves. -/
theorem merge_deep_split_shallow {t : FullTree α} {s : Finset α} (ht : t.Encodes s)
    {q : α} (hq : q ∈ s) (hgap : (t.word q).length + 1 < t.height) :
    ∃ u : FullTree α, u.Encodes s ∧ u.cost s (fun _ => 1) < t.cost s (fun _ => 1) := by
  have hpos : 0 < t.height := by omega
  obtain ⟨c, a, b, ht_eq, hh⟩ := exists_deepest_siblings t hpos
  change t = c.fill (siblings a b) at ht_eq
  subst t
  have hleft : LeafAt a (siblings a b) 1 := .left .root
  have hright : LeafAt b (siblings a b) 1 := .right .root
  have hlenA := (c.leafAt_fill hleft).word_length ht.1
  have hlenB := (c.leafAt_fill hright).word_length ht.1
  have hqa : q ≠ a := by
    intro h
    subst q
    omega
  have hqb : q ≠ b := by
    intro h
    subst q
    omega
  have hqout : q ∈ c.outside := by
    have hm : q ∈ (c.fill (siblings a b)).leafBag := ht.mem_labels.mpr hq
    simpa [siblings, Multiset.mem_add, hqa, hqb] using hm
  obtain ⟨c', d, h⟩ := c.replaceOutside hqout (siblings q b)
  let u := c'.fill (.leaf a)
  have houtside : c'.outside = c.outside + {b} := by
    apply add_right_cancel (b := ({q} : Multiset α))
    calc
      c'.outside + {q} = c.outside + ({q} + {b}) := by
        simpa [siblings] using h.bag_eq
      _ = _ := by ac_rfl
  have huBag : u.leafBag = (c.fill (siblings a b)).leafBag := by
    simp only [u, Context.leafBag_fill, houtside, leafBag_leaf, siblings, leafBag_fork]
    ac_rfl
  have hperm : u.labels.Perm (c.fill (siblings a b)).labels := Multiset.coe_eq_coe.mp huBag
  have hu : u.Encodes s := by
    refine ⟨hperm.nodup_iff.mpr ht.1, ?_⟩
    ext a
    simpa only [List.mem_toFinset, ht.mem_labels] using (hperm.mem_iff (a := a))
  have near := (h.location (siblings a b)).word_length ht.1
  have hd : (d : ℝ) < c.depth := by exact_mod_cast (show d < c.depth by omega)
  have hsplit := h.cost_gap (.leaf a) (fun _ : α => (1 : ℝ)) 0
  have hcollapse := c.costAt_fill_gap (.leaf a) (siblings a b) (fun _ : α => (1 : ℝ)) 0
  refine ⟨u, hu, ?_⟩
  rw [← hu.costAt_root, ← ht.costAt_root]
  unfold u
  simp only [siblings, costAt, Nat.zero_add, one_mul] at hsplit hcollapse ⊢
  push_cast at hsplit hcollapse
  linarith

/-- With equal weights, an optimum uses only the shortest depth and its successor. -/
theorem optimal_equal_weights_adjacent {t : FullTree α} {s : Finset α}
    (hs : s.Nonempty) (ht : t.IsOptimal s (fun _ => 1)) :
    ∃ q ∈ s, ∀ a ∈ s,
      (t.word a).length = (t.word q).length ∨ (t.word a).length = (t.word q).length + 1 := by
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image s (fun a => (t.word a).length) hs
  have hheight : t.height ≤ (t.word q).length + 1 := by
    by_contra! h
    obtain ⟨u, hu, hcost⟩ := merge_deep_split_shallow ht.1 hq h
    exact (not_lt_of_ge (ht.2 u hu)) hcost
  refine ⟨q, hq, fun a ha => ?_⟩
  have hlo := hmin a ha
  have hhi := (ht.1.word_length_le_height ha).trans hheight
  omega

private theorem kraft_eq_one_of_nodup (t : FullTree α) (hn : t.labels.Nodup) :
    kraftSum t.labels.toFinset (fun a => (t.word a).length) = 1 := by
  induction t with
  | leaf a => simp [kraftSum, labels, word]
  | fork l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append.mp hn
    have hdis : Disjoint l.labels.toFinset r.labels.toFinset := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      exact hd a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
    have hu : (l.fork r).labels.toFinset = l.labels.toFinset ∪ r.labels.toFinset := by
      ext a
      simp [labels]
    have hleft : kraftSum l.labels.toFinset (fun a => ((l.fork r).word a).length) =
        (1 / 2 : ℝ) * kraftSum l.labels.toFinset (fun a => (l.word a).length) := by
      unfold kraftSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [word, if_pos (List.mem_toFinset.mp ha), List.length_cons, pow_succ]
      exact mul_comm _ _
    have hright : kraftSum r.labels.toFinset (fun a => ((l.fork r).word a).length) =
        (1 / 2 : ℝ) * kraftSum r.labels.toFinset (fun a => (r.word a).length) := by
      unfold kraftSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hno : a ∉ l.labels := fun hh =>
        Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr hh) ha
      simp only [word, if_neg hno, List.length_cons, pow_succ]
      exact mul_comm _ _
    have hsplit : kraftSum (l.fork r).labels.toFinset (fun a => ((l.fork r).word a).length) =
        kraftSum l.labels.toFinset (fun a => ((l.fork r).word a).length) +
          kraftSum r.labels.toFinset (fun a => ((l.fork r).word a).length) := by
      unfold kraftSum
      rw [hu, Finset.sum_union hdis]
    rw [hsplit, hleft, hright, ihl hl, ihr hr]
    norm_num

/-- A full binary tree has Kraft sum one. -/
theorem Encodes.kraft_eq_one {t : FullTree α} {s : Finset α} (ht : t.Encodes s) :
    kraftSum s (fun a => (t.word a).length) = 1 := by
  rw [← ht.2]
  exact kraft_eq_one_of_nodup t ht.1

/-- The number of words of the indicated depth on the source alphabet. -/
def depthCount (t : FullTree α) (s : Finset α) (d : ℕ) : ℕ :=
  (s.filter fun a => (t.word a).length = d).card

private theorem counts_at_adjacent_depths {t : FullTree α} {s : Finset α} (ht : t.Encodes s)
    (d : ℕ) (hadj : ∀ a ∈ s, (t.word a).length = d ∨ (t.word a).length = d + 1) :
    t.depthCount s d + t.depthCount s (d + 1) = s.card ∧
      2 * t.depthCount s d + t.depthCount s (d + 1) = 2 ^ (d + 1) := by
  let shallow := s.filter fun a => (t.word a).length = d
  let deep := s.filter fun a => (t.word a).length = d + 1
  have hu : shallow ∪ deep = s := by
    ext a
    simp only [shallow, deep, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro ha
      rcases hadj a ha with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h⟩
  have hdis : Disjoint shallow deep := by
    refine Finset.disjoint_left.mpr fun a h₁ h₂ => ?_
    have hshort := (Finset.mem_filter.mp h₁).2
    have hlong := (Finset.mem_filter.mp h₂).2
    omega
  have hcard : shallow.card + deep.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdis, hu]
  have hsh : kraftSum shallow (fun a => (t.word a).length) =
      (shallow.card : ℝ) * (1 / 2 : ℝ) ^ d := by
    calc
      _ = ∑ _ ∈ shallow, (1 / 2 : ℝ) ^ d :=
        Finset.sum_congr rfl fun a ha => by simp only [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp
  have hdeep : kraftSum deep (fun a => (t.word a).length) =
      (deep.card : ℝ) * (1 / 2 : ℝ) ^ (d + 1) := by
    calc
      _ = ∑ _ ∈ deep, (1 / 2 : ℝ) ^ (d + 1) :=
        Finset.sum_congr rfl fun a ha => by simp only [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp
  have hmass : (shallow.card : ℝ) * (1 / 2 : ℝ) ^ d +
      (deep.card : ℝ) * (1 / 2 : ℝ) ^ (d + 1) = 1 := by
    have hK := ht.kraft_eq_one
    rw [← hu] at hK
    unfold kraftSum at hK
    rw [Finset.sum_union hdis] at hK
    exact (congrArg₂ (· + ·) hsh hdeep).symm.trans hK
  have hsPow : (2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ d = 2 := by
    rw [one_div, inv_pow, pow_succ]
    calc
      _ = ((2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹) * 2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  have hdPow : (2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1) = 1 := by
    rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  have hscale : (2 : ℝ) ^ (d + 1) = 2 * (shallow.card : ℝ) + (deep.card : ℝ) := by
    calc
      _ = (2 : ℝ) ^ (d + 1) * 1 := (mul_one _).symm
      _ = (2 : ℝ) ^ (d + 1) * ((shallow.card : ℝ) * (1 / 2 : ℝ) ^ d +
          (deep.card : ℝ) * (1 / 2 : ℝ) ^ (d + 1)) := by rw [hmass]
      _ = ((2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ d) * shallow.card +
          ((2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1)) * deep.card := by ring
      _ = _ := by rw [hsPow, hdPow, one_mul]
  exact ⟨hcard, by simpa only [depthCount] using (show 2 * shallow.card + deep.card = 2 ^ (d + 1) by
    exact_mod_cast hscale.symm)⟩

/-- Math Workspace anchor: #h-6fbd4b18c9d64d05

In a uniform optimal tree, the shallow depth is floor(log₂ K). The numbers of
leaves at this depth and the next are 2^(d+1)-K and 2K-2^(d+1).
If K is a power of two, there are no leaves at the next depth.
-/
theorem optimal_uniform_depth_counts {t : FullTree α} {s : Finset α} (hs : 2 ≤ s.card)
    (ht : t.IsOptimal s (fun _ => (1 : ℝ) / s.card)) :
    let d := s.card.log2
    (∀ a ∈ s, (t.word a).length = d ∨ (t.word a).length = d + 1) ∧
      t.depthCount s d = 2 ^ (d + 1) - s.card ∧
      t.depthCount s (d + 1) = 2 * s.card - 2 ^ (d + 1) ∧
      ∀ k : ℕ, s.card = 2 ^ k → d = k ∧ t.depthCount s (d + 1) = 0 := by
  have hscale (v : FullTree α) :
      v.cost s (fun _ => (1 : ℝ) / s.card) = v.cost s (fun _ => 1) / (s.card : ℝ) :=
    HuffmanOptimality.prefixCost_div s (fun _ => 1) s.card v.word
  have hunit : t.IsOptimal s (fun _ => 1) := by
    refine ⟨ht.1, fun u hu => ?_⟩
    have hbase := ht.2 u hu
    rw [hscale t, hscale u] at hbase
    exact (div_le_div_iff_of_pos_right (by exact_mod_cast (show 0 < s.card by omega))).mp hbase
  have hnonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, hq, hadj⟩ := optimal_equal_weights_adjacent hnonempty hunit
  let shallow := (t.word q).length
  obtain ⟨hcard, hpow⟩ := counts_at_adjacent_depths ht.1 shallow hadj
  have hpositive : 0 < t.depthCount s shallow :=
    Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  have hmul : 2 ^ (shallow + 1) = 2 ^ shallow * 2 := pow_succ _ _
  have hlog : s.card.log2 = shallow :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  dsimp only
  rw [hlog]
  refine ⟨hadj, by omega, by omega, ?_⟩
  intro k hk
  have hek : s.card.log2 = k := by rw [hk, Nat.log2_two_pow]
  have hdk := hlog.symm.trans hek
  refine ⟨hdk, ?_⟩
  have he : s.card = 2 ^ shallow := by rwa [hdk]
  omega

end MathLibrary.InformationTheory.PrefixCoding.FullTree
