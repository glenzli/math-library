import MathLibrary.InformationTheory.PrefixCoding.Kraft
import MathLibrary.InformationTheory.PrefixCoding.WeightedTrees.Stability
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Pi

/-!
# From binary prefix codes to full trees

At a root, split the words by their first bit and remove those bits. A branch
with no words is discarded. The construction shortens only paths with
inessential edges and retains all source labels.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.FullTree

variable {α : Type*}

/-- The number of internal vertices of a full tree. -/
def internalVertices : FullTree α → ℕ
  | .leaf _ => 0
  | .fork l r => l.internalVertices + r.internalVertices + 1

/-- A nonempty full binary tree has one more leaf than internal vertex. -/
theorem internalVertices_add_one (t : FullTree α) :
    t.internalVertices + 1 = t.labels.length := by
  induction t with
  | leaf _ => rfl
  | fork l r ihl ihr =>
    simp only [internalVertices, labels, List.length_append]
    omega

private def comb : List α → α → FullTree α
  | [], a => .leaf a
  | b :: rest, a => .fork (.leaf a) (comb rest b)

private theorem comb_labels (a : α) (rest : List α) : (comb rest a).labels = a :: rest := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih => simp [comb, labels, ih]

variable [DecidableEq α]

theorem encodes_leaf (a : α) : (FullTree.leaf a).Encodes {a} := by
  simp [Encodes, labels]

/-- Joining trees with disjoint label sets gives a full tree for the union. -/
theorem Encodes.fork_union {l r : FullTree α} {s t : Finset α}
    (hl : l.Encodes s) (hr : r.Encodes t) (hd : Disjoint s t) :
    (l.fork r).Encodes (s ∪ t) := by
  refine ⟨List.nodup_append.mpr ⟨hl.1, hr.1, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst b
    exact Finset.disjoint_left.mp hd (hl.mem_labels.mp ha) (hr.mem_labels.mp hb)
  · ext a
    simp [labels, hl.mem_labels, hr.mem_labels]

private def firstBit (s : Finset α) (code : α → List Bool) (bit : Bool) : Finset α :=
  s.filter fun i => (code i).head? = some bit

omit [DecidableEq α] in
private theorem firstBit_subset (s : Finset α) (code : α → List Bool) (bit : Bool) :
    firstBit s code bit ⊆ s :=
  Finset.filter_subset _ _

omit [DecidableEq α] in
private theorem code_eq_cons_tail {s : Finset α} {code : α → List Bool} {bit : Bool} {i : α}
    (hi : i ∈ firstBit s code bit) : code i = bit :: (code i).tail := by
  have hh := (Finset.mem_filter.mp hi).2
  cases hci : code i with
  | nil => simp [hci] at hh
  | cons b w =>
    simp [hci] at hh
    subst b
    rfl

private theorem firstBit_union {s : Finset α} {code : α → List Bool}
    (hnil : ∀ a ∈ s, code a ≠ []) :
    firstBit s code false ∪ firstBit s code true = s := by
  ext a
  constructor
  · exact fun hm => (Finset.mem_union.mp hm).elim
      (fun hb => firstBit_subset s code false hb) (fun hb => firstBit_subset s code true hb)
  · intro ha
    cases hca : code a with
    | nil => exact (hnil a ha hca).elim
    | cons bit tail => cases bit <;> simp [firstBit, ha, hca]

omit [DecidableEq α] in
private theorem firstBit_disjoint (s : Finset α) (code : α → List Bool) :
    Disjoint (firstBit s code false) (firstBit s code true) := by
  refine Finset.disjoint_left.mpr fun a hl hr => ?_
  have hf : (code a).head? = some false := (Finset.mem_filter.mp hl).2
  have ht : (code a).head? = some true := (Finset.mem_filter.mp hr).2
  rw [hf] at ht
  contradiction

omit [DecidableEq α] in
private theorem tail_prefix {s : Finset α} {code : α → List Bool} (hp : IsPrefixCodeOn s code)
    (bit : Bool) : IsPrefixCodeOn (firstBit s code bit) (fun i => (code i).tail) := by
  intro a ha b hb hne hprefix
  apply hp a (firstBit_subset s code bit ha) b (firstBit_subset s code bit hb) hne
  rw [code_eq_cons_tail ha, code_eq_cons_tail hb]
  exact List.cons_prefix_cons.mpr ⟨rfl, hprefix⟩

private theorem singleton_of_empty_word {s : Finset α} {code : α → List Bool}
    (hp : IsPrefixCodeOn s code) {a : α} (ha : a ∈ s) (hz : code a = []) :
    s = {a} := by
  ext b
  rw [Finset.mem_singleton]
  refine ⟨fun hb => ?_, fun h => h ▸ ha⟩
  by_contra! hne
  exact hp a ha b hb hne.symm (hz ▸ List.nil_prefix)

private theorem compress_at_depth (depth : ℕ) :
    ∀ (s : Finset α) (code : α → List Bool), s.Nonempty → IsPrefixCodeOn s code →
      (∀ a ∈ s, (code a).length ≤ depth) →
      ∃ t : FullTree α, t.Encodes s ∧ ∀ a ∈ s, (t.word a).length ≤ (code a).length := by
  induction depth with
  | zero =>
    intro s code hs hp hlen
    obtain ⟨a, ha⟩ := hs
    have hz : code a = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hlen a ha))
    rw [singleton_of_empty_word hp ha hz]
    exact ⟨.leaf a, encodes_leaf a, by simp [word]⟩
  | succ depth ih =>
    intro s code hs hp hlen
    by_cases hzero : ∃ a ∈ s, code a = []
    · obtain ⟨a, ha, hz⟩ := hzero
      rw [singleton_of_empty_word hp ha hz]
      exact ⟨.leaf a, encodes_leaf a, by simp [word]⟩
    · let l := firstBit s code false
      let r := firstBit s code true
      have hu : l ∪ r = s := firstBit_union (fun a ha hz => hzero ⟨a, ha, hz⟩)
      have htail (bit : Bool) (a : α) (ha : a ∈ firstBit s code bit) : (code a).tail.length ≤ depth := by
        have hab := hlen a (firstBit_subset s code bit ha)
        have hcons : (code a).length = (code a).tail.length + 1 :=
          congrArg List.length (code_eq_cons_tail ha)
        omega
      have step (bit : Bool) (hpart : (firstBit s code bit).Nonempty) :
          ∃ t : FullTree α, t.Encodes (firstBit s code bit) ∧
            ∀ a ∈ firstBit s code bit, (t.word a).length ≤ (code a).tail.length :=
        ih _ _ hpart (tail_prefix hp bit) (htail bit)
      have hlength (bit : Bool) (a : α) (ha : a ∈ firstBit s code bit) :
          (code a).length = (code a).tail.length + 1 :=
        congrArg List.length (code_eq_cons_tail ha)
      by_cases hl : l.Nonempty <;> by_cases hr : r.Nonempty
      · obtain ⟨lt, hlt, hll⟩ := step false hl
        obtain ⟨rt, hrt, hrr⟩ := step true hr
        refine ⟨lt.fork rt, hu ▸ hlt.fork_union hrt (firstBit_disjoint s code), ?_⟩
        intro a ha
        have hh : a ∈ l ∪ r := hu ▸ ha
        rcases Finset.mem_union.mp hh with haLeft | haRight
        · rw [word, if_pos (hlt.mem_labels.mpr haLeft), List.length_cons, hlength false a haLeft]
          exact Nat.succ_le_succ (hll a haLeft)
        · have hn : a ∉ lt.labels := fun hhLeft =>
            Finset.disjoint_left.mp (firstBit_disjoint s code) (hlt.mem_labels.mp hhLeft) haRight
          rw [word, if_neg hn, List.length_cons, hlength true a haRight]
          exact Nat.succ_le_succ (hrr a haRight)
      · obtain ⟨t, ht, hlen'⟩ := step false hl
        have he : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
        have hls : l = s := by simpa [he] using hu
        refine ⟨t, hls ▸ ht, ?_⟩
        intro a ha
        have hai : a ∈ l := hls ▸ ha
        exact (hlen' a hai).trans (Nat.le_of_lt (by rw [hlength false a hai]; omega))
      · obtain ⟨t, ht, hlen'⟩ := step true hr
        have he : l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
        have hrs : r = s := by simpa [he] using hu
        refine ⟨t, hrs ▸ ht, ?_⟩
        intro a ha
        have hai : a ∈ r := hrs ▸ ha
        exact (hlen' a hai).trans (Nat.le_of_lt (by rw [hlength true a hai]; omega))
      · have he : l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
        have hf : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
        have hs0 : s = ∅ := by simpa [he, hf, eq_comm] using hu
        exact (hs.ne_empty hs0).elim

/-- Every prefix code on a nonempty finite alphabet can be shortened to paths in
a full binary tree, preserving the labels and never increasing any word length. -/
theorem compress_prefix_code {s : Finset α} (hs : s.Nonempty) {code : α → List Bool}
    (hp : IsPrefixCodeOn s code) :
    ∃ t : FullTree α, t.Encodes s ∧ ∀ a ∈ s, (t.word a).length ≤ (code a).length :=
  compress_at_depth (s.sup fun a => (code a).length) s code hs hp
    (fun _ ha => Finset.le_sup (f := fun a => (code a).length) ha)

/-- A finite nonempty alphabet admits a full tree. -/
theorem exists_encodes (s : Finset α) (hs : s.Nonempty) : ∃ t : FullTree α, t.Encodes s := by
  have hlist : s.toList ≠ [] := by
    intro he
    obtain ⟨a, ha⟩ := hs
    have hm : a ∈ s.toList := by simpa using ha
    simp [he] at hm
  obtain ⟨a, rest, hel⟩ := List.exists_cons_of_ne_nil hlist
  refine ⟨comb rest a, ?_⟩
  rw [Encodes, comb_labels, ← hel]
  exact ⟨Finset.nodup_toList s, by simp⟩

noncomputable section

/-- Weighted length of a binary code on a stated finite alphabet. -/
def prefixCost (s : Finset α) (w : α → ℝ) (code : α → List Bool) : ℝ :=
  ∑ a ∈ s, w a * (code a).length

theorem cost_le_prefixCost {t : FullTree α} {s : Finset α} {w : α → ℝ}
    {code : α → List Bool} (hw : ∀ a ∈ s, 0 ≤ w a)
    (hlen : ∀ a ∈ s, (t.word a).length ≤ (code a).length) :
    t.cost s w ≤ prefixCost s w code :=
  Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlen a ha) (hw a ha)

/-- If every weight is positive, shortening at least one word and lengthening
none strictly decreases the weighted cost. -/
theorem cost_lt_prefixCost_of_shorter {t : FullTree α} {s : Finset α} {w : α → ℝ}
    {code : α → List Bool} (hw : ∀ a ∈ s, 0 < w a)
    (hlen : ∀ a ∈ s, (t.word a).length ≤ (code a).length)
    (hshort : ∃ a ∈ s, (t.word a).length < (code a).length) :
    t.cost s w < prefixCost s w code := by
  refine Finset.sum_lt_sum (fun a ha =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlen a ha) (hw a ha).le) ?_
  obtain ⟨a, ha, hlt⟩ := hshort
  exact ⟨a, ha, mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (hw a ha)⟩

private theorem path_lt_card {t : FullTree α} {s : Finset α} (ht : t.Encodes s)
    {a : α} (ha : a ∈ s) : (t.word a).length < s.card := by
  cases t with
  | leaf b =>
    simpa [word] using Finset.card_pos.mpr (⟨a, ha⟩ : s.Nonempty)
  | fork l r =>
    have hcard := ht.card_eq
    have hl := l.labels_length_pos
    have hr := r.labels_length_pos
    simp only [labels, List.length_append] at hcard
    exact (ht.word_length_bounds (by omega) ha).2

/-- A minimum among full trees exists because the realised length vectors
form a nonempty subset of a finite type. -/
theorem exists_optimal_full_tree {s : Finset α} (hs : s.Nonempty) (w : α → ℝ) :
    ∃ t : FullTree α, t.IsOptimal s w := by
  classical
  let admissible : Finset (s → Fin s.card) := Finset.univ.filter fun f =>
    ∃ t : FullTree α, t.Encodes s ∧ ∀ a : s, (f a).val = (t.word a).length
  let score (f : s → Fin s.card) : ℝ :=
    ∑ a ∈ s, w a * (if ha : a ∈ s then (f ⟨a, ha⟩).val else 0)
  have recover (f : s → Fin s.card) (t : FullTree α)
      (he : ∀ a : s, (f a).val = (t.word a).length) : score f = t.cost s w := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [dif_pos ha, he ⟨a, ha⟩]
  have chooseVector (t : FullTree α) (ht : t.Encodes s) :
      ∃ f ∈ admissible, ∀ a : s, (f a).val = (t.word a).length := by
    let f (a : s) : Fin s.card := ⟨(t.word a).length, path_lt_card ht a.property⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨t₀, ht₀⟩ := exists_encodes s hs
  obtain ⟨f₀, hf₀, _⟩ := chooseVector t₀ ht₀
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image admissible score ⟨f₀, hf₀⟩
  obtain ⟨t, ht, he⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨t, ht, fun other ho => ?_⟩
  obtain ⟨g, hg, hgo⟩ := chooseVector other ho
  simpa only [recover f t he, recover g other hgo] using hmin g hg

/-- Math Workspace anchor: #h-032486ad759b12f1

For nonnegative weights and a nonempty finite alphabet, a full tree attains
the infimum over all binary prefix codes. Its paths give a valid code.
-/
theorem exists_optimal_prefix_tree {s : Finset α} (hs : s.Nonempty) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∃ t : FullTree α, t.Encodes s ∧ IsPrefixCodeOn s t.word ∧
      ∀ code, IsPrefixCodeOn s code → t.cost s w ≤ prefixCost s w code := by
  obtain ⟨t, ht⟩ := exists_optimal_full_tree hs w
  refine ⟨t, ht.1, fun _ ha _ hb hab => ht.1.not_prefix_word ha hb hab, ?_⟩
  intro code hc
  obtain ⟨other, hother, hlen⟩ := compress_prefix_code hs hc
  exact (ht.2 other hother).trans (cost_le_prefixCost hw hlen)

end

end MathLibrary.InformationTheory.PrefixCoding.FullTree
