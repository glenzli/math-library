import MathLibrary.InformationTheory.PrefixCoding.PrefixCompression.Compression

/-!
# Positions and costs in full binary trees

A tree context is a full binary tree with one subtree removed. Filling the hole
lets us compare leaf assignments while keeping every other branch unchanged.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.FullTree

variable {α β : Type*}

/-- The largest leaf depth. -/
def height : FullTree α → ℕ
  | .leaf _ => 0
  | .fork l r => max l.height r.height + 1

/-- The multiset of leaves, with multiplicities. -/
def leafBag (t : FullTree α) : Multiset α := t.labels

@[simp] theorem leafBag_leaf (a : α) : (FullTree.leaf a).leafBag = {a} := rfl

@[simp] theorem leafBag_fork (l r : FullTree α) : (l.fork r).leafBag = l.leafBag + r.leafBag := by
  simp [leafBag, labels]

/-- Apply a function to the labels, leaving the tree shape unchanged. -/
def relabel (f : α → β) : FullTree α → FullTree β
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (l.relabel f) (r.relabel f)

@[simp] theorem leafBag_relabel (t : FullTree α) (f : α → β) :
    (t.relabel f).leafBag = t.leafBag.map f := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp [relabel, ihl, ihr]

/-- Total weight of the leaves. -/
noncomputable def totalWeight (t : FullTree α) (w : α → ℝ) : ℝ :=
  (t.leafBag.map w).sum

@[simp] theorem totalWeight_leaf (a : α) (w : α → ℝ) :
    (FullTree.leaf a).totalWeight w = w a := by simp [totalWeight]

@[simp] theorem totalWeight_fork (l r : FullTree α) (w : α → ℝ) :
    (l.fork r).totalWeight w = l.totalWeight w + r.totalWeight w := by simp [totalWeight]

/-- Weighted path cost when the root is placed at depth d. -/
noncomputable def costAt (w : α → ℝ) : FullTree α → ℕ → ℝ
  | .leaf a, d => w a * d
  | .fork l r, d => l.costAt w (d + 1) + r.costAt w (d + 1)

@[simp] theorem costAt_relabel (t : FullTree α) (f : α → β) (w : β → ℝ) (d : ℕ) :
    (t.relabel f).costAt w d = t.costAt (w ∘ f) d := by
  induction t generalizing d with
  | leaf a => rfl
  | fork l r ihl ihr => simp [relabel, costAt, ihl, ihr]

theorem costAt_shift (t : FullTree α) (w : α → ℝ) (d k : ℕ) :
    t.costAt w (d + k) = t.costAt w d + t.totalWeight w * k := by
  induction t generalizing d with
  | leaf a => simp [costAt]; ring
  | fork l r ihl ihr =>
    simp only [costAt, totalWeight_fork]
    rw [show d + k + 1 = d + 1 + k by omega, ihl, ihr]
    ring

theorem costAt_root_fork (l r : FullTree α) (w : α → ℝ) :
    (l.fork r).costAt w 0 = l.costAt w 0 + r.costAt w 0 + (l.totalWeight w + r.totalWeight w) := by
  change l.costAt w (0 + 1) + r.costAt w (0 + 1) = _
  rw [costAt_shift, costAt_shift]
  ring

/-- The recursive weighted path cost equals the sum over the encoded labels. -/
theorem costAt_eq_sum [DecidableEq α] (t : FullTree α) (w : α → ℝ) (d : ℕ)
    (hn : t.labels.Nodup) :
    t.costAt w d = ∑ a ∈ t.labels.toFinset, w a * (((t.word a).length + d : ℕ) : ℝ) := by
  induction t generalizing d with
  | leaf a => simp [costAt, word, labels]
  | fork l r ihl ihr =>
    obtain ⟨hln, hrn, hd⟩ := List.nodup_append.mp hn
    have hdis : Disjoint l.labels.toFinset r.labels.toFinset := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      exact hd a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
    have hu : (l.fork r).labels.toFinset = l.labels.toFinset ∪ r.labels.toFinset := by
      ext a
      simp [labels]
    rw [costAt, ihl (d + 1) hln, ihr (d + 1) hrn, hu, Finset.sum_union hdis]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp only [word, if_pos (List.mem_toFinset.mp ha), List.length_cons]
      rw [show (l.word a).length + (d + 1) = (l.word a).length + 1 + d by omega]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hno : a ∉ l.labels := fun hh =>
        Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr hh) ha
      simp only [word, if_neg hno, List.length_cons]
      rw [show (r.word a).length + (d + 1) = (r.word a).length + 1 + d by omega]

theorem Encodes.costAt_root [DecidableEq α] {t : FullTree α} {s : Finset α}
    (ht : t.Encodes s) (w : α → ℝ) : t.costAt w 0 = t.cost s w := by
  simpa [ht.2, cost] using costAt_eq_sum t w 0 ht.1

/-- The given label has an occurrence at the given depth. -/
inductive LeafAt (a : α) : FullTree α → ℕ → Prop where
  | root : LeafAt a (.leaf a) 0
  | left {l r : FullTree α} {d : ℕ} : LeafAt a l d → LeafAt a (.fork l r) (d + 1)
  | right {l r : FullTree α} {d : ℕ} : LeafAt a r d → LeafAt a (.fork l r) (d + 1)

theorem LeafAt.mem {t : FullTree α} {a : α} {d : ℕ} (h : LeafAt a t d) : a ∈ t.leafBag := by
  induction h with
  | root => simp
  | left h ih => simpa only [leafBag_fork] using Multiset.mem_add.mpr (Or.inl ih)
  | right h ih => simpa only [leafBag_fork] using Multiset.mem_add.mpr (Or.inr ih)

theorem LeafAt.depth_le_height {t : FullTree α} {a : α} {d : ℕ} (h : LeafAt a t d) :
    d ≤ t.height := by
  induction h with
  | root => exact Nat.zero_le _
  | left h ih => exact Nat.add_le_add_right (ih.trans (le_max_left _ _)) 1
  | right h ih => exact Nat.add_le_add_right (ih.trans (le_max_right _ _)) 1

theorem LeafAt.word_length [DecidableEq α] {t : FullTree α} {a : α} {d : ℕ}
    (h : LeafAt a t d) (hn : t.labels.Nodup) : (t.word a).length = d := by
  induction h with
  | root => rfl
  | left h ih =>
    obtain ⟨hl, _, _⟩ := List.nodup_append.mp hn
    have hh : a ∈ _ := h.mem
    simp only [leafBag, Multiset.mem_coe] at hh
    simp [word, hh, ih hl]
  | right h ih =>
    rename_i l r d
    obtain ⟨_, hr, hd⟩ := List.nodup_append.mp hn
    have hh : a ∈ _ := h.mem
    simp only [leafBag, Multiset.mem_coe] at hh
    have ha : a ∉ l.labels := fun ha => hd a ha a hh rfl
    rw [word, if_neg ha, List.length_cons, ih hr]

/-- A full tree with one hole in place of a subtree. -/
inductive Context (α : Type*) where
  | hole
  | left (holeInLeft : Context α) (right : FullTree α)
  | right (left : FullTree α) (holeInRight : Context α)

namespace Context

/-- Insert a subtree at the hole. -/
def fill : Context α → FullTree α → FullTree α
  | .hole, t => t
  | .left c r, t => .fork (c.fill t) r
  | .right l c, t => .fork l (c.fill t)

/-- Depth of the hole. -/
def depth : Context α → ℕ
  | .hole => 0
  | .left c _ | .right _ c => c.depth + 1

/-- The leaves outside the hole. -/
def outside : Context α → Multiset α
  | .hole => 0
  | .left c r => c.outside + r.leafBag
  | .right l c => c.outside + l.leafBag

@[simp] theorem leafBag_fill (c : Context α) (t : FullTree α) :
    (c.fill t).leafBag = t.leafBag + c.outside := by
  induction c with
  | hole => simp [fill, outside]
  | left c r ih => simp [fill, outside, ih, add_assoc]
  | right l c ih => simp [fill, outside, ih]; ac_rfl

theorem fill_height_congr (c : Context α) {t u : FullTree α} (h : t.height = u.height) :
    (c.fill t).height = (c.fill u).height := by
  induction c with
  | hole => exact h
  | left c r ih => simp [fill, height, ih]
  | right l c ih => simp [fill, height, ih]

theorem leafAt_fill (c : Context α) {a : α} {t : FullTree α} {d : ℕ} (h : LeafAt a t d) :
    LeafAt a (c.fill t) (c.depth + d) := by
  induction c with
  | hole => simpa [fill, depth] using h
  | left c r ih =>
    have hh : LeafAt a (.fork (c.fill t) r) (c.depth + d + 1) := .left ih
    simpa [fill, depth, Nat.add_right_comm] using hh
  | right l c ih =>
    have hh : LeafAt a (.fork l (c.fill t)) (c.depth + d + 1) := .right ih
    simpa [fill, depth, Nat.add_right_comm] using hh

theorem costAt_fill_gap (c : Context α) (t u : FullTree α) (w : α → ℝ) (d : ℕ) :
    (c.fill t).costAt w d - (c.fill u).costAt w d =
      t.costAt w (d + c.depth) - u.costAt w (d + c.depth) := by
  induction c generalizing d with
  | hole => simp [fill, depth]
  | left c r ih =>
    simp only [fill, costAt, add_sub_add_right_eq_sub, ih, depth]
    rw [show d + 1 + c.depth = d + (c.depth + 1) by omega]
  | right l c ih =>
    simp only [fill, costAt, add_sub_add_left_eq_sub, ih, depth]
    rw [show d + 1 + c.depth = d + (c.depth + 1) by omega]

theorem exists_of_mem_leafBag {t : FullTree α} {a : α} (ha : a ∈ t.leafBag) :
    ∃ c : Context α, c.fill (.leaf a) = t := by
  induction t with
  | leaf b =>
    have hb : a = b := by simpa using ha
    subst b
    exact ⟨.hole, rfl⟩
  | fork l r ihl ihr =>
    rw [leafBag_fork, Multiset.mem_add] at ha
    rcases ha with hl | hr
    · obtain ⟨c, hc⟩ := ihl hl
      exact ⟨.left c r, by rw [fill, hc]⟩
    · obtain ⟨c, hc⟩ := ihr hr
      exact ⟨.right l c, by rw [fill, hc]⟩

/-- Data for replacing an existing leaf outside the hole by a new subtree. -/
structure ReplacesOutside (old next : Context α) (a : α) (subtree : FullTree α)
    (d : ℕ) : Prop where
  depth_eq : next.depth = old.depth
  bag_eq : next.outside + {a} = old.outside + subtree.leafBag
  location : ∀ filler, LeafAt a (old.fill filler) d
  same_height : subtree.height = 0 → ∀ filler, (next.fill filler).height = (old.fill filler).height
  cost_gap : ∀ filler w k,
    (next.fill filler).costAt w k - (old.fill filler).costAt w k =
      subtree.costAt w (k + d) - (FullTree.leaf a).costAt w (k + d)

/-- Replace one occurrence of a label outside the hole, keeping the hole depth
and recording the location and cost of the replacement. -/
theorem replaceOutside (c : Context α) {a : α} (ha : a ∈ c.outside) (subtree : FullTree α) :
    ∃ c' d, ReplacesOutside c c' a subtree d := by
  induction c with
  | hole => simp [outside] at ha
  | left c r ih =>
    rcases Multiset.mem_add.mp ha with hc | hr
    · obtain ⟨c', d, h⟩ := ih hc
      refine ⟨.left c' r, d + 1, ⟨?_, ?_, fun t => .left (h.location t), ?_, ?_⟩⟩
      · simp [depth, h.depth_eq]
      · change (c'.outside + r.leafBag) + {a} = (c.outside + r.leafBag) + subtree.leafBag
        calc
          _ = (c'.outside + {a}) + r.leafBag := by ac_rfl
          _ = _ := by rw [h.bag_eq]; ac_rfl
      · intro hz t
        simp [fill, height, h.same_height hz t]
      · intro t w k
        simp only [fill, costAt, add_sub_add_right_eq_sub]
        rw [h.cost_gap, show k + 1 + d = k + (d + 1) by omega]
        rfl
    · obtain ⟨q, hq⟩ := exists_of_mem_leafBag hr
      subst r
      refine ⟨.left c (q.fill subtree), q.depth + 1,
        ⟨rfl, ?_, fun _ => .right (q.leafAt_fill .root), ?_, ?_⟩⟩
      · simp only [outside, leafBag_fill, leafBag_leaf]
        ac_rfl
      · intro hz t
        have hh := q.fill_height_congr (t := subtree) (u := .leaf a) hz
        simp [fill, height, hh]
      · intro t w k
        simp only [fill, costAt, add_sub_add_left_eq_sub]
        rw [costAt_fill_gap, show k + 1 + q.depth = k + (q.depth + 1) by omega]
        rfl
  | right l c ih =>
    rcases Multiset.mem_add.mp ha with hc | hl
    · obtain ⟨c', d, h⟩ := ih hc
      refine ⟨.right l c', d + 1, ⟨?_, ?_, fun t => .right (h.location t), ?_, ?_⟩⟩
      · simp [depth, h.depth_eq]
      · change (c'.outside + l.leafBag) + {a} = (c.outside + l.leafBag) + subtree.leafBag
        calc
          _ = (c'.outside + {a}) + l.leafBag := by ac_rfl
          _ = _ := by rw [h.bag_eq]; ac_rfl
      · intro hz t
        simp [fill, height, h.same_height hz t]
      · intro t w k
        simp only [fill, costAt, add_sub_add_left_eq_sub]
        rw [h.cost_gap, show k + 1 + d = k + (d + 1) by omega]
        rfl
    · obtain ⟨q, hq⟩ := exists_of_mem_leafBag hl
      subst l
      refine ⟨.right (q.fill subtree) c, q.depth + 1,
        ⟨rfl, ?_, fun _ => .left (q.leafAt_fill .root), ?_, ?_⟩⟩
      · simp only [outside, leafBag_fill, leafBag_leaf]
        ac_rfl
      · intro hz t
        have hh := q.fill_height_congr (t := subtree) (u := .leaf a) hz
        simp [fill, height, hh]
      · intro t w k
        simp only [fill, costAt, add_sub_add_right_eq_sub]
        rw [costAt_fill_gap, show k + 1 + q.depth = k + (q.depth + 1) by omega]
        rfl

end Context

private theorem leaf_of_height_zero (t : FullTree α) (h : t.height = 0) :
    ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | fork l r => simp [height] at h

/-- Any full tree of positive height contains a pair of sibling leaves at
maximum depth. -/
theorem exists_deepest_siblings (t : FullTree α) (ht : 0 < t.height) :
    ∃ c : Context α, ∃ a b : α,
      t = c.fill (.fork (.leaf a) (.leaf b)) ∧ t.height = c.depth + 1 := by
  induction t with
  | leaf a => simp [height] at ht
  | fork l r ihl ihr =>
    rcases le_total l.height r.height with lr | rl
    · by_cases hr : r.height = 0
      · obtain ⟨a, rfl⟩ := leaf_of_height_zero l (by omega)
        obtain ⟨b, rfl⟩ := leaf_of_height_zero r hr
        exact ⟨.hole, a, b, rfl, rfl⟩
      · obtain ⟨c, a, b, hc, hd⟩ := ihr (by omega)
        refine ⟨.right l c, a, b, ?_, ?_⟩
        · rw [Context.fill, ← hc]
        · rw [height, max_eq_right lr, hd, Context.depth]
    · by_cases hl : l.height = 0
      · obtain ⟨b, rfl⟩ := leaf_of_height_zero r (by omega)
        obtain ⟨a, rfl⟩ := leaf_of_height_zero l hl
        exact ⟨.hole, a, b, rfl, rfl⟩
      · obtain ⟨c, a, b, hc, hd⟩ := ihl (by omega)
        refine ⟨.left c r, a, b, ?_, ?_⟩
        · rw [Context.fill, ← hc]
        · rw [height, max_eq_left rl, hd, Context.depth]

end MathLibrary.InformationTheory.PrefixCoding.FullTree
