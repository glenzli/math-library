import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted full prefix trees

Each leaf carries one source label. Left and right branches assign the bits
false and true. Fullness keeps the possible lengths between one and the number
of leaves minus one, which gives a centred bound on the cost of a mismatched tree.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding

/-- A labelled full binary tree. A one-symbol alphabet may use a single leaf. -/
inductive FullTree (α : Type*) where
  | leaf (label : α)
  | fork (left right : FullTree α)

namespace FullTree

variable {α : Type*}

/-- The labels of the leaves, in left-to-right order. -/
def labels : FullTree α → List α
  | .leaf a => [a]
  | .fork left right => left.labels ++ right.labels

theorem labels_length_pos : ∀ t : FullTree α, 0 < t.labels.length
  | .leaf _ => by simp [labels]
  | .fork left right => by
      simp only [labels, List.length_append]
      exact Nat.add_pos_left (labels_length_pos left) _

private theorem shape_of_one_leaf (t : FullTree α) (h : t.labels.length = 1) :
    ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | fork left right =>
    have hl := labels_length_pos left
    have hr := labels_length_pos right
    simp only [labels, List.length_append] at h
    omega

private theorem shape_of_two_leaves (t : FullTree α) (h : t.labels.length = 2) :
    ∃ a b, t = .fork (.leaf a) (.leaf b) := by
  cases t with
  | leaf a => simp [labels] at h
  | fork left right =>
    have hl := labels_length_pos left
    have hr := labels_length_pos right
    simp only [labels, List.length_append] at h
    obtain ⟨a, rfl⟩ := shape_of_one_leaf left (by omega)
    obtain ⟨b, rfl⟩ := shape_of_one_leaf right (by omega)
    exact ⟨a, b, rfl⟩

private theorem shape_of_three_leaves (t : FullTree α) (h : t.labels.length = 3) :
    ∃ a b c, t = .fork (.leaf a) (.fork (.leaf b) (.leaf c)) ∨
      t = .fork (.fork (.leaf b) (.leaf c)) (.leaf a) := by
  cases t with
  | leaf a => simp [labels] at h
  | fork left right =>
    have hl := labels_length_pos left
    have hr := labels_length_pos right
    simp only [labels, List.length_append] at h
    by_cases hleft : left.labels.length = 1
    · obtain ⟨a, rfl⟩ := shape_of_one_leaf left hleft
      obtain ⟨b, c, rfl⟩ := shape_of_two_leaves right (by omega)
      exact ⟨a, b, c, Or.inl rfl⟩
    · obtain ⟨b, c, rfl⟩ := shape_of_two_leaves left (by omega)
      obtain ⟨a, rfl⟩ := shape_of_one_leaf right (by omega)
      exact ⟨a, b, c, Or.inr rfl⟩

variable [DecidableEq α]

/-- The path to a leaf with the given label. This is used on labels of the tree. -/
def word : FullTree α → α → List Bool
  | .leaf _, _ => []
  | .fork left right, a =>
      if a ∈ left.labels then false :: left.word a else true :: right.word a

/-- Every source label occurs once and there are no extra leaves. -/
def Encodes (t : FullTree α) (alphabet : Finset α) : Prop :=
  t.labels.Nodup ∧ t.labels.toFinset = alphabet

theorem Encodes.mem_labels {t : FullTree α} {alphabet : Finset α} (h : t.Encodes alphabet)
    {a : α} : a ∈ t.labels ↔ a ∈ alphabet := by
  rw [← h.2, List.mem_toFinset]

theorem Encodes.card_eq {t : FullTree α} {alphabet : Finset α} (h : t.Encodes alphabet) :
    t.labels.length = alphabet.card := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

private theorem not_prefix_word_of_nodup (t : FullTree α) (h : t.labels.Nodup)
    {a b : α} (ha : a ∈ t.labels) (hb : b ∈ t.labels) (hne : a ≠ b) :
    ¬ t.word a <+: t.word b := by
  induction t with
  | leaf c =>
    have hac : a = c := by simpa [labels] using ha
    have hbc : b = c := by simpa [labels] using hb
    exact (hne (hac.trans hbc.symm)).elim
  | fork left right ihl ihr =>
    obtain ⟨hleft, hright, _⟩ := List.nodup_append.mp h
    simp only [labels, List.mem_append] at ha hb
    by_cases hal : a ∈ left.labels <;> by_cases hbl : b ∈ left.labels
    · simpa [word, hal, hbl] using ihl hleft hal hbl
    · simp [word, hal, hbl]
    · simp [word, hal, hbl]
    · simpa [word, hal, hbl] using ihr hright (ha.resolve_left hal) (hb.resolve_left hbl)

/-- Distinct source labels in a full prefix tree have incomparable bit paths. -/
theorem Encodes.not_prefix_word {t : FullTree α} {alphabet : Finset α} (h : t.Encodes alphabet)
    {a b : α} (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hne : a ≠ b) :
    ¬ t.word a <+: t.word b :=
  not_prefix_word_of_nodup t h.1 (h.mem_labels.mpr ha) (h.mem_labels.mpr hb) hne

private theorem word_length_lt_labels (t : FullTree α) {a : α} (ha : a ∈ t.labels) :
    (t.word a).length < t.labels.length := by
  induction t with
  | leaf _ => simp [word, labels]
  | fork left right ihl ihr =>
    simp only [labels, List.mem_append] at ha
    by_cases hal : a ∈ left.labels
    · have hlt := ihl hal
      have hpos := labels_length_pos right
      simp only [word, if_pos hal, List.length_cons, labels, List.length_append]
      omega
    · have hlt := ihr (ha.resolve_left hal)
      have hpos := labels_length_pos left
      simp only [word, if_neg hal, List.length_cons, labels, List.length_append]
      omega

/-- For a full tree with K ≥ 2 distinct leaves, every source word has length in [1,K-1]. -/
theorem Encodes.word_length_bounds {t : FullTree α} {alphabet : Finset α}
    (h : t.Encodes alphabet) (hsize : 2 ≤ alphabet.card) {a : α} (ha : a ∈ alphabet) :
    1 ≤ (t.word a).length ∧ (t.word a).length < alphabet.card := by
  refine ⟨?_, h.card_eq ▸ word_length_lt_labels t (h.mem_labels.mpr ha)⟩
  cases t with
  | leaf x =>
    have hcard := h.card_eq
    simp [labels] at hcard
    omega
  | fork left right =>
    by_cases hal : a ∈ left.labels <;> simp [word, hal]

noncomputable section

/-- Weighted average code length on the stated source alphabet. -/
def cost (t : FullTree α) (alphabet : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ alphabet, p a * (t.word a).length

/-- Optimal cost among full trees encoding the same alphabet. -/
def IsOptimal (t : FullTree α) (alphabet : Finset α) (p : α → ℝ) : Prop :=
  t.Encodes alphabet ∧ ∀ other : FullTree α, other.Encodes alphabet → t.cost alphabet p ≤ other.cost alphabet p

/-- Moving weights of equal total changes the cost of any one full tree by at most
half its allowed length range times the sum of absolute weight differences. -/
theorem cost_change_bound {t : FullTree α} {alphabet : Finset α}
    (h : t.Encodes alphabet) (hsize : 2 ≤ alphabet.card) (p q : α → ℝ)
    (htotal : ∑ a ∈ alphabet, p a = ∑ a ∈ alphabet, q a) :
    |t.cost alphabet p - t.cost alphabet q| ≤
      ((alphabet.card : ℝ) - 2) / 2 * ∑ a ∈ alphabet, |p a - q a| := by
  have hmass : ∑ a ∈ alphabet, (p a - q a) = 0 := by
    rw [Finset.sum_sub_distrib, htotal, sub_self]
  have hshift : t.cost alphabet p - t.cost alphabet q =
      ∑ a ∈ alphabet, (p a - q a) * ((t.word a).length - (alphabet.card : ℝ) / 2) := by
    unfold cost
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, zero_mul, sub_zero]
  rw [hshift]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨hlo, hhi⟩ := h.word_length_bounds hsize ha
  have hlower : (1 : ℝ) ≤ (t.word a).length := by exact_mod_cast hlo
  have hupper : ((t.word a).length : ℝ) + 1 ≤ (alphabet.card : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hhi)
  have hd : |(t.word a).length - (alphabet.card : ℝ) / 2| ≤
      ((alphabet.card : ℝ) - 2) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, mul_comm (((alphabet.card : ℝ) - 2) / 2)]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

/-- Math Workspace anchor: #h-7694c9e434633fc0

If the two full trees minimize the costs for their respective weights, switching
to the second tree under the first weights has nonnegative excess cost bounded
by (K−2) times the total absolute weight error.
-/
theorem optimal_cost_regret {alphabet : Finset α} (hsize : 2 ≤ alphabet.card)
    {p q : α → ℝ} (htotal : ∑ a ∈ alphabet, p a = ∑ a ∈ alphabet, q a)
    {tp tq : FullTree α} (hp : tp.IsOptimal alphabet p) (hq : tq.IsOptimal alphabet q) :
    let excess := tq.cost alphabet p - tp.cost alphabet p
    0 ≤ excess ∧ excess ≤ ((alphabet.card : ℝ) - 2) * ∑ a ∈ alphabet, |p a - q a| := by
  dsimp only
  refine ⟨sub_nonneg.mpr (hp.2 tq hq.1), ?_⟩
  have hp' := abs_le.mp (cost_change_bound hp.1 hsize p q htotal)
  have hq' := abs_le.mp (cost_change_bound hq.1 hsize p q htotal)
  calc
    _ = (tq.cost alphabet p - tq.cost alphabet q) +
        (tq.cost alphabet q - tp.cost alphabet q) +
        (tp.cost alphabet q - tp.cost alphabet p) := by ring
    _ ≤ ((alphabet.card : ℝ) - 2) / 2 * (∑ a ∈ alphabet, |p a - q a|) + 0 +
        ((alphabet.card : ℝ) - 2) / 2 * (∑ a ∈ alphabet, |p a - q a|) := by
      exact add_le_add (add_le_add hq'.2 (sub_nonpos.mpr (hq.2 tp hp.1))) (by linarith [hp'.1])
    _ = _ := by ring

private theorem three_leaf_lengths {t : FullTree α} {alphabet : Finset α}
    (ht : t.Encodes alphabet) (hsize : alphabet.card = 3) :
    ∃ a ∈ alphabet, ∀ b ∈ alphabet, (t.word b).length = if b = a then 1 else 2 := by
  obtain ⟨a, b, c, rfl | rfl⟩ := shape_of_three_leaves t (ht.card_eq.trans hsize)
  · refine ⟨a, ht.mem_labels.mp (by simp [labels]), ?_⟩
    intro i _
    by_cases hia : i = a
    · subst i
      simp [word, labels]
    · simp only [word, labels, List.mem_singleton, if_neg hia, List.length_cons]
      split <;> rfl
  · refine ⟨a, ht.mem_labels.mp (by simp [labels]), ?_⟩
    intro i hi
    by_cases hia : i = a
    · subst i
      have hleft : a ∉ (FullTree.fork (.leaf b) (.leaf c)).labels := by
        intro ha
        exact ((List.nodup_append.mp ht.1).2.2 a ha a (by simp [labels])) rfl
      simp [word, hleft]
    · have hleft : i ∈ (FullTree.fork (.leaf b) (.leaf c)).labels :=
        (List.mem_append.mp (ht.mem_labels.mpr hi)).resolve_right (by simpa [labels] using hia)
      rw [word, if_pos hleft, if_neg hia]
      by_cases hib : i = b <;> simp [word, labels, hib]

private theorem cost_of_three_leaves {t : FullTree α} {alphabet : Finset α}
    (ht : t.Encodes alphabet) (hsize : alphabet.card = 3) :
    ∃ a ∈ alphabet, ∀ w : α → ℝ,
      t.cost alphabet w = 2 * (∑ b ∈ alphabet, w b) - w a := by
  obtain ⟨a, ha, hdepth⟩ := three_leaf_lengths ht hsize
  refine ⟨a, ha, fun w => ?_⟩
  calc
    t.cost alphabet w = ∑ b ∈ alphabet, (2 * w b - if b = a then w b else 0) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hdepth b hb]
      by_cases he : b = a <;> simp [he] <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ha]

private def exampleP : Fin 3 → ℝ := ![45 / 100, 40 / 100, 15 / 100]
private def exampleQ : Fin 3 → ℝ := ![39 / 100, 46 / 100, 15 / 100]

/-- A three-leaf tree putting the first symbol at depth one. -/
def firstShort : FullTree (Fin 3) := .fork (.leaf 0) (.fork (.leaf 1) (.leaf 2))

/-- A three-leaf tree putting the second symbol at depth one. -/
def secondShort : FullTree (Fin 3) := .fork (.leaf 1) (.fork (.leaf 0) (.leaf 2))

/-- Math Workspace anchor: #h-7e541df54138fc01

The probability vectors in the three-symbol example choose different shallow
leaves. Their true costs are 1.55 and 1.60 bits. The excess of 0.05 bits is
strictly smaller than the general upper bound of 0.12 bits.
-/
theorem three_symbol_regret_example :
    let s : Finset (Fin 3) := Finset.univ
    let p : Fin 3 → ℝ := ![45 / 100, 40 / 100, 15 / 100]
    let q : Fin 3 → ℝ := ![39 / 100, 46 / 100, 15 / 100]
    firstShort.IsOptimal s p ∧ secondShort.IsOptimal s q ∧
      firstShort.cost s p = 155 / 100 ∧ secondShort.cost s p = 160 / 100 ∧
      secondShort.cost s p - firstShort.cost s p = 5 / 100 ∧
      ((s.card : ℝ) - 2) * (∑ a ∈ s, |p a - q a|) = 12 / 100 ∧
      secondShort.cost s p - firstShort.cost s p < ((s.card : ℝ) - 2) * (∑ a ∈ s, |p a - q a|) := by
  let s : Finset (Fin 3) := Finset.univ
  change firstShort.IsOptimal s exampleP ∧ secondShort.IsOptimal s exampleQ ∧ _
  have hfirst : firstShort.Encodes s := by unfold Encodes; decide
  have hsecond : secondShort.Encodes s := by unfold Encodes; decide
  have hs : s.card = 3 := by decide
  have hpsum : ∑ a ∈ s, exampleP a = 1 := by norm_num [s, exampleP, Fin.sum_univ_succ]
  have hqsum : ∑ a ∈ s, exampleQ a = 1 := by norm_num [s, exampleQ, Fin.sum_univ_succ]
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  have hpcost : firstShort.cost s exampleP = 155 / 100 := by
    norm_num [cost, s, exampleP, firstShort, word, labels, hne21, Fin.sum_univ_succ]
  have hqcost : secondShort.cost s exampleQ = 154 / 100 := by
    norm_num [cost, s, exampleQ, secondShort, word, labels, hne21, Fin.sum_univ_succ]
  have htrue : secondShort.cost s exampleP = 160 / 100 := by
    norm_num [cost, s, exampleP, secondShort, word, labels, hne21, Fin.sum_univ_succ]
  have hdiff : ((s.card : ℝ) - 2) * (∑ a ∈ s, |exampleP a - exampleQ a|) = 12 / 100 := by
    norm_num [hs, s, exampleP, exampleQ, Fin.sum_univ_succ, abs_of_nonneg, abs_of_nonpos]
  have hoptP : firstShort.IsOptimal s exampleP := by
    refine ⟨hfirst, fun t ht => ?_⟩
    obtain ⟨a, _, hcost⟩ := cost_of_three_leaves ht hs
    rw [hpcost, hcost, hpsum]
    fin_cases a <;> norm_num [exampleP]
  have hoptQ : secondShort.IsOptimal s exampleQ := by
    refine ⟨hsecond, fun t ht => ?_⟩
    obtain ⟨a, _, hcost⟩ := cost_of_three_leaves ht hs
    rw [hqcost, hcost, hqsum]
    fin_cases a <;> norm_num [exampleQ]
  have hgap : secondShort.cost s exampleP - firstShort.cost s exampleP = 5 / 100 := by
    rw [hpcost, htrue]
    norm_num
  have hstrict : secondShort.cost s exampleP - firstShort.cost s exampleP <
      ((s.card : ℝ) - 2) * (∑ a ∈ s, |exampleP a - exampleQ a|) := by
    rw [hgap, hdiff]
    norm_num
  exact ⟨hoptP, hoptQ, hpcost, htrue, hgap, hdiff, hstrict⟩

end

end FullTree

end MathLibrary.InformationTheory.PrefixCoding
