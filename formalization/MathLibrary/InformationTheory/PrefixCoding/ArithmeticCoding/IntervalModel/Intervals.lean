import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional arithmetic intervals

Rows are indexed by the already decoded prefix. A zero-probability symbol
has an empty half-open child interval, so it is never chosen by the decoder.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

/-- Normalised nonnegative symbol probabilities after each history. -/
structure ConditionalTable (α : Type*) [Fintype α] where
  probability : List α → α → ℝ
  nonneg : ∀ history a, 0 ≤ probability history a
  total : ∀ history, ∑ a, probability history a = 1

/-- The endpoints of a half-open interval. Equal endpoints represent the empty interval. -/
structure ArithmeticInterval where
  lower : ℝ
  upper : ℝ

namespace ArithmeticInterval

def region (I : ArithmeticInterval) : Set ℝ := Set.Ico I.lower I.upper

def width (I : ArithmeticInterval) : ℝ := I.upper - I.lower

def Ordered (I : ArithmeticInterval) : Prop := I.lower ≤ I.upper

def unit : ArithmeticInterval := ⟨0, 1⟩

theorem unit_ordered : unit.Ordered := by norm_num [Ordered, unit]

theorem unit_width : unit.width = 1 := by norm_num [width, unit]

end ArithmeticInterval

namespace ConditionalTable

variable {α : Type*} [Fintype α]

noncomputable section

/-- Conditional product for a suffix, starting at the specified history. -/
def massFrom (Q : ConditionalTable α) : List α → List α → ℝ
  | _, [] => 1
  | h, a :: rest => Q.probability h a * Q.massFrom (h ++ [a]) rest

def mass (Q : ConditionalTable α) (word : List α) : ℝ := Q.massFrom [] word

theorem massFrom_append (Q : ConditionalTable α) (h left right : List α) :
    Q.massFrom h (left ++ right) =
      Q.massFrom h left * Q.massFrom (h ++ left) right := by
  induction left generalizing h with
  | nil => simp [massFrom]
  | cons a left ih => simp [massFrom, ih, List.append_assoc, mul_assoc]

theorem mass_append_singleton (Q : ConditionalTable α) (w : List α) (a : α) :
    Q.mass (w ++ [a]) = Q.mass w * Q.probability w a := by
  simp [mass, massFrom_append, massFrom]

theorem massFrom_nonneg (Q : ConditionalTable α) (h w : List α) : 0 ≤ Q.massFrom h w := by
  induction w generalizing h with
  | nil => simp [massFrom]
  | cons a rest ih => exact mul_nonneg (Q.nonneg h a) (ih _)

end

variable [LinearOrder α]

noncomputable section

/-- The total conditional mass of symbols preceding this symbol. -/
def before (Q : ConditionalTable α) (h : List α) (a : α) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => b < a), Q.probability h b

/-- The total conditional mass through this symbol, including its own mass. -/
def through (Q : ConditionalTable α) (h : List α) (a : α) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => b ≤ a), Q.probability h b

private theorem through_eq (Q : ConditionalTable α) (h : List α) (a : α) :
    Q.through h a = Q.before h a + Q.probability h a := by
  have hs : Finset.univ.filter (fun b : α => b ≤ a) =
      insert a (Finset.univ.filter (fun b : α => b < a)) := by
    ext b
    simp [le_iff_eq_or_lt]
  unfold through before
  rw [hs, Finset.sum_insert (by simp), add_comm]

private theorem before_nonneg (Q : ConditionalTable α) (h : List α) (a : α) :
    0 ≤ Q.before h a :=
  Finset.sum_nonneg fun b _ => Q.nonneg h b

private theorem through_le_one (Q : ConditionalTable α) (h : List α) (a : α) :
    Q.through h a ≤ 1 := by
  rw [← Q.total h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b _ _ => Q.nonneg h b)

private theorem through_le_before {a b : α} (Q : ConditionalTable α) (h : List α) (hab : a < b) :
    Q.through h a ≤ Q.before h b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun c _ _ => Q.nonneg h c)
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hc).2 hab⟩

/-- Select the child interval for one symbol, in alphabet order. -/
def child (Q : ConditionalTable α) (h : List α) (I : ArithmeticInterval) (a : α) :
    ArithmeticInterval :=
  ⟨I.lower + I.width * Q.before h a, I.lower + I.width * Q.through h a⟩

theorem child_width (Q : ConditionalTable α) (h : List α) (I : ArithmeticInterval) (a : α) :
    (Q.child h I a).width = I.width * Q.probability h a := by
  simp only [ArithmeticInterval.width, child, through_eq]
  ring

theorem child_ordered (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (a : α) : (Q.child h I a).Ordered := by
  apply sub_nonneg.mp
  change 0 ≤ (Q.child h I a).width
  rw [child_width]
  exact mul_nonneg (sub_nonneg.mpr hi) (Q.nonneg h a)

theorem child_endpoints (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (a : α) :
    I.lower ≤ (Q.child h I a).lower ∧ (Q.child h I a).upper ≤ I.upper := by
  have hW : 0 ≤ I.width := sub_nonneg.mpr hi
  change I.lower ≤ I.lower + I.width * Q.before h a ∧
    I.lower + I.width * Q.through h a ≤ I.upper
  refine ⟨le_add_of_nonneg_right (mul_nonneg hW (Q.before_nonneg h a)), ?_⟩
  have hbound := (mul_le_mul_of_nonneg_left (Q.through_le_one h a) hW).trans_eq
    (mul_one I.width)
  have htop : I.lower + I.width = I.upper := by unfold ArithmeticInterval.width; ring
  linarith

theorem child_subset (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (a : α) : (Q.child h I a).region ⊆ I.region :=
  Set.Ico_subset_Ico (Q.child_endpoints h hi a).1 (Q.child_endpoints h hi a).2

theorem child_order (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) {a b : α} (hab : a < b) :
    (Q.child h I a).upper ≤ (Q.child h I b).lower :=
  by
    change I.lower + I.width * Q.through h a ≤ I.lower + I.width * Q.before h b
    have hh := mul_le_mul_of_nonneg_left (Q.through_le_before h hab)
      (show 0 ≤ I.width from sub_nonneg.mpr hi)
    linarith

theorem child_disjoint (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) {a b : α} (hab : a ≠ b) :
    Disjoint (Q.child h I a).region (Q.child h I b).region := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact (not_lt_of_ge ((Q.child_order h hi hlt).trans hy.1)) hx.2
  · exact (not_lt_of_ge ((Q.child_order h hi hgt).trans hx.1)) hy.2

/-- Every point of the parent half-open interval belongs to a child interval. -/
theorem mem_some_child [Nonempty α] (Q : ConditionalTable α) (h : List α)
    {I : ArithmeticInterval} {x : ℝ} (hx : x ∈ I.region) :
    ∃ a, x ∈ (Q.child h I a).region := by
  classical
  let s : Finset α := Finset.univ
  let last := s.max' Finset.univ_nonempty
  let candidate := s.filter fun a => x < (Q.child h I a).upper
  have hleLast (a : α) : a ≤ last := Finset.le_max' s a (Finset.mem_univ a)
  have hlast : (Q.child h I last).upper = I.upper := by
    have hfull : Finset.univ.filter (fun a : α => a ≤ last) = s := by
      ext a
      simp [s, hleLast]
    simp only [child, through, hfull, s, Q.total, mul_one, ArithmeticInterval.width]
    ring
  have hn : candidate.Nonempty := ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ last, hlast ▸ hx.2⟩⟩
  let a := candidate.min' hn
  have ha := Finset.min'_mem candidate hn
  refine ⟨a, ?_, (Finset.mem_filter.mp ha).2⟩
  by_contra! hleft
  let prev := s.filter fun b => b < a
  by_cases hp : prev.Nonempty
  · let b := prev.max' hp
    have hb := Finset.max'_mem prev hp
    have hba := (Finset.mem_filter.mp hb).2
    have hset : Finset.univ.filter (fun c : α => c ≤ b) = prev := by
      ext c
      simp only [prev, s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hc => lt_of_le_of_lt hc hba,
        fun hc => Finset.le_max' prev c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)⟩
    have hends : (Q.child h I b).upper = (Q.child h I a).lower := by
      simp [child, through, before, hset, prev, s]
    have hm : b ∈ candidate := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hends ▸ hleft⟩
    exact (not_le_of_gt hba) (Finset.min'_le candidate b hm)
  · have he : prev = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    have hb : Q.before h a = 0 := by
      unfold before
      change (∑ b ∈ prev, Q.probability h b) = 0
      rw [he, Finset.sum_empty]
    have hEq : (Q.child h I a).lower = I.lower := by simp [child, hb]
    exact (not_lt_of_ge (hEq ▸ hx.1)) hleft

/-- Repeatedly select the child interval, starting at an arbitrary history. -/
def intervalFrom (Q : ConditionalTable α) : List α → ArithmeticInterval → List α → ArithmeticInterval
  | _, I, [] => I
  | h, I, a :: rest => Q.intervalFrom (h ++ [a]) (Q.child h I a) rest

def interval (Q : ConditionalTable α) (w : List α) : ArithmeticInterval :=
  Q.intervalFrom [] ArithmeticInterval.unit w

theorem intervalFrom_append (Q : ConditionalTable α) (h : List α) (I : ArithmeticInterval)
    (w v : List α) :
    Q.intervalFrom h I (w ++ v) = Q.intervalFrom (h ++ w) (Q.intervalFrom h I w) v := by
  induction w generalizing h I with
  | nil => simp [intervalFrom]
  | cons a w ih => simp [intervalFrom, ih, List.append_assoc]

theorem intervalFrom_width (Q : ConditionalTable α) (h : List α) (I : ArithmeticInterval) (w : List α) :
    (Q.intervalFrom h I w).width = I.width * Q.massFrom h w := by
  induction w generalizing h I with
  | nil => simp [intervalFrom, massFrom]
  | cons a w ih => simp [intervalFrom, massFrom, ih, child_width, mul_assoc]

theorem interval_width (Q : ConditionalTable α) (w : List α) :
    (Q.interval w).width = Q.mass w := by
  simp [interval, mass, intervalFrom_width, ArithmeticInterval.unit_width]

theorem intervalFrom_ordered (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (w : List α) : (Q.intervalFrom h I w).Ordered := by
  induction w generalizing h I with
  | nil => exact hi
  | cons a w ih => exact ih _ (Q.child_ordered h hi a)

theorem intervalFrom_subset (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (w : List α) : (Q.intervalFrom h I w).region ⊆ I.region := by
  induction w generalizing h I with
  | nil => exact fun _ hx => hx
  | cons a w ih => exact (ih _ (Q.child_ordered h hi a)).trans (Q.child_subset h hi a)

theorem intervalFrom_endpoints (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (w : List α) :
    I.lower ≤ (Q.intervalFrom h I w).lower ∧ (Q.intervalFrom h I w).upper ≤ I.upper := by
  induction w generalizing h I with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a w ih =>
    have hp := Q.child_endpoints h hi a
    have hw := ih (h ++ [a]) (Q.child_ordered h hi a)
    exact ⟨hp.1.trans hw.1, hw.2.trans hp.2⟩

theorem interval_endpoints (Q : ConditionalTable α) (w : List α) :
    0 ≤ (Q.interval w).lower ∧ (Q.interval w).upper ≤ 1 :=
  Q.intervalFrom_endpoints [] ArithmeticInterval.unit_ordered w

theorem interval_append_subset (Q : ConditionalTable α) (w v : List α) :
    (Q.interval (w ++ v)).region ⊆ (Q.interval w).region := by
  unfold interval
  rw [intervalFrom_append]
  exact Q.intervalFrom_subset _ (Q.intervalFrom_ordered [] ArithmeticInterval.unit_ordered w) v

theorem intervalFrom_disjoint (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) {w v : List α} (hlen : w.length = v.length) (hne : w ≠ v) :
    Disjoint (Q.intervalFrom h I w).region (Q.intervalFrom h I v).region := by
  induction w generalizing h I v with
  | nil =>
    exact (hne (List.length_eq_zero_iff.mp hlen.symm).symm).elim
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hv : w.length = v.length := by simpa using hlen
      by_cases hb : a = b
      · subst b
        exact ih _ (Q.child_ordered h hi a) hv (fun he => hne (congrArg (List.cons a) he))
      · exact (Q.child_disjoint h hi hb).mono
          (Q.intervalFrom_subset _ (Q.child_ordered h hi a) w)
          (Q.intervalFrom_subset _ (Q.child_ordered h hi b) v)

theorem interval_disjoint_at_length (Q : ConditionalTable α) {w v : List α}
    (hlen : w.length = v.length) (hne : w ≠ v) :
    Disjoint (Q.interval w).region (Q.interval v).region :=
  Q.intervalFrom_disjoint [] ArithmeticInterval.unit_ordered hlen hne

open scoped Classical in
/-- Read a fixed number of remaining symbols by locating the point in a child interval. -/
def decodeFrom (Q : ConditionalTable α) : ℕ → List α → ArithmeticInterval → ℝ → Option (List α)
  | 0, _, I, x => if x ∈ I.region then some [] else none
  | n + 1, h, I, x =>
    if hh : ∃ a, x ∈ (Q.child h I a).region then
      let a := Classical.choose hh
      (Q.decodeFrom n (h ++ [a]) (Q.child h I a) x).map (List.cons a)
    else none

theorem decodeFrom_correct (Q : ConditionalTable α) (h : List α) {I : ArithmeticInterval}
    (hi : I.Ordered) (w : List α) {x : ℝ} (hx : x ∈ (Q.intervalFrom h I w).region) :
    Q.decodeFrom w.length h I x = some w := by
  classical
  induction w generalizing h I with
  | nil => simpa [intervalFrom, decodeFrom] using hx
  | cons a rest ih =>
    have hchild : x ∈ (Q.child h I a).region :=
      Q.intervalFrom_subset _ (Q.child_ordered h hi a) rest hx
    have hex : ∃ b, x ∈ (Q.child h I b).region := ⟨a, hchild⟩
    have hunique : Classical.choose hex = a := by
      by_contra! hother
      exact Set.disjoint_left.mp (Q.child_disjoint h hi hother) (Classical.choose_spec hex) hchild
    simp only [List.length_cons, decodeFrom, dif_pos hex, hunique]
    rw [ih _ (Q.child_ordered h hi a) hx]
    rfl

/-- Decode a known number of symbols from a point in the initial unit interval. -/
def decode (Q : ConditionalTable α) (n : ℕ) (x : ℝ) : Option (List α) :=
  Q.decodeFrom n [] ArithmeticInterval.unit x

theorem decode_correct (Q : ConditionalTable α) (w : List α) {x : ℝ}
    (hx : x ∈ (Q.interval w).region) : Q.decode w.length x = some w :=
  Q.decodeFrom_correct [] ArithmeticInterval.unit_ordered w hx

end

end ConditionalTable

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
