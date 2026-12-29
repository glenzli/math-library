import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.IntervalModel.BlockLaw
import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.DyadicCell
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic grid words

Fair binary interval subdivision is exactly the dyadic word grid. Its nesting
criterion gives prefix-freeness for arithmetic encodings of distinct blocks
of the same length.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

/-- The conditional probability of zero specifies a binary row. -/
def binaryTable (p : List Bool → ℝ) (hp₀ : ∀ h, 0 ≤ p h) (hp₁ : ∀ h, p h ≤ 1) :
    ConditionalTable Bool := by
  refine ⟨fun h a => if a then 1 - p h else p h, ?_, ?_⟩
  · intro h a
    cases a
    · exact hp₀ h
    · exact sub_nonneg.mpr (hp₁ h)
  · intro h
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hu]
    norm_num

theorem child_false (Q : ConditionalTable Bool) (h : List Bool) (I : ArithmeticInterval) :
    Q.child h I false = ⟨I.lower, I.lower + I.width * Q.probability h false⟩ := by
  have ha : Finset.univ.filter (fun b : Bool => b < false) = ∅ := by decide
  have hb : Finset.univ.filter (fun b : Bool => b ≤ false) = {false} := by decide
  simp only [ConditionalTable.child, ConditionalTable.before, ConditionalTable.through, ha, hb,
    Finset.sum_empty, Finset.sum_singleton, mul_zero, add_zero]

theorem child_true (Q : ConditionalTable Bool) (h : List Bool) (I : ArithmeticInterval) :
    Q.child h I true = ⟨I.lower + I.width * Q.probability h false, I.upper⟩ := by
  have ha : Finset.univ.filter (fun b : Bool => b < true) = {false} := by decide
  have hb : Finset.univ.filter (fun b : Bool => b ≤ true) = Finset.univ := by decide
  simp only [ConditionalTable.child, ConditionalTable.before, ConditionalTable.through, ha, hb,
    Finset.sum_singleton, Q.total, mul_one, ArithmeticInterval.width]
  congr 1
  ring

/-- The independent fair binary model. -/
def fairTable : ConditionalTable Bool :=
  binaryTable (fun _ => 1 / 2) (by intro; norm_num) (by intro; norm_num)

/-- The two endpoints of the dyadic cell of index k at level m. -/
def gridInterval (m k : ℕ) : ArithmeticInterval :=
  ⟨(k : ℝ) / (2 : ℝ) ^ m, ((k : ℝ) + 1) / (2 : ℝ) ^ m⟩

theorem gridInterval_width (m k : ℕ) :
    (gridInterval m k).width = 1 / (2 : ℝ) ^ m := by
  unfold gridInterval ArithmeticInterval.width
  ring

private theorem binaryValue_append_bit (w : List Bool) (b : Bool) :
    binaryValue (w ++ [b]) = 2 * binaryValue w + (if b then 1 else 0) := by
  induction w with
  | nil => cases b <;> decide
  | cons a w ih =>
    cases a
    · simp [binaryValue, ih]
    · simp [binaryValue, ih, pow_succ]
      omega

private theorem fair_child_grid (h : List Bool) (m k : ℕ) (b : Bool) :
    fairTable.child h (gridInterval m k) b = gridInterval (m + 1) (2 * k + if b then 1 else 0) := by
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  cases b
  · rw [child_false]
    simp only [fairTable, binaryTable, gridInterval, ArithmeticInterval.width, Bool.false_eq_true,
      if_false, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    apply congrArg₂ ArithmeticInterval.mk
    all_goals field_simp [hpow]
    all_goals ring
  · rw [child_true]
    simp only [fairTable, binaryTable, gridInterval, ArithmeticInterval.width, Bool.false_eq_true,
      if_false, if_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    apply congrArg₂ ArithmeticInterval.mk
    all_goals field_simp [hpow]
    all_goals ring

/-- Each fair binary block produces precisely its own dyadic word grid. -/
theorem fair_interval_grid (w : List Bool) :
    fairTable.interval w = gridInterval w.length (binaryValue w) := by
  induction w using List.reverseRecOn with
  | nil => norm_num [ConditionalTable.interval, ConditionalTable.intervalFrom, ArithmeticInterval.unit,
      gridInterval, binaryValue]
  | append_singleton w b ih =>
    unfold ConditionalTable.interval
    rw [ConditionalTable.intervalFrom_append]
    simp only [List.nil_append, ConditionalTable.intervalFrom]
    change fairTable.child w (fairTable.interval w) b = _
    rw [ih, fair_child_grid, binaryValue_append_bit, List.length_append, List.length_singleton]

theorem fair_interval_region (w : List Bool) : (fairTable.interval w).region = wordCell w := by
  rw [fair_interval_grid]
  rfl

/-- The centre is strictly below the upper endpoint, even for the empty bit word. -/
def gridCentre (bits : List Bool) : ℝ :=
  ((binaryValue bits : ℝ) + 1 / 2) / (2 : ℝ) ^ bits.length

theorem centre_mem_wordCell (bits : List Bool) : gridCentre bits ∈ wordCell bits := by
  have hq : 0 < (2 : ℝ) ^ bits.length := by positivity
  change (binaryValue bits : ℝ) / (2 : ℝ) ^ bits.length ≤ gridCentre bits ∧
    gridCentre bits < ((binaryValue bits : ℝ) + 1) / (2 : ℝ) ^ bits.length
  unfold gridCentre
  constructor
  · apply (div_le_div_iff_of_pos_right hq).mpr
    linarith
  · apply (div_lt_div_iff_of_pos_right hq).mpr
    linarith

/-- Fitting a word cell into another word cell requires at least as many bits. -/
theorem word_length_le_of_subset {u v : List Bool} (h : wordCell v ⊆ wordCell u) :
    u.length ≤ v.length := by
  let L := (binaryValue u : ℝ) / (2 : ℝ) ^ u.length
  let U := ((binaryValue u : ℝ) + 1) / (2 : ℝ) ^ u.length
  have hf : CellFits L U v.length (binaryValue v) := ⟨binaryValue_lt_two_pow v, h⟩
  obtain ⟨_, hl, hu⟩ := (cellFits_iff L U v.length (binaryValue v)).mp hf
  have hwidth : (1 : ℝ) / (2 : ℝ) ^ v.length ≤ 1 / (2 : ℝ) ^ u.length := by
    calc
      _ = ((binaryValue v : ℝ) + 1) / (2 : ℝ) ^ v.length -
          (binaryValue v : ℝ) / (2 : ℝ) ^ v.length := by ring
      _ ≤ U - L := sub_le_sub hu hl
      _ = _ := by unfold U L; ring
  by_contra! hlt
  have hp : (2 : ℝ) ^ v.length < (2 : ℝ) ^ u.length := pow_lt_pow_right₀ (by norm_num) hlt
  exact (not_lt_of_ge hwidth) (one_div_lt_one_div_of_lt (by positivity) hp)

private theorem wordCell_subset_of_prefix {u v : List Bool} (h : u <+: v) :
    wordCell v ⊆ wordCell u := by
  obtain ⟨rest, rfl⟩ := h
  rw [← fair_interval_region, ← fair_interval_region]
  exact fairTable.interval_append_subset u rest

/-- Math Workspace anchor: #h-de1adda17af35e52

Prefix containment of binary words is equivalent to reverse containment of
their half-open dyadic cells.
-/
theorem wordCell_prefix_iff {u v : List Bool} : u <+: v ↔ wordCell v ⊆ wordCell u := by
  refine ⟨wordCell_subset_of_prefix, fun hs => ?_⟩
  let w := v.take u.length
  have hw : w <+: v := List.take_prefix _ _
  have hlen : w.length = u.length := List.length_take_of_le (word_length_le_of_subset hs)
  by_contra! hn
  have hne : w ≠ u := fun he => hn (he ▸ hw)
  have hd : Disjoint (wordCell w) (wordCell u) := by
    rw [← fair_interval_region, ← fair_interval_region]
    exact fairTable.interval_disjoint_at_length hlen hne
  have hx := centre_mem_wordCell v
  exact Set.disjoint_left.mp hd (wordCell_subset_of_prefix hw hx) (hs hx)

namespace ConditionalTable

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Any fitting grid word decodes to its original block at the prescribed length. -/
theorem decode_grid (Q : ConditionalTable α) {w : List α} {bits : List Bool}
    (hf : wordCell bits ⊆ (Q.interval w).region) :
    Q.decode w.length (gridCentre bits) = some w :=
  Q.decode_correct w (hf (centre_mem_wordCell bits))

theorem grids_prefix_free_at_length (Q : ConditionalTable α) {u v : List α}
    (hlen : u.length = v.length) (hne : u ≠ v) {a b : List Bool}
    (ha : wordCell a ⊆ (Q.interval u).region) (hb : wordCell b ⊆ (Q.interval v).region) :
    ¬ a <+: b := by
  intro hp
  have hx := centre_mem_wordCell b
  exact Set.disjoint_left.mp (Q.interval_disjoint_at_length hlen hne)
    (ha (wordCell_prefix_iff.mp hp hx)) (hb hx)

private theorem exists_shortest_bits (Q : ConditionalTable α) (w : List α)
    (hp : 0 < Q.mass w) :
    ∃ bits : List Bool,
      wordCell bits ⊆ (Q.interval w).region ∧
      (∀ other, wordCell other ⊆ (Q.interval w).region → bits.length ≤ other.length) ∧
      -Real.logb 2 (Q.mass w) ≤ (bits.length : ℝ) ∧
      (bits.length : ℝ) < -Real.logb 2 (Q.mass w) + 2 := by
  have hwidth := Q.interval_width w
  have hpos : (Q.interval w).lower < (Q.interval w).upper := by
    apply sub_pos.mp
    change 0 < (Q.interval w).width
    rw [hwidth]
    exact hp
  obtain ⟨bits, hs, hmin, _, hlo, hhi⟩ :=
    shortest_word_bounds (Q.interval_endpoints w).1 hpos (Q.interval_endpoints w).2
  change -Real.logb 2 (Q.interval w).width ≤ (bits.length : ℝ) at hlo
  change (bits.length : ℝ) < -Real.logb 2 (Q.interval w).width + 2 at hhi
  rw [hwidth] at hlo hhi
  exact ⟨bits, hs, hmin, hlo, hhi⟩

/-- A choice of a shortest fitting bit word for a positive-mass block. -/
def shortestBits (Q : ConditionalTable α) (w : List α) (hp : 0 < Q.mass w) : List Bool :=
  Classical.choose (Q.exists_shortest_bits w hp)

theorem shortestBits_spec (Q : ConditionalTable α) (w : List α) (hp : 0 < Q.mass w) :
    let bits := Q.shortestBits w hp
    wordCell bits ⊆ (Q.interval w).region ∧
      (∀ other, wordCell other ⊆ (Q.interval w).region → bits.length ≤ other.length) ∧
      -Real.logb 2 (Q.mass w) ≤ (bits.length : ℝ) ∧
      (bits.length : ℝ) < -Real.logb 2 (Q.mass w) + 2 :=
  Classical.choose_spec (Q.exists_shortest_bits w hp)

open scoped Classical in
/-- Length for evaluating an expectation. Zero-mass words have no code and are
assigned the placeholder length zero outside the encoded support. -/
def codeLength (Q : ConditionalTable α) (w : List α) : ℕ :=
  if hp : 0 < Q.mass w then (Q.shortestBits w hp).length else 0

theorem codeLength_bounds (Q : ConditionalTable α) (w : List α) (hp : 0 < Q.mass w) :
    -Real.logb 2 (Q.mass w) ≤ (Q.codeLength w : ℝ) ∧
      (Q.codeLength w : ℝ) < -Real.logb 2 (Q.mass w) + 2 := by
  rw [codeLength, dif_pos hp]
  exact (Q.shortestBits_spec w hp).2.2

end ConditionalTable

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
