import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.List.Basic

/-!
# The pumping lemma with explicit repetitions

A word is a list in the free monoid. Mathlib's pumping lemma describes the
pumped words using a singleton language under Kleene star. The conversion below
keeps the same split and exhibits its pumped word for every exponent.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- Read a free-monoid power back as a word for a DFA. -/
abbrev word_power {α : Type*} (word : List α) (n : ℕ) : List α :=
  FreeMonoid.toList (FreeMonoid.ofList word ^ n)

@[simp] theorem word_power_zero {α : Type*} (word : List α) : word_power word 0 = [] := rfl

theorem word_power_succ {α : Type*} (word : List α) (n : ℕ) :
    word_power word (n + 1) = word_power word n ++ word := by
  rw [word_power, pow_succ, FreeMonoid.toList_mul]
  rfl

theorem word_power_succ_left {α : Type*} (word : List α) (n : ℕ) :
    word_power word (n + 1) = word ++ word_power word n := by
  rw [word_power, pow_succ', FreeMonoid.toList_mul]
  rfl

theorem word_power_add {α : Type*} (word : List α) (m n : ℕ) :
    word_power word (m + n) = word_power word m ++ word_power word n := by
  rw [word_power, pow_add, FreeMonoid.toList_mul]

theorem word_power_as_replicated_words {α : Type*} (word : List α) (i : ℕ) :
    word_power word i = (List.replicate i word).flatten := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [word_power_succ_left, List.replicate_succ, List.flatten_cons, ih]

@[simp] theorem word_power_replicate {α : Type*} (a : α) (n i : ℕ) :
    word_power (List.replicate n a) i = List.replicate (i * n) a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [word_power_succ, ih, ← List.replicate_add, Nat.succ_mul]

@[simp] theorem length_word_power {α : Type*} (word : List α) (i : ℕ) :
    (word_power word i).length = i * word.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [word_power_succ, List.length_append, ih, Nat.succ_mul]

/-- A legal cut for the bound `p` uses a nonempty piece wholly within the first `p` letters. -/
def PumpCut {α : Type*} (p : ℕ) (word x y z : List α) : Prop :=
  word = x ++ y ++ z ∧ x.length + y.length ≤ p ∧ y ≠ []

theorem PumpCut.middle_length_pos {α : Type*} {p : ℕ} {word x y z : List α}
    (cut : PumpCut p word x y z) : 0 < y.length :=
  List.length_pos_iff.mpr cut.2.2

theorem PumpCut.middle_length_le {α : Type*} {p : ℕ} {word x y z : List α}
    (cut : PumpCut p word x y z) : y.length ≤ p :=
  (Nat.le_add_left _ _).trans cut.2.1

theorem PumpCut.pumped_length {α : Type*} {p : ℕ} {word x y z : List α}
    (cut : PumpCut p word x y z) (i : ℕ) :
    (x ++ word_power y i ++ z).length = word.length - y.length + i * y.length := by
  rw [cut.1]
  simp only [List.length_append, length_word_power]
  omega

/-- The positive bound is fixed before the word, and its cut before the exponent. -/
def PumpsAt {α : Type*} (L : Language α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ word ∈ L, p ≤ word.length →
    ∃ x y z, PumpCut p word x y z ∧ ∀ i, x ++ word_power y i ++ z ∈ L

theorem dfa_pumps_at_state_card {α σ : Type*} [Fintype σ] (M : DFA α σ) :
    PumpsAt M.accepts (Fintype.card σ) := by
  letI : Nonempty σ := ⟨M.start⟩
  refine ⟨Fintype.card_pos, ?_⟩
  intro word accepted long
  obtain ⟨x, y, z, split, cutBound, nonempty, pumps⟩ := M.pumping_lemma accepted long
  refine ⟨x, y, z, ⟨split, cutBound, nonempty⟩, ?_⟩
  intro i
  apply pumps
  have star : word_power y i ∈ KStar.kstar ({y} : Language α) := by
    refine Language.mem_kstar.mpr ⟨List.replicate i y, word_power_as_replicated_words y i, ?_⟩
    intro word wordMem
    exact (List.eq_of_mem_replicate wordMem : word = y)
  exact Language.mem_mul.mpr
    ⟨x ++ word_power y i, Language.mem_mul.mpr ⟨x, rfl, word_power y i, star, rfl⟩,
      z, rfl, rfl⟩

/-- Math Workspace anchor: h-654db7a95c87c18a (Regular language pumping with explicit exponents). -/
theorem regular_language_has_pumping_bound {α : Type*} {L : Language α}
    (regular : L.IsRegular) : ∃ p, PumpsAt L p := by
  obtain ⟨σ, finite, machine, rfl⟩ := regular
  letI := finite
  exact ⟨Fintype.card σ, dfa_pumps_at_state_card machine⟩

/-- Math Workspace anchor: h-546130524da45945 (Counterexamples to every positive pumping bound). -/
theorem not_regular_of_pumping_cex {α : Type*} {L : Language α}
    (counterexample : ∀ p, 0 < p → ∃ word ∈ L, p ≤ word.length ∧
      ∀ x y z, PumpCut p word x y z → ∃ i, x ++ word_power y i ++ z ∉ L) :
    ¬ L.IsRegular := by
  intro regular
  obtain ⟨p, positive, pumps⟩ := regular_language_has_pumping_bound regular
  obtain ⟨word, accepted, long, allCutsFail⟩ := counterexample p positive
  obtain ⟨x, y, z, cut, repAccepted⟩ := pumps word accepted long
  obtain ⟨i, repRejected⟩ := allCutsFail x y z cut
  exact repRejected (repAccepted i)

end MathLibrary.MathematicalComputerScience
