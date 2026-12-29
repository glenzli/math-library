import MathLibrary.MathematicalComputerScience.PumpingLemma
import MathLibrary.MathematicalComputerScience.FiniteWordLanguages
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Pumping an initial block of equal letters

The cut bound locates the repeated piece inside a uniform prefix. Keeping the
whole suffix gives both fixed-exponent counterexamples and an example where the
exponent depends on the length of the piece.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

theorem pumped_uniform_prefix {α : Type*} (a : α) (n : ℕ) (tail : List α)
    {x y z : List α} (cut : PumpCut n (List.replicate n a ++ tail) x y z) (i : ℕ) :
    x ++ word_power y i ++ z = List.replicate (n - y.length + i * y.length) a ++ tail := by
  let prefixLength := x.length + y.length
  have prefixSize : (x ++ y).length = prefixLength := List.length_append
  have withinRepeat : prefixLength ≤ (List.replicate n a).length := by
    simpa only [List.length_replicate] using cut.2.1
  have split : List.replicate n a ++ tail = (x ++ y) ++ z :=
    cut.1
  have repeatedPrefix : x ++ y = List.replicate prefixLength a := by
    calc
      x ++ y = (List.replicate n a ++ tail).take prefixLength := by
        rw [split, List.take_left' prefixSize]
      _ = List.replicate prefixLength a := by
        rw [List.take_append_of_le_length withinRepeat, List.take_replicate,
          Nat.min_eq_left cut.2.1]
  have first : x = List.replicate x.length a := by
    have take := congrArg (List.take x.length) repeatedPrefix
    have withinFirst : x.length ≤ prefixLength := by dsimp [prefixLength]; omega
    simpa only [List.take_left, List.take_replicate, Nat.min_eq_left withinFirst] using take
  have middle : y = List.replicate y.length a := by
    have drop := congrArg (List.drop x.length) repeatedPrefix
    simpa only [List.drop_left, List.drop_replicate, prefixLength, Nat.add_sub_cancel_left] using drop
  have last : z = List.replicate (n - prefixLength) a ++ tail := by
    calc
      z = (List.replicate n a ++ tail).drop prefixLength := by
        rw [split, List.drop_left' prefixSize]
      _ = _ := by rw [List.drop_append_of_le_length withinRepeat, List.drop_replicate]
  calc
    x ++ word_power y i ++ z =
        List.replicate x.length a ++ word_power (List.replicate y.length a) i ++
          (List.replicate (n - prefixLength) a ++ tail) :=
      congrArg₂ List.append
        (congrArg₂ List.append first (congrArg (fun word => word_power word i) middle)) last
    _ = _ := by
      have exponent : x.length + i * y.length + (n - prefixLength) =
          n - y.length + i * y.length := by
        dsimp only [prefixLength]
        have bound := cut.2.1
        omega
      rw [word_power_replicate, ← List.replicate_add, ← List.append_assoc,
        ← List.replicate_add, exponent]

theorem equal_binary_blocks_fail_pumping_test (p : ℕ) (positive : 0 < p) :
    ∃ word ∈ equal_binary_blocks, p ≤ word.length ∧
      ∀ x y z, PumpCut p word x y z → x ++ word_power y 0 ++ z ∉ equal_binary_blocks := by
  refine ⟨List.replicate p false ++ List.replicate p true, ⟨p, rfl⟩, by simp, ?_⟩
  intro x y z cut
  rw [pumped_uniform_prefix false p _ cut, binary_block_mem_equal_iff]
  have middle := cut.middle_length_pos
  omega

/-- Math Workspace anchor: h-c8e892a1d12f2854 (Equal ordered blocks fail under deletion). -/
theorem equal_binary_blocks_not_regular_by_pumping : ¬ equal_binary_blocks.IsRegular := by
  apply not_regular_of_pumping_cex
  intro p positive
  obtain ⟨word, member, long, fails⟩ := equal_binary_blocks_fail_pumping_test p positive
  exact ⟨word, member, long, fun x y z cut => ⟨0, fails x y z cut⟩⟩

/-- A language of two ordered binary blocks with a condition on their lengths. -/
def binary_block_language (relation : ℕ → ℕ → Prop) : Language Bool :=
  {word | ∃ m n : ℕ, word = List.replicate m false ++ List.replicate n true ∧ relation m n}

theorem binary_block_language_mem_iff (relation : ℕ → ℕ → Prop) (m n : ℕ) :
    List.replicate m false ++ List.replicate n true ∈ binary_block_language relation ↔ relation m n := by
  constructor
  · rintro ⟨i, j, equal, related⟩
    have zeros := congrArg (List.count false) equal
    have ones := congrArg (List.count true) equal
    simp [List.count_replicate] at zeros ones
    simpa [zeros, ones] using related
  · intro related
    exact ⟨m, n, rfl, related⟩

/-- Math Workspace anchor: h-f2d22886686987ae (The shorter-first language passes a deletion test). -/
theorem shorter_first_block_passes_deletion :
    ∀ word ∈ binary_block_language Nat.lt, 2 ≤ word.length →
      ∃ x y z, PumpCut 2 word x y z ∧ x ++ word_power y 0 ++ z ∈ binary_block_language Nat.lt := by
  intro word member long
  obtain ⟨m, n, rfl, shorter⟩ := member
  change m < n at shorter
  cases m with
  | zero =>
    cases n with
    | zero => exact (Nat.lt_irrefl 0 shorter).elim
    | succ n =>
      have nPositive : 0 < n := by simpa using long
      refine ⟨[], [true], List.replicate n true, ⟨rfl, by decide, by decide⟩, ?_⟩
      exact ⟨0, n, rfl, nPositive⟩
  | succ m =>
    refine ⟨[], [false], List.replicate m false ++ List.replicate n true,
      ⟨rfl, by decide, by decide⟩, ?_⟩
    exact ⟨m, n, rfl, Nat.lt_of_succ_lt shorter⟩

/-- Math Workspace anchor: h-f2d22886686987ae (The shorter-first language is not regular). -/
theorem shorter_first_block_not_regular : ¬ (binary_block_language Nat.lt).IsRegular := by
  apply not_regular_of_pumping_cex
  intro p _
  refine ⟨List.replicate p false ++ List.replicate (p + 1) true, ⟨p, p + 1, rfl, Nat.lt_succ_self p⟩,
    by simp, ?_⟩
  intro x y z cut
  refine ⟨2, ?_⟩
  rw [pumped_uniform_prefix false p _ cut, binary_block_language_mem_iff]
  change ¬ (p - y.length + 2 * y.length < p + 1)
  have middle := cut.middle_length_pos
  have within := cut.middle_length_le
  omega

/-- Math Workspace anchor: h-c7e39190f08f7b42 (The off-by-one word has a valid pumping cut). -/
theorem unequal_blocks_off_by_one_has_pump (p : ℕ) (bound : 2 ≤ p) :
    ∃ x y z, PumpCut p (List.replicate p false ++ List.replicate (p + 1) true) x y z ∧
      ∀ i, x ++ word_power y i ++ z ∈ binary_block_language Ne := by
  let z := List.replicate (p - 2) false ++ List.replicate (p + 1) true
  have cut : PumpCut p (List.replicate p false ++ List.replicate (p + 1) true) []
      (List.replicate 2 false) z := by
    refine ⟨?_, bound, by decide⟩
    dsimp only [z]
    rw [List.nil_append, ← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le bound]
  refine ⟨[], List.replicate 2 false, z, cut, ?_⟩
  intro i
  rw [pumped_uniform_prefix false p _ cut, binary_block_language_mem_iff, List.length_replicate]
  omega

theorem unequal_blocks_fail_with_factorial_witness (p : ℕ) :
    ∃ word ∈ binary_block_language Ne, p ≤ word.length ∧
      ∀ x y z, PumpCut p word x y z → ∃ i, x ++ word_power y i ++ z ∉ binary_block_language Ne := by
  let q := p + p.factorial
  have positive := Nat.factorial_pos p
  refine ⟨List.replicate p false ++ List.replicate q true,
    ⟨p, q, rfl, by dsimp [q]; omega⟩, by simp, ?_⟩
  intro x y z cut
  have kPositive := cut.middle_length_pos
  have kSmall := cut.middle_length_le
  obtain ⟨d, factorialEq⟩ := Nat.dvd_factorial kPositive kSmall
  refine ⟨1 + d, ?_⟩
  rw [pumped_uniform_prefix false p _ cut, binary_block_language_mem_iff]
  have exponent : p - y.length + (1 + d) * y.length = q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d, ← factorialEq, ← Nat.add_assoc,
      Nat.sub_add_cancel kSmall]
  simp [exponent]

/-- Math Workspace anchor: h-c7e39190f08f7b42 (A factorial difference proves nonregularity). -/
theorem unequal_blocks_not_regular : ¬ (binary_block_language Ne).IsRegular :=
  not_regular_of_pumping_cex (fun p _ => unequal_blocks_fail_with_factorial_witness p)

end MathLibrary.MathematicalComputerScience
