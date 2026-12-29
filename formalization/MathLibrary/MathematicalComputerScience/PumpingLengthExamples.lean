import MathLibrary.MathematicalComputerScience.PumpingLemma
import MathLibrary.MathematicalComputerScience.UnaryResidueProducts

/-!
# Pumping bounds for unary and finite languages

Explicit cuts distinguish a successful rewrite, a least pumping bound, and a
length interval in which a pumped word cannot be accepted.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- Math Workspace anchor: h-7b27b3c1dfd68fb0 (Repeat the first two letters in the even unary DFA). -/
theorem unary_even_prefix_pumping :
    PumpCut 2 (List.replicate 6 ()) [] (List.replicate 2 ()) (List.replicate 4 ()) ∧
      ∀ i : ℕ, let pumped := word_power (List.replicate 2 ()) i ++ List.replicate 4 ()
        pumped = List.replicate (2 * i + 4) () ∧
        (unary_residue_dfa 2 0).eval pumped = 0 ∧
        pumped ∈ (unary_residue_dfa 2 0).accepts := by
  refine ⟨⟨rfl, by decide, by decide⟩, ?_⟩
  intro i
  dsimp only
  rw [word_power_replicate, ← List.replicate_add, Nat.mul_comm i 2]
  refine ⟨rfl, ?_, ?_⟩
  · apply Fin.ext
    rw [unary_residue_eval, Fin.val_ofNat, List.length_replicate]
    change (2 * i + 4) % 2 = 0
    omega
  · rw [unary_residue_accepts, List.length_replicate]
    change (2 * i + 4) % 2 = 0
    omega

/-- A unary language accepting exactly the lengths that are squares. -/
def unary_square_lengths : Language Unit := {word | ∃ n : ℕ, word.length = n * n}

/-- Math Workspace anchor: h-8ba993d56d047357 (Square-length unary words fail pumping). -/
theorem unary_square_lengths_not_regular : ¬ unary_square_lengths.IsRegular := by
  apply not_regular_of_pumping_cex
  intro p positive
  refine ⟨List.replicate (p * p) (), ⟨p, List.length_replicate⟩, ?_, ?_⟩
  · rw [List.length_replicate]
    simpa using Nat.mul_le_mul_left p positive
  · intro x y z cut
    refine ⟨2, ?_⟩
    rintro ⟨n, square⟩
    have yPos := cut.middle_length_pos
    have ySmall := cut.middle_length_le
    have originalLength := congrArg List.length cut.1
    simp only [List.length_replicate, List.length_append] at originalLength
    rw [cut.pumped_length, List.length_replicate] at square
    have lengthEquation : n * n = p * p + y.length := by omega
    rcases le_or_gt n p with atMost | exceeds
    · have squareLe : n * n ≤ p * p := Nat.mul_le_mul atMost atMost
      omega
    · have squareGe : (p + 1) * (p + 1) ≤ n * n := Nat.mul_le_mul exceeds exceeds
      rw [Nat.add_mul, Nat.mul_add] at squareGe
      simp only [Nat.one_mul, Nat.mul_one] at squareGe
      omega

/-- Math Workspace anchor: h-8ba993d56d047357 (A legal deletion that still has square length). -/
theorem unary_square_delete_can_accept :
    PumpCut 1 [()] [] [()] [] ∧ ([] : List Unit) ∈ unary_square_lengths :=
  ⟨⟨rfl, by decide, by decide⟩, ⟨0, rfl⟩⟩

/-- Math Workspace anchor: h-f73370e684c4418f (The least bound for the unary modulo-three machine). -/
theorem unary_mod_three_least_pumping_bound :
    let machine := unary_residue_dfa 3 1
    PumpCut 3 (List.replicate 7 ()) [] (List.replicate 3 ()) (List.replicate 4 ()) ∧
      (∀ i : ℕ, let pumped := word_power (List.replicate 3 ()) i ++ List.replicate 4 ()
        pumped.length = 3 * i + 4 ∧ machine.eval pumped = 1 ∧ pumped ∈ machine.accepts) ∧
      IsLeast {p | PumpsAt machine.accepts p} 3 := by
  dsimp only
  refine ⟨⟨rfl, by decide, by decide⟩, ?_, ?_⟩
  · intro i
    rw [word_power_replicate, ← List.replicate_add, Nat.mul_comm i 3]
    refine ⟨List.length_replicate, ?_, ?_⟩
    · apply Fin.ext
      rw [unary_residue_eval, Fin.val_ofNat, List.length_replicate]
      change (3 * i + 4) % 3 = 1
      omega
    · rw [unary_residue_accepts, List.length_replicate]
      change (3 * i + 4) % 3 = 1
      omega
  · refine ⟨by simpa using dfa_pumps_at_state_card (unary_residue_dfa 3 1), ?_⟩
    intro p (pumps : PumpsAt _ p)
    by_contra! short
    have accepted : List.replicate 4 () ∈ (unary_residue_dfa 3 1).accepts := by
      rw [unary_residue_accepts, List.length_replicate]
      decide
    obtain ⟨x, y, z, cut, allAccepted⟩ := pumps.2 _ accepted (by simp; omega)
    have yPos := cut.middle_length_pos
    have ySmall := cut.middle_length_le
    have deleted := allAccepted 0
    rw [unary_residue_accepts, cut.pumped_length, List.length_replicate] at deleted
    change (4 - y.length + 0 * y.length) % 3 = 1 at deleted
    omega

/-- Math Workspace anchor: h-3240cbb11d08bf1a (Exact bound from an attained greatest length). -/
theorem max_word_length_pumping_bound {α : Type*} (L : Language α) (m p : ℕ)
    (attained : ∃ word ∈ L, word.length = m) (bound : ∀ word ∈ L, word.length ≤ m) :
    PumpsAt L p ↔ m + 1 ≤ p := by
  constructor
  · intro pumps
    obtain ⟨word, member, length⟩ := attained
    by_contra! small
    obtain ⟨x, y, z, cut, kept⟩ := pumps.2 word member (by omega)
    have middle := cut.middle_length_pos
    have total := congrArg List.length cut.1
    simp only [List.length_append] at total
    have tooLong := bound _ (kept 2)
    rw [cut.pumped_length] at tooLong
    omega
  · intro greater
    refine ⟨by omega, ?_⟩
    intro word member long
    have shorter := bound word member
    omega

/-- Math Workspace anchor: h-3240cbb11d08bf1a (Exact bounds for the empty language). -/
theorem empty_language_pumping_bound {α : Type*} (p : ℕ) :
    PumpsAt (⊥ : Language α) p ↔ 1 ≤ p := by
  constructor
  · exact fun pumps => pumps.1
  · intro positive
    exact ⟨positive, fun _ member _ => False.elim member⟩

end MathLibrary.MathematicalComputerScience
