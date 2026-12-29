import MathLibrary.MathematicalComputerScience.PumpingLemma
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A nonregular language that pumps its first letter

The language accepts either a block of true letters followed by false letters
or a nonempty false block preceding two equal-size blocks. Pumping a first
letter stays in this union, while distinct nonempty true blocks remain
distinguishable by an explicitly chosen false suffix.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

def pumping_insufficient_language : Language Bool :=
  {word | (∃ m n : ℕ, word = List.replicate m true ++ List.replicate n false) ∨
    ∃ r n : ℕ, 0 < r ∧ word = List.replicate r false ++ List.replicate n true ++ List.replicate n false}

private theorem prefixed_equal_reverse_blocks_mem (r n : ℕ) :
    List.replicate r false ++ List.replicate n true ++ List.replicate n false ∈
      pumping_insufficient_language := by
  cases r with
  | zero => exact Or.inl ⟨n, n, rfl⟩
  | succ r => exact Or.inr ⟨r + 1, n, Nat.succ_pos _, rfl⟩

private theorem pump_first_uniform_letter (a : Bool) (r i : ℕ) (tail : List Bool) :
    [] ++ word_power [a] i ++ (List.replicate r a ++ tail) =
      List.replicate (r + i) a ++ tail := by
  change word_power (List.replicate 1 a) i ++ (List.replicate r a ++ tail) = _
  rw [word_power_replicate, Nat.mul_one, ← List.append_assoc, ← List.replicate_add, Nat.add_comm i r]

/-- Math Workspace anchor: h-ebe6632493052433 (The first letter can be pumped uniformly). -/
theorem pumping_insufficient_first_letter_pumps_at_one : PumpsAt pumping_insufficient_language 1 := by
  refine ⟨by decide, ?_⟩
  intro word member long
  rcases member with ⟨m, n, rfl⟩ | ⟨r, n, rPositive, rfl⟩
  · cases m with
    | zero =>
      cases n with
      | zero => cases long
      | succ n =>
        refine ⟨[], [false], List.replicate n false, ⟨rfl, by decide, by decide⟩, ?_⟩
        intro i
        have pumped := pump_first_uniform_letter false n i []
        rw [List.append_nil, List.append_nil] at pumped
        exact Or.inl ⟨0, n + i, pumped⟩
    | succ m =>
      refine ⟨[], [true], List.replicate m true ++ List.replicate n false,
        ⟨rfl, by decide, by decide⟩, ?_⟩
      exact fun i => Or.inl ⟨m + i, n, pump_first_uniform_letter true m i _⟩
  · cases r with
    | zero => omega
    | succ r =>
      refine ⟨[], [false],
        List.replicate r false ++ (List.replicate n true ++ List.replicate n false),
        ⟨?_, by decide, by decide⟩, ?_⟩
      · simp only [List.nil_append, List.replicate_succ, List.cons_append,
          List.append_assoc]
      · intro i
        rw [pump_first_uniform_letter false r i _]
        rw [← List.append_assoc]
        exact prefixed_equal_reverse_blocks_mem (r + i) n

theorem one_false_prefix_membership_iff (j n : ℕ) (nonempty : 0 < j) :
    (false :: (List.replicate j true ++ List.replicate n false)) ∈
      pumping_insufficient_language ↔ j = n := by
  constructor
  · rintro (⟨m, i, equal⟩ | ⟨r, i, rPositive, equal⟩)
    · cases m with
      | zero =>
        have counts := congrArg (List.count true) equal
        simp [List.count_replicate] at counts
        omega
      | succ m => simp [List.replicate_succ] at equal
    · cases r with
      | zero => omega
      | succ r =>
        have tails : List.replicate j true ++ List.replicate n false =
            List.replicate r false ++ (List.replicate i true ++ List.replicate i false) := by
          simpa only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and, List.append_assoc]
            using equal
        cases r with
        | zero =>
          have ons := congrArg (List.count true) tails
          have offs := congrArg (List.count false) tails
          simp [List.count_replicate] at ons offs
          exact ons.trans offs.symm
        | succ r =>
          cases j with
          | zero => omega
          | succ j => simp [List.replicate_succ] at tails
  · rintro rfl
    exact Or.inr ⟨1, j, by decide, rfl⟩

/-- Math Workspace anchor: h-ebe6632493052433 (Pumpable language with arbitrarily many distinct prefix behaviors). -/
theorem pumping_insufficient_language_not_regular : ¬ pumping_insufficient_language.IsRegular := by
  rintro ⟨σ, finite, machine, recognizes⟩
  letI := finite
  let prefixWord (i : Fin (Fintype.card σ + 1)) : List Bool := false :: List.replicate (i.val + 1) true
  let state (i : Fin (Fintype.card σ + 1)) := machine.eval (prefixWord i)
  obtain ⟨i, j, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simp)
  let suffix := List.replicate (i.val + 1) false
  have sameFinal : machine.eval (prefixWord i ++ suffix) = machine.eval (prefixWord j ++ suffix) := by
    change machine.evalFrom machine.start (_ ++ _) = machine.evalFrom machine.start (_ ++ _)
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    change machine.evalFrom (state i) suffix = machine.evalFrom (state j) suffix
    rw [same]
  have firstAccepted : prefixWord i ++ suffix ∈ machine.accepts := by
    rw [recognizes]
    exact (one_false_prefix_membership_iff _ _ (Nat.succ_pos _)).mpr rfl
  have secondAccepted : prefixWord j ++ suffix ∈ machine.accepts := by
    rw [DFA.mem_accepts, ← sameFinal]
    exact firstAccepted
  rw [recognizes] at secondAccepted
  have equal := (one_false_prefix_membership_iff _ _ (Nat.succ_pos _)).mp secondAccepted
  exact distinct (Fin.ext (Nat.succ.inj equal.symm))

end MathLibrary.MathematicalComputerScience
