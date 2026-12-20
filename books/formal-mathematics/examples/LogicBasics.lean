import Lean

theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  exact And.intro h.right h.left

theorem all_to_one (P : Nat → Prop) (h : ∀ n : Nat, P n) : P 0 :=
  h 0

theorem has_successor_witness : ∀ n : Nat, ∃ m : Nat, m = n + 1 := by
  intro n
  exact ⟨n + 1, rfl⟩

#check and_swap
#check all_to_one
#check has_successor_witness
#print axioms and_swap
#print axioms all_to_one
#print axioms has_successor_witness
