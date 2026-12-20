import Lean

theorem two_pow_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : n + 1 + 1 ≤ (n + 1) + (n + 1) :=
      Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) (n + 1)
    have h₂ : (n + 1) + (n + 1) ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
    calc
      n + 1 + 1 ≤ (n + 1) + (n + 1) := h
      _ ≤ 2 ^ n + 2 ^ n := h₂
      _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_two]

#check two_pow_ge_succ
#print axioms two_pow_ge_succ
