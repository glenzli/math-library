import MathLibrary.Combinatorics.AttributeClosure.Forward.Saturation

/-! # A four-attribute example of synchronous rounds and a single reverse scan -/

namespace MathLibrary.Combinatorics.AttributeClosure.ForwardExamples

open Forward

abbrev a : Fin 4 := 0
abbrev b : Fin 4 := 1
abbrev c : Fin 4 := 2
abbrev d : Fin 4 := 3

def a_to_b : Rule (Fin 4) := ⟨{a}, {b}⟩
def b_to_c : Rule (Fin 4) := ⟨{b}, {c}⟩
def ac_to_d : Rule (Fin 4) := ⟨{a, c}, {d}⟩

/-- The three implications on the four attributes. -/
def rules : Finset (Rule (Fin 4)) := {a_to_b, b_to_c, ac_to_d}

theorem all_attributes : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by decide

/-- Starting with the first attribute requires three rounds of strict growth. -/
theorem rounds_from_a :
    round rules {a} 0 = {a} ∧
    round rules {a} 1 = {a, b} ∧
    round rules {a} 2 = {a, b, c} ∧
    round rules {a} 3 = {a, b, c, d} ∧
    round rules {a} 4 = round rules {a} 3 := by decide

theorem closure_from_a : saturate rules {a} = (Finset.univ : Finset (Fin 4)) := by
  have hfuel : budget ({a} : Finset (Fin 4)) = 3 := by decide
  rw [saturate, hfuel, all_attributes]
  exact rounds_from_a.2.2.2.1

/-- Starting with the second attribute adds the third and is then stable. -/
theorem initial_rounds_from_b :
    round rules {b} 0 = {b} ∧
    round rules {b} 1 = {b, c} ∧
    round rules {b} 2 = round rules {b} 1 := by decide

theorem rounds_from_b (t : ℕ) (ht : 1 ≤ t) : round rules {b} t = {b, c} := by
  have hmodel := (round_succ_eq_iff_model rules {b} 1).1 initial_rounds_from_b.2.2
  exact (round_stable_from rules {b} hmodel ht).trans initial_rounds_from_b.2.1

theorem closure_from_b : saturate rules {b} = {b, c} :=
  rounds_from_b (budget {b}) (by decide)

theorem last_rule_disabled_from_b (t : ℕ) :
    ¬ ac_to_d.premise ⊆ round rules {b} t := by
  intro h
  have ha := h (by decide : a ∈ ac_to_d.premise)
  cases t with
  | zero => exact (by decide : a ∉ ({b} : Finset (Fin 4))) ha
  | succ t =>
      rw [rounds_from_b (t + 1) (Nat.succ_le_succ (Nat.zero_le t))] at ha
      exact (by decide : a ∉ ({b, c} : Finset (Fin 4))) ha

/-- Apply one rule to the current state in a sequential scan. -/
def applyRule (rule : Rule (Fin 4)) (S : Finset (Fin 4)) : Finset (Fin 4) :=
  if rule.premise ⊆ S then S ∪ rule.conclusion else S

/-- The last rule is examined first, and each rule sees the current accumulator. -/
def reverseScan (S : Finset (Fin 4)) : Finset (Fin 4) :=
  [ac_to_d, b_to_c, a_to_b].foldl (fun acc rule => applyRule rule acc) S

theorem reverse_scan_from_a : reverseScan {a} = {a, b} := by decide

theorem step_after_reverse_scan : step rules (reverseScan {a}) = {a, b, c} := by decide

theorem reverse_scan_not_model : ¬ Model rules (reverseScan {a}) := by
  intro h
  have hfixed := (step_eq_iff_model rules _).2 h
  rw [step_after_reverse_scan, reverse_scan_from_a] at hfixed
  exact (by decide : ({a, b, c} : Finset (Fin 4)) ≠ {a, b}) hfixed

theorem reverse_scan_ne_closure : reverseScan {a} ≠ saturate rules {a} := by
  intro h
  exact reverse_scan_not_model (h.symm ▸ saturate_model rules {a})

end MathLibrary.Combinatorics.AttributeClosure.ForwardExamples
