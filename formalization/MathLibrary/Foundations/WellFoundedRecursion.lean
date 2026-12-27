import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring

/-!
# Dependent well-founded recursion

Lean's well-founded fixed point supplies existence. Induction gives uniqueness
for rules depending on all immediate predecessors. Lexicographic recursion,
list transfer, and two-node cycles illustrate the hypotheses of the theorem.
-/

set_option autoImplicit false

namespace MathLibrary.Foundations

universe u v

/-- Math Workspace anchor: h-64fbadb0d8a84d9b (Dependent well-founded recursion).
The equation has exactly one dependent solution, including on an empty input type. -/
theorem exists_unique_recursive_solution {Input : Type u} {Result : Input → Type v}
    {r : Input → Input → Prop} (wf : WellFounded r)
    (rule : ∀ x, (∀ y, r y x → Result y) → Result x) :
    ∃! f : ∀ x, Result x, ∀ x, f x = rule x (fun y _ => f y) := by
  refine ⟨wf.fix rule, wf.fix_eq rule, ?_⟩
  intro f satisfies
  funext x
  induction x using wf.induction with
  | h x ih =>
      rw [satisfies x, wf.fix_eq rule x]
      apply congrArg (rule x)
      funext y hy
      exact ih y hy

abbrev NatPairLex : (ℕ × ℕ) → (ℕ × ℕ) → Prop := Prod.Lex (· < ·) (· < ·)

/-- The reset only needs the value at a lexicographically smaller pair. -/
def resetCountStep (jump : ℕ → ℕ) :
    (x : ℕ × ℕ) → (∀ y, NatPairLex y x → ℕ) → ℕ
  | (0, 0), _ => 0
  | (a, b + 1), smaller => 1 + smaller (a, b) (Prod.Lex.right a (Nat.lt_succ_self b))
  | (a + 1, 0), smaller =>
      1 + smaller (a, jump a) (Prod.Lex.left (jump a) 0 (Nat.lt_succ_self a))

/-- A count with unit increments along the second coordinate and a reset at zero. -/
noncomputable def resetCount (jump : ℕ → ℕ) (a b : ℕ) : ℕ :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.fix (resetCountStep jump) (a, b)

theorem reset_count_origin (jump : ℕ → ℕ) : resetCount jump 0 0 = 0 := by
  rw [resetCount, WellFounded.fix_eq]
  rfl

theorem reset_count_step (jump : ℕ → ℕ) (a b : ℕ) :
    resetCount jump a (b + 1) = 1 + resetCount jump a b := by
  rw [resetCount, WellFounded.fix_eq]
  cases a <;> rfl

theorem reset_count_reset (jump : ℕ → ℕ) (a : ℕ) :
    resetCount jump (a + 1) 0 = 1 + resetCount jump a (jump a) := by
  rw [resetCount, WellFounded.fix_eq]
  rfl

/-- Math Workspace anchor: h-b04d2892f4f78485 (Lexicographic reset counter).
The three equations characterize the counter among all functions on pairs. -/
theorem reset_count_unique (jump : ℕ → ℕ) :
    ∃! f : ℕ → ℕ → ℕ, f 0 0 = 0 ∧
      (∀ a b, f a (b + 1) = 1 + f a b) ∧
      (∀ a, f (a + 1) 0 = 1 + f a (jump a)) := by
  refine ⟨resetCount jump, ⟨reset_count_origin jump, reset_count_step jump, reset_count_reset jump⟩, ?_⟩
  intro f laws
  have wf : WellFounded NatPairLex := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  let pairValue := fun x : ℕ × ℕ => f x.1 x.2
  have satisfies : ∀ x, pairValue x = resetCountStep jump x (fun y _ => pairValue y) := by
    rintro ⟨a, b⟩
    cases b with
    | zero =>
        cases a with
        | zero => exact laws.1
        | succ a => exact laws.2.2 a
    | succ b =>
        cases a
        · exact laws.2.1 0 b
        · exact laws.2.1 _ b
  have equal := (exists_unique_recursive_solution wf (resetCountStep jump)).unique
    satisfies (wf.fix_eq (resetCountStep jump))
  funext a b
  exact congrFun equal (a, b)

theorem reset_count_add_second (jump : ℕ → ℕ) (a b : ℕ) :
    resetCount jump a b = resetCount jump a 0 + b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [reset_count_step, ih]
      omega

/-- Math Workspace anchor: h-b04d2892f4f78485 (Lexicographic reset counter).
Resetting to a+1 gives the triangular-number expression in the chapter. -/
theorem increasing_reset_closed_form (a b : ℕ) :
    resetCount (fun n => n + 1) a b = b + a * (a + 3) / 2 := by
  rw [reset_count_add_second]
  have base : resetCount (fun n => n + 1) a 0 = a * (a + 3) / 2 := by
    induction a with
    | zero => simpa using reset_count_origin (fun n => n + 1)
    | succ a ih =>
        have expand : (a + 1) * (a + 1 + 3) = a * (a + 3) + 2 * (a + 2) := by ring
        rw [reset_count_reset, reset_count_add_second, ih, expand]
        omega
  rw [base]
  omega

/-- Math Workspace anchor: h-b04d2892f4f78485 (Lexicographic reset counter).
The reset decreases lexicographic order while increasing the coordinate sum for a>0. -/
theorem increasing_reset_not_sum_decreasing {a : ℕ} (positive : 0 < a) :
    NatPairLex (a, a + 1) (a + 1, 0) ∧ a + 1 + 0 < a + (a + 1) := by
  exact ⟨Prod.Lex.left _ _ (Nat.lt_succ_self _), by omega⟩

/-- Math Workspace anchor: h-6d1ae11be2a69501 (Alternative reset).
The same well-founded step accepts the new reset and yields the new closed form. -/
theorem doubled_reset_closed_form (a b : ℕ) :
    resetCount (fun n => 2 * n + 1) a b = a * (a + 1) + b := by
  rw [reset_count_add_second]
  have base : resetCount (fun n => 2 * n + 1) a 0 = a * (a + 1) := by
    induction a with
    | zero => simpa using reset_count_origin (fun n => 2 * n + 1)
    | succ a ih =>
        rw [reset_count_reset, reset_count_add_second, ih]
        ring
  rw [base]

/-- Math Workspace anchor: h-6d1ae11be2a69501 (Alternative reset). -/
theorem doubled_reset_example :
    resetCount (fun n => 2 * n + 1) 3 2 = 14 := by
  rw [doubled_reset_closed_form]

/-- Math Workspace anchor: h-d73d77e6862c288d (No natural-valued lexicographic rank).
Each point of row zero lies below (1,0), but the ranks along row zero grow without bound. -/
theorem no_nat_rank_for_lex :
    ¬ ∃ m : ℕ × ℕ → ℕ, ∀ x y, NatPairLex x y → m x < m y := by
  rintro ⟨m, increasing⟩
  have rank_at_least (b : ℕ) : b ≤ m (0, b) := by
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih =>
        have h := increasing (0, b) (0, b + 1) (Prod.Lex.right 0 (Nat.lt_succ_self b))
        omega
  have below := increasing (0, m (1, 0)) (1, 0) (Prod.Lex.left _ _ (by decide))
  have lower := rank_at_least (m (1, 0))
  omega

/-- Math Workspace anchor: h-55326ee500ccfb84 (Transferring an element between lists).
The first length decreases and the total length is preserved. -/
theorem list_transfer_lengths {α : Type u} (a : α) (s u : List α) :
    s.length < (a :: s).length ∧
      s.length + (a :: u).length = (a :: s).length + u.length := by
  simp only [List.length_cons]
  omega

/-- Math Workspace anchor: h-55326ee500ccfb84 (Transferring an element between lists).
Lean's accumulator reversal performs the same two recursive steps. -/
theorem list_transfer_example :
    List.reverseAux ([1, 2] : List ℕ) [3, 4] = [2, 1, 3, 4] := rfl

/-- Math Workspace anchor: h-8122c0d3f510ac8b (Two-node cycle).
The two copy rules have exactly the two constant Boolean solutions. -/
theorem copy_cycle_solutions (f : Bool → Bool) :
    (f false = f true ∧ f true = f false) ↔ f = (fun _ => false) ∨ f = (fun _ => true) := by
  constructor
  · intro h
    cases chosen : f false
    · apply Or.inl
      funext a
      cases a
      · exact chosen
      · exact h.2.trans chosen
    · apply Or.inr
      funext a
      cases a
      · exact chosen
      · exact h.2.trans chosen
  · rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩

/-- Math Workspace anchor: h-8122c0d3f510ac8b (Two-node cycle).
One copy rule and one flip rule have no simultaneous solution. -/
theorem flipped_cycle_no_solution (f : Bool → Bool) :
    ¬ (f false = f true ∧ f true = !f false) := by
  intro h
  have impossible := h.1.trans h.2
  cases chosen : f false <;> simp [chosen] at impossible

/-- Math Workspace anchor: h-8122c0d3f510ac8b (Two-node cycle).
The entire two-node set has no minimal element under the cycle relation. -/
theorem bool_cycle_not_well_founded : ¬ WellFounded (fun x y : Bool => x = !y) := by
  intro wf
  obtain ⟨y, _, minimal⟩ := wf.has_min Set.univ ⟨false, Set.mem_univ _⟩
  exact minimal (!y) (Set.mem_univ _) rfl

end MathLibrary.Foundations
