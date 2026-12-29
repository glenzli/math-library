import MathLibrary.MathematicalComputerScience.ResidualDFAMinimality
import Mathlib.Data.Fin.Tuple.Basic

/-!
# An exact shift register and its number of states

The register retains a window of the initial zero padding and the input. To
distinguish two full registers, append just enough zeros to expose one
position on which they differ.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- The integer `k` here is the zero-based position from the right. -/
def kth_from_end_language (k : ℕ) : Language Bool :=
  {word | k + 1 ≤ word.length ∧ word[word.length - (k + 1)]? = some true}

/-- The register width is `k + 1`, with the oldest bit at position zero. -/
def bit_register_dfa (k : ℕ) : DFA Bool (Fin (k + 1) → Bool) where
  start := fun _ => false
  step := fun state next => Fin.snoc (fun i : Fin k => state i.succ) next
  accept := {state | state 0 = true}

theorem bit_register_eval_window (k : ℕ) (state : Fin (k + 1) → Bool) (word : List Bool)
    (i : Fin (k + 1)) :
    (bit_register_dfa k).evalFrom state word i =
      ((List.ofFn state ++ word)[word.length + i.val]?).getD false := by
  induction word using List.reverseRecOn generalizing i with
  | nil =>
    rw [DFA.evalFrom_nil, List.length_nil, Nat.zero_add, List.append_nil, List.getElem?_ofFn,
      dif_pos i.isLt]
    rfl
  | append_singleton word a ih =>
    rw [DFA.evalFrom_append_singleton]
    induction i using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ => Bool) (fun j : Fin k => (bit_register_dfa k).evalFrom state word j.succ) a (Fin.last k) = _
      rw [Fin.snoc_last]
      have index : (word ++ [a]).length + (Fin.last k).val = (List.ofFn state ++ word).length := by
        simp
        omega
      rw [index, ← List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    | cast i =>
      change Fin.snoc (α := fun _ => Bool) (fun j : Fin k => (bit_register_dfa k).evalFrom state word j.succ) a i.castSucc = _
      rw [Fin.snoc_castSucc, ih]
      have index : (word ++ [a]).length + i.castSucc.val = word.length + i.succ.val := by
        simp
        omega
      have beforeEnd : word.length + i.succ.val < (List.ofFn state ++ word).length := by
        rw [List.length_append, List.length_ofFn, Fin.val_succ]
        have inside := i.isLt
        omega
      rw [index, ← List.append_assoc, List.getElem?_append_left beforeEnd]

/-- Math Workspace anchor: h-c8805e5d593b8eef (The true shift register accepts the specified position). -/
theorem bit_register_dfa_accepts (k : ℕ) : (bit_register_dfa k).accepts = kth_from_end_language k := by
  ext word
  change (bit_register_dfa k).evalFrom (fun _ => false) word 0 = true ↔
    k + 1 ≤ word.length ∧ word[word.length - (k + 1)]? = some true
  rw [bit_register_eval_window]
  simp only [Fin.val_zero, Nat.add_zero]
  by_cases large : k + 1 ≤ word.length
  · rw [List.getElem?_append_right (by simpa using large), List.length_ofFn]
    simp only [large, true_and]
    cases h : word[word.length - (k + 1)]? with
    | none => decide
    | some a => cases a <;> decide
  · rw [List.getElem?_append_left (by simpa using Nat.lt_of_not_ge large), List.getElem?_ofFn,
      dif_pos (Nat.lt_of_not_ge large)]
    simp [large]

theorem bit_register_reads_full_state (k : ℕ) (state : Fin (k + 1) → Bool) :
    (bit_register_dfa k).eval (List.ofFn state) = state := by
  funext i
  change (bit_register_dfa k).evalFrom (fun _ => false) (List.ofFn state) i = state i
  rw [bit_register_eval_window, List.getElem?_append_right (by simp), List.length_ofFn,
      List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

theorem bit_register_zero_suffix_reads_position (k : ℕ) (state : Fin (k + 1) → Bool)
    (i : Fin (k + 1)) :
    (bit_register_dfa k).eval (List.ofFn state ++ List.replicate i.val false) 0 = state i := by
  change (bit_register_dfa k).evalFrom (bit_register_dfa k).start
    (List.ofFn state ++ List.replicate i.val false) 0 = _
  rw [DFA.evalFrom_of_append]
  change (bit_register_dfa k).evalFrom ((bit_register_dfa k).eval (List.ofFn state))
    (List.replicate i.val false) 0 = _
  rw [bit_register_reads_full_state, bit_register_eval_window]
  simp only [List.length_replicate, Fin.val_zero, Nat.add_zero]
  rw [List.getElem?_append_left (by simpa using i.isLt), List.getElem?_ofFn, dif_pos i.isLt]
  rfl

theorem bit_register_prefix_residuals_injective (k : ℕ) :
    Function.Injective ((kth_from_end_language k).leftQuotient ∘
      (List.ofFn : (Fin (k + 1) → Bool) → List Bool)) := by
  intro left right residual
  funext i
  let suffix := List.replicate i.val false
  have sees (state : Fin (k + 1) → Bool) :
      suffix ∈ (kth_from_end_language k).leftQuotient (List.ofFn state) ↔ state i = true := by
    rw [Language.mem_leftQuotient, ← bit_register_dfa_accepts, DFA.mem_accepts]
    change (bit_register_dfa k).eval (List.ofFn state ++ suffix) 0 = true ↔ _
    rw [bit_register_zero_suffix_reads_position]
  change (kth_from_end_language k).leftQuotient (List.ofFn left) =
    (kth_from_end_language k).leftQuotient (List.ofFn right) at residual
  have sameBit : left i = true ↔ right i = true := by
    rw [← sees left, ← sees right, residual]
  exact Bool.eq_iff_iff.mpr sameBit

theorem bit_register_state_card (k : ℕ) :
    Nat.card (Fin (k + 1) → Bool) = 2 ^ (k + 1) := by
  simp [Nat.card_eq_fintype_card]

/-- Math Workspace anchor: h-c8805e5d593b8eef (The shift register size is a lower bound). -/
theorem kth_from_end_state_limit {σ : Type*} [Finite σ] (k : ℕ) (M : DFA Bool σ)
    (recognizes : M.accepts = kth_from_end_language k) : 2 ^ (k + 1) ≤ Nat.card σ := by
  rw [← bit_register_state_card k]
  apply Nat.card_le_card_of_injective (M.eval ∘ List.ofFn)
  exact distinguishable_prefixes_reach_distinct_states M recognizes List.ofFn
    (bit_register_prefix_residuals_injective k)

/-- Math Workspace anchor: h-b69600531a5bd61b (The concrete third-position witness and eight-state lower bound). -/
theorem third_from_end_witness :
    ([false, false, true] ++ [false]) ∉ kth_from_end_language 2 ∧
      ([false, true, true] ++ [false]) ∈ kth_from_end_language 2 ∧
      ∀ M : DFA Bool (Fin 7), M.accepts ≠ kth_from_end_language 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ (3 ≤ (4 : ℕ) ∧ some false = some true)
    decide
  · change 3 ≤ (4 : ℕ) ∧ some true = some true
    decide
  · intro M recognizes
    have bound := kth_from_end_state_limit 2 M recognizes
    simp at bound

end MathLibrary.MathematicalComputerScience
