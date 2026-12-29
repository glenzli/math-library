import MathLibrary.MathematicalComputerScience.DFAEquivalenceCertificates
import MathLibrary.MathematicalComputerScience.ResidualLanguageExamples

/-!
# Concrete disagreement and equivalence certificates

The last-letter test and the occurrence test disagree first on a two-letter
word. Parity counters with two and four states have a four-pair closed
certificate. A completed one-arrow partial DFA has three distinguishable
reachable states.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

def ends_in_a_dfa : DFA Bool Bool where
  start := false
  step := fun _ a => !a
  accept := {true}

def contains_a_dfa : DFA Bool Bool where
  start := false
  step := fun q a => q || !a
  accept := {true}

theorem ends_in_a_dfa_accepts (word : List Bool) :
    word ∈ ends_in_a_dfa.accepts ↔ ∃ before, word = before ++ [false] := by
  cases word using List.reverseRecOn with
  | nil =>
    change false = true ↔ ∃ before, [] = before ++ [false]
    simp
  | append_singleton word letter =>
    rw [DFA.mem_accepts, DFA.eval_append_singleton]
    change (!letter) = true ↔ ∃ before, word ++ [letter] = before ++ [false]
    cases letter
    · exact iff_of_true rfl ⟨word, rfl⟩
    · constructor
      · intro impossible
        cases impossible
      · rintro ⟨before, same⟩
        have last := congrArg List.getLast? same
        simp at last

theorem contains_a_dfa_accepts (word : List Bool) :
    word ∈ contains_a_dfa.accepts ↔ false ∈ word := by
  induction word using List.reverseRecOn with
  | nil =>
    change false = true ↔ false ∈ ([] : List Bool)
    simp
  | append_singleton word letter ih =>
    rw [DFA.mem_accepts, DFA.eval_append_singleton]
    change (contains_a_dfa.eval word || !letter) = true ↔ false ∈ word ++ [letter]
    change contains_a_dfa.eval word = true ↔ false ∈ word at ih
    rw [Bool.or_eq_true, ih, List.mem_append, List.mem_singleton]
    cases letter <;> simp

theorem last_and_contains_a_shortest_disagreement :
    DFAComparisonValid ends_in_a_dfa contains_a_dfa (.inl [false, true]) := by
  refine ⟨?_, ?_⟩
  · change ¬ (false = true ↔ true = true)
    decide
  · intro word differs
    change 2 ≤ word.length
    by_contra! short
    cases word with
    | nil => exact differs Iff.rfl
    | cons a word =>
      cases word with
      | nil => cases a <;> exact differs Iff.rfl
      | cons b rest =>
        simp only [List.length_cons] at short
        omega

/-- Math Workspace anchor: h-0161ffdcd2fdc215 (The first disagreement occurs at depth two). -/
theorem last_and_contains_bfs_first_difference :
    (∀ q ∈ dfa_bfs_ball (disagreement_dfa ends_in_a_dfa contains_a_dfa) 1,
        q ∉ (disagreement_dfa ends_in_a_dfa contains_a_dfa).accept) ∧
    (false, true) ∈ dfa_bfs_ball (disagreement_dfa ends_in_a_dfa contains_a_dfa) 2 ∧
    (false, true) ∈ (disagreement_dfa ends_in_a_dfa contains_a_dfa).accept := by
  refine ⟨?_, (mem_dfa_bfs_ball _ _ _).mpr ⟨[false, true], by decide, rfl⟩, ?_⟩
  · intro q reached different
    obtain ⟨word, within, reaches⟩ := (mem_dfa_bfs_ball _ _ _).mp reached
    have differs := (disagreement_dfa_accepts ends_in_a_dfa contains_a_dfa word).mp
      (by rwa [DFA.mem_accepts, reaches])
    have least := last_and_contains_a_shortest_disagreement.2 word differs
    change 2 ≤ word.length at least
    omega
  · exact last_and_contains_a_shortest_disagreement.1

def mod_two_a_even : DFA Bool (Fin 2) := count_dfa 2 (fun a => !a) 0

def mod_four_a_even : DFA Bool (Fin 4) :=
  {count_dfa 4 (fun a => !a) 0 with accept := {q | q = 0 ∨ q = 2}}

def parity_four_pair_certificate : Set (Fin 2 × Fin 4) :=
  {(0, 0), (1, 1), (0, 2), (1, 3)}

theorem parity_four_pair_membership (p : Fin 2) (q : Fin 4) :
    (p, q) ∈ parity_four_pair_certificate ↔ p.val = q.val % 2 := by
  fin_cases p <;> fin_cases q <;> simp [parity_four_pair_certificate]

/-- Math Workspace anchor: h-b2eda981f4875731 (The explicit four pairs certify equivalence). -/
theorem parity_four_pair_is_certificate :
    DFAAgreementCertificate mod_two_a_even mod_four_a_even parity_four_pair_certificate := by
  refine ⟨(parity_four_pair_membership 0 0).mpr rfl, ?_, ?_⟩
  · rintro ⟨p, q⟩ mem a
    have agrees := (parity_four_pair_membership p q).mp mem
    cases a
    · change ((p + 1 : Fin 2), (q + 1 : Fin 4)) ∈ parity_four_pair_certificate
      rw [parity_four_pair_membership, Fin.val_add, Fin.val_add]
      change (p.val + 1) % 2 = ((q.val + 1) % 4) % 2
      omega
    · exact mem
  · rintro ⟨p, q⟩ mem
    have agrees := (parity_four_pair_membership p q).mp mem
    change p = 0 ↔ q = 0 ∨ q = 2
    rw [← Fin.val_inj, ← Fin.val_inj, ← Fin.val_inj]
    change p.val = 0 ↔ q.val = 0 ∨ q.val = 2
    have qBound := q.isLt
    omega

theorem mod_two_a_and_mod_four_a_even_equivalent : mod_two_a_even.accepts = mod_four_a_even.accepts :=
  agreement_certificate_sound _ _ parity_four_pair_is_certificate

def single_arrow_partial_step : Bool → Bool → Option Bool
  | false, false => some true
  | _, _ => none

def single_arrow_complete_dfa : DFA Bool (Option Bool) :=
  partial_completion single_arrow_partial_step false {true}

/-- Math Workspace anchor: h-bcd2d152e9825838 (The completed single arrow has the specified transitions). -/
theorem single_arrow_completion_details :
    single_arrow_complete_dfa.accepts = partial_accepts single_arrow_partial_step false {true} ∧
    single_arrow_complete_dfa.step (some false) false = some true ∧
    single_arrow_complete_dfa.step (some false) true = none ∧
    (∀ a, single_arrow_complete_dfa.step (some true) a = none) ∧
    (∀ a, single_arrow_complete_dfa.step none a = none) :=
  ⟨partial_completion_accepts _ _ _, rfl, rfl, fun a => by cases a <;> rfl, fun _ => rfl⟩

private theorem single_arrow_accepts_from (q : Option Bool) (word : List Bool) :
    word ∈ single_arrow_complete_dfa.acceptsFrom q ↔
      single_arrow_complete_dfa.evalFrom q word = some true := by
  change (∃ old, single_arrow_complete_dfa.evalFrom q word = some old ∧ old = true) ↔ _
  simp

theorem single_arrow_distinguishing_witnesses :
    single_arrow_complete_dfa.eval [] = some false ∧
    single_arrow_complete_dfa.eval [false] = some true ∧
    single_arrow_complete_dfa.eval [true] = none ∧
    ([] : List Bool) ∈ single_arrow_complete_dfa.acceptsFrom (some true) ∧
    ([] : List Bool) ∉ single_arrow_complete_dfa.acceptsFrom (some false) ∧
    ([] : List Bool) ∉ single_arrow_complete_dfa.acceptsFrom none ∧
    [false] ∈ single_arrow_complete_dfa.acceptsFrom (some false) ∧
    [false] ∉ single_arrow_complete_dfa.acceptsFrom none := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [single_arrow_accepts_from] <;> decide

/-- Math Workspace anchor: h-bcd2d152e9825838 (All three completed states are required). -/
theorem single_arrow_completion_minimal : Nat.card (Set.range single_arrow_complete_dfa.accepts.leftQuotient) = 3 := by
  rw [residual_card_of_reachable_distinct]
  · simp
  · intro q
    cases q with
    | none => exact ⟨[true], rfl⟩
    | some q =>
      cases q
      · exact ⟨[], rfl⟩
      · exact ⟨[false], rfl⟩
  · intro q r same
    have empty : ([] : List Bool) ∈ single_arrow_complete_dfa.acceptsFrom q ↔
        ([] : List Bool) ∈ single_arrow_complete_dfa.acceptsFrom r :=
      Iff.of_eq (congrArg (fun lang : Language Bool => ([] : List Bool) ∈ lang) same)
    have a : [false] ∈ single_arrow_complete_dfa.acceptsFrom q ↔
        [false] ∈ single_arrow_complete_dfa.acceptsFrom r :=
      Iff.of_eq (congrArg (fun lang : Language Bool => [false] ∈ lang) same)
    obtain ⟨_, _, _, emptyR, notEmptyQ, notEmptySink, aQ, notASink⟩ :=
      single_arrow_distinguishing_witnesses
    fin_cases q <;> fin_cases r <;>
      first
      | rfl
      | exact (notEmptyQ (empty.mp emptyR)).elim
      | exact (notEmptySink (empty.mp emptyR)).elim
      | exact (notEmptyQ (empty.mpr emptyR)).elim
      | exact (notEmptySink (empty.mpr emptyR)).elim
      | exact (notASink (a.mp aQ)).elim
      | exact (notASink (a.mpr aQ)).elim

end MathLibrary.MathematicalComputerScience
