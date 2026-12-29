import MathLibrary.MathematicalComputerScience.SyntacticWordMonoid
import MathLibrary.MathematicalComputerScience.EquivalenceCertificateExamples

/-!
# Concrete finite-word syntactic monoids

Distinguishing the empty word from a final-b word uses a left context.
The unary cycling example then shows why inaccessible states must be
removed before reading syntactic equivalence from transition maps.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v

variable {σ : Type v}

theorem syntactic_word_class_surjective {α : Type u} (L : Language α) :
    Function.Surjective (syntactic_word_class L) := by
  intro candidate
  obtain ⟨word, same⟩ := (syntactic_congruence L).mk'_surjective candidate
  exact ⟨FreeMonoid.toList word, same⟩

theorem last_a_reachable_distinguishable :
    Function.Surjective ends_in_a_dfa.eval ∧ Function.Injective ends_in_a_dfa.acceptsFrom := by
  constructor
  · intro q
    cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
  · intro p q same
    have lookup : p = true ↔ q = true := by
      change ([] : List Bool) ∈ ends_in_a_dfa.acceptsFrom p ↔ [] ∈ ends_in_a_dfa.acceptsFrom q
      rw [same]
    cases p <;> cases q <;> simp_all

theorem last_a_word_classes_eq_iff (u v : List Bool) :
    syntactic_word_class ends_in_a_dfa.accepts u = syntactic_word_class ends_in_a_dfa.accepts v ↔
      u.getLast? = v.getLast? := by
  have evalFrom_last (q : Bool) (word : List Bool) :
      ends_in_a_dfa.evalFrom q word = (word.getLast?.map not).getD q := by
    cases word using List.reverseRecOn with
    | nil => rfl
    | append_singleton prefixWord letter =>
      rw [DFA.evalFrom_of_append]
      simp [ends_in_a_dfa]
  have kernel := syntactic_congruence_eq_transition_kernel ends_in_a_dfa
    last_a_reachable_distinguishable.1 last_a_reachable_distinguishable.2
  unfold syntactic_word_class
  rw [Con.coe_mk', (syntactic_congruence _).eq, kernel]
  change dfa_transition_hom ends_in_a_dfa (FreeMonoid.ofList u) =
    dfa_transition_hom ends_in_a_dfa (FreeMonoid.ofList v) ↔ _
  constructor
  · intro same
    have values (q : Bool) := congrArg (fun t : (Function.End Bool)ᵐᵒᵖ => MulOpposite.unop t q) same
    have atFalse := values false
    have atTrue := values true
    change ends_in_a_dfa.evalFrom false u = ends_in_a_dfa.evalFrom false v at atFalse
    change ends_in_a_dfa.evalFrom true u = ends_in_a_dfa.evalFrom true v at atTrue
    rw [evalFrom_last, evalFrom_last] at atFalse atTrue
    cases hu : u.getLast? <;> cases hv : v.getLast? <;> simp_all
  · intro last
    apply MulOpposite.unop_injective
    funext q
    change ends_in_a_dfa.evalFrom q u = ends_in_a_dfa.evalFrom q v
    rw [evalFrom_last, evalFrom_last, last]

/-- Math Workspace anchor: h-16d4eff1947a7822 (last a three classes). -/
theorem last_a_three_classes :
    Function.Bijective (fun last : Option Bool =>
      syntactic_word_class ends_in_a_dfa.accepts last.toList) := by
  constructor
  · intro a b same
    have last := (last_a_word_classes_eq_iff _ _).mp same
    cases a <;> cases b <;> simp_all
  · intro candidate
    obtain ⟨word, rfl⟩ := syntactic_word_class_surjective ends_in_a_dfa.accepts candidate
    refine ⟨word.getLast?, (last_a_word_classes_eq_iff _ _).mpr ?_⟩
    cases word.getLast? <;> rfl

/-- Math Workspace anchor: h-16d4eff1947a7822 (last a empty and b context). -/
theorem last_a_empty_and_b_context :
    ends_in_a_dfa.eval [] = ends_in_a_dfa.eval [true] ∧
    [false] ++ ([] : List Bool) ++ [] ∈ ends_in_a_dfa.accepts ∧
    [false] ++ [true] ++ [] ∉ ends_in_a_dfa.accepts := by
  change false = false ∧ true = true ∧ false ≠ true
  decide

def unary_even_dfa : DFA Unit Bool where
  start := false
  step := fun q _ => !q
  accept := {false}

def unary_swap : (Function.End Bool)ᵐᵒᵖ :=
  dfa_transition_hom unary_even_dfa (FreeMonoid.of ())

theorem unary_even_dfa_evalFrom (q : Bool) (word : List Unit) :
    unary_even_dfa.evalFrom q word = if word.length % 2 = 0 then q else !q := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word letter ih =>
    rw [DFA.evalFrom_of_append, ih]
    simp only [DFA.evalFrom_singleton, unary_even_dfa, List.length_append, List.length_singleton]
    by_cases even : word.length % 2 = 0
    · have odd : (word.length + 1) % 2 ≠ 0 := by omega
      simp [even, odd]
    · have nextEven : (word.length + 1) % 2 = 0 := by omega
      simp [even, nextEven]

theorem unary_even_dfa_accepts (word : List Unit) :
    word ∈ unary_even_dfa.accepts ↔ word.length % 2 = 0 := by
  rw [DFA.mem_accepts]
  change unary_even_dfa.evalFrom false word = false ↔ _
  rw [unary_even_dfa_evalFrom]
  split <;> simp_all

theorem unary_even_dfa_minimal [Finite σ] (M : DFA Unit σ)
    (recognizes : M.accepts = unary_even_dfa.accepts) : 2 ≤ Nat.card σ := by
  have differs : M.eval [()] ≠ M.eval [] := by
    intro same
    have indistinguishable : ([] : List Unit) ∈ M.accepts ↔ [()] ∈ M.accepts := by
      simp only [DFA.mem_accepts, same]
    rw [recognizes, unary_even_dfa_accepts, unary_even_dfa_accepts] at indistinguishable
    exact (by decide : ¬ (List.length ([] : List Unit) % 2 = 0 ↔ List.length [()] % 2 = 0))
      indistinguishable
  have injective : Function.Injective (fun q : Bool => if q then M.eval [()] else M.eval []) := by
    intro p q same
    cases p <;> cases q
    · rfl
    · exact (differs same.symm).elim
    · exact (differs same).elim
    · rfl
  have boolCard : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [← boolCard]
  exact Nat.card_le_card_of_injective _ injective

theorem unary_even_two_transformations :
    Set.range (dfa_transition_hom unary_even_dfa) = {1, unary_swap} := by
  ext transform
  constructor
  · rintro ⟨word, rfl⟩
    let letters := FreeMonoid.toList word
    by_cases even : letters.length % 2 = 0
    · left
      apply MulOpposite.unop_injective
      funext q
      change unary_even_dfa.evalFrom q letters = q
      simp [unary_even_dfa_evalFrom, even]
    · right
      apply MulOpposite.unop_injective
      funext q
      change unary_even_dfa.evalFrom q letters = !q
      simp [unary_even_dfa_evalFrom, even]
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨FreeMonoid.of (), rfl⟩

/-- Math Workspace anchor: h-1637d99aa289e820 (unary even transition products). -/
theorem unary_even_transition_products :
    (1 : (Function.End Bool)ᵐᵒᵖ) * 1 = 1 ∧
      1 * unary_swap = unary_swap ∧ unary_swap * 1 = unary_swap ∧ unary_swap * unary_swap = 1 := by
  refine ⟨one_mul _, one_mul _, mul_one _, ?_⟩
  apply MulOpposite.unop_injective
  funext q
  change Bool.not (Bool.not q) = q
  exact Bool.not_not _

theorem unary_swap_consecutive_powers_differ (k : ℕ) : unary_swap ^ k ≠ unary_swap ^ (k + 1) := by
  intro same
  rw [pow_succ] at same
  have tested := congrArg (fun t : (Function.End Bool)ᵐᵒᵖ => MulOpposite.unop t false) same
  change MulOpposite.unop (unary_swap ^ k) false = !(MulOpposite.unop (unary_swap ^ k) false) at tested
  generalize MulOpposite.unop (unary_swap ^ k) false = value at tested
  cases value <;> cases tested

def no_b_language : Language Bool := {word | true ∉ word}

theorem no_b_classes_exactly_by_occurrence (u v : List Bool) :
    syntactic_word_class no_b_language u = syntactic_word_class no_b_language v ↔
      (true ∈ u ↔ true ∈ v) := by
  rw [syntactic_word_class_eq_iff]
  constructor
  · intro same
    exact not_iff_not.mp (by simpa [no_b_language] using same [] [])
  · intro same x y
    change (true ∉ x ++ u ++ y) ↔ (true ∉ x ++ v ++ y)
    simp only [List.mem_append, same]

/-- Math Workspace anchor: h-1ea1fe4928ac4702 (no b two classes). -/
theorem no_b_two_classes :
    ∀ t : SyntacticWordMonoid no_b_language, t = 1 ∨ t = syntactic_word_class no_b_language [true] := by
  intro t
  obtain ⟨word, rfl⟩ := syntactic_word_class_surjective no_b_language t
  by_cases occurs : true ∈ word
  · exact Or.inr ((no_b_classes_exactly_by_occurrence _ _).mpr (by simp [occurs]))
  · rw [← syntactic_word_empty_class no_b_language]
    exact Or.inl ((no_b_classes_exactly_by_occurrence _ _).mpr (by simp [occurs]))

/-- Math Workspace anchor: h-1ea1fe4928ac4702 (no b nonidentity absorbing). -/
theorem no_b_nonidentity_absorbing :
    let z := syntactic_word_class no_b_language [true]
    z ≠ 1 ∧ ∀ t : SyntacticWordMonoid no_b_language, t * z = z ∧ z * t = z := by
  dsimp
  refine ⟨?_, ?_⟩
  · rw [← syntactic_word_empty_class no_b_language, no_b_classes_exactly_by_occurrence]
    simp
  · intro t
    obtain ⟨word, rfl⟩ := syntactic_word_class_surjective no_b_language t
    rw [← syntactic_word_class_append, ← syntactic_word_class_append]
    simp [no_b_classes_exactly_by_occurrence, List.mem_append]

theorem no_b_all_idempotent (t : SyntacticWordMonoid no_b_language) : t * t = t := by
  rcases no_b_two_classes t with rfl | rfl
  · exact one_mul _
  · exact (no_b_nonidentity_absorbing.2 _).1

def last_a_transform (letter : Bool) : (Function.End Bool)ᵐᵒᵖ :=
  dfa_transition_hom ends_in_a_dfa (FreeMonoid.of letter)

theorem last_a_constants_multiply (a b : Bool) :
    last_a_transform a * last_a_transform b = last_a_transform b := rfl

/-- Math Workspace anchor: h-d348869ca042276a (last a three transformations). -/
theorem last_a_three_transformations :
    Set.range (dfa_transition_hom ends_in_a_dfa) = {1, last_a_transform false, last_a_transform true} := by
  ext transform
  constructor
  · rintro ⟨word, rfl⟩
    let letters := FreeMonoid.toList word
    have rep : FreeMonoid.ofList letters = word := rfl
    rw [← rep]
    cases letters using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton prefixWord letter =>
      have readsLast : dfa_transition_hom ends_in_a_dfa (FreeMonoid.ofList (prefixWord ++ [letter])) =
          last_a_transform letter := by
        apply MulOpposite.unop_injective
        funext q
        change ends_in_a_dfa.evalFrom q (prefixWord ++ [letter]) = !letter
        rw [DFA.evalFrom_of_append]
        rfl
      change dfa_transition_hom ends_in_a_dfa (FreeMonoid.ofList (prefixWord ++ [letter])) ∈ _
      rw [readsLast]
      cases letter
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨FreeMonoid.of false, rfl⟩
    · exact ⟨FreeMonoid.of true, rfl⟩

/-- Math Workspace anchor: h-00c8e685ae0199e6 (last a constants do not commute). -/
theorem last_a_constants_do_not_commute :
    last_a_transform false * last_a_transform true ≠ last_a_transform true * last_a_transform false := by
  rw [last_a_constants_multiply, last_a_constants_multiply]
  intro same
  have checked := congrArg (fun t : (Function.End Bool)ᵐᵒᵖ => MulOpposite.unop t false) same
  change false = true at checked
  cases checked

/-- Math Workspace anchor: h-eecccfbf2a5011ee (last a monoid all idempotent). -/
theorem last_a_monoid_all_idempotent (t : SyntacticWordMonoid ends_in_a_dfa.accepts) : t * t = t := by
  obtain ⟨last, rfl⟩ := last_a_three_classes.surjective t
  rw [← syntactic_word_class_append, last_a_word_classes_eq_iff]
  cases last <;> rfl

/-- The initial state is represented by none; neither of the other states is accessible. -/
def unary_unreachable_cycle_dfa : DFA Unit (Option Bool) where
  start := none
  accept := {none}
  step := fun q _ => q.map not

theorem unary_cycle_only_start_reachable (word : List Unit) :
    unary_unreachable_cycle_dfa.eval word = none := by
  change unary_unreachable_cycle_dfa.evalFrom none word = none
  induction word with
  | nil => rfl
  | cons letter rest ih =>
    rw [DFA.evalFrom_cons]
    exact ih

theorem unary_cycle_accepts_every_word : unary_unreachable_cycle_dfa.accepts = Set.univ := by
  ext word
  rw [DFA.mem_accepts, unary_cycle_only_start_reachable]
  exact iff_of_true rfl (Set.mem_univ _)

/-- Math Workspace anchor: h-3edeae2caddbbae0 (unary unreachable cycle does not stabilize). -/
theorem unary_unreachable_cycle_does_not_stabilize (k : ℕ) :
    let turn := dfa_transition_hom unary_unreachable_cycle_dfa (FreeMonoid.of ())
    turn ^ k ≠ turn ^ (k + 1) := by
  intro turn same
  rw [pow_succ] at same
  have tested := congrArg (fun t : (Function.End (Option Bool))ᵐᵒᵖ =>
    MulOpposite.unop t (some false)) same
  have mapSome (n : ℕ) : MulOpposite.unop (turn ^ n) (some false) =
      some (MulOpposite.unop (unary_swap ^ n) false) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (MulOpposite.unop (turn ^ n) (some false)).map not =
        some (!(MulOpposite.unop (unary_swap ^ n) false))
      rw [ih]
      rfl
  change MulOpposite.unop (turn ^ k) (some false) =
    (MulOpposite.unop (turn ^ k) (some false)).map not at tested
  rw [mapSome k] at tested
  generalize MulOpposite.unop (unary_swap ^ k) false = value at tested
  cases value <;> cases tested

def unary_all_words_minimal_dfa : DFA Unit Unit where
  start := ()
  step := fun _ _ => ()
  accept := Set.univ

theorem unary_all_words_minimal_recognizes :
    unary_all_words_minimal_dfa.accepts = unary_unreachable_cycle_dfa.accepts := by
  rw [unary_cycle_accepts_every_word]
  ext word
  rw [DFA.mem_accepts]
  exact iff_of_true (Set.mem_univ _) (Set.mem_univ _)

theorem unary_all_words_minimal_state_count [Finite σ] (M : DFA Unit σ) : 1 ≤ Nat.card σ := by
  letI : Nonempty σ := ⟨M.start⟩
  exact Nat.card_pos

/-- Math Workspace anchor: h-3edeae2caddbbae0 (unary all words syntactic trivial). -/
theorem unary_all_words_syntactic_trivial :
    ∀ t : SyntacticWordMonoid unary_unreachable_cycle_dfa.accepts, t = 1 := by
  intro t
  obtain ⟨word, rfl⟩ := syntactic_word_class_surjective _ t
  rw [← syntactic_word_empty_class, syntactic_word_class_eq_iff]
  rw [unary_cycle_accepts_every_word]
  exact fun _ _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)

end MathLibrary.MathematicalComputerScience
