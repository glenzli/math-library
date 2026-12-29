import MathLibrary.MathematicalComputerScience.ResidualDFAMinimality
import Mathlib.Data.Setoid.Basic

/-!
The prefix classes of the textbook and Mathlib's residual-language states
are two presentations of the same deterministic automaton.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v
variable {α : Type u} {σ : Type v}

-- Two histories belong to one class when they have the same legal continuations.
/-- Math Workspace anchor: h-8eebca917c9489f4 (nerodeSetoid). -/
abbrev nerodeSetoid (L : Language α) : Setoid (List α) := Setoid.ker L.leftQuotient

/-- Math Workspace anchor: h-8eebca917c9489f4 (NerodeClass). -/
abbrev NerodeClass (L : Language α) := Quotient (nerodeSetoid L)

/-- Math Workspace anchor: h-8eebca917c9489f4 (nerodeClassOf). -/
def nerodeClassOf (L : Language α) (word : List α) : NerodeClass L :=
  Quotient.mk (nerodeSetoid L) word

/-- Math Workspace anchor: h-8eebca917c9489f4 (nerode_classes_eq_iff). -/
theorem nerode_classes_eq_iff (L : Language α) (x y : List α) :
    nerodeClassOf L x = nerodeClassOf L y ↔ L.leftQuotient x = L.leftQuotient y :=
  ⟨Quotient.exact,@Quotient.sound _ (nerodeSetoid L) x y⟩

/-- Math Workspace anchor: h-8eebca917c9489f4 (nerode_class_distinct_iff_suffix). -/
theorem nerode_class_distinct_iff_suffix (L : Language α) (x y : List α) :
    nerodeClassOf L x ≠ nerodeClassOf L y ↔
      ∃ suffix : List α, (x ++ suffix ∈ L ∧ y ++ suffix ∉ L) ∨
        (y ++ suffix ∈ L ∧ x ++ suffix ∉ L) := by
  classical
  rw [ne_eq,nerode_classes_eq_iff]
  constructor
  · intro distinct
    by_contra noSuffix
    apply distinct
    ext suffix
    rw [Language.mem_leftQuotient,Language.mem_leftQuotient]
    constructor
    · intro acceptsX
      by_contra rejectsY
      exact noSuffix ⟨suffix,Or.inl ⟨acceptsX,rejectsY⟩⟩
    · intro acceptsY
      by_contra rejectsX
      exact noSuffix ⟨suffix,Or.inr ⟨acceptsY,rejectsX⟩⟩
  · rintro ⟨suffix,oneSide⟩ same
    have sameMembership : x ++ suffix ∈ L ↔ y ++ suffix ∈ L :=
      Iff.of_eq (congrArg (fun residual : Language α => suffix ∈ residual) same)
    rcases oneSide with ⟨accepted,rejected⟩ | ⟨accepted,rejected⟩
    · exact rejected (sameMembership.mp accepted)
    · exact rejected (sameMembership.mpr accepted)

/-- Math Workspace anchor: h-8eebca917c9489f4 (nerode_right_append). -/
theorem nerode_right_append (L : Language α) {x y : List α}
    (equal : (nerodeSetoid L).r x y) (suffix : List α) :
    (nerodeSetoid L).r (x ++ suffix) (y ++ suffix) := by
  change L.leftQuotient x = L.leftQuotient y at equal
  change L.leftQuotient (x ++ suffix) = L.leftQuotient (y ++ suffix)
  rw [Language.leftQuotient_append,Language.leftQuotient_append,equal]

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerodeClassDFA). -/
def nerodeClassDFA (L : Language α) : DFA α (NerodeClass L) where
  start := nerodeClassOf L []
  step q a := Quotient.map' (fun x => x ++ [a]) (fun _ _ equal => nerode_right_append L equal [a]) q
  accept := {q | Quotient.lift (fun x => x ∈ L) (fun x y equal => by
      change L.leftQuotient x = L.leftQuotient y at equal
      simpa only [Language.mem_leftQuotient,List.append_nil] using
        congrArg (fun residual : Language α => ([] : List α) ∈ residual) equal) q}

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerode_class_dfa_eval). -/
theorem nerode_class_dfa_eval (L : Language α) (word : List α) :
    (nerodeClassDFA L).eval word = nerodeClassOf L word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word letter ih =>
    rw [DFA.eval_append_singleton,ih]
    rfl

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerodeClassesEquivResiduals). -/
noncomputable def nerodeClassesEquivResiduals (L : Language α) :
    NerodeClass L ≃ Set.range L.leftQuotient :=
  Setoid.quotientKerEquivRange L.leftQuotient

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerode_classes_equiv_mk). -/
theorem nerode_classes_equiv_mk (L : Language α) (word : List α) :
    (nerodeClassesEquivResiduals L (nerodeClassOf L word)).val = L.leftQuotient word := rfl

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerode_class_dfa_is_residual). -/
theorem nerode_class_dfa_is_residual (L : Language α) :
    (nerodeClassDFA L).reindex (nerodeClassesEquivResiduals L) = L.toDFA := by
  let equiv := nerodeClassesEquivResiduals L
  have step (q : NerodeClass L) (a : α) :
      equiv ((nerodeClassDFA L).step q a) = L.toDFA.step (equiv q) a := by
    refine Quotient.inductionOn q ?_
    intro word
    apply Subtype.ext
    change (equiv (nerodeClassOf L (word ++ [a]))).val = _
    rw [show equiv = nerodeClassesEquivResiduals L from rfl,nerode_classes_equiv_mk,
      Language.step_toDFA,show (Quotient.mk (nerodeSetoid L) word) = nerodeClassOf L word from rfl,
      nerode_classes_equiv_mk,Language.leftQuotient_append]
  have start : equiv (nerodeClassDFA L).start = L.toDFA.start := by
    apply Subtype.ext
    rfl
  have accept (q : NerodeClass L) :
      q ∈ (nerodeClassDFA L).accept ↔ equiv q ∈ L.toDFA.accept := by
    refine Quotient.inductionOn q ?_
    intro word
    change word ∈ L ↔ equiv (nerodeClassOf L word) ∈ L.toDFA.accept
    rw [Language.mem_accept_toDFA,show equiv = nerodeClassesEquivResiduals L from rfl,
      nerode_classes_equiv_mk,Language.mem_leftQuotient,List.append_nil]
  have stepEq : ((nerodeClassDFA L).reindex equiv).step = L.toDFA.step := by
    funext q a
    change equiv ((nerodeClassDFA L).step (equiv.symm q) a) = _
    rw [step,Equiv.apply_symm_apply]
  have startEq : ((nerodeClassDFA L).reindex equiv).start = L.toDFA.start := start
  have acceptEq : ((nerodeClassDFA L).reindex equiv).accept = L.toDFA.accept := by
    ext q
    change equiv.symm q ∈ (nerodeClassDFA L).accept ↔ q ∈ L.toDFA.accept
    rw [accept,Equiv.apply_symm_apply]
  change (nerodeClassDFA L).reindex equiv = L.toDFA
  generalize leftDef : (nerodeClassDFA L).reindex equiv = left at *
  generalize rightDef : L.toDFA = right at *
  cases left
  cases right
  cases stepEq
  cases startEq
  cases acceptEq
  rfl

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerode_class_dfa_recognizes). -/
theorem nerode_class_dfa_recognizes (L : Language α) : (nerodeClassDFA L).accepts = L := by
  rw [← DFA.accepts_reindex (nerodeClassDFA L) (nerodeClassesEquivResiduals L),nerode_class_dfa_is_residual]
  exact Language.accepts_toDFA L

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (regular_iff_finite_nerode_classes). -/
theorem regular_iff_finite_nerode_classes (L : Language α) :
    L.IsRegular ↔ Finite (NerodeClass L) := by
  rw [Language.isRegular_iff_finite_range_leftQuotient,← Set.finite_coe_iff]
  exact ⟨fun h => @Finite.of_equiv _ _ h (nerodeClassesEquivResiduals L).symm,
    fun h => @Finite.of_equiv _ _ h (nerodeClassesEquivResiduals L)⟩

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (nerode_class_card_lower_bound). -/
theorem nerode_class_card_lower_bound (L : Language α) (M : DFA α σ) [Finite σ]
    (recognizes : M.accepts = L) : Nat.card (NerodeClass L) ≤ Nat.card σ :=
  (Nat.card_congr (nerodeClassesEquivResiduals L)).le.trans (residual_card_le_dfa_card M recognizes)

end MathLibrary.MathematicalComputerScience
