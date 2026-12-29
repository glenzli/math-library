import MathLibrary.MathematicalComputerScience.ResidualDFAMinimality
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The syntactic monoid of a finite-word language

Use both a left and a right context, so composition of word classes is
well defined. A finite recognizing monoid factors onto the syntactic
monoid. For the transition action, multiplication reads the left factor
first by using the opposite endomorphism monoid.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v

variable {α : Type u} {σ : Type v} {L : Language α}

/-- Math Workspace anchor: h-ac166ed3cd770aff (syntactic congruence). -/
def syntactic_congruence (L : Language α) : Con (FreeMonoid α) where
  r u v := ∀ x y : FreeMonoid α,
    FreeMonoid.toList (x * u * y) ∈ L ↔ FreeMonoid.toList (x * v * y) ∈ L
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun same x y => (same x y).symm,
    fun left right x y => (left x y).trans (right x y)⟩
  mul' := by
    intro u v w z uv wz x y
    have first : FreeMonoid.toList (x * (u * w) * y) ∈ L ↔
        FreeMonoid.toList (x * (v * w) * y) ∈ L := by
      simpa only [mul_assoc] using uv x (w * y)
    have second : FreeMonoid.toList (x * (v * w) * y) ∈ L ↔
        FreeMonoid.toList (x * (v * z) * y) ∈ L := by
      simpa only [mul_assoc] using wz (x * v) y
    exact first.trans second

abbrev SyntacticWordMonoid (L : Language α) := (syntactic_congruence L).Quotient

def syntactic_word_class (L : Language α) (word : List α) : SyntacticWordMonoid L :=
  (syntactic_congruence L).mk' (FreeMonoid.ofList word)

theorem syntactic_word_class_eq_iff (L : Language α) (u v : List α) :
    syntactic_word_class L u = syntactic_word_class L v ↔
      ∀ x y : List α, x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L := by
  change (syntactic_congruence L).mk' (FreeMonoid.ofList u) =
    (syntactic_congruence L).mk' (FreeMonoid.ofList v) ↔ _
  rw [Con.coe_mk', (syntactic_congruence L).eq]
  constructor
  · intro relates x y
    exact relates (FreeMonoid.ofList x) (FreeMonoid.ofList y)
  · intro relates x y
    exact relates (FreeMonoid.toList x) (FreeMonoid.toList y)

theorem syntactic_word_class_append (L : Language α) (u v : List α) :
    syntactic_word_class L (u ++ v) = syntactic_word_class L u * syntactic_word_class L v :=
  (syntactic_congruence L).mk'.map_mul (FreeMonoid.ofList u) (FreeMonoid.ofList v)

theorem syntactic_word_empty_class (L : Language α) : syntactic_word_class L [] = 1 :=
  (syntactic_congruence L).mk'.map_one

theorem syntactic_class_acceptance_constant {L : Language α} {u v : List α}
    (same : syntactic_word_class L u = syntactic_word_class L v) : u ∈ L ↔ v ∈ L := by
  simpa using (syntactic_word_class_eq_iff L u v).mp same [] []

/-- Recognition by the inverse image of a subset of a monoid. -/
def MonoidRecognizes {M : Type v} [Monoid M] (L : Language α) (h : FreeMonoid α →* M)
    (accepting : Set M) : Prop :=
  ∀ word : FreeMonoid α, FreeMonoid.toList word ∈ L ↔ h word ∈ accepting

theorem recognizing_monoid_kernel_le {M : Type v} [Monoid M] {L : Language α}
    (h : FreeMonoid α →* M) {accepting : Set M} (recognizes : MonoidRecognizes L h accepting) :
    Con.ker h ≤ syntactic_congruence L := by
  intro u v same left right
  change h u = h v at same
  exact (recognizes (left * u * right)).trans
    ((by rw [map_mul, map_mul, same, ← map_mul, ← map_mul] :
      h (left * u * right) ∈ accepting ↔ h (left * v * right) ∈ accepting).trans
      (recognizes (left * v * right)).symm)

/-- Math Workspace anchor: h-412ebe2f147b2018 (recognizing range surjects syntactic). -/
theorem recognizing_range_surjects_syntactic {M : Type v} [Monoid M] {L : Language α}
    (h : FreeMonoid α →* M) {accepting : Set M} (recognizes : MonoidRecognizes L h accepting) :
    ∃ factor : (MonoidHom.mrange h) →* SyntacticWordMonoid L, Function.Surjective factor ∧
      factor.comp h.mrangeRestrict = (syntactic_congruence L).mk' := by
  let congruence := syntactic_congruence L
  have below : Con.ker h ≤ Con.ker congruence.mk' := by
    rw [Con.mk'_ker]
    exact recognizing_monoid_kernel_le h recognizes
  let quotientFactor := (Con.ker h).lift congruence.mk' below
  let rangeEquiv := Con.quotientKerEquivRange h
  let factor := quotientFactor.comp rangeEquiv.symm.toMonoidHom
  refine ⟨factor, (Con.lift_surjective_of_surjective below Con.mk'_surjective).comp rangeEquiv.symm.surjective, ?_⟩
  apply MonoidHom.ext
  intro word
  have onRange : rangeEquiv ((Con.ker h).mk' word) = h.mrangeRestrict word := Subtype.ext rfl
  change quotientFactor (rangeEquiv.symm (h.mrangeRestrict word)) = _
  rw [← onRange, MulEquiv.symm_apply_apply]
  exact Con.lift_mk' below word

/-- Its product reads the left transformation before the right transformation. -/
def dfa_transition_hom {σ : Type v} (M : DFA α σ) : FreeMonoid α →* (Function.End σ)ᵐᵒᵖ where
  toFun word := MulOpposite.op (fun q => M.evalFrom q (FreeMonoid.toList word))
  map_one' := rfl
  map_mul' := by
    intro u v
    apply MulOpposite.unop_injective
    funext q
    exact DFA.evalFrom_of_append M q (FreeMonoid.toList u) (FreeMonoid.toList v)

theorem dfa_transition_recognizes {σ : Type v} (M : DFA α σ) :
    MonoidRecognizes M.accepts (dfa_transition_hom M)
      {transform | MulOpposite.unop transform M.start ∈ M.accept} := fun _ => Iff.rfl

/-- Right multiplication by a letter drives the recognizing monoid machine. -/
def monoid_recognizer_dfa {M : Type v} [Monoid M] (h : FreeMonoid α →* M)
    (accepting : Set M) : DFA α M where
  start := 1
  accept := accepting
  step q a := q * h (FreeMonoid.of a)

theorem monoid_recognizer_eval {M : Type v} [Monoid M] (h : FreeMonoid α →* M)
    (accepting : Set M) (word : List α) :
    (monoid_recognizer_dfa h accepting).eval word = h (FreeMonoid.ofList word) := by
  induction word using List.reverseRecOn with
  | nil => exact h.map_one.symm
  | append_singleton word a ih =>
    rw [DFA.eval_append_singleton]
    change (monoid_recognizer_dfa h accepting).eval word * h (FreeMonoid.of a) =
      h (FreeMonoid.ofList word * FreeMonoid.of a)
    rw [ih, map_mul]

theorem monoid_recognizer_accepts {M : Type v} [Monoid M] {L : Language α}
    (h : FreeMonoid α →* M) (accepting : Set M) (recognizes : MonoidRecognizes L h accepting) :
    (monoid_recognizer_dfa h accepting).accepts = L := by
  ext word
  rw [DFA.mem_accepts, monoid_recognizer_eval]
  exact (recognizes (FreeMonoid.ofList word)).symm

def accepting_syntactic_classes (L : Language α) : Set (SyntacticWordMonoid L) :=
  {candidate | ∃ word ∈ L, syntactic_word_class L word = candidate}

theorem syntactic_monoid_recognizes (L : Language α) :
    MonoidRecognizes L (syntactic_congruence L).mk' (accepting_syntactic_classes L) := by
  intro word
  constructor
  · exact fun member => ⟨FreeMonoid.toList word, member, rfl⟩
  · rintro ⟨w, accepted, same⟩
    exact (syntactic_class_acceptance_constant (u := w) (v := FreeMonoid.toList word) same).mp accepted

/-- Math Workspace anchor: h-412ebe2f147b2018 (regular iff finite syntactic monoid). -/
theorem regular_iff_finite_syntactic_monoid (L : Language α) :
    L.IsRegular ↔ Finite (SyntacticWordMonoid L) := by
  constructor
  · rintro ⟨σ, finite, machine, recognizes⟩
    letI := finite
    letI : Finite (Function.End σ) := inferInstanceAs (Finite (σ → σ))
    letI : Finite ((Function.End σ)ᵐᵒᵖ) :=
      Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
    obtain ⟨factor, onto, _⟩ := recognizing_range_surjects_syntactic
      (dfa_transition_hom machine) (recognizes ▸ dfa_transition_recognizes machine)
    exact Finite.of_surjective factor onto
  · intro finite
    letI := finite
    exact Language.isRegular_iff.mpr ⟨_, Fintype.ofFinite _, _,
      monoid_recognizer_accepts _ _ (syntactic_monoid_recognizes L)⟩

theorem residual_dfa_reachable (L : Language α) : Function.Surjective L.toDFA.eval := by
  intro q
  obtain ⟨word, reaches⟩ := q.property
  exact ⟨word, Subtype.ext ((residual_dfa_eval L word).trans reaches)⟩

theorem residual_dfa_state_language (L : Language α) (q : Set.range L.leftQuotient) :
    L.toDFA.acceptsFrom q = q.val := by
  obtain ⟨word, rfl⟩ := residual_dfa_reachable L q
  rw [residual_dfa_eval, ← Language.accepts_toDFA L, Language.leftQuotient_accepts_apply]
  rw [Language.accepts_toDFA]

theorem minimum_dfa_reachable_distinguishable (M : DFA α σ) [Finite σ]
    (recognizes : M.accepts = L)
    (minimum : Nat.card σ = Nat.card (Set.range L.leftQuotient)) :
    Function.Surjective M.eval ∧ Function.Injective M.acceptsFrom := by
  obtain ⟨e, identifies⟩ := minimum_dfa_is_residual M recognizes minimum
  constructor
  · intro q
    obtain ⟨word, reaches⟩ := residual_dfa_reachable L (e q)
    rw [← identifies, DFA.eval_reindex] at reaches
    exact ⟨word, e.injective reaches⟩
  · have acceptsFrom_reindexed (q : σ) : L.toDFA.acceptsFrom (e q) = M.acceptsFrom q := by
      rw [← identifies]
      ext word
      change (M.reindex e).evalFrom (e q) word ∈ (M.reindex e).accept ↔ M.evalFrom q word ∈ M.accept
      rw [DFA.evalFrom_reindex, e.symm_apply_apply]
      show e.symm (e (M.evalFrom q word)) ∈ M.accept ↔ M.evalFrom q word ∈ M.accept
      rw [e.symm_apply_apply]
    intro p q looksSame
    apply e.injective
    apply Subtype.ext
    rw [← residual_dfa_state_language L (e p), ← residual_dfa_state_language L (e q),
      acceptsFrom_reindexed, acceptsFrom_reindexed, looksSame]

theorem syntactic_congruence_eq_transition_kernel (M : DFA α σ)
    (reachable : Function.Surjective M.eval) (distinguishable : Function.Injective M.acceptsFrom) :
    syntactic_congruence M.accepts = Con.ker (dfa_transition_hom M) := by
  apply le_antisymm _ (recognizing_monoid_kernel_le _ (dfa_transition_recognizes M))
  intro u v sameContext
  change dfa_transition_hom M u = dfa_transition_hom M v
  apply MulOpposite.unop_injective
  funext q
  obtain ⟨prefixWord, rfl⟩ := reachable q
  apply distinguishable
  ext suffixWord
  have context := sameContext (FreeMonoid.ofList prefixWord) (FreeMonoid.ofList suffixWord)
  change prefixWord ++ FreeMonoid.toList u ++ suffixWord ∈ M.accepts ↔
    prefixWord ++ FreeMonoid.toList v ++ suffixWord ∈ M.accepts at context
  change M.evalFrom (M.evalFrom (M.eval prefixWord) (FreeMonoid.toList u)) suffixWord ∈ M.accept ↔
    M.evalFrom (M.evalFrom (M.eval prefixWord) (FreeMonoid.toList v)) suffixWord ∈ M.accept
  simpa only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] using context

/-- Math Workspace anchor: h-d2e150ea1583b797 (minimal dfa syntactic monoid equiv). -/
noncomputable def minimal_dfa_syntactic_monoid_equiv (M : DFA α σ) [Finite σ] (recognizes : M.accepts = L)
    (minimum : Nat.card σ = Nat.card (Set.range L.leftQuotient)) :
    SyntacticWordMonoid L ≃* MonoidHom.mrange (dfa_transition_hom M) := by
  obtain ⟨reachable, distinguishable⟩ := minimum_dfa_reachable_distinguishable M recognizes minimum
  have kernel := syntactic_congruence_eq_transition_kernel M reachable distinguishable
  rw [recognizes] at kernel
  change (syntactic_congruence L).Quotient ≃* MonoidHom.mrange (dfa_transition_hom M)
  rw [kernel]
  exact Con.quotientKerEquivRange _

/-- Consecutive equal powers persist at all higher powers. -/
theorem powers_stable_from {M : Type v} [Monoid M] {m : M} {k : ℕ}
    (stable : m ^ k = m ^ (k + 1)) {n : ℕ} (bound : k ≤ n) : m ^ n = m ^ (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le bound
  have exponent : k + d + 1 = (k + 1) + d := by omega
  rw [exponent, pow_add, pow_add m (k+1), stable]

/-- Math Workspace anchor: h-b09969865ddcd572 (uniform aperiodic exponent)..

A single positive exponent works for the entire finite monoid.
-/
theorem uniform_aperiodic_exponent {M : Type v} [Monoid M] [Finite M]
    (elementwise : ∀ m : M, ∃ k : ℕ, 0 < k ∧ m ^ k = m ^ (k + 1)) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : M, m ^ k = m ^ (k + 1) := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  choose exponent positive stable using elementwise
  let k := Finset.univ.sup exponent + 1
  refine ⟨k, Nat.zero_lt_succ _, fun m => powers_stable_from (stable m) ?_⟩
  exact (Finset.le_sup (f := exponent) (Finset.mem_univ m)).trans (Nat.le_succ _)

theorem iterate_stable_from (f : σ → σ) {k : ℕ} (stable : f^[k] = f^[k + 1])
    {n : ℕ} (bound : k ≤ n) : f^[n] = f^[n + 1] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le bound
  have exponent : k + d + 1 = (k + 1) + d := by omega
  funext q
  rw [exponent, Function.iterate_add_apply, Function.iterate_add_apply f (k+1), stable]

theorem stabilized_map_fixes_periodic_point (f : σ → σ) {k : ℕ}
    (stable : f^[k] = f^[k + 1]) (q : σ) {p : ℕ} (positive : 0 < p)
    (periodic : Function.IsPeriodicPt f p q) : Function.IsFixedPt f q := by
  let n := p * k
  have beyond : k ≤ n := by
    simpa only [one_mul] using Nat.mul_le_mul_right k (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt positive))
  have next := congrFun (iterate_stable_from f stable beyond) q
  have again : f^[n] q = q := periodic.mul_const k
  rw [Nat.add_comm n 1, Function.iterate_add_apply, Function.iterate_one, again] at next
  exact next.symm

/-- Math Workspace anchor: h-156f1188b1d352e7 (singleton cycles stabilize at state count). -/
theorem singleton_cycles_stabilize_at_state_count [Fintype σ] (f : σ → σ)
    (singleton : ∀ (q : σ) (p : ℕ), 0 < p → Function.IsPeriodicPt f p q → Function.IsFixedPt f q) :
    f^[Fintype.card σ] = f^[Fintype.card σ + 1] := by
  funext q
  let n := Fintype.card σ
  let orbit (i : Fin (n + 1)) := f^[i.val] q
  obtain ⟨i, j, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt orbit (by simp [n])
  have ordered : ∃ i j : Fin (n + 1), i < j ∧ orbit i = orbit j := by
    rcases lt_or_gt_of_ne different with forward | backward
    · exact ⟨i, j, forward, same⟩
    · exact ⟨j, i, backward, same.symm⟩
  obtain ⟨first, second, increases, repeats⟩ := ordered
  have firstLess : first.val < second.val := increases
  have positive : 0 < second.val - first.val := by omega
  have periodic : Function.IsPeriodicPt f (second.val - first.val) (orbit first) := by
    change f^[second.val - first.val] (f^[first.val] q) = f^[first.val] q
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel firstLess.le]
    exact repeats.symm
  have fixed := singleton (orbit first) _ positive periodic
  have beforeEnd : first.val ≤ n := Nat.le_of_lt_succ first.isLt
  have arrived : f^[n] q = orbit first := by
    rw [← Nat.sub_add_cancel beforeEnd, Function.iterate_add_apply]
    exact fixed.iterate (n - first.val)
  rw [Nat.add_comm (Fintype.card σ) 1, Function.iterate_add_apply, Function.iterate_one]
  change f^[n] q = f (f^[n] q)
  rw [arrived]
  exact fixed.symm

/-- Math Workspace anchor: h-156f1188b1d352e7 (stable iff singleton cycles). -/
theorem stable_iff_singleton_cycles [Fintype σ] (f : σ → σ) :
    (∃ k : ℕ, 0 < k ∧ f^[k] = f^[k + 1]) ↔
      ∀ q ∈ Function.periodicPts f, (Function.periodicOrbit f q).length = 1 := by
  constructor
  · rintro ⟨k, _, stable⟩ q periodic
    rw [Function.periodicOrbit_length, Function.minimalPeriod_eq_one_iff_isFixedPt]
    exact stabilized_map_fixes_periodic_point f stable q
      (Function.minimalPeriod_pos_of_mem_periodicPts periodic) (Function.isPeriodicPt_minimalPeriod f q)
  · intro cycles
    have stable := singleton_cycles_stabilize_at_state_count f (fun q p positive periodic => by
      have singleton := cycles q ⟨p, positive, periodic⟩
      rwa [Function.periodicOrbit_length, Function.minimalPeriod_eq_one_iff_isFixedPt] at singleton)
    exact ⟨Fintype.card σ + 1, Nat.zero_lt_succ _, iterate_stable_from f stable (Nat.le_succ _)⟩

end MathLibrary.MathematicalComputerScience
