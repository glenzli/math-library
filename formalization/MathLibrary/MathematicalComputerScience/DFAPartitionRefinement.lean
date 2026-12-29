import MathLibrary.MathematicalComputerScience.ResidualDFAMinimality
import Mathlib.Data.Set.Finite.Range

/-!
# Finite-depth DFA partition refinement

A state's signature records its current acceptance flag and the previous
classes of its successors. The number of classes grows on every strict
refinement, giving the sharp short-witness bound.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ : Type*}

/-- The suffixes of length at most `k` accepted from the specified state. -/
def bounded_suffix_behavior (M : DFA α σ) (k : ℕ) (q : σ) : Language α :=
  {word | word.length ≤ k ∧ word ∈ M.acceptsFrom q}

abbrev SameThrough (M : DFA α σ) (k : ℕ) (q r : σ) : Prop :=
  bounded_suffix_behavior M k q = bounded_suffix_behavior M k r

theorem same_through_iff (M : DFA α σ) (k : ℕ) (q r : σ) :
    SameThrough M k q r ↔ ∀ word : List α, word.length ≤ k →
      (word ∈ M.acceptsFrom q ↔ word ∈ M.acceptsFrom r) := by
  constructor
  · intro same word within
    have membership : word ∈ bounded_suffix_behavior M k q ↔ word ∈ bounded_suffix_behavior M k r := by
      rw [same]
    change (_ ∧ _) ↔ (_ ∧ _) at membership
    simpa only [within, true_and] using membership
  · intro same
    ext word
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_right (same word)

/-- Math Workspace anchor: h-9913e0f65bf41586 (The empty suffix gives the initial partition). -/
theorem same_through_zero_iff (M : DFA α σ) (q r : σ) :
    SameThrough M 0 q r ↔ (q ∈ M.accept ↔ r ∈ M.accept) := by
  rw [same_through_iff]
  constructor
  · exact fun same => same [] (Nat.le_refl 0)
  · intro flags word within
    obtain rfl : word = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero within)
    exact flags

theorem same_through_succ_iff (M : DFA α σ) (k : ℕ) (q r : σ) :
    SameThrough M (k + 1) q r ↔ (q ∈ M.accept ↔ r ∈ M.accept) ∧
      ∀ a, SameThrough M k (M.step q a) (M.step r a) := by
  rw [same_through_iff]
  constructor
  · intro same
    refine ⟨same [] (Nat.zero_le _), ?_⟩
    intro a
    rw [same_through_iff]
    intro word within
    exact same (a :: word) (Nat.succ_le_succ within)
  · rintro ⟨flags, next⟩ word within
    cases word with
    | nil => exact flags
    | cons a word =>
      exact (same_through_iff _ _ _ _).mp (next a) word (Nat.le_of_succ_le_succ within)

theorem same_through_of_le (M : DFA α σ) {k l : ℕ} (within : k ≤ l) {q r : σ} :
    SameThrough M l q r → SameThrough M k q r := by
  rw [same_through_iff, same_through_iff]
  exact fun same word len => same word (len.trans within)

/-- The acceptance flag and the old class of each letter's successor. -/
def refinement_signature (M : DFA α σ) (k : ℕ) (q : σ) : Prop × (α → Language α) :=
  (q ∈ M.accept, fun a => bounded_suffix_behavior M k (M.step q a))

/-- Math Workspace anchor: h-bf34cf40ec711344 (Refine by current flags and old successor classes). -/
theorem refinement_signature_eq_iff (M : DFA α σ) (k : ℕ) (q r : σ) :
    refinement_signature M k q = refinement_signature M k r ↔ SameThrough M (k + 1) q r := by
  rw [same_through_succ_iff]
  change (_, _) = (_, _) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · exact fun ⟨flags, next⟩ => ⟨Iff.of_eq flags, congrFun next⟩
  · exact fun ⟨flags, next⟩ => ⟨propext flags, funext next⟩

/-- Equality of the two consecutive partitions, using the automatic refinement in the other direction. -/
def StableRefinement (M : DFA α σ) (k : ℕ) : Prop :=
  ∀ q r, SameThrough M k q r → SameThrough M (k + 1) q r

/-- Math Workspace anchor: h-bf34cf40ec711344 (A stable round detects every distinguishing suffix). -/
theorem stable_refinement_exact (M : DFA α σ) (k : ℕ) (stable : StableRefinement M k)
    (q r : σ) : SameThrough M k q r ↔ M.acceptsFrom q = M.acceptsFrom r := by
  constructor
  · intro same
    have all (word : List α) : ∀ q r, SameThrough M k q r →
        (word ∈ M.acceptsFrom q ↔ word ∈ M.acceptsFrom r) := by
      induction word with
      | nil =>
        exact fun q r relates => ((same_through_succ_iff M k q r).mp (stable q r relates)).1
      | cons a word ih =>
        intro q r relates
        have next := ((same_through_succ_iff M k q r).mp (stable q r relates)).2 a
        exact ih (M.step q a) (M.step r a) next
    exact Set.ext (fun word => all word q r same)
  · intro same
    apply (same_through_iff M k q r).mpr
    intro word _
    rw [same]

theorem stable_refinement_later (M : DFA α σ) {k l : ℕ} (later : k ≤ l)
    (stable : StableRefinement M k) : StableRefinement M l := by
  intro q r same
  have full := (stable_refinement_exact M k stable q r).mp (same_through_of_le M later same)
  apply (same_through_iff M (l + 1) q r).mpr
  intro word _
  rw [full]

noncomputable def refinement_class_count (M : DFA α σ) (k : ℕ) : ℕ :=
  Nat.card (Set.range (bounded_suffix_behavior M k))

theorem refinement_class_count_le (M : DFA α σ) [Finite σ] (k : ℕ) :
    refinement_class_count M k ≤ Nat.card σ :=
  Nat.card_le_card_of_surjective (Set.rangeFactorization (bounded_suffix_behavior M k))
    Set.rangeFactorization_surjective

private def refinement_projection (M : DFA α σ) {k l : ℕ} (within : k ≤ l)
    (behavior : Set.range (bounded_suffix_behavior M l)) :
    Set.range (bounded_suffix_behavior M k) :=
  ⟨{word | word.length ≤ k ∧ word ∈ behavior.val}, by
    obtain ⟨q, represents⟩ := behavior.property
    use q
    ext word
    change (word.length ≤ k ∧ word ∈ M.acceptsFrom q) ↔
      word.length ≤ k ∧ word ∈ behavior.val
    rw [← represents]
    exact and_congr_right (fun bound => (and_iff_right (bound.trans within)).symm)⟩

private theorem refinement_projection_apply (M : DFA α σ) {k l : ℕ} (within : k ≤ l) (q : σ) :
    refinement_projection M within (Set.rangeFactorization (bounded_suffix_behavior M l) q) =
      Set.rangeFactorization (bounded_suffix_behavior M k) q := by
  apply Subtype.ext
  ext word
  change (word.length ≤ k ∧ (word.length ≤ l ∧ word ∈ M.acceptsFrom q)) ↔
    word.length ≤ k ∧ word ∈ M.acceptsFrom q
  exact and_congr_right (fun bound => and_iff_right (bound.trans within))

theorem refinement_class_count_strict (M : DFA α σ) [Finite σ] (k : ℕ)
    (changes : ¬ StableRefinement M k) :
    refinement_class_count M k < refinement_class_count M (k + 1) := by
  by_contra! noGrowth
  let project := refinement_projection M (Nat.le_succ k)
  have onto : Function.Surjective project := by
    rintro ⟨_, q, rfl⟩
    exact ⟨Set.rangeFactorization (bounded_suffix_behavior M (k + 1)) q,
      refinement_projection_apply M (Nat.le_succ k) q⟩
  have oneToOne := (onto.bijective_of_nat_card_le noGrowth).1
  apply changes
  intro q r same
  have projected : project (Set.rangeFactorization (bounded_suffix_behavior M (k + 1)) q) =
      project (Set.rangeFactorization (bounded_suffix_behavior M (k + 1)) r) := by
    dsimp only [project]
    rw [refinement_projection_apply, refinement_projection_apply]
    exact Subtype.ext same
  exact congrArg Subtype.val (oneToOne projected)

theorem initial_refinement_has_two_classes (M : DFA α σ) [Finite σ]
    (yes : ∃ q, q ∈ M.accept) (no : ∃ r, r ∉ M.accept) :
    2 ≤ refinement_class_count M 0 := by
  obtain ⟨q, accepts⟩ := yes
  obtain ⟨r, rejects⟩ := no
  let select (flag : Bool) := if flag then q else r
  let map (flag : Bool) := Set.rangeFactorization (bounded_suffix_behavior M 0) (select flag)
  have injective : Function.Injective map := by
    intro a b same
    have sameFlags := (same_through_zero_iff M _ _).mp (congrArg Subtype.val same)
    have actualFlags (bit : Bool) : select bit ∈ M.accept ↔ bit = true := by
      cases bit <;> simp [select, accepts, rejects]
    exact Bool.eq_iff_iff.mpr ((actualFlags a).symm.trans (sameFlags.trans (actualFlags b)))
  simpa [refinement_class_count] using Nat.card_le_card_of_injective map injective

theorem refinement_stable_by_card_sub_two (M : DFA α σ) [Finite σ]
    (yes : ∃ q, q ∈ M.accept) (no : ∃ r, r ∉ M.accept) :
    StableRefinement M (Nat.card σ - 2) := by
  let m := Nat.card σ
  have start := initial_refinement_has_two_classes M yes no
  have bound := refinement_class_count_le M
  have two : 2 ≤ m := start.trans (bound 0)
  by_contra unstable
  have growth (n : ℕ) (within : n ≤ m - 2) : refinement_class_count M n <
      refinement_class_count M (n + 1) :=
    refinement_class_count_strict M n (fun stable => unstable (stable_refinement_later M within stable))
  have countAtLeast (n : ℕ) (within : n ≤ m - 1) : n + 2 ≤ refinement_class_count M n := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have previous := ih (by omega)
      have grew := growth n (by omega)
      omega
  have excessive := countAtLeast (m - 1) (Nat.le_refl _)
  have maxCount := bound (m - 1)
  omega

theorem distinguishing_suffix_length_le (M : DFA α σ) [Finite σ]
    (yes : ∃ q, q ∈ M.accept) (no : ∃ r, r ∉ M.accept)
    {q r : σ} (distinct : M.acceptsFrom q ≠ M.acceptsFrom r) :
    ∃ word : List α, word.length ≤ Nat.card σ - 2 ∧
      ¬ (word ∈ M.acceptsFrom q ↔ word ∈ M.acceptsFrom r) := by
  have stable := refinement_stable_by_card_sub_two M yes no
  by_contra missing
  apply distinct
  apply (stable_refinement_exact M _ stable q r).mp
  apply (same_through_iff M _ q r).mpr
  intro word within
  by_contra different
  exact missing ⟨word, within, different⟩

theorem identical_flags_have_no_distinguishing_suffix (M : DFA α σ)
    (uniform : ∀ q r, q ∈ M.accept ↔ r ∈ M.accept) (q r : σ) :
    M.acceptsFrom q = M.acceptsFrom r := by
  ext word
  exact uniform _ _

theorem reachable_acceptsFrom_eq (M : DFA α σ) (q : Set.range M.eval) :
    (reachable_dfa M).acceptsFrom q = M.acceptsFrom q.val := by
  obtain ⟨word, reaches⟩ := q.property
  have reachesSubtype : (reachable_dfa M).eval word = q :=
    Subtype.ext ((reachable_dfa_eval M word).trans reaches)
  calc
    (reachable_dfa M).acceptsFrom q = (reachable_dfa M).accepts.leftQuotient word := by
      rw [Language.leftQuotient_accepts_apply, reachesSubtype]
    _ = M.acceptsFrom q.val := by
      rw [reachable_dfa_accepts, Language.leftQuotient_accepts_apply, reaches]

/-- Math Workspace anchor: h-dd07aa7c034509bd (Short distinguishing suffix bound in the reachable subautomaton). -/
theorem reachable_distinguishing_suffix_length_le (M : DFA α σ) [Finite σ]
    (yes : ∃ q : Set.range M.eval, q.val ∈ M.accept)
    (no : ∃ r : Set.range M.eval, r.val ∉ M.accept) {q r : Set.range M.eval}
    (distinct : M.acceptsFrom q.val ≠ M.acceptsFrom r.val) :
    ∃ word : List α, word.length ≤ Nat.card (Set.range M.eval) - 2 ∧
      ¬ (word ∈ M.acceptsFrom q.val ↔ word ∈ M.acceptsFrom r.val) := by
  have distinctReachable : (reachable_dfa M).acceptsFrom q ≠ (reachable_dfa M).acceptsFrom r := by
    simpa only [reachable_acceptsFrom_eq] using distinct
  simpa only [reachable_acceptsFrom_eq] using
    distinguishing_suffix_length_le (reachable_dfa M) yes no distinctReachable

end MathLibrary.MathematicalComputerScience
