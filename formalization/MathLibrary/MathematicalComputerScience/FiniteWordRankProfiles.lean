import MathLibrary.MathematicalComputerScience.FiniteWordFirstOrder
import Mathlib.Data.Fintype.Powerset

/-!
# Finite rank profiles and the syntactic quotient

A profile records atomic data and, at successor rank, the set of profiles
obtained by adding one marked point. Equal profiles give a reply from either
word. The closed profiles then bound the number of rank types and the number
of syntactic classes of a first-order definable language.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.FiniteWordFO

open WordEF

universe u

variable {α : Type u}

abbrev AtomicProfile (α : Type u) (n : ℕ) :=
  (Fin n → α) × (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)

def RankProfile (α : Type u) : ℕ → ℕ → Type u
  | 0, n => AtomicProfile α n
  | r + 1, n => AtomicProfile α n × Set (RankProfile α r (n + 1))

theorem finite_rank_profiles [Finite α] (r n : ℕ) : Finite (RankProfile α r n) := by
  induction r generalizing n with
  | zero =>
    change Finite (AtomicProfile α n)
    infer_instance
  | succ r ih =>
    haveI : Finite (RankProfile α r (n + 1)) := ih _
    change Finite (AtomicProfile α n × Set (RankProfile α r (n + 1)))
    infer_instance

open Classical in
noncomputable def atomicProfile (A : Positions α) {n : ℕ} (p : Fin n → A.Point) : AtomicProfile α n :=
  (fun i => A.color (p i), fun i j => decide (p i = p j), fun i j => decide (A.before (p i) (p j)))

noncomputable def rankProfile (A : Positions α) {n : ℕ} (p : Fin n → A.Point) :
    (r : ℕ) → RankProfile α r n
  | 0 => atomicProfile A p
  | r + 1 => (atomicProfile A p, Set.range (fun x => rankProfile A (Fin.lastCases x p) r))

variable {A B : Positions α}

def valuationPairing {n : ℕ} (p : Fin n → A.Point) (q : Fin n → B.Point) : Pairing A B :=
  fun a b => ∃ i, a = p i ∧ b = q i

theorem agree_from_atomic_profile {n : ℕ} {p : Fin n → A.Point} {q : Fin n → B.Point}
    (same : atomicProfile A p = atomicProfile B q) : Agreement (valuationPairing p q) where
  color := by
    rintro a b ⟨i, rfl, rfl⟩
    exact congrArg (fun data : AtomicProfile α n => data.1 i) same
  equal := by
    rintro a a' b b' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact decide_eq_decide.mp (congrArg (fun data : AtomicProfile α n => data.2.1 i j) same)
  before := by
    rintro a a' b b' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact decide_eq_decide.mp (congrArg (fun data : AtomicProfile α n => data.2.2 i j) same)

theorem valuation_pairing_extension {n : ℕ} (p : Fin n → A.Point) (q : Fin n → B.Point)
    (a : A.Point) (b : B.Point) (x : A.Point) (y : B.Point)
    (h : withPair (valuationPairing p q) a b x y) :
    valuationPairing (Fin.lastCases a p) (Fin.lastCases b q) x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact ⟨Fin.last n, by simp⟩
  · exact ⟨i.castSucc, by simp⟩

theorem profiles_give_game (r : ℕ) {n : ℕ} {p : Fin n → A.Point} {q : Fin n → B.Point}
    (same : rankProfile A p r = rankProfile B q r) : Wins r (valuationPairing p q) := by
  induction r generalizing n with
  | zero => exact agree_from_atomic_profile same
  | succ r ih =>
    change (atomicProfile A p, Set.range (fun x => rankProfile A (Fin.lastCases x p) r)) =
      (atomicProfile B q, Set.range (fun x => rankProfile B (Fin.lastCases x q) r)) at same
    have choices : Set.range (fun x => rankProfile A (Fin.lastCases x p) r) =
        Set.range (fun x => rankProfile B (Fin.lastCases x q) r) := congrArg Prod.snd same
    refine ⟨agree_from_atomic_profile (congrArg Prod.fst same), ?_, ?_⟩
    · intro a
      have available : rankProfile A (Fin.lastCases a p) r ∈ Set.range (fun x =>
          rankProfile B (Fin.lastCases x q) r) := by
        rw [← choices]
        exact ⟨a, rfl⟩
      obtain ⟨b, identifies⟩ := available
      exact ⟨b, (ih identifies.symm).subpair (valuation_pairing_extension p q a b)⟩
    · intro b
      have available : rankProfile B (Fin.lastCases b q) r ∈ Set.range (fun x =>
          rankProfile A (Fin.lastCases x p) r) := by
        rw [choices]
        exact ⟨b, rfl⟩
      obtain ⟨a, identifies⟩ := available
      exact ⟨a, (ih identifies).subpair (valuation_pairing_extension p q a b)⟩

theorem profiles_preserve_bounded_formulas (r : ℕ) {n : ℕ}
    {p : Fin n → A.Point} {q : Fin n → B.Point}
    (same : rankProfile A p r = rankProfile B q r)
    (f : Formula α n) (bounded : f.rank ≤ r) : f.Holds A p ↔ f.Holds B q :=
  formula_equivalence_of_game f bounded (profiles_give_game r same) (fun i => ⟨i, rfl, rfl⟩)

def Formula.conjunction {n : ℕ} : List (Formula α n) → Formula α n
  | [] => .truth
  | head :: tail => head.conj (conjunction tail)

theorem Formula.conjunction_rank_le {n r : ℕ} (terms : List (Formula α n))
    (bounded : ∀ term ∈ terms, term.rank ≤ r) : (Formula.conjunction terms).rank ≤ r := by
  induction terms with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    exact max_le (bounded head List.mem_cons_self)
      (ih (fun f member => bounded f (List.mem_cons_of_mem _ member)))

theorem Formula.holds_conjunction {n : ℕ} (terms : List (Formula α n)) (p : Fin n → A.Point) :
    (Formula.conjunction terms).Holds A p ↔ ∀ term ∈ terms, term.Holds A p := by
  induction terms with
  | nil => simp [Formula.conjunction, Formula.Holds]
  | cons head tail ih =>
    change (head.Holds A p ∧ (Formula.conjunction tail).Holds A p) ↔ _
    rw [ih]
    exact ⟨fun ⟨h, rest⟩ f member => (List.mem_cons.mp member).elim
      (fun equal => equal.symm ▸ h) (rest f),
      fun all => ⟨all head List.mem_cons_self, fun f member => all f (List.mem_cons_of_mem _ member)⟩⟩

def RankEquivalent (r : ℕ) {n : ℕ} (p : Fin n → A.Point) (q : Fin n → B.Point) : Prop :=
  ∀ f : Formula α n, f.rank ≤ r → (f.Holds A p ↔ f.Holds B q)

theorem RankEquivalent.symm {r n : ℕ} {p : Fin n → A.Point} {q : Fin n → B.Point}
    (same : RankEquivalent r p q) : RankEquivalent r q p :=
  fun f bounded => (same f bounded).symm

theorem RankEquivalent.has_reply [Fintype B.Point] {r n : ℕ}
    {p : Fin n → A.Point} {q : Fin n → B.Point} (same : RankEquivalent (r + 1) p q) (a : A.Point) :
    ∃ b : B.Point, RankEquivalent r (Fin.lastCases a p) (Fin.lastCases b q) := by
  classical
  by_contra missing
  have distinguishes (b : B.Point) :
      ∃ f : Formula α (n + 1), f.rank ≤ r ∧ f.Holds A (Fin.lastCases a p) ∧
        ¬ f.Holds B (Fin.lastCases b q) := by
    have unlike : ¬ RankEquivalent r (Fin.lastCases a p) (Fin.lastCases b q) :=
      fun equivalent => missing ⟨b, equivalent⟩
    unfold RankEquivalent at unlike
    push Not at unlike
    rcases unlike with ⟨f, bounded, ⟨left, notRight⟩ | ⟨notLeft, right⟩⟩
    · exact ⟨f, bounded, left, notRight⟩
    · exact ⟨f.neg, bounded, notLeft, fun negated => negated right⟩
  choose distinguishing bounded acceptsLeft rejectsRight using distinguishes
  let casesList := (Finset.univ : Finset B.Point).toList.map distinguishing
  let allCases := Formula.conjunction casesList
  have enough : (Formula.existsPoint allCases).rank ≤ r + 1 := by
    apply Nat.succ_le_succ
    apply Formula.conjunction_rank_le
    intro f member
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp member
    exact bounded b
  have left : (Formula.existsPoint allCases).Holds A p := by
    refine ⟨a, (Formula.holds_conjunction _ _).mpr ?_⟩
    intro f member
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp member
    exact acceptsLeft b
  obtain ⟨b, right⟩ := (same (.existsPoint allCases) enough).mp left
  have inList : distinguishing b ∈ casesList :=
    List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩
  exact rejectsRight b ((Formula.holds_conjunction _ _).mp right _ inList)

theorem RankEquivalent.gives_game [Fintype A.Point] [Fintype B.Point] {r n : ℕ}
    {p : Fin n → A.Point} {q : Fin n → B.Point} (same : RankEquivalent r p q) :
    Wins r (valuationPairing p q) := by
  have agreement {steps k : ℕ} {p' : Fin k → A.Point} {q' : Fin k → B.Point}
      (consistent : RankEquivalent steps p' q') : Agreement (valuationPairing p' q') := by
    constructor
    · rintro a b ⟨i, rfl, rfl⟩
      exact ((consistent (.letter (A.color (p' i)) i) (Nat.zero_le _)).mp rfl).symm
    · rintro a a' b b' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
      exact consistent (.same i j) (Nat.zero_le _)
    · rintro a a' b b' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
      exact consistent (.before i j) (Nat.zero_le _)
  induction r generalizing n with
  | zero => exact agreement same
  | succ r ih =>
    refine ⟨agreement same, ?_, ?_⟩
    · intro a
      obtain ⟨b, after⟩ := same.has_reply a
      exact ⟨b, (ih after).subpair (valuation_pairing_extension p q a b)⟩
    · intro b
      obtain ⟨a, after⟩ := same.symm.has_reply b
      exact ⟨a, (ih after.symm).subpair (valuation_pairing_extension p q a b)⟩

noncomputable def closedProfile (r : ℕ) (word : List α) : RankProfile α r 0 :=
  rankProfile (wordPositions word) (fun i => i.elim0) r

def closedRankTruthType (r : ℕ) (word : List α) : Set {f : Formula α 0 // f.rank ≤ r} :=
  {f | word ∈ sentenceLanguage f.val}

/-- Math Workspace anchor: h-127ec64ed4c0b4f4 (finite closed rank truth types). -/
theorem finite_closed_rank_truth_types [Finite α] (r : ℕ) :
    (Set.range (closedRankTruthType (α := α) r)).Finite := by
  haveI := finite_rank_profiles (α := α) r 0
  let decode (profile : RankProfile α r 0) : Set {f : Formula α 0 // f.rank ≤ r} :=
    {f | ∃ word : List α, closedProfile r word = profile ∧ word ∈ sentenceLanguage f.val}
  have factor (word : List α) : closedRankTruthType r word = decode (closedProfile r word) := by
    ext f
    constructor
    · exact fun holds => ⟨word, rfl, holds⟩
    · rintro ⟨other, same, holds⟩
      exact (profiles_preserve_bounded_formulas r same f.val f.property).mp holds
  apply (Set.finite_range decode).subset
  rintro _ ⟨word, rfl⟩
  exact ⟨closedProfile r word, (factor word).symm⟩

theorem word_game_in_context {r : ℕ} {u v : List α}
    (game : Wins r (empty (A := wordPositions u) (B := wordPositions v))) (x y : List α) :
    Wins r (empty
      (A := wordPositions (x ++ u ++ y)) (B := wordPositions (x ++ v ++ y))) := by
  have withEnds := ((diagonal_wins (wordPositions x) r).sum game).sum (diagonal_wins (wordPositions y) r)
  let glue (w : List α) := ((concatIso x w).sum (PositionIso.refl (wordPositions y))).trans (concatIso _ _)
  exact (withEnds.transport (glue u).symm (glue v).symm).subpair (fun _ _ => False.elim)

theorem same_closed_rank_type_gives_game {r : ℕ} {u v : List α}
    (same : closedRankTruthType r u = closedRankTruthType r v) :
    Wins r (empty (A := wordPositions u) (B := wordPositions v)) := by
  haveI : Fintype (wordPositions u).Point := inferInstanceAs (Fintype (Fin u.length))
  haveI : Fintype (wordPositions v).Point := inferInstanceAs (Fintype (Fin v.length))
  have equivalent : RankEquivalent (A := wordPositions u) (B := wordPositions v) r
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) := by
    intro f bounded
    change ⟨f, bounded⟩ ∈ closedRankTruthType r u ↔ ⟨f, bounded⟩ ∈ closedRankTruthType r v
    rw [same]
  exact equivalent.gives_game.subpair (fun _ _ => False.elim)

theorem closed_rank_type_implies_syntactic_equivalence (f : Formula α 0) {u v : List α}
    (same : closedRankTruthType f.rank u = closedRankTruthType f.rank v) :
    syntactic_word_class (sentenceLanguage f) u = syntactic_word_class (sentenceLanguage f) v := by
  rw [syntactic_word_class_eq_iff]
  intro x y
  exact formula_equivalence_of_game f le_rfl
    (word_game_in_context (same_closed_rank_type_gives_game same) x y) (fun i => i.elim0)

theorem finite_syntactic_from_rank_profiles [Finite α] (f : Formula α 0) :
    Finite (SyntacticWordMonoid (sentenceLanguage f)) := by
  classical
  let rankType := closedRankTruthType (α := α) f.rank
  letI : Fintype (Set.range rankType) := (finite_closed_rank_truth_types f.rank).fintype
  let fromType (t : Set.range rankType) :=
    syntactic_word_class (sentenceLanguage f) (Classical.choose t.property)
  apply Finite.of_surjective fromType
  intro candidate
  obtain ⟨word, rfl⟩ := syntactic_word_class_surjective _ candidate
  let t : Set.range rankType := ⟨rankType word, word, rfl⟩
  exact ⟨t, closed_rank_type_implies_syntactic_equivalence f (Classical.choose_spec t.property)⟩

/-- Math Workspace anchor: h-127ec64ed4c0b4f4 (first order regular from finite rank profiles). -/
theorem first_order_regular_from_finite_rank_profiles [Finite α] (f : Formula α 0) :
    (sentenceLanguage f).IsRegular :=
  (regular_iff_finite_syntactic_monoid _).mpr (finite_syntactic_from_rank_profiles f)

end MathLibrary.MathematicalComputerScience.FiniteWordFO
