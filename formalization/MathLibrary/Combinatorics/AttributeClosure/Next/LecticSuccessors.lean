import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Closure

/-!
# The lectic successor of a closed set

The candidate at a missing position closes the old prefix together with
that position. The largest position whose prefix survives gives the next
closed set in first-difference order.
-/

namespace MathLibrary.Combinatorics.AttributeClosure

variable {n : ℕ}

/-- The order of two distinct attribute records is decided at their first differing position. -/
def LecticLT (A B : Finset (Fin n)) : Prop :=
  ∃ i : Fin n, i ∉ A ∧ i ∈ B ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B)

theorem lectic_irrefl (A : Finset (Fin n)) : ¬ LecticLT A A := by
  rintro ⟨_, missing, member, _⟩
  exact missing member

theorem lectic_trans {A B D : Finset (Fin n)} (ab : LecticLT A B) (bd : LecticLT B D) : LecticLT A D := by
  obtain ⟨i, absentA, presentB, beforeAB⟩ := ab
  obtain ⟨j, absentB, presentD, beforeBD⟩ := bd
  rcases lt_trichotomy i j with before | equal | after
  · exact ⟨i, absentA, (beforeBD i before).1 presentB,
      fun k hk => (beforeAB k hk).trans (beforeBD k (hk.trans before))⟩
  · exact (absentB (equal ▸ presentB)).elim
  · exact ⟨j, fun h => absentB ((beforeAB j after).1 h), presentD,
      fun k hk => (beforeAB k (hk.trans after)).trans (beforeBD k hk)⟩

theorem lectic_of_ne {A B : Finset (Fin n)} (different : A ≠ B) : LecticLT A B ∨ LecticLT B A := by
  classical
  let differentAt := Finset.univ.filter fun i : Fin n => ¬ (i ∈ A ↔ i ∈ B)
  have nonempty : differentAt.Nonempty := by
    by_contra empty
    apply different
    ext i
    by_contra h
    exact empty ⟨i, by simp [differentAt, h]⟩
  let i := differentAt.min' nonempty
  have member : i ∈ differentAt := Finset.min'_mem _ _
  have unequal : ¬ (i ∈ A ↔ i ∈ B) := (Finset.mem_filter.mp member).2
  have earlier (j : Fin n) (h : j < i) : j ∈ A ↔ j ∈ B := by
    by_contra notSame
    have belongs : j ∈ differentAt := by simp [differentAt, notSame]
    exact h.not_ge (Finset.min'_le _ _ belongs)
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · exact (unequal ⟨fun _ => hB, fun _ => hA⟩).elim
  · exact Or.inr ⟨i, hB, hA, fun j h => (earlier j h).symm⟩
  · exact Or.inl ⟨i, hA, hB, earlier⟩
  · exact (unequal ⟨fun h => (hA h).elim, fun h => (hB h).elim⟩).elim

theorem lectic_or_eq_of_subset {A B : Finset (Fin n)} (subset : A ⊆ B) : A = B ∨ LecticLT A B := by
  classical
  by_cases equal : A = B
  · exact Or.inl equal
  · rcases lectic_of_ne equal with sooner | ⟨_, absent, present, _⟩
    · exact Or.inr sooner
    · exact (absent (subset present)).elim

/-- Retain the old record strictly before the current position. -/
def prefixOf (A : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := A.filter (· < i)

/-- Close the old prefix with the new position inserted. -/
def candidate (closure : ClosureOperator (Finset (Fin n))) (A : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) := closure (insert i (prefixOf A i))

/-- A missing position is eligible precisely when closing its candidate preserves the prefix. -/
def Admissible (closure : ClosureOperator (Finset (Fin n))) (A : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∉ A ∧ prefixOf (candidate closure A i) i = prefixOf A i

variable (closure : ClosureOperator (Finset (Fin n)))

private theorem earlier_agreement {A B : Finset (Fin n)} {i j : Fin n}
    (h : prefixOf B i = prefixOf A i) (before : j < i) : j ∈ A ↔ j ∈ B := by
  have mem : j ∈ prefixOf A i ↔ j ∈ prefixOf B i := by rw [h]
  simpa [prefixOf, before] using mem

theorem lectic_candidate {A : Finset (Fin n)} {i : Fin n} (h : Admissible closure A i) :
    LecticLT A (candidate closure A i) := by
  have included := closure.le_closure (insert i (prefixOf A i))
  exact ⟨i, h.1, included (Finset.mem_insert_self _ _), fun _ before => earlier_agreement h.2 before⟩

/-- The first change toward any later fixed point is eligible and its candidate is contained
in that fixed point. -/
theorem admissible_of_later {A B : Finset (Fin n)} {i : Fin n} (closed : closure B = B)
    (absent : i ∉ A) (present : i ∈ B) (agrees : ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B)) :
    Admissible closure A i ∧ candidate closure A i ⊆ B := by
  have input : insert i (prefixOf A i) ⊆ B := by
    intro j h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact present
    · obtain ⟨inA, smaller⟩ := Finset.mem_filter.mp h
      exact (agrees j smaller).1 inA
  have contained : candidate closure A i ⊆ B := by
    simpa only [candidate, closed] using closure.monotone input
  refine ⟨⟨absent, ?_⟩, contained⟩
  ext j
  simp only [prefixOf, Finset.mem_filter]
  constructor
  · rintro ⟨inside, smaller⟩
    exact ⟨(agrees j smaller).2 (contained inside), smaller⟩
  · rintro ⟨inside, smaller⟩
    exact ⟨closure.le_closure _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨inside, smaller⟩)), smaller⟩

/-- The positions the descending scan may use. -/
instance (A : Finset (Fin n)) (i : Fin n) : Decidable (Admissible closure A i) := by
  unfold Admissible
  infer_instance

def admissiblePositions (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => Admissible closure A i

theorem mem_admissiblePositions {A : Finset (Fin n)} {i : Fin n} :
    i ∈ admissiblePositions closure A ↔ Admissible closure A i := by
  simp [admissiblePositions]

/-- The first eligible position in descending order is the largest eligible position. -/
def lecticNext (A : Finset (Fin n)) : Option (Finset (Fin n)) :=
  if h : (admissiblePositions closure A).Nonempty then
    some (candidate closure A ((admissiblePositions closure A).max' h)) else none

/-- The next record is fixed by closure and is the least strictly later fixed point. -/
theorem lecticNext_spec {A B : Finset (Fin n)} (h : lecticNext closure A = some B) :
    closure B = B ∧ LecticLT A B ∧
      ∀ D : Finset (Fin n), closure D = D → LecticLT A D → B = D ∨ LecticLT B D := by
  classical
  unfold lecticNext at h
  split at h
  · rename_i nonempty
    let i := (admissiblePositions closure A).max' nonempty
    have hB : candidate closure A i = B := Option.some.inj h
    subst B
    have eligible := (mem_admissiblePositions closure).1 (Finset.max'_mem _ nonempty)
    have admissible : Admissible closure A i := eligible
    refine ⟨closure.idempotent _, lectic_candidate closure admissible, ?_⟩
    intro D closed later
    obtain ⟨j, absent, present, sameBefore⟩ := later
    obtain ⟨eligibleJ, contained⟩ := admissible_of_later closure closed absent present sameBefore
    have bound : j ≤ i := (admissiblePositions closure A).le_max' j ((mem_admissiblePositions closure).2 eligibleJ)
    rcases lt_or_eq_of_le bound with earlier | equal
    · exact Or.inr ⟨j, fun member => absent ((earlier_agreement admissible.2 earlier).2 member), present,
        fun k hk => (earlier_agreement admissible.2 (hk.trans earlier)).symm.trans (sameBefore k hk)⟩
    · rw [equal] at contained
      exact lectic_or_eq_of_subset contained
  · contradiction

/-- The descending scan stops exactly at the full record. -/
theorem lecticNext_eq_none (A : Finset (Fin n)) : lecticNext closure A = none ↔ A = Finset.univ := by
  classical
  constructor
  · intro stopped
    rcases lectic_or_eq_of_subset (Finset.subset_univ A) with equal | later
    · exact equal
    obtain ⟨j, absent, present, before⟩ := later
    have closed : closure (Finset.univ : Finset (Fin n)) = Finset.univ := closure.closure_top
    have eligible := (admissible_of_later closure closed absent present before).1
    have nonempty : (admissiblePositions closure A).Nonempty :=
      ⟨j, (mem_admissiblePositions closure).2 eligible⟩
    simp [lecticNext, nonempty] at stopped
  · rintro rfl
    have empty : ¬ (admissiblePositions closure Finset.univ).Nonempty := by
      rintro ⟨i, hi⟩
      exact ((mem_admissiblePositions closure).1 hi).1 (Finset.mem_univ _)
    simp [lecticNext, empty]

private noncomputable def future (A : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun B => closure B = B ∧ LecticLT A B

private theorem mem_future {A B : Finset (Fin n)} :
    B ∈ future closure A ↔ closure B = B ∧ LecticLT A B := by simp [future]

private theorem future_decreases {A B : Finset (Fin n)} (h : lecticNext closure A = some B) :
    (future closure B).card < (future closure A).card := by
  obtain ⟨closed, step, _⟩ := lecticNext_spec closure h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
  · intro D member
    obtain ⟨closedD, later⟩ := (mem_future closure).1 member
    exact (mem_future closure).2 ⟨closedD, lectic_trans step later⟩
  · intro equal
    have member : B ∈ future closure A := (mem_future closure).2 ⟨closed, step⟩
    exact lectic_irrefl B ((mem_future closure).1 (equal.symm ▸ member)).2

/-- Repeatedly run the descending pivot scan, beginning with the given record. -/
noncomputable def enumerateFrom (A : Finset (Fin n)) : List (Finset (Fin n)) :=
  match _h : lecticNext closure A with
  | none => [A]
  | some B => A :: enumerateFrom B
termination_by (future closure A).card
decreasing_by exact future_decreases closure _h

/-- From a fixed record the actual scan lists it and all later fixed records, once each. -/
theorem enumerateFrom_spec {A : Finset (Fin n)} (closedA : closure A = A) :
    (enumerateFrom closure A).Nodup ∧
      ∀ X : Finset (Fin n), X ∈ enumerateFrom closure A ↔ closure X = X ∧ (A = X ∨ LecticLT A X) := by
  rw [enumerateFrom]
  split
  · rename_i stopped
    refine ⟨by simp, ?_⟩
    intro X
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨closedA, Or.inl rfl⟩
    · rintro ⟨_, equal | ⟨j, absent, _, _⟩⟩
      · exact equal.symm
      have top := (lecticNext_eq_none closure A).1 stopped
      rw [top] at absent
      exact (absent (Finset.mem_univ j)).elim
  · rename_i B found
    obtain ⟨closedB, step, least⟩ := lecticNext_spec closure found
    obtain ⟨tailUnique, tailSpec⟩ := enumerateFrom_spec closedB
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨fun member => ?_, tailUnique⟩
      rcases ((tailSpec A).1 member).2 with equal | backwards
      · exact lectic_irrefl A (equal ▸ step)
      · exact lectic_irrefl A (lectic_trans step backwards)
    · intro X
      rw [List.mem_cons, tailSpec X]
      constructor
      · rintro (rfl | ⟨closedX, equal | later⟩)
        · exact ⟨closedA, Or.inl rfl⟩
        · exact ⟨closedX, Or.inr (equal ▸ step)⟩
        · exact ⟨closedX, Or.inr (lectic_trans step later)⟩
      · rintro ⟨closedX, equal | later⟩
        · exact Or.inl equal.symm
        · exact Or.inr ⟨closedX, least X closedX later⟩
termination_by (future closure A).card
decreasing_by
  apply future_decreases closure
  assumption

/-- Begin the scan at the closure of the empty record. -/
noncomputable def enumerateClosed : List (Finset (Fin n)) := enumerateFrom closure (closure ∅)

/-- Theorem 40.2: starting at the closed empty record enumerates precisely all fixed points,
with no duplicate. -/
theorem enumerateClosed_correct : (enumerateClosed closure).Nodup ∧
    ∀ X : Finset (Fin n), X ∈ enumerateClosed closure ↔ closure X = X := by
  obtain ⟨unique, lists⟩ := enumerateFrom_spec closure (closure.idempotent ∅)
  refine ⟨unique, fun X => (lists X).trans ⟨And.left, ?_⟩⟩
  intro closed
  have included : closure ∅ ⊆ X := by
    simpa only [closed] using closure.monotone (Finset.empty_subset X)
  exact ⟨closed, lectic_or_eq_of_subset included⟩

end MathLibrary.Combinatorics.AttributeClosure
