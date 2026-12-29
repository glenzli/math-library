import MathLibrary.MathematicalComputerScience.FiniteWordMSO

/-!
# MSO formulas for ordered positions and finite families of conditions

These are formulas in the same finite-word syntax. The successor formula
checks the strict order and excludes an intermediate position. Finite
conjunction, disjunction and repeated set quantification supply the
building blocks for the DFA run sentence.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.FiniteWordMSO

variable {α : Type*}

def implies {r s : ℕ} (f g : FiniteWordMSO α r s) : FiniteWordMSO α r s := .or (.not f) g

def biconditional {r s : ℕ} (f g : FiniteWordMSO α r s) : FiniteWordMSO α r s :=
  .and (implies f g) (implies g f)

def allPositions {r s : ℕ} (f : FiniteWordMSO α (r + 1) s) : FiniteWordMSO α r s :=
  .not (.existsPosition (.not f))

def conjoin {r s : ℕ} (formulas : List (FiniteWordMSO α r s)) : FiniteWordMSO α r s :=
  formulas.foldr .and .truth

def disjoin {r s : ℕ} (formulas : List (FiniteWordMSO α r s)) : FiniteWordMSO α r s :=
  formulas.foldr .or (.not .truth)

theorem holds_implies {r s : ℕ} (f g : FiniteWordMSO α r s) (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (implies f g).Holds word p S ↔ (f.Holds word p S → g.Holds word p S) := by
  classical
  change (¬ f.Holds word p S ∨ g.Holds word p S) ↔ _
  constructor
  · rintro (no | yes) input
    · exact (no input).elim
    · exact yes
  · intro conditional
    by_cases premise : f.Holds word p S
    · exact Or.inr (conditional premise)
    · exact Or.inl premise

theorem holds_biconditional {r s : ℕ} (f g : FiniteWordMSO α r s) (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (biconditional f g).Holds word p S ↔ (f.Holds word p S ↔ g.Holds word p S) := by
  change (implies f g).Holds word p S ∧ (implies g f).Holds word p S ↔ _
  rw [holds_implies, holds_implies]
  exact ⟨fun ⟨lr, rl⟩ => ⟨lr, rl⟩, fun both => ⟨both.mp, both.mpr⟩⟩

theorem holds_allPositions {r s : ℕ} (f : FiniteWordMSO α (r + 1) s) (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (allPositions f).Holds word p S ↔ ∀ i : Fin word.length, f.Holds word (Fin.lastCases i p) S := by
  classical
  simp only [allPositions, Holds, not_exists, not_not]

theorem holds_conjoin {r s : ℕ} (formulas : List (FiniteWordMSO α r s)) (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (conjoin formulas).Holds word p S ↔ ∀ f ∈ formulas, f.Holds word p S := by
  induction formulas with
  | nil => simp [conjoin, Holds]
  | cons f formulas ih =>
    change (f.Holds word p S ∧ (conjoin formulas).Holds word p S) ↔ _
    rw [ih, List.forall_mem_cons]

theorem holds_disjoin {r s : ℕ} (formulas : List (FiniteWordMSO α r s)) (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (disjoin formulas).Holds word p S ↔ ∃ f ∈ formulas, f.Holds word p S := by
  induction formulas with
  | nil => simp [disjoin, Holds]
  | cons f formulas ih =>
    change (f.Holds word p S ∨ (disjoin formulas).Holds word p S) ↔ _
    rw [ih]
    constructor
    · rintro (first | ⟨g, member, accepted⟩)
      · exact ⟨f, List.mem_cons_self, first⟩
      · exact ⟨g, List.mem_cons_of_mem _ member, accepted⟩
    · rintro ⟨g, member, accepted⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact Or.inl accepted
      · exact Or.inr ⟨g, later, accepted⟩

theorem holds_conjoin_map {ι : Type*} {r s : ℕ} (terms : List ι) (f : ι → FiniteWordMSO α r s)
    (word : List α) (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (conjoin (terms.map f)).Holds word p S ↔ ∀ i ∈ terms, (f i).Holds word p S := by
  rw [holds_conjoin]
  simp

theorem holds_disjoin_map {ι : Type*} {r s : ℕ} (terms : List ι) (f : ι → FiniteWordMSO α r s)
    (word : List α) (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (disjoin (terms.map f)).Holds word p S ↔ ∃ i ∈ terms, (f i).Holds word p S := by
  rw [holds_disjoin]
  simp

def noPosition {s : ℕ} : FiniteWordMSO α 0 s := .not (.existsPosition .truth)

def firstPosition {s : ℕ} : FiniteWordMSO α 1 s := .not (.existsPosition (.before 1 0))

def lastPosition {s : ℕ} : FiniteWordMSO α 1 s := .not (.existsPosition (.before 0 1))

def nextPositions {s : ℕ} : FiniteWordMSO α 2 s :=
  .and (.before 0 1) (.not (.existsPosition (.and (.before 0 2) (.before 2 1))))

theorem holds_noPosition {s : ℕ} (word : List α) (p : Fin 0 → Fin word.length)
    (S : Fin s → Fin word.length → Bool) :
    (noPosition : FiniteWordMSO α 0 s).Holds word p S ↔ word = [] := by
  change (¬ ∃ _ : Fin word.length, True) ↔ word = []
  constructor
  · intro no
    cases word with
    | nil => rfl
    | cons a word => exact (no ⟨0, trivial⟩).elim
  · rintro rfl ⟨i, _⟩
    exact i.elim0

theorem holds_firstPosition {s : ℕ} (word : List α) (p : Fin 1 → Fin word.length)
    (S : Fin s → Fin word.length → Bool) :
    (firstPosition : FiniteWordMSO α 1 s).Holds word p S ↔ (p 0).val = 0 := by
  change (¬ ∃ z : Fin word.length, z < p 0) ↔ _
  constructor
  · intro no
    by_contra unequal
    have pos := (p 0).isLt
    exact no ⟨⟨0, by omega⟩, by change 0 < (p 0).val; omega⟩
  · intro first
    rintro ⟨z, earlier⟩
    change z.val < (p 0).val at earlier
    omega

theorem holds_lastPosition {s : ℕ} (word : List α) (p : Fin 1 → Fin word.length)
    (S : Fin s → Fin word.length → Bool) :
    (lastPosition : FiniteWordMSO α 1 s).Holds word p S ↔ (p 0).val + 1 = word.length := by
  change (¬ ∃ z : Fin word.length, p 0 < z) ↔ _
  constructor
  · intro no
    have bound := (p 0).isLt
    by_contra unequal
    exact no ⟨⟨(p 0).val + 1, by omega⟩, by change (p 0).val < (p 0).val + 1; omega⟩
  · intro last
    rintro ⟨z, later⟩
    have bounded := z.isLt
    change (p 0).val < z.val at later
    omega

/-- Math Workspace anchor: h-778d25e9e722d4f8 (The explicit successor formula means adjacent positions). -/
theorem holds_nextPositions {s : ℕ} (word : List α) (p : Fin 2 → Fin word.length)
    (S : Fin s → Fin word.length → Bool) :
    (nextPositions : FiniteWordMSO α 2 s).Holds word p S ↔ (p 1).val = (p 0).val + 1 := by
  change ((p 0).val < (p 1).val ∧ ¬ ∃ z : Fin word.length, (p 0).val < z.val ∧ z.val < (p 1).val) ↔ _
  constructor
  · rintro ⟨ordered, noBetween⟩
    have upper := (p 1).isLt
    by_contra unequal
    exact noBetween ⟨⟨(p 0).val + 1, by omega⟩, by
      change (p 0).val < (p 0).val + 1 ∧ (p 0).val + 1 < (p 1).val
      omega⟩
  · intro next
    refine ⟨by omega, ?_⟩
    rintro ⟨z, greater, lesser⟩
    omega

def existsAllSets {r : ℕ} : {s : ℕ} → FiniteWordMSO α r s → FiniteWordMSO α r 0
  | 0, f => f
  | _ + 1, f => existsAllSets (.existsSet f)

theorem holds_existsAllSets {r s : ℕ} (f : FiniteWordMSO α r s) (word : List α)
    (p : Fin r → Fin word.length) (empty : Fin 0 → Fin word.length → Bool) :
    (existsAllSets f).Holds word p empty ↔
      ∃ S : Fin s → Fin word.length → Bool, f.Holds word p S := by
  induction s with
  | zero =>
    constructor
    · exact fun holds => ⟨empty, holds⟩
    · rintro ⟨S, holds⟩
      have same : S = empty := by funext i; exact i.elim0
      exact same ▸ holds
  | succ s ih =>
    rw [existsAllSets, ih]
    change (∃ S : Fin s → Fin word.length → Bool, ∃ X : Fin word.length → Bool,
        f.Holds word p (Fin.lastCases X S)) ↔
      ∃ S : Fin (s + 1) → Fin word.length → Bool, f.Holds word p S
    constructor
    · rintro ⟨S, X, holds⟩
      exact ⟨Fin.lastCases X S, holds⟩
    · rintro ⟨S, holds⟩
      refine ⟨fun i => S i.castSucc, S (Fin.last s), ?_⟩
      have joined : Fin.lastCases (S (Fin.last s)) (fun i => S i.castSucc) = S := by
        funext i
        induction i using Fin.lastCases <;> simp
      rwa [joined]

end MathLibrary.MathematicalComputerScience.FiniteWordMSO
