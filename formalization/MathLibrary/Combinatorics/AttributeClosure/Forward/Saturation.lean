import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Closure

/-! # Synchronous forward closure of finite attribute rules -/

namespace MathLibrary.Combinatorics.AttributeClosure.Forward

/-- An implication between two sets of attributes. -/
structure Rule (α : Type*) where
  premise : Finset α
  conclusion : Finset α
  deriving DecidableEq

variable {α : Type*} [DecidableEq α]

/-- A model contains the conclusion of every rule whose premise it contains. -/
def Model (rules : Finset (Rule α)) (S : Finset α) : Prop :=
  ∀ rule ∈ rules, rule.premise ⊆ S → rule.conclusion ⊆ S

/-- Perform one round using the same old state for every premise test. -/
def step (rules : Finset (Rule α)) (S : Finset α) : Finset α :=
  S ∪ (rules.filter (fun rule => rule.premise ⊆ S)).biUnion Rule.conclusion

theorem mem_step (rules : Finset (Rule α)) (S : Finset α) (x : α) :
    x ∈ step rules S ↔ x ∈ S ∨
      ∃ rule ∈ rules, rule.premise ⊆ S ∧ x ∈ rule.conclusion := by
  simp only [step, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  simp only [and_assoc]

theorem subset_step (rules : Finset (Rule α)) (S : Finset α) :
    S ⊆ step rules S := by
  intro x hx
  exact (mem_step rules S x).2 (Or.inl hx)

theorem step_subset_of_model (rules : Finset (Rule α)) {S C : Finset α}
    (hSC : S ⊆ C) (hC : Model rules C) : step rules S ⊆ C := by
  intro x hx
  obtain hx | ⟨rule, hRule, hPremise, hConclusion⟩ := (mem_step rules S x).1 hx
  · exact hSC hx
  · exact hC rule hRule (hPremise.trans hSC) hConclusion

/-- The model condition is exactly the fixed-point condition of one round. -/
theorem step_eq_iff_model (rules : Finset (Rule α)) (S : Finset α) :
    step rules S = S ↔ Model rules S := by
  constructor
  · intro h rule hRule hPremise x hx
    have hx' := (mem_step rules S x).2 (Or.inr ⟨rule, hRule, hPremise, hx⟩)
    simpa only [h] using hx'
  · intro h
    exact Finset.Subset.antisymm (step_subset_of_model rules (fun _ hx => hx) h)
      (subset_step rules S)

/-- The round sequence starts at the given seed. -/
def round (rules : Finset (Rule α)) (A : Finset α) : ℕ → Finset α
  | 0 => A
  | t + 1 => step rules (round rules A t)

@[simp] theorem round_zero (rules : Finset (Rule α)) (A : Finset α) :
    round rules A 0 = A := rfl

theorem round_succ (rules : Finset (Rule α)) (A : Finset α) (t : ℕ) :
    round rules A (t + 1) = step rules (round rules A t) := rfl

theorem round_succ_eq_iff_model (rules : Finset (Rule α)) (A : Finset α) (t : ℕ) :
    round rules A (t + 1) = round rules A t ↔ Model rules (round rules A t) :=
  step_eq_iff_model rules (round rules A t)

theorem subset_round (rules : Finset (Rule α)) (A : Finset α) (t : ℕ) :
    A ⊆ round rules A t := by
  induction t with
  | zero => exact fun _ hx => hx
  | succ t ih => exact ih.trans (subset_step rules (round rules A t))

/-- Every stage stays below any model containing the seed. -/
theorem round_subset_of_model (rules : Finset (Rule α)) {A C : Finset α}
    (hAC : A ⊆ C) (hC : Model rules C) (t : ℕ) : round rules A t ⊆ C := by
  induction t with
  | zero => exact hAC
  | succ _ ih => exact step_subset_of_model rules ih hC

/-- Once a stage is a model, subsequent stages have exactly the same value. -/
theorem round_stable_from (rules : Finset (Rule α)) (A : Finset α) {s t : ℕ}
    (hs : Model rules (round rules A s)) (hst : s ≤ t) :
    round rules A t = round rules A s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Nat.add_succ, round_succ, ih, (step_eq_iff_model rules _).2 hs]

theorem round_ssubset_succ_of_not_model (rules : Finset (Rule α)) (A : Finset α) (t : ℕ)
    (h : ¬ Model rules (round rules A t)) : round rules A t ⊂ round rules A (t + 1) := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_step rules (round rules A t), ?_⟩
  exact fun heq => h ((round_succ_eq_iff_model rules A t).1 heq.symm)

private theorem card_round_ge_of_not_model (rules : Finset (Rule α)) (A : Finset α) (t : ℕ)
    (h : ¬ Model rules (round rules A t)) : A.card + t ≤ (round rules A t).card := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hp : ¬ Model rules (round rules A t) := by
        intro hm
        apply h
        rwa [(round_succ_eq_iff_model rules A t).2 hm]
      have hcard := ih hp
      have hstrict := Finset.card_lt_card (round_ssubset_succ_of_not_model rules A t hp)
      omega

variable [Fintype α]

/-- The number of attributes absent from the seed. -/
def budget (A : Finset α) : ℕ :=
  Fintype.card α - A.card

/-- A stage that still admits strict growth lies strictly below the round bound. -/
theorem lt_budget_of_not_model (rules : Finset (Rule α)) (A : Finset α) (t : ℕ)
    (h : ¬ Model rules (round rules A t)) : t < budget A := by
  have hcard := card_round_ge_of_not_model rules A t h
  have hstrict := Finset.card_lt_card (round_ssubset_succ_of_not_model rules A t h)
  have hmax := (round rules A (t + 1)).card_le_univ
  unfold budget
  omega

/-- The bounded round sequence reaches its stationary value. -/
def saturate (rules : Finset (Rule α)) (A : Finset α) : Finset α :=
  round rules A (budget A)

theorem saturate_model (rules : Finset (Rule α)) (A : Finset α) :
    Model rules (saturate rules A) := by
  by_contra h
  exact (Nat.lt_irrefl (budget A)) (lt_budget_of_not_model rules A (budget A) h)

theorem round_eq_saturate_of_budget_le (rules : Finset (Rule α)) (A : Finset α) {t : ℕ}
    (ht : budget A ≤ t) : round rules A t = saturate rules A :=
  round_stable_from rules A (saturate_model rules A) ht

theorem subset_saturate (rules : Finset (Rule α)) (A : Finset α) :
    A ⊆ saturate rules A :=
  subset_round rules A (budget A)

theorem saturate_subset_of_model (rules : Finset (Rule α)) {A C : Finset α}
    (hAC : A ⊆ C) (hC : Model rules C) : saturate rules A ⊆ C :=
  round_subset_of_model rules hAC hC (budget A)

/-- Saturation is the least model containing the seed, in the subset order. -/
theorem saturate_isLeast (rules : Finset (Rule α)) (A : Finset α) :
    IsLeast {C : Finset α | A ⊆ C ∧ Model rules C} (saturate rules A) := by
  refine ⟨⟨subset_saturate rules A, saturate_model rules A⟩, ?_⟩
  intro C h
  exact saturate_subset_of_model rules h.1 h.2

theorem saturate_monotone (rules : Finset (Rule α)) : Monotone (saturate rules) := by
  intro A B hAB
  exact saturate_subset_of_model rules (hAB.trans (subset_saturate rules B))
    (saturate_model rules B)

theorem saturate_eq_iff_model (rules : Finset (Rule α)) (A : Finset α) :
    saturate rules A = A ↔ Model rules A := by
  constructor
  · intro h
    simpa only [h] using saturate_model rules A
  · intro h
    exact Finset.Subset.antisymm (saturate_subset_of_model rules (fun _ hx => hx) h)
      (subset_saturate rules A)

theorem saturate_idempotent (rules : Finset (Rule α)) (A : Finset α) :
    saturate rules (saturate rules A) = saturate rules A :=
  (saturate_eq_iff_model rules (saturate rules A)).2 (saturate_model rules A)

/-- The forward rule system induces a Mathlib closure operator in the subset order. -/
def closureOperator (rules : Finset (Rule α)) : ClosureOperator (Finset α) where
  toFun := saturate rules
  monotone' := saturate_monotone rules
  le_closure' := subset_saturate rules
  idempotent' := saturate_idempotent rules
  IsClosed := Model rules
  isClosed_iff := (saturate_eq_iff_model rules _).symm

@[simp] theorem closureOperator_apply (rules : Finset (Rule α)) (A : Finset α) :
    closureOperator rules A = saturate rules A := rfl

@[simp] theorem closureOperator_isClosed (rules : Finset (Rule α)) (A : Finset α) :
    (closureOperator rules).IsClosed A ↔ Model rules A := Iff.rfl

end MathLibrary.Combinatorics.AttributeClosure.Forward
