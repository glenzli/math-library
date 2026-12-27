import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Complexity

/-!
# Existential prenex form under Boolean operations

Finite conjunctions and disjunctions have existential equivalents.
Moving a quantifier across a disjunction uses nonemptiness of the domain.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w z

private theorem existential_lift_one {L : Language.{u,v}} {α : Type w} {n m : ℕ}
    {φ : L.BoundedFormula α n} (existential : φ.IsExistential) : (φ.liftAt 1 m).IsExistential := by
  induction existential with
  | of_isQF h => exact h.liftAt.isExistential
  | ex _ ih =>
    simpa [BoundedFormula.liftAt, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.mapTermRel]
      using ih.ex

private def binaryFormula {L : Language.{u,v}} {α : Type w} {n : ℕ} (meet : Bool)
    (φ ψ : L.BoundedFormula α n) : L.BoundedFormula α n :=
  if meet then φ ⊓ ψ else φ ⊔ ψ

private theorem realize_binaryFormula {L : Language.{u,v}} {α : Type w} {n : ℕ} {M : Type z}
    [L.Structure M] (meet : Bool) (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (binaryFormula meet φ ψ).Realize v xs ↔
      if meet then φ.Realize v xs ∧ ψ.Realize v xs else φ.Realize v xs ∨ ψ.Realize v xs := by
  cases meet <;> simp [binaryFormula]

private theorem binaryFormula_comm_semantics {L : Language.{u,v}} {α : Type w} {n : ℕ} {M : Type z}
    [L.Structure M] (meet : Bool) (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (binaryFormula meet φ ψ).Realize v xs ↔ (binaryFormula meet ψ φ).Realize v xs := by
  rw [realize_binaryFormula, realize_binaryFormula]
  cases meet <;> simp [and_comm, or_comm]

private theorem binaryFormula_isQF {L : Language.{u,v}} {α : Type w} {n : ℕ}
    (meet : Bool) {φ ψ : L.BoundedFormula α n} (left : φ.IsQF) (right : ψ.IsQF) :
    (binaryFormula meet φ ψ).IsQF := by
  cases meet
  · exact left.sup right
  · exact left.inf right

private theorem realize_push_left_existential {L : Language.{u,v}} {α : Type w} {n : ℕ}
    {M : Type z} [L.Structure M] [Nonempty M] (meet : Bool)
    (φ : L.BoundedFormula α (n+1)) (ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    ((binaryFormula meet φ (ψ.liftAt 1 n)).ex).Realize v xs ↔
      (binaryFormula meet φ.ex ψ).Realize v xs := by
  rw [BoundedFormula.realize_ex, realize_binaryFormula]
  have drop (x : M) : (ψ.liftAt 1 n).Realize v (Fin.snoc xs x) ↔ ψ.Realize v xs := by
    have vals : Fin.snoc xs x ∘ Fin.castSucc = xs :=
      funext (Fin.snoc_castSucc (α := fun _ => M) x xs)
    rw [BoundedFormula.realize_liftAt_one_self, vals]
  simp only [realize_binaryFormula, drop]
  cases meet
  · simp [BoundedFormula.realize_ex, exists_or, exists_const]
  · simp [BoundedFormula.realize_ex, exists_and_right]

private theorem combination_with_quantifier_free_has_existential_form
    {L : Language.{u,v}} {α : Type w} {n : ℕ} (meet : Bool)
    {φ ψ : L.BoundedFormula α n} (left : φ.IsExistential) (right : ψ.IsQF) :
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ (binaryFormula meet φ ψ).Realize v xs := by
  induction left with
  | of_isQF h =>
    exact ⟨binaryFormula meet _ _, (binaryFormula_isQF meet h right).isExistential, fun _ _ _ _ _ => Iff.rfl⟩
  | @ex n φ hex ih =>
    obtain ⟨θ, hθ, sem⟩ := ih (right.liftAt (k := 1) (m := n))
    refine ⟨θ.ex, hθ.ex, fun M _ _ v xs => ?_⟩
    exact ((BoundedFormula.realize_ex).trans
      ((exists_congr fun x => sem M v (Fin.snoc xs x)).trans BoundedFormula.realize_ex.symm)).trans
      (realize_push_left_existential meet φ _ v xs)

private theorem existential_combination_has_existential_form {L : Language.{u,v}} {α : Type w}
    {n : ℕ} (meet : Bool) {φ ψ : L.BoundedFormula α n}
    (left : φ.IsExistential) (right : ψ.IsExistential) :
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ (binaryFormula meet φ ψ).Realize v xs := by
  induction left with
  | of_isQF h =>
    obtain ⟨θ,hθ,sem⟩ := combination_with_quantifier_free_has_existential_form meet right h
    exact ⟨θ,hθ,fun M _ _ v xs => (sem M v xs).trans (binaryFormula_comm_semantics meet _ _ v xs)⟩
  | @ex n φ hex ih =>
    obtain ⟨θ,hθ,sem⟩ := ih (existential_lift_one (m := n) right)
    refine ⟨θ.ex,hθ.ex,fun M _ _ v xs => ?_⟩
    exact ((BoundedFormula.realize_ex).trans
      ((exists_congr fun x => sem M v (Fin.snoc xs x)).trans BoundedFormula.realize_ex.symm)).trans
      (realize_push_left_existential meet φ _ v xs)

/-- The conjunction of two existential formulas has an existential equivalent over nonempty models. -/
theorem existential_conjunction_equivalent {L : Language.{u,v}} {α : Type w} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (left : φ.IsExistential) (right : ψ.IsExistential) :
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ (φ ⊓ ψ).Realize v xs :=
  existential_combination_has_existential_form true left right

/-- The disjunction of two existential formulas has an existential equivalent over nonempty models. -/
theorem existential_disjunction_equivalent {L : Language.{u,v}} {α : Type w} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (left : φ.IsExistential) (right : ψ.IsExistential) :
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ (φ ⊔ ψ).Realize v xs :=
  existential_combination_has_existential_form false left right

private theorem existential_finite_combination {L : Language.{u,v}} {α : Type w}
    (meet : Bool) (Γ : Finset (L.Formula α)) (existential : ∀ φ ∈ Γ, BoundedFormula.IsExistential φ) :
    ∃ θ : L.Formula α, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (a : α → M),
        θ.Realize a ↔ if meet then (∀ φ ∈ Γ, φ.Realize a) else (∃ φ ∈ Γ, φ.Realize a) := by
  classical
  induction Γ using Finset.induction_on with
  | empty =>
    cases meet
    · exact ⟨⊥, BoundedFormula.isQF_bot.isExistential, by simp⟩
    · exact ⟨⊤, BoundedFormula.IsQF.top.isExistential, by simp⟩
  | @insert ψ Γ fresh ih =>
    obtain ⟨tail, isEx, tails⟩ := ih (fun φ hφ => existential φ (Finset.mem_insert_of_mem hφ))
    obtain ⟨θ, θ_ex, connected⟩ := existential_combination_has_existential_form meet
      (existential ψ (Finset.mem_insert_self _ _)) isEx
    refine ⟨θ, θ_ex, fun M _ _ a => ?_⟩
    have means : Formula.Realize θ a ↔
        if meet then ψ.Realize a ∧ tail.Realize a else ψ.Realize a ∨ tail.Realize a :=
      (connected M a default).trans (realize_binaryFormula meet ψ tail a default)
    rw [means, tails M a]
    cases meet
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]
      constructor
      · rintro (h | ⟨φ,hφ,holds⟩)
        · exact ⟨ψ,Or.inl rfl,h⟩
        · exact ⟨φ,Or.inr hφ,holds⟩
      · rintro ⟨φ,pos,holds⟩
        rcases pos with rfl | mem
        · exact Or.inl holds
        · exact Or.inr ⟨φ,mem,holds⟩
    · simp only [↓reduceIte, Finset.mem_insert]
      constructor
      · rintro ⟨h, rest⟩ φ (rfl | mem)
        · exact h
        · exact rest φ mem
      · exact fun all => ⟨all ψ (Or.inl rfl), fun φ mem => all φ (Or.inr mem)⟩

/-- A finite conjunction of existential conditions is existential up to equivalence. -/
theorem existential_finite_conjunction_equivalent
    {L : Language.{u,v}} {α : Type w} (Γ : Finset (L.Formula α))
    (existential : ∀ φ ∈ Γ, BoundedFormula.IsExistential φ) :
    ∃ θ : L.Formula α, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (a : α → M),
        θ.Realize a ↔ ∀ φ ∈ Γ, φ.Realize a :=
  existential_finite_combination true Γ existential

/-- A finite disjunction of existential conditions is existential up to equivalence. -/
theorem existential_finite_disjunction_equivalent
    {L : Language.{u,v}} {α : Type w} (Γ : Finset (L.Formula α))
    (existential : ∀ φ ∈ Γ, BoundedFormula.IsExistential φ) :
    ∃ θ : L.Formula α, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] [Nonempty M] (a : α → M),
        θ.Realize a ↔ ∃ φ ∈ Γ, φ.Realize a :=
  existential_finite_combination false Γ existential

/-- An existential formula has a universal equivalent for its negation. -/
theorem existential_negation_has_universal_form {L : Language.{u,v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (existential : φ.IsExistential) :
    ∃ θ : L.BoundedFormula α n, θ.IsUniversal ∧
      ∀ (M : Type z) [L.Structure M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction existential with
  | of_isQF qf => exact ⟨_, qf.not.isUniversal, fun _ _ _ _ => BoundedFormula.realize_not⟩
  | @ex n φ _ ih =>
    obtain ⟨θ,hθ,sem⟩ := ih
    refine ⟨θ.all,hθ.all,fun M _ v xs => ?_⟩
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, not_exists]
    exact forall_congr' fun x => sem M v (Fin.snoc xs x)

/-- A universal formula has an existential equivalent for its negation. -/
theorem universal_negation_has_existential_form {L : Language.{u,v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (universal : φ.IsUniversal) :
    ∃ θ : L.BoundedFormula α n, θ.IsExistential ∧
      ∀ (M : Type z) [L.Structure M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction universal with
  | of_isQF qf => exact ⟨_, qf.not.isExistential, fun _ _ _ _ => BoundedFormula.realize_not⟩
  | @all n φ _ ih =>
    obtain ⟨θ,hθ,sem⟩ := ih
    refine ⟨θ.ex,hθ.ex,fun M _ v xs => ?_⟩
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, not_forall]
    exact exists_congr fun x => sem M v (Fin.snoc xs x)

end MathLibrary.ModelTheory
