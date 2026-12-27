import MathLibrary.UniversalAlgebra.CentralizerClone
import MathLibrary.UniversalAlgebra.PolynomialCongruence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Finite-arity term operations, invariants of term and named-constant clones,
and finite evaluation-table separation. Positive clone arities are indexed by n+1;
basic operations, in contrast, may have arity zero. -/

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u}

/-- Math Workspace anchor: h-f5a32a4e59b776cc TermOperation. -/
inductive TermOperation (S : FinitaryOperations A) (n : ℕ) : ((Fin n → A) → A) → Prop
  | var (i : Fin n) : TermOperation S n (fun x => x i)
  | op {m : ℕ} (f : (Fin m → A) → A) (hf : f ∈ S m)
      (p : Fin m → (Fin n → A) → A) (hp : ∀ i, TermOperation S n (p i)) :
      TermOperation S n (fun x => f (fun i => p i x))

/-- Math Workspace anchor: h-f5a32a4e59b776cc term_operation_substitute. -/
theorem term_operation_substitute {S : FinitaryOperations A} {n m : ℕ}
    {f : (Fin n → A) → A} (hf : TermOperation S n f)
    (p : Fin n → (Fin m → A) → A) (hp : ∀ i, TermOperation S m (p i)) :
    TermOperation S m (fun x => f (fun i => p i x)) := by
  induction hf with
  | var i => exact hp i
  | op f hf q _ ih => exact .op f hf (fun i x => q i (fun j => p j x)) ih

/-- Math Workspace anchor: h-f5a32a4e59b776cc term_clone. -/
def term_clone (S : FinitaryOperations A) : OperationFamily A :=
  fun n => {f | TermOperation S (n+1) f}

/-- Math Workspace anchor: h-f5a32a4e59b776cc term_clone_is_clone. -/
theorem term_clone_is_clone (S : FinitaryOperations A) : IsClone (term_clone S) := by
  constructor
  · intro n i
    exact .var i
  · intro m k f h hf hh
    exact term_operation_substitute hf h hh

/-- Math Workspace anchor: h-f5a32a4e59b776cc named_operations. -/
def named_operations (S : FinitaryOperations A) : FinitaryOperations A :=
  fun n => if n = 0 then Set.univ else S n

/-- Math Workspace anchor: h-f5a32a4e59b776cc named_term_clone. -/
def named_term_clone (S : FinitaryOperations A) : OperationFamily A :=
  term_clone (named_operations S)

/-- Math Workspace anchor: h-f5a32a4e59b776cc named_term_clone_is_clone. -/
theorem named_term_clone_is_clone (S : FinitaryOperations A) :
    IsClone (named_term_clone S) := term_clone_is_clone _

/-- Math Workspace anchor: h-6b9b102c1e6a2764 relation_image. -/
def relation_image {n r : ℕ} (f : (Fin n → A) → A) (x : Fin n → Fin r → A) :
    Fin r → A := fun j => f (fun i => x i j)

/-- Math Workspace anchor: h-6b9b102c1e6a2764 PreservesRelation. -/
def PreservesRelation {n r : ℕ} (f : (Fin n → A) → A) (R : Set (Fin r → A)) : Prop :=
  ∀ x : Fin n → Fin r → A, (∀ i, x i ∈ R) → relation_image f x ∈ R

/-- Math Workspace anchor: h-6b9b102c1e6a2764 InvariantRelation. -/
def InvariantRelation (C : OperationFamily A) {r : ℕ} (R : Set (Fin r → A)) : Prop :=
  ∀ n (f : PositiveOperation A n), f ∈ C n → PreservesRelation f R

/-- Math Workspace anchor: h-f5a32a4e59b776cc IsSubpower. -/
def IsSubpower (S : FinitaryOperations A) {r : ℕ} (R : Set (Fin r → A)) : Prop :=
  R.Nonempty ∧ ∀ n (f : (Fin n → A) → A), f ∈ S n → PreservesRelation f R

/-- Math Workspace anchor: h-f5a32a4e59b776cc ContainsDiagonal. -/
def ContainsDiagonal {r : ℕ} (R : Set (Fin r → A)) : Prop :=
  ∀ a : A, (fun _ : Fin r => a) ∈ R

/-- Math Workspace anchor: h-f5a32a4e59b776cc basic_is_term. -/
theorem basic_is_term {S : FinitaryOperations A} {n : ℕ} {f : (Fin n → A) → A}
    (hf : f ∈ S n) : TermOperation S n f := by
  have h := TermOperation.op f hf (fun i x => x i) (fun i => TermOperation.var i)
  exact h

/-- Math Workspace anchor: h-f5a32a4e59b776cc term_operation_preserves_subpower. -/
theorem term_operation_preserves_subpower {S : FinitaryOperations A} {n r : ℕ}
    {f : (Fin n → A) → A} (hf : TermOperation S n f)
    {R : Set (Fin r → A)} (hR : IsSubpower S R) : PreservesRelation f R := by
  intro x hx
  induction hf with
  | var i => exact hx i
  | op f hf p _ ih => exact hR.2 _ f hf (fun i => relation_image (p i) x) ih

/-- Math Workspace anchor: h-f5a32a4e59b776cc nullary_to_unary_term. -/
theorem nullary_to_unary_term {S : FinitaryOperations A} {f : (Fin 0 → A) → A}
    (hf : f ∈ S 0) : TermOperation S 1 (fun _ => f Fin.elim0) := by
  have h := TermOperation.op (n := 1) f hf (fun i : Fin 0 => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  convert h using 1
  funext x
  exact congrArg f (funext fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-f5a32a4e59b776cc nullary_relation_image. -/
theorem nullary_relation_image {r : ℕ} (f : (Fin 0 → A) → A)
    (x : Fin 0 → Fin r → A) :
    relation_image f x = fun _ => f Fin.elim0 := by
  funext j
  exact congrArg f (funext fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-f5a32a4e59b776cc term_clone_invariant_iff_subpower. -/
theorem term_clone_invariant_iff_subpower (S : FinitaryOperations A) {r : ℕ}
    {R : Set (Fin r → A)} (hR : R.Nonempty) :
    InvariantRelation (term_clone S) R ↔ IsSubpower S R := by
  constructor
  · intro h
    refine ⟨hR, ?_⟩
    intro n f hf
    cases n with
    | zero =>
      obtain ⟨a, ha⟩ := hR
      have hu := h 0 (fun _ => f Fin.elim0) (nullary_to_unary_term hf)
        (fun _ => a) (fun _ => ha)
      intro x _
      rw [nullary_relation_image]
      exact hu
    | succ n => exact h n f (basic_is_term hf)
  · intro h n f hf
    exact term_operation_preserves_subpower hf h

/-- Math Workspace anchor: h-f5a32a4e59b776cc named_subpower_iff. -/
theorem named_subpower_iff (S : FinitaryOperations A) {r : ℕ}
    (R : Set (Fin r → A)) :
    IsSubpower (named_operations S) R ↔ IsSubpower S R ∧ ContainsDiagonal R := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro n f hf
      apply h.2 n f
      by_cases hn : n = 0
      · simp [named_operations, hn]
      · simpa [named_operations, hn] using hf
    · intro a
      exact h.2 0 (fun _ => a) (by simp [named_operations])
        Fin.elim0 (fun i => Fin.elim0 i)
  · rintro ⟨h, hD⟩
    refine ⟨h.1, ?_⟩
    intro n f hf
    cases n with
    | zero =>
      intro x _
      rw [nullary_relation_image]
      exact hD _
    | succ n => exact h.2 _ f (by simpa [named_operations] using hf)

/-- Math Workspace anchor: h-f5a32a4e59b776cc named_term_clone_invariant_iff. -/
theorem named_term_clone_invariant_iff (S : FinitaryOperations A) {r : ℕ}
    {R : Set (Fin r → A)} (hR : R.Nonempty) :
    InvariantRelation (named_term_clone S) R ↔ IsSubpower S R ∧ ContainsDiagonal R :=
  (term_clone_invariant_iff_subpower (named_operations S) hR).trans (named_subpower_iff _ _)

/-- Math Workspace anchor: h-f5a32a4e59b776cc clone_preserves_empty. -/
theorem clone_preserves_empty (C : OperationFamily A) (r : ℕ) :
    InvariantRelation C (∅ : Set (Fin r → A)) := by
  intro n f hf x hx
  exact False.elim (hx 0)

/-- Math Workspace anchor: h-f5a32a4e59b776cc nullary_does_not_preserve_empty. -/
theorem nullary_does_not_preserve_empty {r : ℕ} (f : (Fin 0 → A) → A) :
    ¬ PreservesRelation f (∅ : Set (Fin r → A)) := by
  intro h
  exact h Fin.elim0 (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-6b9b102c1e6a2764 evaluation_relation. -/
def evaluation_relation (C : OperationFamily A) (n : ℕ) {r : ℕ}
    (e : Fin r → Fin (n+1) → A) : Set (Fin r → A) :=
  {y | ∃ g : PositiveOperation A n, g ∈ C n ∧ y = fun j => g (e j)}

/-- Math Workspace anchor: h-6b9b102c1e6a2764 evaluation_relation_invariant. -/
theorem evaluation_relation_invariant {C : OperationFamily A} (hC : IsClone C)
    (n : ℕ) {r : ℕ} (e : Fin r → Fin (n+1) → A) :
    InvariantRelation C (evaluation_relation C n e) := by
  classical
  intro k f hf x hx
  choose g hg hEq using hx
  refine ⟨compose f g, hC.composition_mem hf hg, ?_⟩
  funext j
  exact congrArg f (funext fun i => congrFun (hEq i) j)

/-- Math Workspace anchor: h-6b9b102c1e6a2764 evaluation_relation_nonempty. -/
theorem evaluation_relation_nonempty {C : OperationFamily A} (hC : IsClone C)
    (n : ℕ) {r : ℕ} (e : Fin r → Fin (n+1) → A) :
    (evaluation_relation C n e).Nonempty :=
  ⟨fun j => e j 0, projection 0, hC.projection_mem n 0, rfl⟩

/-- Math Workspace anchor: h-6b9b102c1e6a2764 preserves_evaluation_relation_implies_interpolates. -/
theorem preserves_evaluation_relation_implies_interpolates {C : OperationFamily A}
    (hC : IsClone C) {n r : ℕ} (f : PositiveOperation A n)
    (e : Fin r → Fin (n+1) → A)
    (h : PreservesRelation f (evaluation_relation C n e)) :
    ∃ g : PositiveOperation A n, g ∈ C n ∧ ∀ j, f (e j) = g (e j) := by
  have hx : ∀ i : Fin (n+1), (fun j => e j i) ∈ evaluation_relation C n e :=
    fun i => ⟨projection i, hC.projection_mem n i, rfl⟩
  obtain ⟨g, hg, heq⟩ := h (fun i j => e j i) hx
  exact ⟨g, hg, fun j => congrFun heq j⟩

/-- Math Workspace anchor: h-6b9b102c1e6a2764 finite_clone_relation_characterization. -/
theorem finite_clone_relation_characterization [Fintype A] [Nonempty A]
    {C : OperationFamily A} (hC : IsClone C) {n : ℕ} (f : PositiveOperation A n) :
    f ∈ C n ↔ ∀ r > 0, ∀ R : Set (Fin r → A), InvariantRelation C R →
      PreservesRelation f R := by
  classical
  constructor
  · intro hf r hr R hR
    exact hR n f hf
  · intro h
    let r := Fintype.card (Fin (n+1) → A)
    have hr : 0 < r := Fintype.card_pos
    let e : Fin r ≃ (Fin (n+1) → A) := (Fintype.equivFin _).symm
    obtain ⟨g, hg, heq⟩ := preserves_evaluation_relation_implies_interpolates hC f e
      (h r hr _ (evaluation_relation_invariant hC n e))
    have hfg : f = g := by
      funext x
      obtain ⟨j, rfl⟩ := e.surjective x
      exact heq j
    simpa [hfg] using hg

/-- Math Workspace anchor: h-6b9b102c1e6a2764 finite_clone_separating_relation. -/
theorem finite_clone_separating_relation [Fintype A] [Nonempty A]
    {C : OperationFamily A} (hC : IsClone C) {n : ℕ} (f : PositiveOperation A n)
    (hf : f ∉ C n) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card A ^ (n+1) ∧
      ∃ R : Set (Fin r → A), R.Nonempty ∧ InvariantRelation C R ∧ ¬ PreservesRelation f R := by
  classical
  let r := Fintype.card (Fin (n+1) → A)
  let e : Fin r ≃ (Fin (n+1) → A) := (Fintype.equivFin _).symm
  refine ⟨r, Fintype.card_pos, ?_, evaluation_relation C n e,
    evaluation_relation_nonempty hC n e, evaluation_relation_invariant hC n e, ?_⟩
  · simp [r]
  · intro h
    obtain ⟨g, hg, heq⟩ := preserves_evaluation_relation_implies_interpolates hC f e h
    apply hf
    have hfg : f = g := by
      funext x
      obtain ⟨j, rfl⟩ := e.surjective x
      exact heq j
    simpa [hfg] using hg

/-- Math Workspace anchor: h-f5a32a4e59b776cc positive_operation_preserves_empty. -/
theorem positive_operation_preserves_empty {n r : ℕ} (f : PositiveOperation A n) :
    PreservesRelation f (∅ : Set (Fin r → A)) := by
  intro x hx
  exact False.elim (hx 0)

/-- Math Workspace anchor: h-59107a136bd6553e finite_term_clone_relation_test. -/
theorem finite_term_clone_relation_test [Fintype A] [Nonempty A]
    (S : FinitaryOperations A) {n : ℕ} (f : PositiveOperation A n) :
    f ∈ term_clone S n ↔ ∀ r > 0, ∀ R : Set (Fin r → A),
      IsSubpower S R → PreservesRelation f R := by
  constructor
  · intro hf r _ R hR
    exact term_operation_preserves_subpower hf hR
  · intro h
    apply (finite_clone_relation_characterization (term_clone_is_clone S) f).2
    intro r hr R hR
    by_cases hne : R.Nonempty
    · exact h r hr R ((term_clone_invariant_iff_subpower S hne).1 hR)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact positive_operation_preserves_empty f

/-- Math Workspace anchor: h-59107a136bd6553e finite_named_term_clone_relation_test. -/
theorem finite_named_term_clone_relation_test [Fintype A] [Nonempty A]
    (S : FinitaryOperations A) {n : ℕ} (f : PositiveOperation A n) :
    f ∈ named_term_clone S n ↔ ∀ r > 0, ∀ R : Set (Fin r → A),
      IsSubpower S R → ContainsDiagonal R → PreservesRelation f R := by
  constructor
  · intro hf r _ R hR hD
    exact term_operation_preserves_subpower hf ((named_subpower_iff S R).2 ⟨hR,hD⟩)
  · intro h
    apply (finite_term_clone_relation_test (named_operations S) f).2
    intro r hr R hR
    obtain ⟨hs, hd⟩ := (named_subpower_iff S R).1 hR
    exact h r hr R hs hd

end MathLibrary.UniversalAlgebra
