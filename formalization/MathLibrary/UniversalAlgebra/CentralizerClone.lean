import Mathlib.Data.Set.Basic

/-!
# Centralizers of positive finite-arity operations

Operations of arity `n + 1` are indexed by `n : ℕ`. In particular no nullary
operation is silently admitted to the clone.
-/

namespace MathLibrary.UniversalAlgebra

universe u

abbrev PositiveOperation (A : Type u) (n : ℕ) :=
  (Fin (n + 1) → A) → A

abbrev OperationFamily (A : Type u) :=
  (n : ℕ) → Set (PositiveOperation A n)

/-- Matrix interchange for two (possibly different) positive arities. -/
def Commutes {A : Type u} {m n : ℕ} (f : PositiveOperation A m)
    (g : PositiveOperation A n) : Prop :=
  ∀ x : Fin (m + 1) → Fin (n + 1) → A,
    f (fun i => g (x i)) = g (fun j => f (fun i => x i j))

theorem commutes_symm {A : Type u} {m n : ℕ} {f : PositiveOperation A m}
    {g : PositiveOperation A n} (h : Commutes f g) : Commutes g f := by
  intro x
  exact (h (fun i j => x j i)).symm

def projection {A : Type u} {n : ℕ} (i : Fin (n + 1)) :
    PositiveOperation A n :=
  fun x => x i

def compose {A : Type u} {m k : ℕ} (f : PositiveOperation A m)
    (h : Fin (m + 1) → PositiveOperation A k) : PositiveOperation A k :=
  fun x => f (fun i => h i x)

theorem projection_commutes {A : Type u} {m n : ℕ} (i : Fin (m + 1))
    (g : PositiveOperation A n) : Commutes (projection (A := A) i) g := by
  intro x
  rfl

theorem compose_commutes {A : Type u} {m k n : ℕ}
    {f : PositiveOperation A m} {h : Fin (m + 1) → PositiveOperation A k}
    {g : PositiveOperation A n} (hf : Commutes f g)
    (hh : ∀ i, Commutes (h i) g) : Commutes (compose f h) g := by
  intro x
  change f (fun i => h i (fun r => g (x r))) =
    g (fun j => f (fun i => h i (fun r => x r j)))
  rw [show (fun i => h i (fun r => g (x r))) =
      (fun i => g (fun j => h i (fun r => x r j))) from
    funext (fun i => hh i x)]
  exact hf (fun i j => h i (fun r => x r j))

def FamilySubset {A : Type u} (C D : OperationFamily A) : Prop :=
  ∀ n, C n ⊆ D n

/-- All positive-arity projections, closed under simultaneous substitution. -/
structure IsClone {A : Type u} (C : OperationFamily A) : Prop where
  projection_mem : ∀ n (i : Fin (n + 1)), projection i ∈ C n
  composition_mem : ∀ {m k : ℕ} {f : PositiveOperation A m}
    {h : Fin (m + 1) → PositiveOperation A k},
    f ∈ C m → (∀ i, h i ∈ C k) → compose f h ∈ C k

/-- The family of operations commuting with every member of the given family. -/
def centralizer {A : Type u} (S : OperationFamily A) : OperationFamily A :=
  fun _ => {f | ∀ n (g : PositiveOperation A n), g ∈ S n → Commutes f g}

/-- Math Workspace anchor: h-457d55b495eb9141 中心化克隆。 -/
theorem centralizer_is_clone {A : Type u} (S : OperationFamily A) :
    IsClone (centralizer S) := by
  constructor
  · intro n i _ g _
    exact projection_commutes i g
  · intro m k f h hf hh n g hg
    exact compose_commutes (hf n g hg) (fun i => hh i n g hg)

/-- The intersection of all clones which contain the given family. -/
def generated_clone {A : Type u} (S : OperationFamily A) : OperationFamily A :=
  fun n => {f | ∀ C : OperationFamily A, IsClone C → FamilySubset S C → f ∈ C n}

theorem generated_contains {A : Type u} (S : OperationFamily A) :
    FamilySubset S (generated_clone S) := by
  intro n f hf C hC hSC
  exact hSC n hf

theorem generated_least {A : Type u} {S C : OperationFamily A}
    (hC : IsClone C) (hSC : FamilySubset S C) :
    FamilySubset (generated_clone S) C := by
  intro n f hf
  exact hf C hC hSC

theorem generated_is_clone {A : Type u} (S : OperationFamily A) :
    IsClone (generated_clone S) := by
  constructor
  · intro n i C hC _
    exact hC.projection_mem n i
  · intro m k f h hf hh C hC hSC
    exact hC.composition_mem (hf C hC hSC) (fun i => hh i C hC hSC)

/-- Pairwise interchange, including an operation with itself. -/
def PairwiseCommutes {A : Type u} (S : OperationFamily A) : Prop :=
  ∀ m n (f : PositiveOperation A m) (g : PositiveOperation A n),
    f ∈ S m → g ∈ S n → Commutes f g

/-- Math Workspace anchor: h-42c3485dc4c9f068 基本运算与所有项运算。 -/
theorem generated_clone_pairwise_commutes {A : Type u} {S : OperationFamily A}
    (hS : PairwiseCommutes S) : PairwiseCommutes (generated_clone S) := by
  have hs : FamilySubset S (centralizer S) := by
    intro m f hf n g hg
    exact hS m n f g hf hg
  have hc : FamilySubset (generated_clone S) (centralizer S) :=
    generated_least (centralizer_is_clone S) hs
  have hs' : FamilySubset S (centralizer (generated_clone S)) := by
    intro m f hf n g hg
    exact commutes_symm (hc n hg m f hf)
  have hc' : FamilySubset (generated_clone S) (centralizer (generated_clone S)) :=
    generated_least (centralizer_is_clone (generated_clone S)) hs'
  intro m n f g hf hg
  exact hc' m hf n g hg

end MathLibrary.UniversalAlgebra
