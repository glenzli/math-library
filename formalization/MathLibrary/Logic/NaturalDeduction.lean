import Mathlib.Data.Set.Basic

namespace MathLibrary.Logic.NaturalDeduction

universe u v

/-- Formulas of the propositional fragment: atoms, falsum, conjunction, disjunction, implication. -/
inductive Formula (Atom : Type u) : Type u where
  | atom : Atom → Formula Atom
  | bot : Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom
  | impl : Formula Atom → Formula Atom → Formula Atom

variable {Atom : Type u} {Label : Type v}

/-- Truth under a Boolean assignment, using material implication. -/
def eval (valuation : Atom → Bool) : Formula Atom → Bool
  | .atom p => valuation p
  | .bot => false
  | .conj A B => eval valuation A && eval valuation B
  | .disj A B => eval valuation A || eval valuation B
  | .impl A B => !eval valuation A || eval valuation B

/-- A true material implication takes true antecedents to true consequents. -/
theorem eval_impl_true_iff (valuation : Atom → Bool) (A B : Formula Atom) :
    eval valuation (.impl A B) = true ↔
      (eval valuation A = true → eval valuation B = true) := by
  change (!eval valuation A || eval valuation B) = true ↔
    (eval valuation A = true → eval valuation B = true)
  cases eval valuation A <;> cases eval valuation B <;> decide

/-- A finite tree indexed by its open labels and conclusion. A single fixed
label assignment ensures every leaf bearing a given label has the same formula.
The indices implement union and discharge of all occurrences with the chosen label.
Additional discharge-name hygiene is specified by `Tree.Legal` below. -/
inductive Tree (lab : Label → Formula Atom) : Set Label → Formula Atom → Type (max u v) where
  | leaf (i : Label) : Tree lab {i} (lab i)
  | conjI {O P : Set Label} {A B : Formula Atom} :
      Tree lab O A → Tree lab P B → Tree lab (O ∪ P) (.conj A B)
  | conjE₁ {O : Set Label} {A B : Formula Atom} : Tree lab O (.conj A B) → Tree lab O A
  | conjE₂ {O : Set Label} {A B : Formula Atom} : Tree lab O (.conj A B) → Tree lab O B
  | disjI₁ {O : Set Label} {A B : Formula Atom} : Tree lab O A → Tree lab O (.disj A B)
  | disjI₂ {O : Set Label} {A B : Formula Atom} : Tree lab O B → Tree lab O (.disj A B)
  | implE {O P : Set Label} {A B : Formula Atom} :
      Tree lab O (.impl A B) → Tree lab P A → Tree lab (O ∪ P) B
  | botE {O : Set Label} {C : Formula Atom} : Tree lab O .bot → Tree lab O C
  | implI {O : Set Label} {B : Formula Atom} (i : Label) :
      Tree lab O B → Tree lab (O \ {i}) (.impl (lab i) B)
  | disjE {O P Q : Set Label} {C : Formula Atom} (i j : Label) :
      Tree lab O (.disj (lab i) (lab j)) → Tree lab P C → Tree lab Q C →
      Tree lab (O ∪ (P \ {i}) ∪ (Q \ {j})) C

/-- The labels used at all leaves, and labels used as discharge marks. -/
structure LabelProfile (Label : Type v) where
  leaves : Set Label
  discharged : Set Label

/-- Merge the marks occurring in two subtrees. -/
def LabelProfile.merge (a b : LabelProfile Label) : LabelProfile Label :=
  ⟨a.leaves ∪ b.leaves, a.discharged ∪ b.discharged⟩

/-- Add a discharge mark without deleting its leaf occurrences from the tree. -/
def LabelProfile.mark (a : LabelProfile Label) (i : Label) : LabelProfile Label :=
  ⟨a.leaves, a.discharged ∪ {i}⟩

/-- Distinct subtrees cannot share a discharge mark, nor can one contain
leaves with a mark discharged inside the other. -/
def LabelProfile.compatible (a b : LabelProfile Label) : Prop :=
  Disjoint a.discharged b.discharged ∧
  Disjoint a.discharged b.leaves ∧ Disjoint b.discharged a.leaves

variable {lab : Label → Formula Atom}

/-- The full leaf/discharge profile, including already discharged leaves. -/
def Tree.profile {O : Set Label} {C : Formula Atom} (D : Tree lab O C) : LabelProfile Label :=
  match D with
  | .leaf i => ⟨{i}, ∅⟩
  | .conjI d e => d.profile.merge e.profile
  | .conjE₁ d => d.profile
  | .conjE₂ d => d.profile
  | .disjI₁ d => d.profile
  | .disjI₂ d => d.profile
  | .implE d e => d.profile.merge e.profile
  | .botE d => d.profile
  | .implI i d => d.profile.mark i
  | .disjE i j d e f => ((d.profile.merge e.profile).merge f.profile).mark i |>.mark j

/-- The textbook's freshness and branch-locality convention for discharge names.
A discharged name is used at most once in the whole tree; its leaves are restricted
to the designated premise subtree. Vacuous discharge is allowed. -/
def Tree.Legal {O : Set Label} {C : Formula Atom} (D : Tree lab O C) : Prop :=
  match D with
  | .leaf _ => True
  | .conjI d e => d.Legal ∧ e.Legal ∧ d.profile.compatible e.profile
  | .conjE₁ d => d.Legal
  | .conjE₂ d => d.Legal
  | .disjI₁ d => d.Legal
  | .disjI₂ d => d.Legal
  | .implE d e => d.Legal ∧ e.Legal ∧ d.profile.compatible e.profile
  | .botE d => d.Legal
  | .implI i d => d.Legal ∧ i ∉ d.profile.discharged
  | .disjE i j d e f =>
    d.Legal ∧ e.Legal ∧ f.Legal ∧
    d.profile.compatible e.profile ∧ d.profile.compatible f.profile ∧
    e.profile.compatible f.profile ∧ i ≠ j ∧
    i ∉ d.profile.discharged ∧ i ∉ e.profile.discharged ∧ i ∉ f.profile.discharged ∧
    j ∉ d.profile.discharged ∧ j ∉ e.profile.discharged ∧ j ∉ f.profile.discharged ∧
    i ∉ d.profile.leaves ∧ i ∉ f.profile.leaves ∧
    j ∉ d.profile.leaves ∧ j ∉ e.profile.leaves

/-- Every open label has true corresponding formula. -/
def AllTrue (valuation : Atom → Bool) (lab : Label → Formula Atom) (O : Set Label) : Prop :=
  ∀ i ∈ O, eval valuation (lab i) = true

private theorem truth_of_discharge {valuation : Atom → Bool} {O : Set Label} {i : Label}
    (h : AllTrue valuation lab (O \ {i})) (hi : eval valuation (lab i) = true) :
    AllTrue valuation lab O := by
  intro j hj
  by_cases hij : j = i
  · simpa [hij] using hi
  · exact h j ⟨hj, by simpa using hij⟩

/-- Soundness is in fact valid without the additional discharge-name hygiene:
the open-set indices suffice for the Boolean induction. The legal textbook
derivations form a subtype of these proof trees. -/
private theorem sound_all {O : Set Label} {C : Formula Atom} (D : Tree lab O C)
    (valuation : Atom → Bool) (h : AllTrue valuation lab O) : eval valuation C = true := by
  induction D with
  | leaf i => exact h i rfl
  | conjI d e ihd ihe =>
    change (_ && _) = true
    exact Bool.and_eq_true_iff.mpr ⟨ihd (fun i hi => h i (Or.inl hi)),
      ihe (fun i hi => h i (Or.inr hi))⟩
  | conjE₁ d ih =>
    exact (Bool.and_eq_true_iff.mp (ih h)).1
  | conjE₂ d ih =>
    exact (Bool.and_eq_true_iff.mp (ih h)).2
  | disjI₁ d ih =>
    change (_ || _) = true
    exact Bool.or_eq_true_iff.mpr (Or.inl (ih h))
  | disjI₂ d ih =>
    change (_ || _) = true
    exact Bool.or_eq_true_iff.mpr (Or.inr (ih h))
  | implE d e ihd ihe =>
    exact (eval_impl_true_iff _ _ _).mp (ihd (fun i hi => h i (Or.inl hi)))
      (ihe (fun i hi => h i (Or.inr hi)))
  | botE d ih =>
    have absurd := ih h
    change false = true at absurd
    contradiction
  | implI i d ih =>
    apply (eval_impl_true_iff _ _ _).mpr
    intro hi
    exact ih (truth_of_discharge h hi)
  | disjE i j d e f ihd ihe ihf =>
    have hm := ihd (fun k hk => h k (Or.inl (Or.inl hk)))
    change (_ || _) = true at hm
    rcases Bool.or_eq_true_iff.mp hm with hi | hj
    · exact ihe (truth_of_discharge (fun k hk => h k (Or.inl (Or.inr hk))) hi)
    · exact ihf (truth_of_discharge (fun k hk => h k (Or.inr hk)) hj)

/-- Math Workspace anchor: h-f63e423255952c0f
Every legal finite labelled derivation is sound under any Boolean valuation
making all of its open hypotheses true. -/
theorem derivation_sound {O : Set Label} {C : Formula Atom} (D : Tree lab O C)
    (_legal : D.Legal) (valuation : Atom → Bool) (h : AllTrue valuation lab O) :
    eval valuation C = true :=
  sound_all D valuation h

/-- A derivation from a permissive hypothesis set: not every permitted formula
must occur in the actual tree. Labels may be chosen freely. -/
def Derives (Label : Type v) (Γ : Set (Formula Atom)) (C : Formula Atom) : Prop :=
  ∃ (lab : Label → Formula Atom) (O : Set Label) (D : Tree lab O C),
    D.Legal ∧ ∀ i ∈ O, lab i ∈ Γ

/-- Semantic consequence for every Boolean assignment, including empty or
unsatisfiable premise sets. -/
def Entails (Γ : Set (Formula Atom)) (C : Formula Atom) : Prop :=
  ∀ valuation : Atom → Bool, (∀ A ∈ Γ, eval valuation A = true) → eval valuation C = true

/-- Math Workspace anchor: h-f63e423255952c0f
Syntactic derivability from a permitted hypothesis set implies semantic consequence. -/
theorem derives_entails {Γ : Set (Formula Atom)} {C : Formula Atom}
    (derives : Derives Label Γ C) : Entails Γ C := by
  obtain ⟨lab, O, D, hd, hs⟩ := derives
  intro valuation hv
  exact derivation_sound D hd valuation (fun i hi => hv _ (hs i hi))

end MathLibrary.Logic.NaturalDeduction
