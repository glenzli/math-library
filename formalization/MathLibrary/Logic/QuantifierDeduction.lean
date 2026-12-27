import Mathlib.ModelTheory.Semantics
import MathLibrary.Logic.NaturalDeduction

namespace MathLibrary.Logic.QuantifierDeduction

open FirstOrder
open FirstOrder.Language
open FirstOrder.Language.Structure
open MathLibrary.Logic.NaturalDeduction (LabelProfile)
open Set
universe u v w

/-- Named first-order syntax over an arbitrary signature, with actual finite
first-order terms from Mathlib. Negation is implication to falsity. -/
inductive Formula (L : Language.{u,v}) where
  | equal : L.Term ℕ → L.Term ℕ → Formula L
  | rel {n : ℕ} : L.Relations n → (Fin n → L.Term ℕ) → Formula L
  | bot : Formula L
  | conj : Formula L → Formula L → Formula L
  | disj : Formula L → Formula L → Formula L
  | impl : Formula L → Formula L → Formula L
  | all : ℕ → Formula L → Formula L
  | ex : ℕ → Formula L → Formula L

variable {L : Language.{u,v}}

/-- The set of free named variables. -/
def FV : Formula L → Finset ℕ
  | .equal t u => t.varFinset ∪ u.varFinset
  | .rel _ ts => Finset.univ.biUnion (fun i => (ts i).varFinset)
  | .bot => ∅
  | .conj A B | .disj A B | .impl A B => FV A ∪ FV B
  | .all x A | .ex x A => (FV A).erase x

/-- Direct first-order realization in a structure, with named assignments. -/
def Realize {M : Type*} [L.Structure M] (s : ℕ → M) : Formula L → Prop
  | .equal t u => t.realize s = u.realize s
  | .rel R ts => RelMap R fun i => (ts i).realize s
  | .bot => False
  | .conj A B => Realize s A ∧ Realize s B
  | .disj A B => Realize s A ∨ Realize s B
  | .impl A B => Realize s A → Realize s B
  | .all x A => ∀ a : M, Realize (Function.update s x a) A
  | .ex x A => ∃ a : M, Realize (Function.update s x a) A

/-- A term's value depends precisely on agreement on its occurring variables. -/
private theorem term_agree {M : Type*} [L.Structure M] (t : L.Term ℕ) (s r : ℕ → M)
    (h : ∀ z ∈ t.varFinset, s z = r z) : t.realize s = t.realize r := by
  induction t with
  | var z => exact h z (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.realize]
    congr 1
    funext i
    exact ih i (fun z hz => h z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hz⟩))

private theorem update_agree {M : Type*} (s r : ℕ → M) (z : ℕ) (a : M)
    (S : Finset ℕ) (h : ∀ x ∈ S.erase z, s x = r x) :
    ∀ x ∈ S, Function.update s z a x = Function.update r z a x := by
  intro x hx
  by_cases he : x = z
  · subst x; simp
  · simp [Function.update_of_ne he, h x (Finset.mem_erase.mpr ⟨he,hx⟩)]

/-- Math Workspace anchor: h-fab031c58a354e37
Realization agrees whenever assignments agree on the free names. -/
theorem realize_agree {M : Type*} [L.Structure M] (A : Formula L) (s r : ℕ → M)
    (h : ∀ z ∈ FV A, s z = r z) : Realize s A ↔ Realize r A := by
  induction A generalizing s r with
  | equal t u =>
    change (t.realize s = u.realize s) ↔ (t.realize r = u.realize r)
    rw [term_agree t s r (fun z hz => h z (Finset.mem_union.mpr (Or.inl hz))),
      term_agree u s r (fun z hz => h z (Finset.mem_union.mpr (Or.inr hz)))]
  | rel R ts =>
    change RelMap R (fun i => (ts i).realize s) ↔ RelMap R (fun i => (ts i).realize r)
    have he : (fun i => (ts i).realize s) = (fun i => (ts i).realize r) := by
      funext i
      exact term_agree _ _ _ (fun z hz => h z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩))
    rw [he]
  | bot => rfl
  | conj A B ihA ihB =>
    exact and_congr (ihA s r (fun z hz => h z (Finset.mem_union.mpr (Or.inl hz))))
      (ihB s r (fun z hz => h z (Finset.mem_union.mpr (Or.inr hz))))
  | disj A B ihA ihB =>
    exact or_congr (ihA s r (fun z hz => h z (Finset.mem_union.mpr (Or.inl hz))))
      (ihB s r (fun z hz => h z (Finset.mem_union.mpr (Or.inr hz))))
  | impl A B ihA ihB =>
    exact imp_congr (ihA s r (fun z hz => h z (Finset.mem_union.mpr (Or.inl hz))))
      (ihB s r (fun z hz => h z (Finset.mem_union.mpr (Or.inr hz))))
  | all z A ih =>
    change (∀ a, Realize (Function.update s z a) A) ↔ (∀ a, Realize (Function.update r z a) A)
    exact forall_congr' fun a => ih _ _ (update_agree s r z a (FV A) h)
  | ex z A ih =>
    change (∃ a, Realize (Function.update s z a) A) ↔ (∃ a, Realize (Function.update r z a) A)
    exact exists_congr fun a => ih _ _ (update_agree s r z a (FV A) h)

/-- A term is admissible at all free occurrences of x exactly if no bound name
along a substitution path would capture a variable in that term. -/
def FreeFor (x : ℕ) (t : L.Term ℕ) : Formula L → Prop
  | .equal _ _ | .rel _ _ | .bot => True
  | .conj A B | .disj A B | .impl A B => FreeFor x t A ∧ FreeFor x t B
  | .all z A | .ex z A => z = x ∨ x ∉ FV A ∨ (z ∉ t.varFinset ∧ FreeFor x t A)

private def tsubst (x : ℕ) (t u : L.Term ℕ) : L.Term ℕ :=
  u.subst (fun z => if z = x then t else .var z)

/-- Replace just the free occurrences of x; FreeFor is the condition for
admissibility, not a semantic equality hypothesis. -/
def subst (x : ℕ) (t : L.Term ℕ) : Formula L → Formula L
  | .equal u v => .equal (tsubst x t u) (tsubst x t v)
  | .rel R us => .rel R fun i => tsubst x t (us i)
  | .bot => .bot
  | .conj A B => .conj (subst x t A) (subst x t B)
  | .disj A B => .disj (subst x t A) (subst x t B)
  | .impl A B => .impl (subst x t A) (subst x t B)
  | .all z A => .all z (if z = x then A else subst x t A)
  | .ex z A => .ex z (if z = x then A else subst x t A)

private theorem tsubst_not_mem (x : ℕ) (t u : L.Term ℕ) (h : x ∉ u.varFinset) :
    tsubst x t u = u := by
  induction u with
  | var z =>
    have he : z ≠ x := fun e => h (by simp [Term.varFinset, e])
    simp [tsubst, Term.subst, he]
  | func f ts ih =>
    change Term.func f (fun i => tsubst x t (ts i)) = Term.func f ts
    congr 1
    funext i
    exact ih i (fun hx => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,hx⟩))

/-- The definition leaves a formula syntactically unchanged when the target
name has no free occurrence, exactly as in the textbook. -/
private theorem subst_no_free (x : ℕ) (t : L.Term ℕ) (A : Formula L) (h : x ∉ FV A) :
    subst x t A = A := by
  induction A with
  | equal u v =>
    simp only [subst]
    rw [tsubst_not_mem x t u (fun hx => h (Finset.mem_union.mpr (Or.inl hx))),
      tsubst_not_mem x t v (fun hx => h (Finset.mem_union.mpr (Or.inr hx)))]
  | rel R us =>
    simp only [subst]
    congr 1
    funext i
    exact tsubst_not_mem x t (us i) (fun hx => h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩))
  | bot => rfl
  | conj A B ihA ihB =>
    simp only [subst]
    rw [ihA (fun hx => h (Finset.mem_union.mpr (Or.inl hx))),
      ihB (fun hx => h (Finset.mem_union.mpr (Or.inr hx)))]
  | disj A B ihA ihB =>
    simp only [subst]
    rw [ihA (fun hx => h (Finset.mem_union.mpr (Or.inl hx))),
      ihB (fun hx => h (Finset.mem_union.mpr (Or.inr hx)))]
  | impl A B ihA ihB =>
    simp only [subst]
    rw [ihA (fun hx => h (Finset.mem_union.mpr (Or.inl hx))),
      ihB (fun hx => h (Finset.mem_union.mpr (Or.inr hx)))]
  | all z A ih =>
    by_cases he : z = x
    · simp [subst,he]
    · simp only [subst,if_neg he]
      rw [ih (fun hx => h (Finset.mem_erase.mpr ⟨Ne.symm he,hx⟩))]
  | ex z A ih =>
    by_cases he : z = x
    · simp [subst,he]
    · simp only [subst,if_neg he]
      rw [ih (fun hx => h (Finset.mem_erase.mpr ⟨Ne.symm he,hx⟩))]

private theorem realize_tsubst {M : Type*} [L.Structure M] (x : ℕ) (t u : L.Term ℕ) (s : ℕ → M) :
    (tsubst x t u).realize s = u.realize (Function.update s x (t.realize s)) := by
  rw [tsubst, Term.realize_subst]
  congr 1
  funext z
  by_cases h : z = x
  · subst z; simp
  · simp [h]

private theorem realize_update_of_not_free {M : Type*} [L.Structure M]
    (A : Formula L) (s : ℕ → M) (x : ℕ) (a : M) (h : x ∉ FV A) :
    Realize (Function.update s x a) A ↔ Realize s A :=
  realize_agree A _ _ fun z hz => Function.update_of_ne (show z ≠ x from fun he => h (he ▸ hz)) _ _

private theorem term_update_of_not_mem {M : Type*} [L.Structure M]
    (t : L.Term ℕ) (s : ℕ → M) (z : ℕ) (a : M) (h : z ∉ t.varFinset) :
    t.realize (Function.update s z a) = t.realize s :=
  term_agree t _ _ fun x hx => Function.update_of_ne (show x ≠ z from fun he => h (he ▸ hx)) _ _

private theorem swap_updates {M : Type*} [L.Structure M] (A : Formula L) (s : ℕ → M)
    (x z : ℕ) (a : M) (t : L.Term ℕ) (hne : z ≠ x)
    (hf : x ∉ FV A ∨ z ∉ t.varFinset) :
    Realize (Function.update (Function.update s z a) x (t.realize (Function.update s z a))) A ↔
      Realize (Function.update (Function.update s x (t.realize s)) z a) A := by
  rcases hf with hx | hz
  · rw [Function.update_comm hne.symm]
    exact (realize_update_of_not_free A _ x _ hx).trans
      (realize_update_of_not_free A _ x _ hx).symm
  · rw [term_update_of_not_mem t s z a hz, Function.update_comm hne]

private theorem realize_subst {M : Type*} [L.Structure M] (A : Formula L) (s : ℕ → M)
    (x : ℕ) (t : L.Term ℕ) (hf : FreeFor x t A) :
    Realize s (subst x t A) ↔ Realize (Function.update s x (t.realize s)) A := by
  induction A generalizing s with
  | equal u v =>
    change (tsubst x t u).realize s = (tsubst x t v).realize s ↔ _
    rw [realize_tsubst, realize_tsubst]
    rfl
  | rel R us =>
    change RelMap R (fun i => (tsubst x t (us i)).realize s) ↔ _
    have he : (fun i => (tsubst x t (us i)).realize s) =
        (fun i => (us i).realize (Function.update s x (t.realize s))) := by
      funext i
      exact realize_tsubst x t _ s
    rw [he]
    rfl
  | bot => rfl
  | conj A B ihA ihB => exact and_congr (ihA s hf.1) (ihB s hf.2)
  | disj A B ihA ihB => exact or_congr (ihA s hf.1) (ihB s hf.2)
  | impl A B ihA ihB => exact imp_congr (ihA s hf.1) (ihB s hf.2)
  | all z A ih =>
    change (∀ a, Realize (Function.update s z a) (if z = x then A else subst x t A)) ↔
      (∀ a, Realize (Function.update (Function.update s x (t.realize s)) z a) A)
    by_cases he : z = x
    · subst z; simp [Function.update_idem]
    · simp only [if_neg he]
      rcases hf with h | hnf | ⟨ht, hf⟩
      · exact False.elim (he h)
      · rw [subst_no_free x t A hnf]
        exact forall_congr' fun a =>
          (realize_update_of_not_free A _ x _ hnf).symm.trans
            (swap_updates A s x z a t he (Or.inl hnf))
      · exact forall_congr' fun a => (ih _ hf).trans (swap_updates A s x z a t he (Or.inr ht))
  | ex z A ih =>
    change (∃ a, Realize (Function.update s z a) (if z = x then A else subst x t A)) ↔
      (∃ a, Realize (Function.update (Function.update s x (t.realize s)) z a) A)
    by_cases he : z = x
    · subst z; simp [Function.update_idem]
    · simp only [if_neg he]
      rcases hf with h | hnf | ⟨ht, hf⟩
      · exact False.elim (he h)
      · rw [subst_no_free x t A hnf]
        exact exists_congr fun a =>
          (realize_update_of_not_free A _ x _ hnf).symm.trans
            (swap_updates A s x z a t he (Or.inl hnf))
      · exact exists_congr fun a => (ih _ hf).trans (swap_updates A s x z a t he (Or.inr ht))


variable {Label : Type w}

/-- Actual open- and discharged-label indices for the textbook's propositional
rules extended by its four first-order quantifier rules. The global assignment
lab ensures labels always denote the very same formula. -/
inductive Tree (lab : Label → Formula L) : Set Label → Formula L → Type (max u v w) where
  | leaf (i : Label) : Tree lab {i} (lab i)
  | conjI {O P : Set Label} {A B : Formula L} :
      Tree lab O A → Tree lab P B → Tree lab (O ∪ P) (.conj A B)
  | conjE₁ {O : Set Label} {A B : Formula L} : Tree lab O (.conj A B) → Tree lab O A
  | conjE₂ {O : Set Label} {A B : Formula L} : Tree lab O (.conj A B) → Tree lab O B
  | disjI₁ {O : Set Label} {A B : Formula L} : Tree lab O A → Tree lab O (.disj A B)
  | disjI₂ {O : Set Label} {A B : Formula L} : Tree lab O B → Tree lab O (.disj A B)
  | implE {O P : Set Label} {A B : Formula L} :
      Tree lab O (.impl A B) → Tree lab P A → Tree lab (O ∪ P) B
  | botE {O : Set Label} {C : Formula L} : Tree lab O .bot → Tree lab O C
  | implI {O : Set Label} {B : Formula L} (i : Label) :
      Tree lab O B → Tree lab (O \ {i}) (.impl (lab i) B)
  | disjE {O P Q : Set Label} {C : Formula L} (i j : Label) :
      Tree lab O (.disj (lab i) (lab j)) → Tree lab P C → Tree lab Q C →
      Tree lab (O ∪ (P \ {i}) ∪ (Q \ {j})) C
  | allE {O : Set Label} {A : Formula L} {x : ℕ} (t : L.Term ℕ) (safe : FreeFor x t A) :
      Tree lab O (.all x A) → Tree lab O (subst x t A)
  | exI {O : Set Label} {A : Formula L} {x : ℕ} (t : L.Term ℕ) (safe : FreeFor x t A) :
      Tree lab O (subst x t A) → Tree lab O (.ex x A)
  | allI {O : Set Label} {A : Formula L} (x : ℕ)
      (fresh : ∀ i ∈ O, x ∉ FV (lab i)) : Tree lab O A → Tree lab O (.all x A)
  | exE {O P : Set Label} {A C : Formula L} {x y : ℕ} (i : Label)
      (distinct : x ≠ y) (safe : FreeFor x (.var y) A) (witness : lab i = subst x (.var y) A)
      (freshMain : y ∉ FV (.ex x A)) (freshSide : ∀ j ∈ P \ {i}, y ∉ FV (lab j))
      (freshResult : y ∉ FV C) :
      Tree lab O (.ex x A) → Tree lab P C → Tree lab (O ∪ (P \ {i})) C

variable {lab : Label → Formula L}

/-- The profile uses the already established leaf and discharge-set structure
from the propositional proof system. Quantifier discharge behaves exactly as
in the labelled branch from the textbook. -/
def Tree.profile {O : Set Label} {C : Formula L} (D : Tree lab O C) : LabelProfile Label :=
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
  | .allE _ _ d => d.profile
  | .exI _ _ d => d.profile
  | .allI _ _ d => d.profile
  | .exE i _ _ _ _ _ _ d e => (d.profile.merge e.profile).mark i

/-- Discharge-name hygiene: each discharged label occurs as a discharge mark
at most once and its leaves lie in the designated subtree, allowing vacuous
discharge. The quantifier eigenvariable conditions are in Tree itself. -/
def Tree.Legal {O : Set Label} {C : Formula L} (D : Tree lab O C) : Prop :=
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
  | .disjE i j d e f => d.Legal ∧ e.Legal ∧ f.Legal ∧
      d.profile.compatible e.profile ∧ d.profile.compatible f.profile ∧
      e.profile.compatible f.profile ∧ i ≠ j ∧
      i ∉ d.profile.discharged ∧ i ∉ e.profile.discharged ∧ i ∉ f.profile.discharged ∧
      j ∉ d.profile.discharged ∧ j ∉ e.profile.discharged ∧ j ∉ f.profile.discharged ∧
      i ∉ d.profile.leaves ∧ i ∉ f.profile.leaves ∧
      j ∉ d.profile.leaves ∧ j ∉ e.profile.leaves
  | .allE _ _ d => d.Legal
  | .exI _ _ d => d.Legal
  | .allI _ _ d => d.Legal
  | .exE i _ _ _ _ _ _ d e => d.Legal ∧ e.Legal ∧ d.profile.compatible e.profile ∧
      i ∉ d.profile.discharged ∧ i ∉ e.profile.discharged ∧ i ∉ d.profile.leaves

/-- Truth of all currently open labelled premises under a real assignment. -/
def AllTrue {M : Type*} [L.Structure M] (s : ℕ → M) (lab : Label → Formula L) (O : Set Label) : Prop :=
  ∀ i ∈ O, Realize s (lab i)

private theorem truth_of_discharge {M : Type*} [L.Structure M] {s : ℕ → M} {O : Set Label} {i : Label}
    (h : AllTrue s lab (O \ {i})) (hi : Realize s (lab i)) : AllTrue s lab O := by
  intro j hj
  by_cases he : j = i
  · simpa [he] using hi
  · exact h j ⟨hj, by simpa using he⟩

private theorem true_update {M : Type*} [L.Structure M] {s : ℕ → M} {O : Set Label}
    (h : AllTrue s lab O) (x : ℕ) (a : M) (hf : ∀ i ∈ O, x ∉ FV (lab i)) :
    AllTrue (Function.update s x a) lab O :=
  fun i hi => (realize_update_of_not_free (lab i) s x a (hf i hi)).mpr (h i hi)

private theorem sound_all {M : Type*} [L.Structure M] {O : Set Label} {C : Formula L}
    (D : Tree lab O C) (s : ℕ → M) (h : AllTrue s lab O) : Realize s C := by
  induction D generalizing s with
  | leaf i => exact h i rfl
  | conjI d e ihd ihe => exact ⟨ihd s (fun i hi => h i (Or.inl hi)), ihe s (fun i hi => h i (Or.inr hi))⟩
  | conjE₁ d ih => exact (ih s h).1
  | conjE₂ d ih => exact (ih s h).2
  | disjI₁ d ih => exact Or.inl (ih s h)
  | disjI₂ d ih => exact Or.inr (ih s h)
  | implE d e ihd ihe => exact (ihd s (fun i hi => h i (Or.inl hi))) (ihe s (fun i hi => h i (Or.inr hi)))
  | botE d ih => exact False.elim (ih s h)
  | implI i d ih => exact fun hi => ih s (truth_of_discharge h hi)
  | disjE i j d e f ihd ihe ihf =>
    rcases ihd s (fun k hk => h k (Or.inl (Or.inl hk))) with hi | hj
    · exact ihe s (truth_of_discharge (fun k hk => h k (Or.inl (Or.inr hk))) hi)
    · exact ihf s (truth_of_discharge (fun k hk => h k (Or.inr hk)) hj)
  | @allE O A x t safe d ih =>
    exact (realize_subst A s x t safe).mpr (ih s h (t.realize s))
  | @exI O A x t safe d ih => exact ⟨t.realize s, (realize_subst A s x t safe).mp (ih s h)⟩
  | allI x fresh d ih => exact fun a => ih _ (true_update h x a fresh)
  | @exE O P A C x y i distinct safe witness freshMain freshSide freshResult d e ihd ihe =>
    obtain ⟨a, ha⟩ := ihd s (fun j hj => h j (Or.inl hj))
    let s' : ℕ → M := Function.update s y a
    have hf : y ∉ FV A := by
      intro hy
      exact freshMain (Finset.mem_erase.mpr ⟨distinct.symm,hy⟩)
    have ha' : Realize (Function.update s' x a) A := by
      have hh := (realize_update_of_not_free A (Function.update s x a) y a hf).mpr ha
      rw [Function.update_comm distinct] at hh
      exact hh
    have hi : Realize s' (lab i) := by
      rw [witness]
      apply (realize_subst A s' x (.var y) safe).mpr
      simpa [s',Term.realize_var] using ha'
    have hs' : AllTrue s' lab (P \ {i}) := true_update (fun j hj => h j (Or.inr hj)) y a freshSide
    exact (realize_update_of_not_free C s y a freshResult).mp (ihe s' (truth_of_discharge hs' hi))

/-- Math Workspace anchor: h-1bcce5c0b6710364
Every legal finite first-order natural deduction proof with exactly the
textbook's four quantifier rules preserves truth under an assignment. -/
theorem deduction_sound {M : Type*} [Nonempty M] [L.Structure M]
    {O : Set Label} {C : Formula L} (D : Tree lab O C) (_legal : D.Legal)
    (Γ : Set (Formula L)) (hΓ : ∀ i ∈ O, lab i ∈ Γ) (s : ℕ → M)
    (h : ∀ A ∈ Γ, Realize s A) : Realize s C :=
  sound_all D s (fun i hi => h (lab i) (hΓ i hi))

end MathLibrary.Logic.QuantifierDeduction
