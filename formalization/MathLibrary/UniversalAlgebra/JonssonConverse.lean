import MathLibrary.UniversalAlgebra.JonssonNearUnanimity
import Mathlib.Data.Quot

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v w

variable {L : Language.{u,v}}

/-- Math Workspace anchor: h-b4027cc187e46f9a EquationalTheory. -/
def EquationalTheory (L : Language.{u,v}) :=
  (n : ℕ) → Set (L.Term (Fin n) × L.Term (Fin n))

/-- Math Workspace anchor: h-b4027cc187e46f9a SatisfiesEquations. -/
def SatisfiesEquations (E : EquationalTheory L) (A : Type w) [L.Structure A] : Prop :=
  ∀ n (s t : L.Term (Fin n)), (s,t) ∈ E n → ∀ x : Fin n → A,
    s.realize x = t.realize x

/-- Math Workspace anchor: h-b4027cc187e46f9a SemanticTermEq. -/
def SemanticTermEq (E : EquationalTheory L) (s t : L.Term (Fin 3)) : Prop :=
  ∀ (A : Type u) [L.Structure A], SatisfiesEquations E A → ∀ x : Fin 3 → A,
    s.realize x = t.realize x

/-- Math Workspace anchor: h-b4027cc187e46f9a semantic_term_eq_iff_nonempty. -/
theorem semantic_term_eq_iff_nonempty {E : EquationalTheory L} {s t : L.Term (Fin 3)} :
    SemanticTermEq E s t ↔
      ∀ (A : Type u) [L.Structure A], Nonempty A → SatisfiesEquations E A →
        ∀ x : Fin 3 → A, s.realize x = t.realize x := by
  constructor
  · intro h A _ _ hm x
    exact h A hm x
  · intro h A _ hm x
    exact h A ⟨x 0⟩ hm x

/-- Math Workspace anchor: h-b4027cc187e46f9a freeTermSetoid. -/
def freeTermSetoid (E : EquationalTheory L) : Setoid (L.Term (Fin 3)) where
  r := SemanticTermEq E
  iseqv := ⟨fun _ _ _ _ _ => rfl,
    fun h A _ hm x => (h A hm x).symm,
    fun h₁ h₂ A _ hm x => (h₁ A hm x).trans (h₂ A hm x)⟩

/-- Math Workspace anchor: h-b4027cc187e46f9a EquationalFreeThree. -/
abbrev EquationalFreeThree (E : EquationalTheory L) : Type u :=
  Quotient (freeTermSetoid E)

/-- Math Workspace anchor: h-b4027cc187e46f9a freeTermClass. -/
def freeTermClass (E : EquationalTheory L) (t : L.Term (Fin 3)) : EquationalFreeThree E :=
  Quotient.mk _ t

/-- Math Workspace anchor: h-b4027cc187e46f9a free_term_class_eq. -/
theorem free_term_class_eq {E : EquationalTheory L} {s t : L.Term (Fin 3)} :
    freeTermClass E s = freeTermClass E t ↔ SemanticTermEq E s t :=
  ⟨fun h => @Quotient.exact _ (freeTermSetoid E) s t h,
    fun h => @Quotient.sound _ (freeTermSetoid E) s t h⟩

/-- Math Workspace anchor: h-b4027cc187e46f9a equationalFreeStructure. -/
@[reducible] noncomputable def equationalFreeStructure (E : EquationalTheory L) :
    L.Structure (EquationalFreeThree E) where
  funMap f x := freeTermClass E (Language.func f (fun i => (x i).out))
  RelMap _ _ := False

attribute [local instance] equationalFreeStructure

/-- Math Workspace anchor: h-b4027cc187e46f9a free_realize_substitution. -/
theorem free_realize_substitution {I : Type*} (E : EquationalTheory L) (t : L.Term I)
    (x : I → L.Term (Fin 3)) :
    t.realize (fun i => freeTermClass E (x i)) = freeTermClass E (t.subst x) := by
  induction t with
  | var i => rfl
  | @func n f ts ih =>
    change freeTermClass E (Language.func f
      (fun i => ((ts i).realize (fun j => freeTermClass E (x j))).out)) =
      freeTermClass E (Language.func f (fun i => (ts i).subst x))
    apply free_term_class_eq.2
    intro A _ hm v
    simp only [Language.Term.realize_func]
    congr 1
    funext i
    have h : freeTermClass E (((ts i).realize (fun j => freeTermClass E (x j))).out) =
        freeTermClass E ((ts i).subst x) := (Quotient.out_eq _).trans (ih i)
    exact (free_term_class_eq.1 h) A hm v

/-- Math Workspace anchor: h-b4027cc187e46f9a free_realize_representatives. -/
theorem free_realize_representatives {I : Type*} (E : EquationalTheory L) (t : L.Term I)
    (x : I → EquationalFreeThree E) :
    t.realize x = freeTermClass E (t.subst (fun i => (x i).out)) := by
  have h := free_realize_substitution E t (fun i => (x i).out)
  have hx : (fun i => freeTermClass E (x i).out) = x := funext fun _ => Quotient.out_eq _
  rwa [hx] at h

/-- Math Workspace anchor: h-b4027cc187e46f9a equational_free_satisfies. -/
theorem equational_free_satisfies (E : EquationalTheory L) :
    SatisfiesEquations E (EquationalFreeThree E) := by
  intro n s t h x
  rw [free_realize_representatives E s x, free_realize_representatives E t x]
  apply free_term_class_eq.2
  intro A _ hm v
  simp only [Language.Term.realize_subst]
  exact hm n s t h _

/-- Math Workspace anchor: h-b4027cc187e46f9a freeGenerator. -/
def freeGenerator (E : EquationalTheory L) (i : Fin 3) : EquationalFreeThree E :=
  freeTermClass E (Language.Term.var i)

variable {A : Type u} [L.Structure A]

/-- Math Workspace anchor: h-b4027cc187e46f9a freeEvaluation. -/
def freeEvaluation (E : EquationalTheory L) (hm : SatisfiesEquations E A)
    (x : Fin 3 → A) : EquationalFreeThree E → A :=
  Quotient.lift (fun t => t.realize x) (fun _ _ h => h A hm x)

/-- Math Workspace anchor: h-b4027cc187e46f9a free_evaluation_term. -/
theorem free_evaluation_term (E : EquationalTheory L) (hm : SatisfiesEquations E A)
    (x : Fin 3 → A) (t : L.Term (Fin 3)) :
    freeEvaluation E hm x (freeTermClass E t) = t.realize x := rfl

/-- Math Workspace anchor: h-b4027cc187e46f9a free_evaluation_generator. -/
theorem free_evaluation_generator (E : EquationalTheory L) (hm : SatisfiesEquations E A)
    (x : Fin 3 → A) (i : Fin 3) :
    freeEvaluation E hm x (freeGenerator E i) = x i := rfl

/-- Math Workspace anchor: h-b4027cc187e46f9a free_evaluation_preserves. -/
theorem free_evaluation_preserves (E : EquationalTheory L) (hm : SatisfiesEquations E A)
    (x : Fin 3 → A) {n : ℕ} (f : L.Functions n) (q : Fin n → EquationalFreeThree E) :
    freeEvaluation E hm x (Language.Structure.funMap f q) =
      Language.Structure.funMap f (fun i => freeEvaluation E hm x (q i)) := by
  change (Language.func f (fun i => (q i).out)).realize x = _
  rw [Language.Term.realize_func]
  congr 1
  funext i
  have h := congrArg (freeEvaluation E hm x) (Quotient.out_eq (q i))
  exact h

/-- Math Workspace anchor: h-b4027cc187e46f9a free_evaluation_kernel_congruence. -/
theorem free_evaluation_kernel_congruence (E : EquationalTheory L) (hm : SatisfiesEquations E A)
    (x : Fin 3 → A) : IsLanguageCongruence L (Setoid.ker (freeEvaluation E hm x)) := by
  refine ⟨(Setoid.ker (freeEvaluation E hm x)).iseqv, ?_⟩
  rintro n g ⟨f,rfl⟩ q r h
  change freeEvaluation E hm x (Language.Structure.funMap f q) =
    freeEvaluation E hm x (Language.Structure.funMap f r)
  rw [free_evaluation_preserves E hm x, free_evaluation_preserves E hm x]
  congr 1
  exact funext h

/-- Math Workspace anchor: h-b4027cc187e46f9a free_generator_realize. -/
theorem free_generator_realize (E : EquationalTheory L) (t : L.Term (Fin 3)) :
    t.realize (freeGenerator E) = freeTermClass E t := by
  induction t with
  | var j => rfl
  | @func n f ts ih =>
    change freeTermClass E (Language.func f (fun i => ((ts i).realize (freeGenerator E)).out)) =
      freeTermClass E (Language.func f ts)
    apply free_term_class_eq.2
    intro B _ hm x
    simp only [Language.Term.realize_func]
    congr 1
    funext i
    have h : freeTermClass E ((ts i).realize (freeGenerator E)).out = freeTermClass E (ts i) :=
      (Quotient.out_eq _).trans (ih i)
    exact (free_term_class_eq.1 h) B hm x

/-- Math Workspace anchor: h-b4027cc187e46f9a free_evaluation_unique. -/
theorem free_evaluation_unique (E : EquationalTheory L) (hm : SatisfiesEquations E A)
    (x : Fin 3 → A) (f : EquationalFreeThree E → A)
    (hf : ∀ n (g : L.Functions n) q,
      f (Language.Structure.funMap g q) = Language.Structure.funMap g (fun i => f (q i)))
    (hx : ∀ i, f (freeGenerator E i) = x i) :
    f = freeEvaluation E hm x := by
  funext q
  refine Quotient.inductionOn q ?_
  intro t
  change f (freeTermClass E t) = t.realize x
  rw [← free_generator_realize]
  induction t with
  | var j => exact hx j
  | @func n g ts ih =>
    rw [Language.Term.realize_func,Language.Term.realize_func,hf]
    congr 1
    exact funext ih

section CongruenceGeneration

variable {B : Type w} [L.Structure B]

/-- Math Workspace anchor: h-b4027cc187e46f9a principalLanguageCongruence. -/
def principalLanguageCongruence (L : Language.{u,v}) {B : Type w} [L.Structure B] (a b : B) : Setoid B where
  r := PolynomialChain (interpretedFinitaryOperations L B) (fun x y => x=a ∧ y=b)
  iseqv := (polynomial_chain_is_congruence _ _).equivalence

/-- Math Workspace anchor: h-b4027cc187e46f9a principal_language_congruence_compatible. -/
theorem principal_language_congruence_compatible (a b : B) :
    IsLanguageCongruence L (principalLanguageCongruence L a b) :=
  polynomial_chain_is_congruence _ _

/-- Math Workspace anchor: h-b4027cc187e46f9a principal_language_congruence_contains. -/
theorem principal_language_congruence_contains (a b : B) :
    principalLanguageCongruence L a b a b :=
  polynomial_chain_contains _ _ a b ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-b4027cc187e46f9a principal_language_congruence_least. -/
theorem principal_language_congruence_least {a b : B} {r : Setoid B}
    (hr : IsLanguageCongruence L r) (hab : r a b) :
    principalLanguageCongruence L a b ≤ r := by
  intro x y h
  change PolynomialChain (interpretedFinitaryOperations L B) (fun x y => x=a ∧ y=b) x y at h
  exact polynomial_chain_least hr (by
    rintro _ _ ⟨rfl,rfl⟩
    exact hab) h

end CongruenceGeneration

section AlternatingPaths

variable {B : Type w}

/-- Math Workspace anchor: h-b4027cc187e46f9a AlternatingSteps. -/
def AlternatingSteps {N : ℕ} (r s : Setoid B) (p : Fin (N+1) → B) : Prop :=
  ∀ i : Fin N, if i.val % 2 = 0 then r (p i.castSucc) (p i.succ) else s (p i.castSucc) (p i.succ)

/-- Math Workspace anchor: h-b4027cc187e46f9a alternating_steps_append. -/
theorem alternating_steps_append {N : ℕ} {r s : Setoid B} {p : Fin (N+1) → B}
    (hp : AlternatingSteps r s p) (b : B)
    (h : if N % 2 = 0 then r (p (Fin.last N)) b else s (p (Fin.last N)) b) :
    AlternatingSteps r s (Fin.snoc p b) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simpa only [Fin.val_last,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using h
  | cast i =>
    have heq : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [heq]
    simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hp i

/-- Math Workspace anchor: h-b4027cc187e46f9a setoid_sup_alternating_path. -/
theorem setoid_sup_alternating_path (r s : Setoid B) {a b : B} (h : (r ⊔ s) a b) :
    ∃ N : ℕ, N % 2 = 0 ∧ ∃ p : Fin (N+1) → B,
      p 0 = a ∧ p (Fin.last N) = b ∧ AlternatingSteps r s p := by
  rw [Setoid.sup_eq_eqvGen] at h
  change Relation.EqvGen (fun x y => r x y ∨ s x y) a b at h
  have hpath : Relation.ReflTransGen (fun x y => r x y ∨ s x y) a b := by
    induction h with
    | rel x y h => exact .single h
    | refl x => exact .refl
    | symm x y _ ih =>
      exact Relation.ReflTransGen.symmetric
        (fun _ _ h => h.elim (fun hr => Or.inl (r.symm' hr)) (fun hs => Or.inr (s.symm' hs))) ih
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  clear h
  induction hpath with
  | refl =>
    exact ⟨0,rfl,fun _ => a,rfl,rfl,fun i => Fin.elim0 i⟩
  | @tail x y _ hxy ih =>
    obtain ⟨N,hN,p,hfirst,hlast,hp⟩ := ih
    have hN' : (N+1)%2 ≠ 0 := by omega
    rcases hxy with hr | hs
    · let q : Fin (N+2) → B := Fin.snoc p y
      have hq : AlternatingSteps r s q := alternating_steps_append hp y (by simpa [hN,hlast] using hr)
      let q' : Fin (N+3) → B := Fin.snoc q y
      have hq' : AlternatingSteps r s q' := alternating_steps_append hq y (by
        simp only [hN', if_false,q,Fin.snoc_last]
        exact s.refl' y)
      refine ⟨N+2,by omega,q',?_,?_,hq'⟩
      · simpa [q',q,Fin.snoc_apply_zero] using hfirst
      · simp [q']
    · let q : Fin (N+2) → B := Fin.snoc p x
      have hq : AlternatingSteps r s q := alternating_steps_append hp x (by
        simp only [hN,if_true,hlast]
        exact r.refl' x)
      let q' : Fin (N+3) → B := Fin.snoc q y
      have hq' : AlternatingSteps r s q' := alternating_steps_append hq y (by
        simpa [hN',q] using hs)
      refine ⟨N+2,by omega,q',?_,?_,hq'⟩
      · simpa [q',q,Fin.snoc_apply_zero] using hfirst
      · simp [q']

/-- Math Workspace anchor: h-b4027cc187e46f9a alternating_path_stays_in_left_class. -/
theorem alternating_path_stays_in_left_class {N : ℕ} {α β γ : Setoid B}
    {p : Fin (N+1) → B} (hp : AlternatingSteps (α ⊓ β) (α ⊓ γ) p) :
    ∀ i : Fin (N+1), α (p 0) (p i) := by
  have hall : ∀ n (h : n ≤ N), α (p 0) (p ⟨n,by omega⟩) := by
    intro n
    induction n with
    | zero => intro h; exact α.refl' _
    | succ n ih =>
      intro hn
      let i : Fin N := ⟨n,by omega⟩
      have hh : α (p i.castSucc) (p i.succ) := by
        have h := hp i
        unfold AlternatingSteps at hp
        by_cases he : i.val % 2 = 0
        · rw [if_pos he] at h
          exact h.1
        · rw [if_neg he] at h
          exact h.1
      exact α.trans' (ih (by omega)) hh
  intro i
  exact hall i.val (Nat.le_of_lt_succ i.isLt)

end AlternatingPaths

/-- Math Workspace anchor: h-b4027cc187e46f9a EquationalCongruenceDistributive. -/
def EquationalCongruenceDistributive (E : EquationalTheory L) : Prop :=
  ∀ (A : Type u) [L.Structure A], Nonempty A → SatisfiesEquations E A →
    ∀ α β γ : Setoid A, IsLanguageCongruence L α → IsLanguageCongruence L β →
      IsLanguageCongruence L γ → α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ)

/-- Math Workspace anchor: h-b4027cc187e46f9a EquationalJonssonTerms. -/
def EquationalJonssonTerms (E : EquationalTheory L) : Prop :=
  ∃ N : ℕ, ∃ t : Fin (N+1) → L.Term (Fin 3),
    ∀ (A : Type u) [L.Structure A], Nonempty A → SatisfiesEquations E A →
      JonssonIdentities (A := A) t

/-- Math Workspace anchor: h-b4027cc187e46f9a equational_congruence_distributive_from_jonsson. -/
theorem equational_congruence_distributive_from_jonsson {E : EquationalTheory L}
    (h : EquationalJonssonTerms E) : EquationalCongruenceDistributive E := by
  obtain ⟨N,t,ht⟩ := h
  intro A _ hA hm α β γ hα hβ hγ
  exact jonsson_distributive_congruences t (ht A hA hm) α β γ hα hβ hγ

/-- Math Workspace anchor: h-b4027cc187e46f9a equational_jonsson_terms_from_distributivity. -/
theorem equational_jonsson_terms_from_distributivity {E : EquationalTheory L}
    (hd : EquationalCongruenceDistributive E) : EquationalJonssonTerms E := by
  classical
  let F := EquationalFreeThree E
  let X : F := freeGenerator E 0
  let Y : F := freeGenerator E 1
  let Z : F := freeGenerator E 2
  let α := principalLanguageCongruence L X Z
  let β := principalLanguageCongruence L X Y
  let γ := principalLanguageCongruence L Y Z
  have hXZ : α X Z := principal_language_congruence_contains X Z
  have hXY : β X Y := principal_language_congruence_contains X Y
  have hYZ : γ Y Z := principal_language_congruence_contains Y Z
  have hjoin : (β ⊔ γ) X Z := (β ⊔ γ).trans'
    ((show β ≤ β ⊔ γ from le_sup_left) hXY)
    ((show γ ≤ β ⊔ γ from le_sup_right) hYZ)
  have heq := hd F ⟨X⟩ (equational_free_satisfies E) α β γ
    (principal_language_congruence_compatible X Z) (principal_language_congruence_compatible X Y)
    (principal_language_congruence_compatible Y Z)
  have hpath : ((α ⊓ β) ⊔ (α ⊓ γ)) X Z := by
    rw [← heq]
    exact ⟨hXZ,hjoin⟩
  obtain ⟨N,_,p,hfirst,hlast,hp⟩ :=
    setoid_sup_alternating_path (α ⊓ β) (α ⊓ γ) hpath
  let t : Fin (N+1) → L.Term (Fin 3) := fun i =>
    if i = 0 then Language.Term.var 0 else
    if i = Fin.last N then Language.Term.var 2 else (p i).out
  have hclass : ∀ i, freeTermClass E (t i) = p i := by
    intro i
    dsimp [t]
    by_cases h0 : i = 0
    · rw [if_pos h0,h0,hfirst]
      rfl
    · rw [if_neg h0]
      by_cases hN : i = Fin.last N
      · rw [if_pos hN,hN,hlast]
        rfl
      · rw [if_neg hN]
        exact Quotient.out_eq _
  refine ⟨N,t,?_⟩
  intro A _ _ hm
  have ht (i : Fin (N+1)) (v : Fin 3 → A) :
      (t i).realize v = freeEvaluation E hm v (p i) :=
    (free_evaluation_term E hm v (t i)).symm.trans (congrArg (freeEvaluation E hm v) (hclass i))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y z
    rw [ht,hfirst]
    rfl
  · intro x y z
    rw [ht,hlast]
    rfl
  · intro i x y
    let f := freeEvaluation E hm ![x,y,x]
    have hker : α ≤ Setoid.ker f := principal_language_congruence_least
      (free_evaluation_kernel_congruence E hm ![x,y,x]) (by show f X = f Z; rfl)
    have hi : α X (p i) := by
      rw [← hfirst]
      exact alternating_path_stays_in_left_class hp i
    have hfi : f X = f (p i) := hker hi
    rw [ht]
    exact hfi.symm.trans (by rfl)
  · intro i he x z
    let f := freeEvaluation E hm ![x,x,z]
    have hker : β ≤ Setoid.ker f := principal_language_congruence_least
      (free_evaluation_kernel_congruence E hm ![x,x,z]) (by show f X = f Y; rfl)
    have hstep := hp i
    rw [if_pos he] at hstep
    rw [ht,ht]
    exact hker hstep.2
  · intro i ho x z
    let f := freeEvaluation E hm ![x,z,z]
    have hker : γ ≤ Setoid.ker f := principal_language_congruence_least
      (free_evaluation_kernel_congruence E hm ![x,z,z]) (by show f Y = f Z; rfl)
    have hstep := hp i
    rw [if_neg (by omega : i.val % 2 ≠ 0)] at hstep
    rw [ht,ht]
    exact hker hstep.2

/-- Math Workspace anchor: h-b4027cc187e46f9a jonsson_equational_class_iff. -/
theorem jonsson_equational_class_iff (E : EquationalTheory L) :
    EquationalCongruenceDistributive E ↔ EquationalJonssonTerms E :=
  ⟨equational_jonsson_terms_from_distributivity,equational_congruence_distributive_from_jonsson⟩

end MathLibrary.UniversalAlgebra
