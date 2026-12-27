import MathLibrary.UniversalAlgebra.JonssonConverse
import Mathlib.Order.ModularLattice

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v w

variable {B : Type w}

/-- Math Workspace anchor: h-e4061d5ba5f20029 SetoidPermutes. -/
def SetoidPermutes (r s : Setoid B) : Prop :=
  Relation.Comp r.r s.r = Relation.Comp s.r r.r

/-- Math Workspace anchor: h-e4061d5ba5f20029 setoid_permutes_symm. -/
theorem setoid_permutes_symm {r s : Setoid B} (h : SetoidPermutes r s) : SetoidPermutes s r :=
  h.symm

/-- Math Workspace anchor: h-e4061d5ba5f20029 setoid_comp_le_sup. -/
theorem setoid_comp_le_sup (r s : Setoid B) :
    ∀ x y, Relation.Comp r.r s.r x y → (r ⊔ s) x y := by
  rintro x y ⟨z,hr,hs⟩
  exact (r ⊔ s).trans' ((show r ≤ r ⊔ s from le_sup_left) hr)
    ((show s ≤ r ⊔ s from le_sup_right) hs)

/-- Math Workspace anchor: h-e4061d5ba5f20029 permutable_comp_equivalence. -/
theorem permutable_comp_equivalence {r s : Setoid B} (h : SetoidPermutes r s) :
    Equivalence (Relation.Comp r.r s.r) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨x,r.refl' x,s.refl' x⟩
  · rintro x y ⟨z,hr,hs⟩
    have hh : Relation.Comp s.r r.r y x := ⟨z,s.symm' hs,r.symm' hr⟩
    rwa [← h] at hh
  · rintro x y z ⟨a,ha,hay⟩ ⟨b,hyb,hbz⟩
    have hh : Relation.Comp s.r r.r a b := ⟨y,hay,hyb⟩
    rw [← h] at hh
    obtain ⟨c,hac,hcb⟩ := hh
    exact ⟨c,r.trans' ha hac,s.trans' hcb hbz⟩

/-- Math Workspace anchor: h-e4061d5ba5f20029 permutableCompSetoid. -/
def permutableCompSetoid {r s : Setoid B} (h : SetoidPermutes r s) : Setoid B :=
  ⟨Relation.Comp r.r s.r, permutable_comp_equivalence h⟩

/-- Math Workspace anchor: h-e4061d5ba5f20029 permutable_comp_setoid_eq_sup. -/
theorem permutable_comp_setoid_eq_sup {r s : Setoid B} (h : SetoidPermutes r s) :
    permutableCompSetoid h = r ⊔ s := by
  apply le_antisymm
  · exact fun _ _ hr => setoid_comp_le_sup r s _ _ hr
  · apply sup_le
    · intro x y hxy
      exact ⟨y,hxy,s.refl' y⟩
    · intro x y hxy
      exact ⟨x,r.refl' x,hxy⟩

/-- Math Workspace anchor: h-e4061d5ba5f20029 setoid_permutes_iff_comp_eq_sup. -/
theorem setoid_permutes_iff_comp_eq_sup (r s : Setoid B) :
    SetoidPermutes r s ↔ Relation.Comp r.r s.r = (r ⊔ s).r := by
  constructor
  · intro h
    exact congrArg (fun q : Setoid B => q.r) (permutable_comp_setoid_eq_sup h)
  · intro h
    apply funext; intro x
    apply funext; intro y
    apply propext
    constructor
    · rintro ⟨z,hr,hs⟩
      have hh : (r ⊔ s) y x := (r ⊔ s).symm' (setoid_comp_le_sup r s x y ⟨z,hr,hs⟩)
      rw [← h] at hh
      obtain ⟨w,hr',hs'⟩ := hh
      exact ⟨w,s.symm' hs',r.symm' hr'⟩
    · rintro ⟨z,hs,hr⟩
      have hh : (r ⊔ s) y x := setoid_comp_le_sup r s y x ⟨z,r.symm' hr,s.symm' hs⟩
      have hh' : (r ⊔ s) x y := (r ⊔ s).symm' hh
      rwa [h]

variable {L : Language.{u,v}} [L.Structure B]

/-- Math Workspace anchor: h-e4061d5ba5f20029 permutable_comp_is_language_congruence. -/
theorem permutable_comp_is_language_congruence {r s : Setoid B}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) (h : SetoidPermutes r s) :
    IsLanguageCongruence L (permutableCompSetoid h) := by
  classical
  refine ⟨(permutableCompSetoid h).iseqv, ?_⟩
  intro n f hf a b hab
  change ∀ i, Relation.Comp r.r s.r (a i) (b i) at hab
  choose z hz₁ hz₂ using hab
  exact ⟨f z,hr.compatible _ f hf a z hz₁,hs.compatible _ f hf z b hz₂⟩

/-- Math Workspace anchor: h-bf4b97307cd30a4d PairwiseLanguageCongruencePermutes. -/
def PairwiseLanguageCongruencePermutes (L : Language.{u,v}) (B : Type w)
    [L.Structure B] : Prop :=
  ∀ r s : Setoid B, IsLanguageCongruence L r → IsLanguageCongruence L s → SetoidPermutes r s

/-- Math Workspace anchor: h-bf4b97307cd30a4d permutable_congruence_modular_law. -/
theorem permutable_congruence_modular_law
    (h : PairwiseLanguageCongruencePermutes L B)
    (α β γ : Setoid B) (hα : IsLanguageCongruence L α) (hβ : IsLanguageCongruence L β)
    (hle : α ≤ γ) :
    α ⊔ (β ⊓ γ) = (α ⊔ β) ⊓ γ := by
  apply le_antisymm
  · exact sup_le (le_inf le_sup_left hle)
      (le_inf ((inf_le_left : β ⊓ γ ≤ β).trans le_sup_right) inf_le_right)
  · intro a c hmem
    have hcomp := (setoid_permutes_iff_comp_eq_sup α β).1 (h α β hα hβ)
    have hjoin : (α ⊔ β).r a c := hmem.1
    rw [← hcomp] at hjoin
    obtain ⟨b,hab,hbc⟩ := hjoin
    have hg : γ b c := γ.trans' (γ.symm' (hle hab)) hmem.2
    exact setoid_comp_le_sup α (β ⊓ γ) a c ⟨b,hab,⟨hbc,hg⟩⟩

/-- Math Workspace anchor: h-bf4b97307cd30a4d permutable_congruence_modular_lattice. -/
theorem permutable_congruence_modular_lattice (h : PairwiseLanguageCongruencePermutes L B) :
    letI := language_congruence_lattice L B
    IsModularLattice (LanguageCongruences L B) := by
  letI := language_congruence_lattice L B
  constructor
  intro α β γ hle
  change (α.val ⊔ β.val) ⊓ γ.val ≤ α.val ⊔ (β.val ⊓ γ.val)
  rw [permutable_congruence_modular_law h α.val β.val γ.val α.property β.property hle]

/-- Math Workspace anchor: h-02ffb2e54dba7e80 MalcevIdentities. -/
def MalcevIdentities (p : L.Term (Fin 3)) : Prop :=
  (∀ x y : B, p.realize ![x,y,y] = x) ∧ (∀ x y : B, p.realize ![x,x,y] = y)

/-- Math Workspace anchor: h-02ffb2e54dba7e80 malcev_term_congruences_permute. -/
theorem malcev_term_congruences_permute (p : L.Term (Fin 3))
    (hp : MalcevIdentities (B := B) p) : PairwiseLanguageCongruencePermutes L B := by
  have hswap (α β : Setoid B) (hα : IsLanguageCongruence L α) (hβ : IsLanguageCongruence L β)
      (a c : B) (h : Relation.Comp α.r β.r a c) : Relation.Comp β.r α.r a c := by
    obtain ⟨b,hab,hbc⟩ := h
    let d := p.realize ![a,b,c]
    have hbd : β d (p.realize ![a,c,c]) :=
      language_congruence_compatible_term hβ p ![a,b,c] ![a,c,c] (by
        intro i; fin_cases i
        · exact β.refl' _
        · exact hbc
        · exact β.refl' _)
    have had : α d (p.realize ![b,b,c]) :=
      language_congruence_compatible_term hα p ![a,b,c] ![b,b,c] (by
        intro i; fin_cases i
        · exact hab
        · exact α.refl' _
        · exact α.refl' _)
    rw [hp.1 a c] at hbd
    rw [hp.2 b c] at had
    exact ⟨d,β.symm' hbd,had⟩
  intro α β hα hβ
  funext a c
  exact propext ⟨hswap α β hα hβ a c,hswap β α hβ hα a c⟩

attribute [local instance] equationalFreeStructure

/-- Math Workspace anchor: h-02ffb2e54dba7e80 EquationalPermutable. -/
def EquationalPermutable (E : EquationalTheory L) : Prop :=
  ∀ (A : Type u) [L.Structure A], Nonempty A → SatisfiesEquations E A →
    PairwiseLanguageCongruencePermutes L A

/-- Math Workspace anchor: h-02ffb2e54dba7e80 EquationalMalcevTerm. -/
def EquationalMalcevTerm (E : EquationalTheory L) : Prop :=
  ∃ p : L.Term (Fin 3), ∀ (A : Type u) [L.Structure A], Nonempty A →
    SatisfiesEquations E A → MalcevIdentities (B := A) p

/-- Math Workspace anchor: h-02ffb2e54dba7e80 equational_permutable_from_malcev. -/
theorem equational_permutable_from_malcev {E : EquationalTheory L}
    (h : EquationalMalcevTerm E) : EquationalPermutable E := by
  obtain ⟨p,hp⟩ := h
  intro A _ hA hm
  exact malcev_term_congruences_permute p (hp A hA hm)

/-- Math Workspace anchor: h-02ffb2e54dba7e80 equational_malcev_from_permutable. -/
theorem equational_malcev_from_permutable {E : EquationalTheory L}
    (h : EquationalPermutable E) : EquationalMalcevTerm E := by
  let F := EquationalFreeThree E
  let X : F := freeGenerator E 0
  let Y : F := freeGenerator E 1
  let Z : F := freeGenerator E 2
  let α := principalLanguageCongruence L X Y
  let β := principalLanguageCongruence L Y Z
  have hperm := h F ⟨X⟩ (equational_free_satisfies E) α β
    (principal_language_congruence_compatible X Y) (principal_language_congruence_compatible Y Z)
  have hstep : Relation.Comp α.r β.r X Z :=
    ⟨Y,principal_language_congruence_contains X Y,principal_language_congruence_contains Y Z⟩
  rw [hperm] at hstep
  obtain ⟨a,hXa,haZ⟩ := hstep
  let p := a.out
  have hclass : freeTermClass E p = a := Quotient.out_eq _
  refine ⟨p,?_⟩
  intro A _ _ hm
  constructor
  · intro x y
    let f := freeEvaluation E hm ![x,y,y]
    have hβ : β ≤ Setoid.ker f := principal_language_congruence_least
      (free_evaluation_kernel_congruence E hm ![x,y,y]) (by show f Y = f Z; rfl)
    have he : f X = f a := hβ hXa
    change f (freeTermClass E p) = x
    rw [hclass,← he]
    rfl
  · intro x y
    let f := freeEvaluation E hm ![x,x,y]
    have hα : α ≤ Setoid.ker f := principal_language_congruence_least
      (free_evaluation_kernel_congruence E hm ![x,x,y]) (by show f X = f Y; rfl)
    have he : f a = f Z := hα haZ
    change f (freeTermClass E p) = y
    rw [hclass,he]
    rfl

/-- Math Workspace anchor: h-02ffb2e54dba7e80 malcev_equational_class_iff. -/
theorem malcev_equational_class_iff (E : EquationalTheory L) :
    EquationalPermutable E ↔ EquationalMalcevTerm E :=
  ⟨equational_malcev_from_permutable,equational_permutable_from_malcev⟩

end MathLibrary.UniversalAlgebra
