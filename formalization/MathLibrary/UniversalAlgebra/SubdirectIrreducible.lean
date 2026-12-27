import MathLibrary.UniversalAlgebra.QuotientCongruenceCorrespondence
import Mathlib.Order.Atoms.Finite
import Mathlib.Data.Fintype.Powerset

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v w z

variable {L : Language.{u,v}} {A : Type w} [L.Structure A]

attribute [local instance] coordinate_structure languageQuotientStructure

local notation "Con(" M ")" => AlgebraCongruence (interpretedFinitaryOperations L M)

/-- Math Workspace anchor: h-ac06c374e15ac0e2 languageHomKernel. -/
def languageHomKernel {B : Type z} [L.Structure B] (f : A →[L] B) : Con(A) := by
  refine ⟨Setoid.ker f,⟨(Setoid.ker f).iseqv,?_⟩⟩
  rintro n f' ⟨g,rfl⟩ a b hab
  change f.toFun (Language.Structure.funMap g a) = f.toFun (Language.Structure.funMap g b)
  rw [f.map_fun',f.map_fun']
  congr 1
  exact funext hab

/-- Math Workspace anchor: h-ac06c374e15ac0e2 language_hom_kernel_bottom_iff_injective. -/
theorem language_hom_kernel_bottom_iff_injective {B : Type z} [L.Structure B] (f : A →[L] B) :
    languageHomKernel f = ⊥ ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    have hrel : (languageHomKernel f).val.r a b := hab
    rw [h] at hrel
    exact (AlgebraCongruence.bot_rel_iff _ a b).1 hrel
  · intro h
    apply Subtype.ext
    ext a b
    rw [AlgebraCongruence.bot_rel_iff]
    exact ⟨fun hrel => h (show f a = f b from hrel),fun heq => congrArg (fun x => f x) heq⟩

/-- Math Workspace anchor: h-ac06c374e15ac0e2 algebraHomEquivOfBijective. -/
noncomputable def algebraHomEquivOfBijective {B : Type z} [L.Structure B] (hL : L.IsAlgebraic)
    (f : A →[L] B) (hf : Function.Bijective f) : A ≃[L] B where
  toEquiv := Equiv.ofBijective f hf
  map_fun' := f.map_fun'
  map_rel' := fun r _ => (hL _).elim r

/-- Math Workspace anchor: h-ac06c374e15ac0e2 productCoordinateHom. -/
def productCoordinateHom {I : Type*} {B : I → Type z} [∀ i, L.Structure (B i)]
    (f : A →[L] (∀ i, B i)) (i : I) : A →[L] B i where
  toFun := fun a => f a i
  map_fun' := fun g x => congrFun (f.map_fun' g x) i
  map_rel' := fun r x h => f.map_rel' r x h i

/-- Math Workspace anchor: h-ac06c374e15ac0e2 familyProductHom. -/
def familyProductHom {I : Type*} {B : I → Type z} [∀ i, L.Structure (B i)]
    (f : ∀ i, A →[L] B i) : A →[L] (∀ i, B i) where
  toFun := fun a i => f i a
  map_fun' := fun g x => funext fun i => (f i).map_fun' g x
  map_rel' := fun r x h i => (f i).map_rel' r x h

/-- Math Workspace anchor: h-ac06c374e15ac0e2 product_hom_kernel_inf_iff_injective. -/
theorem product_hom_kernel_inf_iff_injective {I : Type*} {B : I → Type z}
    [∀ i, L.Structure (B i)] (f : A →[L] (∀ i, B i)) :
    sInf (Set.range fun i => languageHomKernel (productCoordinateHom f i)) = ⊥ ↔
      Function.Injective f := by
  constructor
  · intro h a b hab
    have hrel : (sInf (Set.range fun i => languageHomKernel (productCoordinateHom f i))).val.r a b :=
      (AlgebraCongruence.sInf_rel_iff _ _ a b).2 (by
        rintro _ ⟨i,rfl⟩
        exact congrFun hab i)
    rw [h] at hrel
    exact (AlgebraCongruence.bot_rel_iff _ a b).1 hrel
  · intro h
    apply le_antisymm _ bot_le
    apply (AlgebraCongruence.le_iff _).2
    intro a b hab
    have heq : f a = f b := funext fun i =>
      (AlgebraCongruence.sInf_rel_iff _ _ a b).1 hab _ ⟨i,rfl⟩
    exact (AlgebraCongruence.bot_rel_iff _ a b).2 (h heq)

/-- Math Workspace anchor: h-ac06c374e15ac0e2 IsLanguageSubdirectlyIrreducible. -/
def IsLanguageSubdirectlyIrreducible (L : Language.{u,v}) (A : Type w) [L.Structure A] : Prop :=
  Nontrivial A ∧ ∀ (I : Type w) (B : I → Type w) [∀ i, L.Structure (B i)]
    (f : A →[L] (∀ i, B i)), Function.Injective f →
    (∀ i, Function.Surjective (productCoordinateHom f i)) →
      ∃ i, ∃ e : A ≃[L] B i, ∀ a, e a = f a i

/-- Math Workspace anchor: h-ac06c374e15ac0e2 NonzeroLanguageCongruences. -/
def NonzeroLanguageCongruences (L : Language.{u,v}) (A : Type w) [L.Structure A] :
    Set (AlgebraCongruence (interpretedFinitaryOperations L A)) := {C | ⊥ < C}

/-- Math Workspace anchor: h-ac06c374e15ac0e2 HasLeastNonzeroCongruence. -/
def HasLeastNonzeroCongruence (L : Language.{u,v}) (A : Type w) [L.Structure A] : Prop :=
  ∃ C : AlgebraCongruence (interpretedFinitaryOperations L A), ⊥ < C ∧
    ∀ D : AlgebraCongruence (interpretedFinitaryOperations L A), ⊥ < D → C ≤ D

/-- Math Workspace anchor: h-ac06c374e15ac0e2 nonzero_congruence_inf_iff_has_least. -/
theorem nonzero_congruence_inf_iff_has_least :
    (⊥ : Con(A)) < sInf (NonzeroLanguageCongruences L A) ↔ HasLeastNonzeroCongruence L A := by
  constructor
  · intro h
    exact ⟨sInf (NonzeroLanguageCongruences L A),h,fun D hD => sInf_le hD⟩
  · rintro ⟨C,hC,h⟩
    exact hC.trans_le (le_sInf h)

/-- Math Workspace anchor: h-ac06c374e15ac0e2 subdirect_irreducible_from_nonzero_inf. -/
theorem subdirect_irreducible_from_nonzero_inf (hL : L.IsAlgebraic) [Nontrivial A]
    (h : (⊥ : Con(A)) < sInf (NonzeroLanguageCongruences L A)) :
    IsLanguageSubdirectlyIrreducible L A := by
  classical
  refine ⟨inferInstance,?_⟩
  intro I B _ f hf hs
  by_contra! hn
  let C := sInf (NonzeroLanguageCongruences L A)
  have hk (i : I) : ⊥ < languageHomKernel (productCoordinateHom f i) := by
    apply bot_lt_iff_ne_bot.2
    intro heq
    have hi := (language_hom_kernel_bottom_iff_injective (productCoordinateHom f i)).1 heq
    let e := algebraHomEquivOfBijective hL (productCoordinateHom f i) ⟨hi,hs i⟩
    obtain ⟨a,ha⟩ := hn i e
    exact ha rfl
  have hbot : C ≤ (⊥ : Con(A)) := by
    rw [← (product_hom_kernel_inf_iff_injective f).2 hf]
    apply le_sInf
    rintro _ ⟨i,rfl⟩
    exact sInf_le (hk i)
  exact h.not_ge hbot

/-- Math Workspace anchor: h-ac06c374e15ac0e2 nonzero_inf_from_subdirect_irreducible. -/
theorem nonzero_inf_from_subdirect_irreducible (hL : L.IsAlgebraic)
    (h : IsLanguageSubdirectlyIrreducible L A) :
    (⊥ : Con(A)) < sInf (NonzeroLanguageCongruences L A) := by
  classical
  apply bot_lt_iff_ne_bot.2
  intro heq
  let I := {C : Con(A) // C ∈ NonzeroLanguageCongruences L A}
  let B : I → Type w := fun i => Quotient i.val.val
  letI : ∀ i, L.Structure (B i) := fun i => languageQuotientStructure i.val.val
  let f : ∀ i : I, A →[L] B i := fun i => languageQuotientProjection hL i.val.property
  let e := familyProductHom f
  have hinj : Function.Injective e := by
    intro a b hab
    have hrel : (sInf (NonzeroLanguageCongruences L A)).val.r a b := by
      apply (AlgebraCongruence.sInf_rel_iff _ _ a b).2
      intro C hC
      have hh : Quotient.mk C.val a = Quotient.mk C.val b := congrFun hab ⟨C,hC⟩
      exact Quotient.exact hh
    rw [heq] at hrel
    exact (AlgebraCongruence.bot_rel_iff _ a b).1 hrel
  have hs (i : I) : Function.Surjective (productCoordinateHom e i) :=
    Quotient.mk_surjective
  obtain ⟨i,g,hg⟩ := h.2 I B e hinj hs
  have hbot : i.val ≤ (⊥ : Con(A)) := by
    apply (AlgebraCongruence.le_iff _).2
    intro a b hab
    have hq : Quotient.mk i.val.val a = Quotient.mk i.val.val b := Quotient.sound hab
    have hh : g a = g b := (hg a).trans (hq.trans (hg b).symm)
    exact (AlgebraCongruence.bot_rel_iff _ a b).2 (g.toEquiv.injective hh)
  exact (show ⊥ < i.val from i.property).not_ge hbot

/-- Math Workspace anchor: h-ac06c374e15ac0e2 subdirect_irreducible_iff_nonzero_inf. -/
theorem subdirect_irreducible_iff_nonzero_inf (hL : L.IsAlgebraic) [Nontrivial A] :
    IsLanguageSubdirectlyIrreducible L A ↔ (⊥ : Con(A)) < sInf (NonzeroLanguageCongruences L A) :=
  ⟨nonzero_inf_from_subdirect_irreducible hL,subdirect_irreducible_from_nonzero_inf hL⟩

/-- Math Workspace anchor: h-ac06c374e15ac0e2 subdirect_irreducible_iff_has_least_congruence. -/
theorem subdirect_irreducible_iff_has_least_congruence (hL : L.IsAlgebraic) [Nontrivial A] :
    IsLanguageSubdirectlyIrreducible L A ↔ HasLeastNonzeroCongruence L A :=
  (subdirect_irreducible_iff_nonzero_inf hL).trans nonzero_congruence_inf_iff_has_least

/-- Math Workspace anchor: h-ac06c374e15ac0e2 finite_language_congruence_lattice. -/
theorem finite_language_congruence_lattice [Finite A] : Finite (Con(A)) := by
  let encode : Con(A) → Set (A × A) := fun C => {p | C.val.r p.1 p.2}
  apply Finite.of_injective encode
  intro C D h
  apply Subtype.ext
  ext a b
  exact Set.ext_iff.1 h (a,b)

/-- Math Workspace anchor: h-ac06c374e15ac0e2 finite_unique_minimal_congruence_is_least. -/
theorem finite_unique_minimal_congruence_is_least [Finite A] (h : ∃! C : Con(A), IsAtom C) :
    HasLeastNonzeroCongruence L A := by
  letI : Finite (Con(A)) := finite_language_congruence_lattice
  obtain ⟨C,hC,hu⟩ := h
  refine ⟨C,bot_lt_iff_ne_bot.2 hC.ne_bot,?_⟩
  intro D hD
  obtain hd | ⟨R,hR,hRD⟩ := eq_bot_or_exists_atom_le D
  · exact False.elim (hD.ne' hd)
  · rwa [hu R hR] at hRD

/-- Math Workspace anchor: h-ac06c374e15ac0e2 has_least_congruence_implies_unique_atom. -/
theorem has_least_congruence_implies_unique_atom (h : HasLeastNonzeroCongruence L A) :
    ∃! C : Con(A), IsAtom C := by
  obtain ⟨C,hC,hle⟩ := h
  have hc : IsAtom C := isAtom_iff_le_of_ge.2
    ⟨hC.ne',fun D hD _ => hle D (bot_lt_iff_ne_bot.2 hD)⟩
  refine ⟨C,hc,?_⟩
  intro D hD
  have hcd := hle D (bot_lt_iff_ne_bot.2 hD.ne_bot)
  exact le_antisymm ((isAtom_iff_le_of_ge.1 hD).2 C hC.ne' hcd) hcd

/-- Math Workspace anchor: h-ac06c374e15ac0e2 finite_unique_atom_iff_has_least_congruence. -/
theorem finite_unique_atom_iff_has_least_congruence [Finite A] :
    (∃! C : Con(A), IsAtom C) ↔ HasLeastNonzeroCongruence L A :=
  ⟨finite_unique_minimal_congruence_is_least,has_least_congruence_implies_unique_atom⟩

end MathLibrary.UniversalAlgebra
