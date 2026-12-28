import MathLibrary.UniversalAlgebra.FiniteChainCongruence

namespace MathLibrary.UniversalAlgebra.DirectProductSI

open FirstOrder CongruenceCounterexamples FiniteChainCongruence
attribute [local instance] algebraProductStructure latticeStructure

universe u v w z
variable {L : Language.{u,v}} {A : Type w} {B : Type z}
variable [L.Structure A] [L.Structure B]

/-- Math Workspace anchor: h-455ae8919bb81be6 firstProjection. -/
def firstProjection : (A × B) →[L] A where
  toFun := Prod.fst
  map_fun' := fun _ _ => rfl
  map_rel' := fun _ _ h => h.1

/-- Math Workspace anchor: h-455ae8919bb81be6 secondProjection. -/
def secondProjection : (A × B) →[L] B where
  toFun := Prod.snd
  map_fun' := fun _ _ => rfl
  map_rel' := fun _ _ h => h.2

/-- Math Workspace anchor: h-455ae8919bb81be6 first_projection_surjective. -/
theorem first_projection_surjective [Nonempty B] :
    Function.Surjective (firstProjection (L:=L) (A:=A) (B:=B)) := by
  intro a
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨(a,b),rfl⟩

/-- Math Workspace anchor: h-455ae8919bb81be6 second_projection_surjective. -/
theorem second_projection_surjective [Nonempty A] :
    Function.Surjective (secondProjection (L:=L) (A:=A) (B:=B)) := by
  intro b
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨(a,b),rfl⟩

/-- Math Workspace anchor: h-455ae8919bb81be6 first_projection_not_injective. -/
theorem first_projection_not_injective [Nonempty A] [Nontrivial B] :
    ¬ Function.Injective (firstProjection (L:=L) (A:=A) (B:=B)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b,c,hbc⟩ := exists_pair_ne B
  intro h
  exact hbc (congrArg Prod.snd (h (a₁:=(a,b)) (a₂:=(a,c)) rfl))

/-- Math Workspace anchor: h-455ae8919bb81be6 second_projection_not_injective. -/
theorem second_projection_not_injective [Nontrivial A] [Nonempty B] :
    ¬ Function.Injective (secondProjection (L:=L) (A:=A) (B:=B)) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a,c,hac⟩ := exists_pair_ne A
  intro h
  exact hac (congrArg Prod.fst (h (a₁:=(a,b)) (a₂:=(c,b)) rfl))

/-- Math Workspace anchor: h-455ae8919bb81be6 projection_kernels_meet_bottom. -/
theorem projection_kernels_meet_bottom :
    languageHomKernel (firstProjection (L:=L) (A:=A) (B:=B)) ⊓
      languageHomKernel (secondProjection (L:=L) (A:=A) (B:=B)) = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro a b hab
  have h1 := (AlgebraCongruence.le_iff _).1 inf_le_left a b hab
  have h2 := (AlgebraCongruence.le_iff _).1 inf_le_right a b hab
  exact (AlgebraCongruence.bot_rel_iff _ a b).2 (Prod.ext h1 h2)

/-- Math Workspace anchor: h-455ae8919bb81be6 nontrivial_product_not_subdirect_irreducible. -/
theorem nontrivial_product_not_subdirect_irreducible (hL : L.IsAlgebraic)
    [Nontrivial A] [Nontrivial B] :
    ¬ IsLanguageSubdirectlyIrreducible L (A × B) := by
  intro h
  obtain ⟨C,hC,hLeast⟩ := (subdirect_irreducible_iff_has_least_congruence hL).1 h
  let D := languageHomKernel (firstProjection (L:=L) (A:=A) (B:=B))
  let E := languageHomKernel (secondProjection (L:=L) (A:=A) (B:=B))
  have hD : ⊥ < D := bot_lt_iff_ne_bot.2
    (fun he => first_projection_not_injective ((language_hom_kernel_bottom_iff_injective _).1 he))
  have hE : ⊥ < E := bot_lt_iff_ne_bot.2
    (fun he => second_projection_not_injective ((language_hom_kernel_bottom_iff_injective _).1 he))
  have hbot := le_inf (hLeast D hD) (hLeast E hE)
  change C ≤ languageHomKernel (firstProjection (L:=L) (A:=A) (B:=B)) ⊓
    languageHomKernel (secondProjection (L:=L) (A:=A) (B:=B)) at hbot
  rw [projection_kernels_meet_bottom] at hbot
  exact hC.not_ge hbot

/-- Math Workspace anchor: h-455ae8919bb81be6 three_chain_not_subdirect_irreducible. -/
theorem three_chain_not_subdirect_irreducible :
    ¬ IsLanguageSubdirectlyIrreducible latticeLanguage (Fin 3) := by
  intro h
  have hL : latticeLanguage.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty Empty)
  obtain ⟨C,hC,hLeast⟩ := (subdirect_irreducible_iff_has_least_congruence hL).1 h
  have hbot := le_inf
    (hLeast (cutCongruence {0}) (singleton_cut_congruence_nonzero (0:Fin 2)))
    (hLeast (cutCongruence {1}) (singleton_cut_congruence_nonzero (1:Fin 2)))
  rw [distinct_singleton_cut_congruences_meet_bot (0:Fin 2) 1 (by decide)] at hbot
  exact hC.not_ge hbot

/-- Math Workspace anchor: h-455ae8919bb81be6 three_elements_no_nontrivial_product. -/
theorem three_elements_no_nontrivial_product (X : Type*) [Finite X]
    (hX : Nat.card X = 3) (U : Type*) (V : Type*) [Nontrivial U] [Nontrivial V] :
    ¬ Nonempty (X ≃ U × V) := by
  rintro ⟨e⟩
  obtain ⟨u,u',hu⟩ := exists_pair_ne U
  obtain ⟨v,v',hv⟩ := exists_pair_ne V
  let f : Bool × Bool → U × V :=
    fun b => (if b.1 then u else u',if b.2 then v else v')
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have ha : a = c := by
      cases a <;> cases c <;> simp [f,hu,Ne.symm hu] at h₁ ⊢
    have hb : b = d := by
      cases b <;> cases d <;> simp [f,hv,Ne.symm hv] at h₂ ⊢
    exact Prod.ext ha hb
  have hc := Nat.card_le_card_of_injective (e.symm ∘ f) (e.symm.injective.comp hf)
  rw [hX,Nat.card_prod] at hc
  simp [Nat.card_eq_fintype_card] at hc

/-- Math Workspace anchor: h-455ae8919bb81be6 three_chain_no_nontrivial_algebra_product. -/
theorem three_chain_no_nontrivial_algebra_product
    (U : Type*) (V : Type*) [latticeLanguage.Structure U] [latticeLanguage.Structure V]
    [Nontrivial U] [Nontrivial V] :
    ¬ Nonempty (Fin 3 ≃[latticeLanguage] (U × V)) := by
  rintro ⟨e⟩
  exact three_elements_no_nontrivial_product (Fin 3) (by simp) U V ⟨e.toEquiv⟩

end MathLibrary.UniversalAlgebra.DirectProductSI
