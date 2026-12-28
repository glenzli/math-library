import MathLibrary.HomologicalAlgebra.MatrixFactorizationLifting
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Both sides of composition preserve zero-homotopic matrix-factorization
maps. Composition of the actual induced cokernel maps agrees with this
composition, and factoring through a finite free module is preserved. -/
set_option autoImplicit false
namespace MathLibrary.HomologicalAlgebra.FactorizationNullComposition
open MatrixFactorizationLifting

variable {S : Type*} [CommRing S]
variable {P₀ P₁ Q₀ Q₁ W₀ W₁ : Type*}
  [AddCommGroup P₀] [Module S P₀] [AddCommGroup P₁] [Module S P₁]
  [AddCommGroup Q₀] [Module S Q₀] [AddCommGroup Q₁] [Module S Q₁]
  [AddCommGroup W₀] [Module S W₀] [AddCommGroup W₁] [Module S W₁]

theorem postcompose_null
    (B : P₀ →ₗ[S] P₁) (A : P₁ →ₗ[S] P₀)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (E : W₁ →ₗ[S] W₀) (F : W₀ →ₗ[S] W₁)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (s₀ : P₀ →ₗ[S] Q₁) (s₁ : P₁ →ₗ[S] Q₀)
    (v₀ : Q₀ →ₗ[S] W₀) (v₁ : Q₁ →ₗ[S] W₁)
    (hu₀ : u₀ = C.comp s₀ + s₁.comp B)
    (hu₁ : u₁ = D.comp s₁ + s₀.comp A)
    (hv₀ : v₀.comp C = E.comp v₁) (hv₁ : v₁.comp D = F.comp v₀) :
    v₀.comp u₀ = E.comp (v₁.comp s₀) + (v₀.comp s₁).comp B ∧
    v₁.comp u₁ = F.comp (v₀.comp s₁) + (v₁.comp s₀).comp A := by
  constructor
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hv₀ (s₀ x)
    change v₀ (C (s₀ x)) = E (v₁ (s₀ x)) at h
    simp only [hu₀, LinearMap.comp_apply, LinearMap.add_apply, map_add, h]
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hv₁ (s₁ x)
    change v₁ (D (s₁ x)) = F (v₀ (s₁ x)) at h
    simp only [hu₁, LinearMap.comp_apply, LinearMap.add_apply, map_add, h]

theorem precompose_null
    (B : P₀ →ₗ[S] P₁) (A : P₁ →ₗ[S] P₀)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (E : W₁ →ₗ[S] W₀) (F : W₀ →ₗ[S] W₁)
    (v₀ : P₀ →ₗ[S] Q₀) (v₁ : P₁ →ₗ[S] Q₁)
    (u₀ : Q₀ →ₗ[S] W₀) (u₁ : Q₁ →ₗ[S] W₁)
    (s₀ : Q₀ →ₗ[S] W₁) (s₁ : Q₁ →ₗ[S] W₀)
    (hu₀ : u₀ = E.comp s₀ + s₁.comp D)
    (hu₁ : u₁ = F.comp s₁ + s₀.comp C)
    (hv₀ : v₀.comp A = C.comp v₁) (hv₁ : v₁.comp B = D.comp v₀) :
    u₀.comp v₀ = E.comp (s₀.comp v₀) + (s₁.comp v₁).comp B ∧
    u₁.comp v₁ = F.comp (s₁.comp v₁) + (s₀.comp v₀).comp A := by
  constructor
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hv₁ x
    change v₁ (B x) = D (v₀ x) at h
    simp only [hu₀, LinearMap.comp_apply, LinearMap.add_apply, h]
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hv₀ x
    change v₀ (A x) = C (v₁ x) at h
    simp only [hu₁, LinearMap.comp_apply, LinearMap.add_apply, h]

/-- Composition preserves the even compatibility equation. -/
theorem compose_first
    (A : P₁ →ₗ[S] P₀) (C : Q₁ →ₗ[S] Q₀) (E : W₁ →ₗ[S] W₀)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (v₀ : Q₀ →ₗ[S] W₀) (v₁ : Q₁ →ₗ[S] W₁)
    (hu : u₀.comp A = C.comp u₁) (hv : v₀.comp C = E.comp v₁) :
    (v₀.comp u₀).comp A = E.comp (v₁.comp u₁) := by
  apply LinearMap.ext
  intro x
  change v₀ (u₀ (A x)) = E (v₁ (u₁ x))
  exact (congrArg v₀ (LinearMap.congr_fun hu x)).trans (LinearMap.congr_fun hv (u₁ x))

theorem compose_second
    (B : P₀ →ₗ[S] P₁) (D : Q₀ →ₗ[S] Q₁) (F : W₀ →ₗ[S] W₁)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (v₀ : Q₀ →ₗ[S] W₀) (v₁ : Q₁ →ₗ[S] W₁)
    (hu : u₁.comp B = D.comp u₀) (hv : v₁.comp D = F.comp v₀) :
    (v₁.comp u₁).comp B = F.comp (v₀.comp u₀) := by
  apply LinearMap.ext
  intro x
  change v₁ (u₁ (B x)) = F (v₀ (u₀ x))
  exact (congrArg v₁ (LinearMap.congr_fun hu x)).trans (LinearMap.congr_fun hv (u₀ x))

/-- The actual quotient-linear induced morphism of a composite is the
composite of the two actual quotient-linear induced morphisms. -/
theorem induced_composition
    (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (E : W₁ →ₗ[S] W₀) (F : W₀ →ₗ[S] W₁)
    (hAB : A.comp B = f • LinearMap.id) (hCD : C.comp D = f • LinearMap.id)
    (hEF : E.comp F = f • LinearMap.id)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (v₀ : Q₀ →ₗ[S] W₀) (v₁ : Q₁ →ₗ[S] W₁)
    (hu : u₀.comp A = C.comp u₁) (hv : v₀.comp C = E.comp v₁) :
    letI := cokerModule f A B hAB
    letI := cokerModule f C D hCD
    letI := cokerModule f E F hEF
    inducedCoker f A B E F hAB hEF (v₀.comp u₀) (v₁.comp u₁)
       (compose_first A C E u₀ u₁ v₀ v₁ hu hv) =
      (inducedCoker f C D E F hCD hEF v₀ v₁ hv).comp
        (inducedCoker f A B C D hAB hCD u₀ u₁ hu) := by
  letI := cokerModule f A B hAB
  letI := cokerModule f C D hCD
  letI := cokerModule f E F hEF
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := A.range.mkQ_surjective x
  rw [LinearMap.comp_apply, inducedCoker_mk, inducedCoker_mk, inducedCoker_mk]
  rfl

section FiniteFree
variable {R : Type*} [CommRing R]
variable {M N L : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

/-- Factoring through a genuine finite-rank free module R^n. -/
def FactorsFiniteFree (φ : M →ₗ[R] N) : Prop :=
  ∃ (n : ℕ) (g : M →ₗ[R] (Fin n → R)) (h : (Fin n → R) →ₗ[R] N), φ = h.comp g

/-- Choosing a finite basis identifies every finite free intermediate
with one of the coordinate modules in the predicate. -/
theorem factor_arbitrary_free {T : Type*} [AddCommGroup T] [Module R T]
    [Module.Free R T] [Module.Finite R T] (g : M →ₗ[R] T) (h : T →ₗ[R] N) :
    FactorsFiniteFree (h.comp g) := by
  classical
  let e := ((Module.Free.chooseBasis R T).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex R T))).equivFun
  refine ⟨_, e.toLinearMap.comp g, h.comp e.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  change h (g x) = h (e.symm (e (g x)))
  rw [e.symm_apply_apply]

theorem factor_postcompose (u : M →ₗ[R] N) (v : N →ₗ[R] L)
    (hu : FactorsFiniteFree u) : FactorsFiniteFree (v.comp u) := by
  obtain ⟨n, g, h, rfl⟩ := hu
  refine ⟨n, g, v.comp h, ?_⟩
  rfl

theorem factor_precompose (u : N →ₗ[R] L) (v : M →ₗ[R] N)
    (hu : FactorsFiniteFree u) : FactorsFiniteFree (u.comp v) := by
  obtain ⟨n, g, h, rfl⟩ := hu
  refine ⟨n, g.comp v, h, ?_⟩
  rfl

theorem stable_postcompose (u u' : M →ₗ[R] N) (v : N →ₗ[R] L)
    (h : FactorsFiniteFree (u-u')) : FactorsFiniteFree (v.comp u - v.comp u') := by
  have heq : v.comp (u-u') = v.comp u - v.comp u' := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  rw [← heq]
  exact factor_postcompose _ _ h

theorem stable_precompose (u u' : N →ₗ[R] L) (v : M →ₗ[R] N)
    (h : FactorsFiniteFree (u-u')) : FactorsFiniteFree (u.comp v - u'.comp v) := by
  have heq : (u-u').comp v = u.comp v - u'.comp v := rfl
  rw [← heq]
  exact factor_precompose _ _ h

private def splitFree (m n : ℕ) : (Fin (m+n) → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) :=
  (LinearEquiv.piCongrLeft R (fun _ : Fin m ⊕ Fin n => R) finSumFinEquiv.symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R)

theorem factor_add (u v : M →ₗ[R] N) (hu : FactorsFiniteFree u) (hv : FactorsFiniteFree v) :
    FactorsFiniteFree (u+v) := by
  obtain ⟨m, g, h, rfl⟩ := hu
  obtain ⟨n, g', h', rfl⟩ := hv
  let e : (Fin (m+n) → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) := splitFree m n
  refine ⟨m+n, e.symm.toLinearMap.comp (g.prod g'), (h.coprod h').comp e.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  change h (g x) + h' (g' x) =
    (h.coprod h') (e (e.symm (g x, g' x)))
  rw [e.apply_symm_apply]
  rfl

theorem factor_smul (r : R) (u : M →ₗ[R] N) (hu : FactorsFiniteFree u) :
    FactorsFiniteFree (r • u) := by
  obtain ⟨n, g, h, rfl⟩ := hu
  exact ⟨n, g, r • h, (LinearMap.smul_comp r h g).symm⟩

def freeFactors (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : Submodule R (M →ₗ[R] N) where
  carrier := {u | FactorsFiniteFree u}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := factor_add _ _
  smul_mem' := fun r x hx => factor_smul r x hx

abbrev StableHom (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] := (M →ₗ[R] N) ⧸ freeFactors R M N

theorem stable_equal_iff (u u' : M →ₗ[R] N) :
    (Submodule.Quotient.mk u : StableHom R M N) = Submodule.Quotient.mk u' ↔
    FactorsFiniteFree (u-u') := Submodule.Quotient.eq _

theorem stable_both (u u' : M →ₗ[R] N) (v v' : N →ₗ[R] L)
    (hu : FactorsFiniteFree (u-u')) (hv : FactorsFiniteFree (v-v')) :
    FactorsFiniteFree (v.comp u - v'.comp u') := by
  have h₁ := stable_postcompose u u' v hu
  have h₂ := stable_precompose v v' u' hv
  have h₃ := factor_add _ _ h₁ h₂
  have heq : (v.comp u - v.comp u') + (v.comp u' - v'.comp u') =
      v.comp u - v'.comp u' := by abel
  rw [heq] at h₃
  exact h₃

/-- Composition descends to the actual stable-Hom quotient. -/
def stableCompose (v : StableHom R N L) (u : StableHom R M N) : StableHom R M L :=
  Quotient.liftOn₂ v u (fun v' u' => Submodule.Quotient.mk (v'.comp u')) (by
    intro v₁ u₁ v₂ u₂ hv hu
    apply (stable_equal_iff _ _).2
    exact stable_both u₁ u₂ v₁ v₂
      ((Submodule.quotientRel_def _).1 hu) ((Submodule.quotientRel_def _).1 hv))

@[simp] theorem stableCompose_mk (v : N →ₗ[R] L) (u : M →ₗ[R] N) :
    stableCompose (Submodule.Quotient.mk v) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (v.comp u) := rfl

end FiniteFree
/-- Compatibility of the two compositions, expressed in the genuine
stable-Hom quotients. This does not assert the general bijection (19.3). -/
theorem stable_induced_composition
    (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (E : W₁ →ₗ[S] W₀) (F : W₀ →ₗ[S] W₁)
    (hAB : A.comp B = f • LinearMap.id) (hCD : C.comp D = f • LinearMap.id)
    (hEF : E.comp F = f • LinearMap.id)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (v₀ : Q₀ →ₗ[S] W₀) (v₁ : Q₁ →ₗ[S] W₁)
    (hu : u₀.comp A = C.comp u₁) (hv : v₀.comp C = E.comp v₁) :
    letI := cokerModule f A B hAB
    letI := cokerModule f C D hCD
    letI := cokerModule f E F hEF
    (Submodule.Quotient.mk
       (inducedCoker f A B E F hAB hEF (v₀.comp u₀) (v₁.comp u₁)
         (compose_first A C E u₀ u₁ v₀ v₁ hu hv)) : StableHom (S ⧸ Ideal.span {f}) (Coker A) (Coker E)) =
      stableCompose (Submodule.Quotient.mk (inducedCoker f C D E F hCD hEF v₀ v₁ hv))
        (Submodule.Quotient.mk (inducedCoker f A B C D hAB hCD u₀ u₁ hu)) := by
  letI := cokerModule f A B hAB
  letI := cokerModule f C D hCD
  letI := cokerModule f E F hEF
  rw [stableCompose_mk, induced_composition]

end MathLibrary.HomologicalAlgebra.FactorizationNullComposition
