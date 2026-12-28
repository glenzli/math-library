import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! Actual cokernels of two matrix factorizations are modules over the
hypersurface quotient, and their quotient-linear maps lift to compatible
pairs on the original free modules. -/
set_option autoImplicit false
namespace MathLibrary.HomologicalAlgebra.MatrixFactorizationLifting

variable {S : Type*} [CommRing S]
variable {P₀ P₁ Q₀ Q₁ : Type*}
  [AddCommGroup P₀] [Module S P₀] [AddCommGroup P₁] [Module S P₁]
  [AddCommGroup Q₀] [Module S Q₀] [AddCommGroup Q₁] [Module S Q₁]

abbrev Coker (A : P₁ →ₗ[S] P₀) := P₀ ⧸ LinearMap.range A

theorem factorization_injective (f : S) (hf : IsRegular f)
    [Module.Free S P₁] (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (hBA : B.comp A = f • LinearMap.id) : Function.Injective A := by
  intro u v h
  apply hf.smul_right_injective P₁
  have hu : B (A u) = f • u := LinearMap.congr_fun hBA u
  have hv : B (A v) = f • v := LinearMap.congr_fun hBA v
  change f • u = f • v
  rw [← hu, ← hv, h]

theorem cokerKilled (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (hAB : A.comp B = f • LinearMap.id) : Module.IsTorsionBy S (Coker A) f := by
  apply (Module.isTorsionBy_quotient_iff (LinearMap.range A) f).2
  intro v
  exact ⟨B v, LinearMap.congr_fun hAB v⟩

theorem cokerIdealKilled (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (hAB : A.comp B = f • LinearMap.id) :
    Module.IsTorsionBySet S (Coker A) (Ideal.span {f}) :=
  (Module.isTorsionBySet_span_singleton_iff f).2 (cokerKilled f A B hAB)

/-- The actual action of S/(f) on the ordinary module cokernel. -/
abbrev cokerModule (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (hAB : A.comp B = f • LinearMap.id) : Module (S ⧸ Ideal.span {f}) (Coker A) :=
  (cokerIdealKilled f A B hAB).module

theorem coker_mk_scalar (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (hAB : A.comp B = f • LinearMap.id) (r : S) (x : Coker A) :
    letI := cokerModule f A B hAB
    (Ideal.Quotient.mk (Ideal.span {f}) r) • x = r • x :=
  Module.IsTorsionBySet.mk_smul (cokerIdealKilled f A B hAB) r x

theorem maps_range (A : P₁ →ₗ[S] P₀) (C : Q₁ →ₗ[S] Q₀)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (h₁ : u₀.comp A = C.comp u₁) : A.range ≤ C.range.comap u₀ := by
  rintro x ⟨y, rfl⟩
  exact ⟨u₁ y, (LinearMap.congr_fun h₁ y).symm⟩

def inducedS (A : P₁ →ₗ[S] P₀) (C : Q₁ →ₗ[S] Q₀)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (h₁ : u₀.comp A = C.comp u₁) : Coker A →ₗ[S] Coker C :=
  A.range.mapQ C.range u₀ (maps_range A C u₀ u₁ h₁)

theorem inducedS_mk (A : P₁ →ₗ[S] P₀) (C : Q₁ →ₗ[S] Q₀)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (h₁ : u₀.comp A = C.comp u₁) (x : P₀) :
    inducedS A C u₀ u₁ h₁ (A.range.mkQ x) = C.range.mkQ (u₀ x) := rfl

/-- The first compatibility relation descends to an actual quotient-linear map. -/
def inducedCoker (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (hAB : A.comp B = f • LinearMap.id) (hCD : C.comp D = f • LinearMap.id)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (h₁ : u₀.comp A = C.comp u₁) :
    letI := cokerModule f A B hAB
    letI := cokerModule f C D hCD
    Coker A →ₗ[S ⧸ Ideal.span {f}] Coker C := by
  letI := cokerModule f A B hAB
  letI := cokerModule f C D hCD
  let ψ := inducedS A C u₀ u₁ h₁
  refine ⟨⟨ψ, ψ.map_add⟩, ?_⟩
  intro r x
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
  change ψ ((Ideal.Quotient.mk (Ideal.span {f}) r') • x) =
    (Ideal.Quotient.mk (Ideal.span {f}) r') • ψ x
  rw [coker_mk_scalar, coker_mk_scalar, map_smul]

theorem inducedCoker_mk (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (hAB : A.comp B = f • LinearMap.id) (hCD : C.comp D = f • LinearMap.id)
    (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (h₁ : u₀.comp A = C.comp u₁) (x : P₀) :
    letI := cokerModule f A B hAB
    letI := cokerModule f C D hCD
    inducedCoker f A B C D hAB hCD u₀ u₁ h₁ (A.range.mkQ x) = C.range.mkQ (u₀ x) := rfl

theorem lifted_first_surjectivity [Module.Projective S P₀]
    (A : P₁ →ₗ[S] P₀) (C : Q₁ →ₗ[S] Q₀) (φ : Coker A →ₗ[S] Coker C) :
    ∃ u₀ : P₀ →ₗ[S] Q₀, C.range.mkQ.comp u₀ = φ.comp A.range.mkQ :=
  Module.projective_lifting_property _ _ C.range.mkQ_surjective

theorem firstLift_in_range (A : P₁ →ₗ[S] P₀) (C : Q₁ →ₗ[S] Q₀)
    (φ : Coker A →ₗ[S] Coker C) (u₀ : P₀ →ₗ[S] Q₀)
    (hu : C.range.mkQ.comp u₀ = φ.comp A.range.mkQ) (x : P₁) :
    u₀ (A x) ∈ C.range := by
  have h := LinearMap.congr_fun hu (A x)
  change C.range.mkQ (u₀ (A x)) = φ (A.range.mkQ (A x)) at h
  have hz : A.range.mkQ (A x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  rw [hz, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h

theorem second_compatibility (f : S) (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (hAB : A.comp B = f • LinearMap.id) (hCD : C.comp D = f • LinearMap.id)
    (hC : Function.Injective C) (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
    (h₁ : C.comp u₁ = u₀.comp A) : u₁.comp B = D.comp u₀ := by
  ext v
  apply hC
  change C (u₁ (B v)) = C (D (u₀ v))
  calc
    C (u₁ (B v)) = u₀ (A (B v)) := LinearMap.congr_fun h₁ (B v)
    _ = u₀ (f • v) := congrArg u₀ (LinearMap.congr_fun hAB v)
    _ = f • u₀ v := map_smul u₀ f v
    _ = C (D (u₀ v)) := (LinearMap.congr_fun hCD (u₀ v)).symm

theorem secondLift_unique (C : Q₁ →ₗ[S] Q₀) (hC : Function.Injective C)
    (u₁ v₁ : P₁ →ₗ[S] Q₁) (h : C.comp u₁ = C.comp v₁) : u₁ = v₁ := by
  ext x
  exact hC (LinearMap.congr_fun h x)

theorem lift_restricted_map [Module.Projective S P₀] (f : S)
    (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (hAB : A.comp B = f • LinearMap.id) (hCD : C.comp D = f • LinearMap.id)
    (hC : Function.Injective C) (φ : Coker A →ₗ[S] Coker C) :
    ∃ (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁),
      u₀.comp A = C.comp u₁ ∧ u₁.comp B = D.comp u₀ ∧
      C.range.mkQ.comp u₀ = φ.comp A.range.mkQ := by
  obtain ⟨u₀, h₀⟩ := lifted_first_surjectivity A C φ
  let u₁ := LinearMap.codRestrictOfInjective (u₀.comp A) C hC
      (firstLift_in_range A C φ u₀ h₀)
  have h₁ : C.comp u₁ = u₀.comp A := LinearMap.codRestrictOfInjective_comp _ _ _ _
  exact ⟨u₀, u₁, h₁.symm, second_compatibility f A B C D hAB hCD hC u₀ u₁ h₁, h₀⟩

/-- An arbitrary morphism of the actual S/(f)-modules underlying the cokernels
lifts to both factors and induces exactly the given morphism. -/
theorem lift_factorization_morphism [Module.Free S P₀] [Module.Free S Q₁]
    (f : S) (hf : IsRegular f)
    (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (hAB : A.comp B = f • LinearMap.id) (_hBA : B.comp A = f • LinearMap.id)
    (hCD : C.comp D = f • LinearMap.id) (hDC : D.comp C = f • LinearMap.id) :
    letI := cokerModule f A B hAB
    letI := cokerModule f C D hCD
    ∀ φ : Coker A →ₗ[S ⧸ Ideal.span {f}] Coker C,
    ∃ (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁),
      u₀.comp A = C.comp u₁ ∧ u₁.comp B = D.comp u₀ ∧
      ∀ v : P₀, C.range.mkQ (u₀ v) = φ (A.range.mkQ v) := by
  letI := cokerModule f A B hAB
  letI := cokerModule f C D hCD
  intro φ
  letI : IsScalarTower S (S ⧸ Ideal.span {f}) (Coker A) :=
    Module.IsTorsionBySet.isScalarTower (cokerIdealKilled f A B hAB)
  letI : IsScalarTower S (S ⧸ Ideal.span {f}) (Coker C) :=
    Module.IsTorsionBySet.isScalarTower (cokerIdealKilled f C D hCD)
  let ψ : Coker A →ₗ[S] Coker C := φ.restrictScalars S
  have hC : Function.Injective C := factorization_injective f hf C D hDC
  obtain ⟨u₀, u₁, h₁, h₂, h₀⟩ := lift_restricted_map f A B C D hAB hCD hC ψ
  exact ⟨u₀, u₁, h₁, h₂, LinearMap.congr_fun h₀⟩

/-- Equality with the prescribed map holds in the actual quotient-linear Hom. -/
theorem every_coker_morphism_induced [Module.Free S P₀] [Module.Free S Q₁]
    (f : S) (hf : IsRegular f)
    (A : P₁ →ₗ[S] P₀) (B : P₀ →ₗ[S] P₁)
    (C : Q₁ →ₗ[S] Q₀) (D : Q₀ →ₗ[S] Q₁)
    (hAB : A.comp B = f • LinearMap.id) (hBA : B.comp A = f • LinearMap.id)
    (hCD : C.comp D = f • LinearMap.id) (hDC : D.comp C = f • LinearMap.id) :
    letI := cokerModule f A B hAB
    letI := cokerModule f C D hCD
    ∀ φ : Coker A →ₗ[S ⧸ Ideal.span {f}] Coker C,
    ∃ (u₀ : P₀ →ₗ[S] Q₀) (u₁ : P₁ →ₗ[S] Q₁)
      (h₁ : u₀.comp A = C.comp u₁),
      u₁.comp B = D.comp u₀ ∧ inducedCoker f A B C D hAB hCD u₀ u₁ h₁ = φ := by
  letI := cokerModule f A B hAB
  letI := cokerModule f C D hCD
  intro φ
  obtain ⟨u₀, u₁, h₁, h₂, hφ⟩ := lift_factorization_morphism f hf A B C D hAB hBA hCD hDC φ
  refine ⟨u₀, u₁, h₁, h₂, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := A.range.mkQ_surjective x
  exact (inducedCoker_mk f A B C D hAB hCD u₀ u₁ h₁ v).trans (hφ v)

end MathLibrary.HomologicalAlgebra.MatrixFactorizationLifting
