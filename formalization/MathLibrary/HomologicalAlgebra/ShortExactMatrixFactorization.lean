import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The companion of a short exact presentation annihilated by a scalar.
The construction uses the actual restriction of a linear map into the
range of an injection. -/
set_option autoImplicit false
namespace MathLibrary.HomologicalAlgebra.ShortExactMatrixFactorization

variable {S : Type*} [CommRing S]
variable {P₀ P₁ M : Type*} [AddCommGroup P₀] [Module S P₀]
  [AddCommGroup P₁] [Module S P₁] [AddCommGroup M] [Module S M]

theorem scalar_in_range (f : S) (A : P₁ →ₗ[S] P₀) (π : P₀ →ₗ[S] M)
    (hExact : LinearMap.range A = LinearMap.ker π) (hKilled : ∀ m : M, f • m = 0)
    (v : P₀) : f • v ∈ LinearMap.range A := by
  rw [hExact, LinearMap.mem_ker, map_smul]
  exact hKilled (π v)

/-- The actual second matrix, as an S-linear map, recovered by taking the
unique preimage of scalar multiplication under the injective first map. -/
noncomputable def companion (f : S) (A : P₁ →ₗ[S] P₀) (hA : Function.Injective A)
    (hRange : ∀ v : P₀, f • v ∈ LinearMap.range A) : P₀ →ₗ[S] P₁ :=
  LinearMap.codRestrictOfInjective (f • LinearMap.id) A hA (by
    intro v
    exact hRange v)

@[simp] theorem left_factor (f : S) (A : P₁ →ₗ[S] P₀) (hA : Function.Injective A)
    (hRange : ∀ v : P₀, f • v ∈ LinearMap.range A) :
    A.comp (companion f A hA hRange) = f • LinearMap.id :=
  LinearMap.codRestrictOfInjective_comp _ _ _ _

@[simp] theorem companion_preimage (f : S) (A : P₁ →ₗ[S] P₀) (hA : Function.Injective A)
    (hRange : ∀ v : P₀, f • v ∈ LinearMap.range A) (v : P₀) :
    A (companion f A hA hRange v) = f • v :=
  LinearMap.congr_fun (left_factor f A hA hRange) v

theorem right_factor_of_left (f : S) (A : P₁ →ₗ[S] P₀) (hA : Function.Injective A)
    (B : P₀ →ₗ[S] P₁) (h : A.comp B = f • LinearMap.id) :
    B.comp A = f • LinearMap.id := by
  ext u
  apply hA
  change A (B (A u)) = A (f • u)
  have hh : A (B (A u)) = f • A u := LinearMap.congr_fun h (A u)
  rw [hh, map_smul]

@[simp] theorem right_factor (f : S) (A : P₁ →ₗ[S] P₀) (hA : Function.Injective A)
    (hRange : ∀ v : P₀, f • v ∈ LinearMap.range A) :
    (companion f A hA hRange).comp A = f • LinearMap.id :=
  right_factor_of_left f A hA _ (left_factor f A hA hRange)

theorem companion_unique (f : S) (A : P₁ →ₗ[S] P₀) (hA : Function.Injective A)
    (B C : P₀ →ₗ[S] P₁) (hB : A.comp B = f • LinearMap.id)
    (hC : A.comp C = f • LinearMap.id) : B = C := by
  ext v
  apply hA
  exact (LinearMap.congr_fun hB v).trans (LinearMap.congr_fun hC v).symm

theorem unique_factorization_of_killed_presentation (f : S) (A : P₁ →ₗ[S] P₀)
    (hA : Function.Injective A) (π : P₀ →ₗ[S] M)
    (hExact : LinearMap.range A = LinearMap.ker π)
    (_hSurj : Function.Surjective π) (hKilled : ∀ m : M, f • m = 0) :
    ∃! B : P₀ →ₗ[S] P₁, A.comp B = f • LinearMap.id ∧ B.comp A = f • LinearMap.id := by
  let hRange := scalar_in_range f A π hExact hKilled
  refine ⟨companion f A hA hRange, ⟨left_factor f A hA hRange, right_factor f A hA hRange⟩, ?_⟩
  intro C hC
  exact companion_unique f A hA C _ hC.1 (left_factor f A hA hRange)

/-- A genuine module over S/(f), when restricted to S, is annihilated by f. -/
theorem quotient_module_killed (f : S)
    [Module (S ⧸ Ideal.span {f}) M] [IsScalarTower S (S ⧸ Ideal.span {f}) M]
    (m : M) : f • m = 0 := by
  have hf : (algebraMap S (S ⧸ Ideal.span {f})) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  rw [← one_smul (S ⧸ Ideal.span {f}) m, ← smul_assoc]
  change ((algebraMap S (S ⧸ Ideal.span {f})) f * 1) • m = 0
  rw [hf, zero_mul, zero_smul]

/-- The source proposition for a short exact sequence of finite free S-modules
ending in a module over the actual hypersurface quotient S/(f).
The finite free, regularity and nonunit hypotheses are not needed for this
specific companion construction. -/
theorem unique_factorization_of_short_exact (f : S)
    [Module (S ⧸ Ideal.span {f}) M] [IsScalarTower S (S ⧸ Ideal.span {f}) M]
    (A : P₁ →ₗ[S] P₀) (π : P₀ →ₗ[S] M) (hA : Function.Injective A)
    (hExact : LinearMap.range A = LinearMap.ker π) (hSurj : Function.Surjective π) :
    ∃! B : P₀ →ₗ[S] P₁, A.comp B = f • LinearMap.id ∧ B.comp A = f • LinearMap.id :=
  unique_factorization_of_killed_presentation f A hA π hExact hSurj
    (quotient_module_killed f)

end MathLibrary.HomologicalAlgebra.ShortExactMatrixFactorization
