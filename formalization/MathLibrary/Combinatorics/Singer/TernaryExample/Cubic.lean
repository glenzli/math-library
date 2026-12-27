import MathLibrary.Combinatorics.Singer.QuotientIntersection.TraceCosets
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.AdjoinRoot

/-!
# Trace coordinates in the ternary Singer example

The concrete field is obtained by adjoining a root of `X^3 - X - 1` over `ZMod 3`.
The trace and the second trace after multiplication by the root read off two
separate coordinates of the same power basis.
-/

open Module Polynomial
open scoped Pointwise

namespace MathLibrary.Combinatorics.Singer.TernaryExample

open QuotientIntersection

noncomputable section

abbrev K := ZMod 3

scoped instance ternary_prime : Fact (Nat.Prime 3) := ⟨by decide⟩

def cubic : K[X] := X ^ 3 - X - 1

private theorem cubic_degree : cubic.natDegree = 3 := by
  have hX : (X : K[X]).natDegree < ((X : K[X]) ^ 3).natDegree := by simp
  have h1 : (1 : K[X]).natDegree < ((X : K[X]) ^ 3 - X).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hX]
    simp
  rw [cubic, natDegree_sub_eq_left_of_natDegree_lt h1,
    natDegree_sub_eq_left_of_natDegree_lt hX]
  simp

/-- This polynomial has no root in the three-element field, hence is irreducible. -/
theorem cubic_irreducible : Irreducible cubic := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [cubic_degree]
  · intro a
    simp [IsRoot, cubic]

scoped instance cubic_irreducible_fact : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩

abbrev L := AdjoinRoot cubic

def beta : L := AdjoinRoot.root cubic

/-- The ordered basis `(1, β, β²)` of the indicated quotient field. -/
def cubic_basis : Basis (Fin 3) K L :=
  (AdjoinRoot.powerBasis cubic_irreducible.ne_zero).basis.reindex (finCongr cubic_degree)

theorem cubic_basis_apply (i : Fin 3) : cubic_basis i = beta ^ (i : ℕ) := by
  rw [cubic_basis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

scoped instance cubic_finite_dimensional : FiniteDimensional K L := Module.Finite.of_basis cubic_basis

scoped instance cubic_finite : Finite L := Module.finite_of_finite K

theorem cubic_finrank : Module.finrank K L = 3 := by
  simpa using Module.finrank_eq_card_basis cubic_basis

theorem cubic_card : Nat.card L = 27 := by
  rw [Nat.card_congr cubic_basis.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]
  decide

theorem beta_cube : beta ^ 3 = beta + 1 := by
  have h : beta ^ 3 - beta - 1 = 0 := by
    have root_eq := AdjoinRoot.eval₂_root cubic
    change (X ^ 3 - X - 1 : K[X]).eval₂ (AdjoinRoot.of cubic) beta = 0 at root_eq
    rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one] at root_eq
    exact root_eq
  linear_combination h

private theorem char_three : (3 : L) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap K L) (show (3 : K) = 0 from by decide)

theorem beta_nine : beta ^ 9 = beta + 2 := by
  calc
    beta ^ 9 = (beta ^ 3) ^ 3 := by rw [← pow_mul]
    _ = (beta + 1) ^ 3 := by rw [beta_cube]
    _ = beta ^ 3 + 1 := by linear_combination (beta ^ 2 + beta) * char_three
    _ = beta + 2 := by rw [beta_cube]; ring

private theorem trace_image (x : L) :
    algebraMap K L (Algebra.trace K L x) = x + x ^ 3 + x ^ 9 := by
  simpa [cubic_finrank, Finset.sum_range_succ, Nat.card_eq_fintype_card, add_assoc, add_comm] using
    FiniteField.algebraMap_trace_eq_sum_pow K L x

theorem trace_one : Algebra.trace K L 1 = 0 := by
  apply (algebraMap K L).injective
  rw [trace_image]
  simp only [one_pow, map_zero]
  linear_combination char_three

theorem trace_beta : Algebra.trace K L beta = 0 := by
  apply (algebraMap K L).injective
  rw [trace_image, beta_cube, beta_nine, map_zero]
  linear_combination (beta + 1) * char_three

theorem trace_beta_sq : Algebra.trace K L (beta ^ 2) = 2 := by
  apply (algebraMap K L).injective
  rw [trace_image, show (beta ^ 2) ^ 3 = (beta ^ 3) ^ 2 by rw [← pow_mul, ← pow_mul],
    show (beta ^ 2) ^ 9 = (beta ^ 9) ^ 2 by rw [← pow_mul, ← pow_mul], beta_cube, beta_nine, map_ofNat]
  linear_combination (beta ^ 2 + 2 * beta + 1) * char_three

private theorem cubic_coordinates (x : L) :
    (cubic_basis.repr x 0) • (1 : L) + (cubic_basis.repr x 1) • beta +
      (cubic_basis.repr x 2) • beta ^ 2 = x := by
  simpa [Fin.sum_univ_three, cubic_basis_apply, add_assoc] using cubic_basis.sum_repr x

private theorem trace_linear_combination (a b c : K) :
    Algebra.trace K L (a • (1 : L) + b • beta + c • beta ^ 2) = 2 * c := by
  simp [trace_one, trace_beta, trace_beta_sq, smul_eq_mul, mul_comm]

/-- Trace is twice the coefficient of `β²`. -/
theorem trace_coordinates (x : L) : Algebra.trace K L x = 2 * cubic_basis.repr x 2 := by
  conv_lhs => rw [← cubic_coordinates x, trace_linear_combination]

private theorem beta_mul_linear_combination (a b c : K) :
    beta * (a • (1 : L) + b • beta + c • beta ^ 2) =
      c • (1 : L) + (a + c) • beta + b • beta ^ 2 := by
  simp only [Algebra.smul_def, map_add]
  linear_combination algebraMap K L c * beta_cube

/-- Trace after multiplication by `β` is twice the coefficient of `β`. -/
theorem trace_beta_coordinates (x : L) :
    Algebra.trace K L (beta * x) = 2 * cubic_basis.repr x 1 := by
  conv_lhs => rw [← cubic_coordinates x, beta_mul_linear_combination, trace_linear_combination]

private def kernel_generators : Fin 2 → L := ![1, beta]

private theorem kernel_generators_independent : LinearIndependent K kernel_generators := by
  let inclusion : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hinj : Function.Injective inclusion := Fin.castLE_injective _
  convert cubic_basis.linearIndependent.comp inclusion hinj using 1
  ext i
  fin_cases i <;> simp [kernel_generators, inclusion, cubic_basis_apply]

private theorem kernel_generators_span :
    Submodule.span K (Set.range kernel_generators) = (Algebra.trace K L).ker := by
  have hone : (1 : L) ∈ Submodule.span K (Set.range kernel_generators) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hbeta : beta ∈ Submodule.span K (Set.range kernel_generators) :=
    Submodule.subset_span ⟨1, rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i <;> simp [kernel_generators, trace_one, trace_beta]
  · intro x hx
    have h := (trace_coordinates x).symm.trans (LinearMap.mem_ker.mp hx)
    have h₂ : cubic_basis.repr x 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by decide)
    rw [← cubic_coordinates x, h₂, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hone) (Submodule.smul_mem _ _ hbeta)

/-- An actual basis of the trace-zero subspace, with underlying vectors `1` and `β`. -/
def trace_kernel_basis : Basis (Fin 2) K (Algebra.trace K L).ker :=
  (Basis.span kernel_generators_independent).map (LinearEquiv.ofEq _ _ kernel_generators_span)

theorem trace_kernel_basis_vectors :
    (trace_kernel_basis 0 : L) = 1 ∧ (trace_kernel_basis 1 : L) = beta := by
  constructor
  · change ((Basis.span kernel_generators_independent) 0 : L) = 1
    exact Basis.coe_span_apply kernel_generators_independent 0
  · change ((Basis.span kernel_generators_independent) 1 : L) = beta
    exact Basis.coe_span_apply kernel_generators_independent 1

/-- The two trace equations cut out exactly the line over the base field through `1`. -/
theorem common_trace_kernel (x : L) :
    Algebra.trace K L x = 0 ∧ Algebra.trace K L (beta * x) = 0 ↔
      x ∈ Set.range (algebraMap K L) := by
  constructor
  · rintro ⟨hx, hb⟩
    rw [trace_coordinates] at hx
    rw [trace_beta_coordinates] at hb
    have h₁ := (mul_eq_zero.mp hb).resolve_left (show (2 : K) ≠ 0 by decide)
    have h₂ := (mul_eq_zero.mp hx).resolve_left (show (2 : K) ≠ 0 by decide)
    refine ⟨cubic_basis.repr x 0, ?_⟩
    symm
    simpa [h₁, h₂, Algebra.smul_def] using (cubic_coordinates x).symm
  · rintro ⟨c, rfl⟩
    have h : algebraMap K L c = c • (1 : L) := by simp [Algebra.smul_def]
    rw [h]
    simp [trace_one, trace_beta, Algebra.mul_smul_comm]

private theorem beta_ne_zero : beta ≠ 0 := by
  intro h
  have hbad : (0 : L) = 1 := by simpa [h] using beta_cube
  exact zero_ne_one hbad

def beta_unit : Lˣ := Units.mk0 beta beta_ne_zero

/-- The intersection of the trace-zero projective set and the indicated translate is `{1}`. -/
theorem trace_coset_intersection :
    trace_zero_cosets K L ∩ (unit_class K L beta_unit)⁻¹ • trace_zero_cosets K L = {1} := by
  ext g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (base_units K L) g
  change unit_class K L x ∈
      trace_zero_cosets K L ∩ (unit_class K L beta_unit)⁻¹ • trace_zero_cosets K L ↔
    unit_class K L x ∈ ({1} : Set (SingerQuotient K L))
  rw [← map_inv, unit_class_mem_inter_translate_iff, Set.mem_singleton_iff,
    unit_class_eq_one_iff]
  simpa [beta_unit] using common_trace_kernel (x : L)

/-- The ordered pair `(1, [β])` belongs to `C²` and realizes the required quotient. -/
theorem trace_coset_pair :
    (1 : SingerQuotient K L) ∈ trace_zero_cosets K L ∧
      unit_class K L beta_unit ∈ trace_zero_cosets K L ∧
      (1 : SingerQuotient K L) * (unit_class K L beta_unit)⁻¹ = (unit_class K L beta_unit)⁻¹ := by
  refine ⟨?_, (unit_class_mem_trace_zero_cosets_iff K L beta_unit).mpr trace_beta, ?_⟩
  · simpa using (unit_class_mem_trace_zero_cosets_iff K L (1 : Lˣ)).mpr trace_one
  · exact one_mul ((unit_class K L beta_unit)⁻¹)

end

end MathLibrary.Combinatorics.Singer.TernaryExample
