import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! # Hermite interpolation at distinct real nodes -/

open Polynomial
open scoped Function

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private theorem eq_zero_of_double_nodes {n : ℕ} {nodes : Fin n → ℝ}
    (distinct : Function.Injective nodes) {p : ℝ[X]} (degree : p.degree < (2 * n : ℕ))
    (values : ∀ i, p.eval (nodes i) = 0)
    (slopes : ∀ i, p.derivative.eval (nodes i) = 0) : p = 0 := by
  classical
  by_contra hp
  let factors : Fin n → ℝ[X] := fun i => (X - C (nodes i)) ^ 2
  have coprime : Pairwise (IsCoprime on factors) := by
    intro i j hij
    exact (pairwise_coprime_X_sub_C distinct hij).pow
  have divisibility : (∏ i, factors i) ∣ p :=
    Fintype.prod_dvd_of_coprime coprime fun i =>
      (le_rootMultiplicity_iff hp).mp
        ((one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨values i, slopes i⟩)
  have productDegree : (∏ i, factors i).natDegree = 2 * n := by
    rw [natDegree_prod_of_monic Finset.univ factors
      (fun i _ => (monic_X_sub_C (nodes i)).pow 2)]
    simp [factors, natDegree_pow, Nat.mul_comm]
  exact (not_le_of_gt ((natDegree_lt_iff_degree_lt hp).mpr degree))
    (productDegree ▸ natDegree_le_of_dvd divisibility hp)

private def hermiteData {n : ℕ} (nodes : Fin n → ℝ) :
    degreeLT ℝ (2 * n) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  (LinearMap.pi fun i => (leval (nodes i)).comp (degreeLT ℝ (2 * n)).subtype).prod
    (LinearMap.pi fun i =>
      ((leval (nodes i)).comp derivative).comp (degreeLT ℝ (2 * n)).subtype)

private theorem hermiteData_injective {n : ℕ} {nodes : Fin n → ℝ}
    (distinct : Function.Injective nodes) : Function.Injective (hermiteData nodes) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun p h => Subtype.ext ?_
  have values (i : Fin n) : (p : ℝ[X]).eval (nodes i) = 0 :=
    congrFun (congrArg Prod.fst h) i
  have slopes (i : Fin n) : (p : ℝ[X]).derivative.eval (nodes i) = 0 :=
    congrFun (congrArg Prod.snd h) i
  exact eq_zero_of_double_nodes distinct (mem_degreeLT.mp p.property) values slopes

/-- Math Workspace anchor: h-291b0ed26e7df595
The real polynomial of degree at most `2*n-1` matching both data sets exists uniquely. -/
theorem existsUnique_hermite_interpolant {n : ℕ} (positive : 0 < n) {nodes : Fin n → ℝ}
    (distinct : Function.Injective nodes) (values slopes : Fin n → ℝ) :
    ∃! p : ℝ[X], p.natDegree ≤ 2 * n - 1 ∧
      (∀ i, p.eval (nodes i) = values i) ∧ (∀ i, p.derivative.eval (nodes i) = slopes i) := by
  have degree_iff (p : ℝ[X]) : p ∈ degreeLT ℝ (2 * n) ↔ p.natDegree ≤ 2 * n - 1 := by
    by_cases hp : p = 0
    · subst p
      simp
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hp]
    omega
  let e := degreeLTEquiv ℝ (2 * n)
  letI : FiniteDimensional ℝ (degreeLT ℝ (2 * n)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have dimension : Module.finrank ℝ (degreeLT ℝ (2 * n)) =
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
    rw [e.finrank_eq, Module.finrank_prod]
    simp [Nat.two_mul]
  have injective := hermiteData_injective distinct
  have surjective := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp injective
  obtain ⟨p, hp⟩ := surjective (values, slopes)
  refine ⟨(p : ℝ[X]), ⟨(degree_iff _).mp p.property, ?_, ?_⟩, ?_⟩
  · intro i
    exact congrFun (congrArg Prod.fst hp) i
  · intro i
    exact congrFun (congrArg Prod.snd hp) i
  · intro q hq
    let q' : degreeLT ℝ (2 * n) := ⟨q, (degree_iff _).mpr hq.1⟩
    have data : hermiteData nodes q' = (values, slopes) :=
      Prod.ext (funext hq.2.1) (funext hq.2.2)
    exact congrArg Subtype.val (injective (data.trans hp.symm))

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
