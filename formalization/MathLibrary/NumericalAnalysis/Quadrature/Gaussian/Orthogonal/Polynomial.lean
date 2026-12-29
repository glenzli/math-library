import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Foundations.Rules
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Topology.Order.IntermediateValue

/-! # The weighted monic orthogonal polynomial and its simple interior roots -/

open Polynomial
open UniqueFactorizationMonoid

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- Math Workspace anchor: h-62b651160661c65f
Orthogonality is to the entire real polynomial space of strictly lower degree. -/
structure OrthogonalMonic {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (n : ℕ) (p : ℝ[X]) : Prop where
  monic : p.Monic
  natDegree : p.natDegree = n
  orthogonal : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → weightedPairing weight p q = 0

theorem OrthogonalMonic.degree {w : ℝ → ℝ} {a b : ℝ} {weight : PositiveWeight w a b}
    {n : ℕ} {p : ℝ[X]} (orthogonal : OrthogonalMonic weight n p) : p.degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree orthogonal.monic.ne_zero, orthogonal.natDegree]

/-- Two monic polynomials of the same prescribed degree that are orthogonal to the lower space
are equal, by testing the difference against itself. -/
theorem OrthogonalMonic.unique {w : ℝ → ℝ} {a b : ℝ} {weight : PositiveWeight w a b}
    {n : ℕ} {p q : ℝ[X]} (hp : OrthogonalMonic weight n p) (hq : OrthogonalMonic weight n q) : p = q := by
  have d_lt : (p - q).degree < (n : WithBot ℕ) := by
    rw [← hp.degree]
    exact degree_sub_lt (hp.degree.trans hq.degree.symm) hp.monic.ne_zero
      (hp.monic.leadingCoeff.trans hq.monic.leadingCoeff.symm)
  apply sub_eq_zero.mp
  by_contra nonzero
  have positive := (weightedPairing_comm_pos weight).2 (p - q) nonzero
  have vanishes : weightedPairing weight (p - q) (p - q) = 0 := calc
    weightedPairing weight (p - q) (p - q) =
        weightedPairing weight p (p - q) - weightedPairing weight q (p - q) :=
      DFunLike.congr_fun ((weightedPairing weight).map_sub p q) (p - q)
    _ = 0 := by rw [hp.orthogonal _ d_lt, hq.orthogonal _ d_lt, sub_self]
  exact positive.ne' vanishes

/-- The restricted moment form maps the lower-degree polynomial space bijectively to its dual. -/
private theorem restricted_pairing_surjective {w : ℝ → ℝ} {a b : ℝ}
    (weight : PositiveWeight w a b) (n : ℕ) :
    Function.Surjective ((weightedPairing weight).restrict (degreeLT ℝ n)) := by
  let S := degreeLT ℝ n
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective
    (degreeLTEquiv ℝ n).toLinearMap (degreeLTEquiv ℝ n).injective
  let gram : S →ₗ[ℝ] Module.Dual ℝ S := (weightedPairing weight).restrict S
  have injective : Function.Injective gram := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro p hp
    change p = 0
    by_contra p_ne
    have coerced_ne : (p : ℝ[X]) ≠ 0 := fun equal => p_ne (Subtype.ext equal)
    have positive := (weightedPairing_comm_pos weight).2 (p : ℝ[X]) coerced_ne
    have equation := DFunLike.congr_fun (LinearMap.mem_ker.mp hp) p
    exact positive.ne' equation
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := S)).symm).mp injective

/-- Math Workspace anchor: h-62b651160661c65f
A monic orthogonal polynomial exists uniquely for every degree. The lower-degree correction
solves the finite-dimensional moment system for the top monomial. -/
theorem orthogonal_monic_exists_unique {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (n : ℕ) : ∃! p : ℝ[X], OrthogonalMonic weight n p := by
  let top : ℝ[X] := X ^ n
  let S := degreeLT ℝ n
  let moments : Module.Dual ℝ S := (weightedPairing weight top).comp S.subtype
  obtain ⟨correction, matched⟩ := restricted_pairing_surjective weight n moments
  let p := top - (correction : ℝ[X])
  have lower : (correction : ℝ[X]).degree < (n : WithBot ℕ) := mem_degreeLT.mp correction.2
  have top_degree : top.degree = (n : WithBot ℕ) := Polynomial.degree_X_pow n
  have lower_top : (correction : ℝ[X]).degree < top.degree := by rwa [top_degree]
  have actual_degree : p.degree = (n : WithBot ℕ) := (degree_sub_eq_left_of_degree_lt lower_top).trans top_degree
  have prop : OrthogonalMonic weight n p := by
    refine ⟨monic_X_pow_sub lower, natDegree_eq_of_degree_eq_some actual_degree, ?_⟩
    intro q q_lower
    let q' : S := ⟨q, mem_degreeLT.mpr q_lower⟩
    have moment_eq : weightedPairing weight (correction : ℝ[X]) q = weightedPairing weight top q :=
      DFunLike.congr_fun matched q'
    change weightedPairing weight (top - (correction : ℝ[X])) q = 0
    rw [map_sub, LinearMap.sub_apply, moment_eq, sub_self]
  exact ⟨p, prop, fun q hq => hq.unique prop⟩

/-- Math Workspace anchor: h-62b651160661c65f
The actual uniquely determined monic polynomial for the given weight and degree. -/
def orthogonalPolynomial {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) : ℝ[X] :=
  (orthogonal_monic_exists_unique weight n).exists.choose

theorem orthogonalPolynomial_spec {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) :
    OrthogonalMonic weight n (orthogonalPolynomial weight n) :=
  (orthogonal_monic_exists_unique weight n).exists.choose_spec

private theorem no_nonnegative_factor {w : ℝ → ℝ} {a b : ℝ} {weight : PositiveWeight w a b}
    {n : ℕ} {p d q : ℝ[X]} (orthogonal : OrthogonalMonic weight n p)
    (factors : p = d * q) (nonconstant : 0 < d.natDegree)
    (nonnegative : ∀ t ∈ Set.Ioo a b, 0 ≤ d.eval t) : False := by
  have d_ne : d ≠ 0 := ne_zero_of_natDegree_gt nonconstant
  have q_ne : q ≠ 0 := by
    intro zero
    exact orthogonal.monic.ne_zero (by simp [factors, zero])
  have degree_sum : n = d.natDegree + q.natDegree := by
    rw [← orthogonal.natDegree, factors, natDegree_mul d_ne q_ne]
  have q_lt : q.degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree q_ne]
    exact_mod_cast (show q.natDegree < n by omega)
  have positive : 0 < polynomialIntegral weight (p * q) := by
    apply polynomialIntegral_pos_of_nonneg weight (mul_ne_zero orthogonal.monic.ne_zero q_ne)
    intro t ht
    rw [factors, eval_mul, eval_mul, mul_assoc]
    exact mul_nonneg (nonnegative t ht) (mul_self_nonneg _)
  exact positive.ne' (orthogonal.orthogonal q q_lt)

private theorem nonconstant_factor_has_interior_root {w : ℝ → ℝ} {a b : ℝ}
    {weight : PositiveWeight w a b} {n : ℕ} {p d : ℝ[X]} (orthogonal : OrthogonalMonic weight n p)
    (nonconstant : 0 < d.natDegree) (divides : d ∣ p) :
    ∃ t ∈ Set.Ioo a b, d.IsRoot t := by
  by_contra! root_free
  obtain ⟨q, factors⟩ := divides
  obtain ⟨c, hc⟩ := Set.nonempty_Ioo.mpr weight.ordered
  have no_zero (t : ℝ) (ht : t ∈ Set.Ioo a b) : d.eval t ≠ 0 := root_free t ht
  rcases lt_or_gt_of_ne (no_zero c hc) with negative | positive
  · have sign (t : ℝ) (ht : t ∈ Set.Ioo a b) : 0 ≤ (-d).eval t := by
      rw [eval_neg, neg_nonneg]
      by_contra! positive_t
      obtain ⟨x, hx, zero⟩ := isPreconnected_Ioo.intermediate_value hc ht d.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (d.eval c) (d.eval t) from ⟨negative.le, positive_t.le⟩)
      exact no_zero x hx zero
    exact no_nonnegative_factor orthogonal (show p = (-d) * (-q) by rw [neg_mul_neg, factors])
      (by simpa using nonconstant) sign
  · have sign (t : ℝ) (ht : t ∈ Set.Ioo a b) : 0 ≤ d.eval t := by
      by_contra! negative_t
      obtain ⟨x, hx, zero⟩ := isPreconnected_Ioo.intermediate_value ht hc d.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (d.eval t) (d.eval c) from ⟨negative_t.le, positive.le⟩)
      exact no_zero x hx zero
    exact no_nonnegative_factor orthogonal factors nonconstant sign

/-- The positive weighted pairing forces every irreducible factor to have a real root. -/
private theorem OrthogonalMonic.splits {w : ℝ → ℝ} {a b : ℝ} {weight : PositiveWeight w a b}
    {n : ℕ} {p : ℝ[X]} (orthogonal : OrthogonalMonic weight n p) : p.Splits := by
  classical
  obtain ⟨u, factorization⟩ := factors_prod orthogonal.monic.ne_zero
  rw [← factorization]
  refine (Splits.multisetProd (fun g hg => ?_)).mul u.isUnit.splits
  have irreducible : Irreducible g := irreducible_of_factor g hg
  obtain ⟨x, _, is_root⟩ := nonconstant_factor_has_interior_root orthogonal irreducible.natDegree_pos
    (dvd_of_mem_factors hg)
  apply Splits.of_natDegree_eq_one
  by_contra wrong
  exact irreducible.not_isRoot_of_natDegree_ne_one wrong is_root

/-- Math Workspace anchor: h-8b121b9c88f9025e
Every root is in the open interval and has multiplicity one, and the distinct root set
has the full polynomial degree as its cardinality. -/
theorem OrthogonalMonic.interior_simple_roots {w : ℝ → ℝ} {a b : ℝ} {weight : PositiveWeight w a b}
    {n : ℕ} {p : ℝ[X]} (orthogonal : OrthogonalMonic weight n p) :
    p.roots.toFinset.card = n ∧ ∀ x ∈ p.roots.toFinset,
      x ∈ Set.Ioo a b ∧ p.rootMultiplicity x = 1 := by
  classical
  have p_ne := orthogonal.monic.ne_zero
  have multiplicity_bound (r : ℝ) : p.rootMultiplicity r ≤ 1 := by
    by_contra! repeated
    have divides : (X - C r) ^ 2 ∣ p := (le_rootMultiplicity_iff p_ne).mp (by omega)
    obtain ⟨q, factors⟩ := divides
    exact no_nonnegative_factor orthogonal factors (by simp) (fun t _ => by
      rw [eval_pow]
      exact sq_nonneg _)
  have no_duplicates : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [count_roots]
    exact multiplicity_bound x
  refine ⟨by rw [Multiset.toFinset_card_of_nodup no_duplicates, ← orthogonal.splits.natDegree_eq_card_roots,
    orthogonal.natDegree], ?_⟩
  intro x hx
  have p_root : p.IsRoot x := (mem_roots p_ne).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨y, hy, linear_root⟩ := nonconstant_factor_has_interior_root orthogonal
    (d := X - C x) (by simp) (dvd_iff_isRoot.mpr p_root)
  have y_eq : y = x := by simpa only [Polynomial.IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] using linear_root
  refine ⟨y_eq ▸ hy, le_antisymm (multiplicity_bound x) ?_⟩
  exact (le_rootMultiplicity_iff p_ne).mpr (by
    simpa only [pow_one] using dvd_iff_isRoot.mpr p_root)

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
