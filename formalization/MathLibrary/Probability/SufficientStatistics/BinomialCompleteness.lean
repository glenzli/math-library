import MathLibrary.Probability.SufficientStatistics.FiniteOptimality
import MathLibrary.Probability.SufficientStatistics.BernoulliSufficiency
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators ENNReal NNReal

namespace MathLibrary.Probability.SufficientStatistics

open MathLibrary.Probability.DiscreteDistributions

noncomputable section

/-- The finite Bernoulli likelihood polynomial after division by the common failure factor. -/
def binomialMomentPolynomial {n : ℕ} (b : Fin (n+1) → ℝ) : ℝ[X] :=
  ∑ s : Fin (n+1), monomial (s : ℕ) (b s * (n.choose (s : ℕ) : ℝ))

@[simp] theorem binomialMomentPolynomial_coeff {n : ℕ} (b : Fin (n+1) → ℝ) (s : Fin (n+1)) :
    (binomialMomentPolynomial b).coeff (s : ℕ) = b s * (n.choose (s : ℕ) : ℝ) := by
  rw [binomialMomentPolynomial, finset_sum_coeff, Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    rw [coeff_monomial, if_neg]
    exact fun h ↦ hj (Fin.ext h)
  · simp

theorem binomialMomentPolynomial_natDegree {n : ℕ} (b : Fin (n+1) → ℝ) :
    (binomialMomentPolynomial b).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [binomialMomentPolynomial, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial, if_neg]
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  omega

/-- Odds as a real number. All uses of the inverse transformation assume an interior parameter. -/
def bernoulliOdds (p : BernoulliParameter) : ℝ := (p.val : ℝ) / (1 - (p.val : ℝ))

theorem bernoulliOdds_injOn : InjOn bernoulliOdds {p | p.val < 1} := by
  intro p hp q hq h
  have hp' : (p.val : ℝ) < 1 := by exact_mod_cast hp
  have hq' : (q.val : ℝ) < 1 := by exact_mod_cast hq
  have hProd := (div_eq_div_iff (sub_ne_zero.mpr hp'.ne') (sub_ne_zero.mpr hq'.ne')).mp h
  apply Subtype.ext
  have hEq : (p.val : ℝ) = (q.val : ℝ) := by linarith
  exact_mod_cast hEq

/-- Every positive real odds value comes from an interior Bernoulli parameter. -/
theorem bernoulliOdds_positive_surjective (z : ℝ) (hz : 0 < z) :
    ∃ p : BernoulliParameter, 0 < p.val ∧ p.val < 1 ∧ bernoulliOdds p = z := by
  have hz1 : 0 < 1+z := by positivity
  let p : ℝ≥0 := ⟨z/(1+z), (div_pos hz hz1).le⟩
  have hp0 : 0 < p := div_pos hz hz1
  have hp1 : p < 1 := (div_lt_one hz1).mpr (by linarith)
  refine ⟨⟨p,hp1.le⟩,hp0,hp1,?_⟩
  change (z/(1+z)) / (1 - z/(1+z)) = z
  have hq : 1 - z/(1+z) = 1/(1+z) := by field_simp; ring
  rw [hq]
  field_simp

/-- The zero-mean condition is exactly polynomial vanishing at the parameter odds. -/
theorem bernoulli_expectation_polynomial {n : ℕ} (b : Fin (n+1) → ℝ) (p : BernoulliParameter)
    (hp : p.val < 1) :
    (∫ x, b (successCount x) ∂(bernoulliRecord n p).toMeasure) =
      (1-(p.val : ℝ))^n * (binomialMomentPolynomial b).eval (bernoulliOdds p) := by
  have hMap : (∫ x, b (successCount x) ∂(bernoulliRecord n p).toMeasure) =
      ∫ s, b s ∂((bernoulliRecord n p).map successCount).toMeasure := by
    rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hMap, PMF.integral_eq_sum, binomialMomentPolynomial, eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [eval_monomial, smul_eq_mul, ← fiberMass_eq_map]
  rw [bernoulli_fiber_mass, bernoulliOdds, div_pow]
  have hs : (s : ℕ) ≤ n := Nat.lt_succ_iff.mp s.isLt
  have hn : (1-(p.val : ℝ))^n = (1-(p.val : ℝ))^(n-(s : ℕ)) * (1-(p.val : ℝ))^(s : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hpr : (p.val : ℝ) < 1 := by exact_mod_cast hp
  rw [hn]
  field_simp [sub_ne_zero.mpr hpr.ne']

theorem bernoulli_polynomial_isRoot_iff {n : ℕ} (b : Fin (n+1) → ℝ) (p : BernoulliParameter)
    (hp : p.val < 1) :
    (binomialMomentPolynomial b).IsRoot (bernoulliOdds p) ↔
      (∫ x, b (successCount x) ∂(bernoulliRecord n p).toMeasure) = 0 := by
  have hp' : (p.val : ℝ) < 1 := by exact_mod_cast hp
  rw [IsRoot, bernoulli_expectation_polynomial b p hp, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (sub_ne_zero.mpr hp'.ne'))]

theorem binomialMomentPolynomial_eq_zero_iff {n : ℕ} (b : Fin (n+1) → ℝ) :
    binomialMomentPolynomial b = 0 ↔ ∀ s, b s = 0 := by
  constructor
  · intro h s
    have hc : (n.choose (s : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp s.isLt)).ne'
    have he := congrArg (fun f : ℝ[X] ↦ f.coeff (s : ℕ)) h
    dsimp only at he
    rw [binomialMomentPolynomial_coeff, coeff_zero, mul_eq_zero] at he
    exact he.resolve_right hc
  · intro h
    simp [binomialMomentPolynomial, h]

private theorem binomial_complete_of_positive_odds {Θ : Type*} {n : ℕ}
    (P : Θ → BernoulliParameter)
    (hP : ∀ z : ℝ, 0 < z → ∃ θ, (P θ).val < 1 ∧ bernoulliOdds (P θ) = z) :
    Complete (bernoulliRecord n ∘ P) (successCount (n := n)) := by
  intro b hb s _
  apply (binomialMomentPolynomial_eq_zero_iff b).mp _ s
  apply (binomialMomentPolynomial b).eq_zero_of_infinite_isRoot
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro z hz
  obtain ⟨θ,hθ,he⟩ := hP z hz
  change (binomialMomentPolynomial b).IsRoot z
  rw [← he]
  exact (bernoulli_polynomial_isRoot_iff b (P θ) hθ).mpr (hb θ)

/-- The binomial count is complete for the full closed parameter interval. -/
theorem bernoulli_successCount_complete_closed (n : ℕ) :
    Complete (bernoulliRecord n) (successCount (n := n)) := by
  apply binomial_complete_of_positive_odds (fun p ↦ p)
  intro z hz
  obtain ⟨p,_,hq,he⟩ := bernoulliOdds_positive_surjective z hz
  exact ⟨p,hq,he⟩

/-- The same completeness holds when both boundary parameters are omitted. -/
theorem bernoulli_successCount_complete_open (n : ℕ) :
    Complete (fun p : {p : BernoulliParameter // 0 < p.val ∧ p.val < 1} ↦ bernoulliRecord n p.val)
      (successCount (n := n)) := by
  apply binomial_complete_of_positive_odds Subtype.val
  intro z hz
  obtain ⟨p,hp,hq,he⟩ := bernoulliOdds_positive_surjective z hz
  exact ⟨⟨p,hp,hq⟩,hq,he⟩

/-- Sufficiency is preserved when the allowed Bernoulli parameters are restricted. -/
theorem bernoulli_successCount_sufficient_restrict (n : ℕ) (P : Set BernoulliParameter) :
    Sufficient (fun p : P ↦ bernoulliRecord n p.val) (successCount (n := n)) := by
  obtain ⟨K,hK⟩ := bernoulli_successCount_sufficient n
  exact ⟨K,fun p ↦ hK p.val⟩

private theorem polynomial_from_normalized_coefficients {n : ℕ} (Q : ℝ[X])
    (hQ : Q.natDegree ≤ n) :
    binomialMomentPolynomial (fun s : Fin (n+1) ↦ Q.coeff (s : ℕ) / (n.choose (s : ℕ) : ℝ)) = Q := by
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ n
  · let s : Fin (n+1) := ⟨k, Nat.lt_succ_iff.mpr hk⟩
    change _root_.Polynomial.coeff _ (s : ℕ) = _
    rw [binomialMomentPolynomial_coeff]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  · have hLarge : n < k := lt_of_not_ge hk
    rw [coeff_eq_zero_of_natDegree_lt ((binomialMomentPolynomial_natDegree _).trans_lt hLarge),
      coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hLarge)]

/-- The exact number of distinct interior parameters needed for completeness. A smaller finite
 set gives a nonzero polynomial from the linear factors at its parameter odds. -/
theorem bernoulli_successCount_complete_restrict_iff (n : ℕ) (P : Set BernoulliParameter)
    (hP : P.Nonempty) (hOpen : ∀ p ∈ P, 0 < p.val ∧ p.val < 1) :
    Complete (fun p : P ↦ bernoulliRecord n p.val) (successCount (n := n)) ↔ (n : ℕ∞) < P.encard := by
  classical
  constructor
  · intro hC
    by_contra! hSize
    have hFin := Set.finite_of_encard_le_coe hSize
    have hCard : hFin.toFinset.card ≤ n := by
      rw [hFin.encard_eq_coe_toFinset_card] at hSize
      exact_mod_cast hSize
    let Q : ℝ[X] := ∏ p ∈ hFin.toFinset, (X - C (bernoulliOdds p))
    have hMonic : Q.Monic := monic_prod_of_monic _ _ (fun p _ ↦ monic_X_sub_C (bernoulliOdds p))
    have hDeg : Q.natDegree ≤ n := by
      dsimp [Q]
      rw [natDegree_prod_of_monic hFin.toFinset (fun p ↦ X - C (bernoulliOdds p))
        (fun p _ ↦ monic_X_sub_C (bernoulliOdds p))]
      simpa using hCard
    let b : Fin (n+1) → ℝ := fun s ↦ Q.coeff (s : ℕ) / (n.choose (s : ℕ) : ℝ)
    have hRecons : binomialMomentPolynomial b = Q := polynomial_from_normalized_coefficients Q hDeg
    have hMean (p : P) : (∫ x, b (successCount x) ∂(bernoulliRecord n p.val).toMeasure) = 0 := by
      apply (bernoulli_polynomial_isRoot_iff b p.val (hOpen p.val p.property).2).mp
      rw [hRecons, IsRoot, show Q = _ from rfl, eval_prod]
      apply Finset.prod_eq_zero (i := p.val) (hFin.mem_toFinset.mpr p.property)
      simp
    obtain ⟨p,hp⟩ := hP
    have hB (s : Fin (n+1)) : b s = 0 := hC b hMean s
      ⟨⟨p,hp⟩,bernoulli_fiber_mass_pos p (hOpen p hp).1 (hOpen p hp).2 s⟩
    exact hMonic.ne_zero (hRecons.symm.trans ((binomialMomentPolynomial_eq_zero_iff b).mpr hB))
  · intro hSize b hb s _
    apply (binomialMomentPolynomial_eq_zero_iff b).mp _ s
    let Q := binomialMomentPolynomial b
    by_contra hz
    have hMaps : MapsTo bernoulliOdds P (Q.roots.toFinset : Set ℝ) := by
      intro p hp
      exact Multiset.mem_toFinset.mpr ((mem_roots hz).mpr
        ((bernoulli_polynomial_isRoot_iff b p (hOpen p hp).2).mpr (hb ⟨p,hp⟩)))
    have hLe := encard_le_encard_of_injOn hMaps (bernoulliOdds_injOn.mono fun p hp ↦ (hOpen p hp).2)
    have hBound : Q.roots.toFinset.card ≤ n :=
      (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans (binomialMomentPolynomial_natDegree b))
    have hFinset : (Q.roots.toFinset : Set ℝ).encard ≤ (n : ℕ∞) := by
      simpa only [Set.encard_coe_eq_coe_finsetCard] using (show (Q.roots.toFinset.card : ℕ∞) ≤ n by exact_mod_cast hBound)
    exact (not_lt_of_ge (hLe.trans hFinset)) hSize

end
end MathLibrary.Probability.SufficientStatistics
