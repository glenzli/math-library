import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.RadialPoint
import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.AnnulusPoints
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The geometric series at the inner boundary

The finite Laurent sums have tails of quotient norm one. Their pointwise
evaluations converge exactly off the inner boundary.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u v

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {a : K}

noncomputable local instance boundaryCommRing : CommRing (AnnulusAlgebra a) :=
  Ideal.Quotient.commRing (annulusIdeal a)

noncomputable local instance boundaryAddCommGroup : AddCommGroup (AnnulusAlgebra a) :=
  (Ideal.Quotient.commRing (annulusIdeal a)).toAddCommGroup

noncomputable local instance boundaryAddCommMonoid : AddCommMonoid (AnnulusAlgebra a) :=
  (Ideal.Quotient.commRing (annulusIdeal a)).toAddCommGroup.toAddCommMonoid

/-- The partial sum of the positive powers of the second annulus coordinate. -/
noncomputable def boundaryGeometricPartialSum (a : K) (N : ℕ) : AnnulusAlgebra a :=
  ∑ n ∈ Finset.range N, annulusU a ^ (n + 1)

private theorem include_u_monomial (h0 : a ≠ 0) (n : ℕ) :
    annulusLaurentInclude h0
        (LaurentPolynomial.C (a ^ n) * LaurentPolynomial.T (-(n : ℤ))) =
      annulusU a ^ n := by
  calc
    _ = annulusLaurentInclude h0 ((LaurentPolynomial.C a * LaurentPolynomial.T (-1)) ^ n) := by
      rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_neg_one]
    _ = _ := by rw [map_pow, annulusLaurentInclude_U h0]

private theorem include_u_sum (h0 : a ≠ 0) (S : Finset ℕ) :
    annulusLaurentInclude h0 (∑ n ∈ S,
        LaurentPolynomial.C (a ^ (n + 1)) * LaurentPolynomial.T (-(↑(n + 1) : ℤ))) =
      ∑ n ∈ S, annulusU a ^ (n + 1) := by
  refine (map_sum (annulusLaurentInclude h0) _ S).trans ?_
  exact Finset.sum_congr rfl (fun n _ => include_u_monomial h0 (n + 1))

/--
Math Workspace anchor: #h-7624c3310c3b5f90

The partial sum is exactly the Laurent polynomial with terms aᵐT⁻ᵐ for 1 ≤ m ≤ N.
-/
theorem boundary_geometric_laurent (h0 : a ≠ 0) (N : ℕ) :
    annulusLaurentInclude h0 (∑ n ∈ Finset.range N,
        LaurentPolynomial.C (a ^ (n + 1)) * LaurentPolynomial.T (-(↑(n + 1) : ℤ))) =
      boundaryGeometricPartialSum a N :=
  include_u_sum h0 (Finset.range N)

private theorem u_tail (N M : ℕ) (hNM : N ≤ M) :
    boundaryGeometricPartialSum a M - boundaryGeometricPartialSum a N =
      ∑ n ∈ Finset.Ico N M, annulusU a ^ (n + 1) :=
  (Finset.sum_Ico_eq_sub (fun n => annulusU a ^ (n + 1)) hNM).symm

omit [IsUltrametricDist K] in
private theorem u_sum_laurent_coeff (S : Finset ℕ) (m : ℕ) (hm : m ∈ S) :
    (∑ n ∈ S, LaurentPolynomial.C (a ^ (n + 1)) *
        LaurentPolynomial.T (-(↑(n + 1) : ℤ)) : LaurentPolynomial K) (-(↑(m + 1) : ℤ)) = a ^ (m + 1) := by
  simp only [← LaurentPolynomial.single_eq_C_mul_T]
  change (∑ n ∈ S, Finsupp.single (-(↑(n + 1) : ℤ)) (a ^ (n + 1)) : ℤ →₀ K)
      (-(↑(m + 1) : ℤ)) = a ^ (m + 1)
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single_of_mem m hm]
  · exact Finsupp.single_eq_same
  · intro n _ hnm
    rw [Finsupp.single_apply, if_neg (show -(↑(n + 1) : ℤ) ≠ -(↑(m + 1) : ℤ) by omega)]

section Norm

variable [CompleteSpace K] [small : Fact (‖a‖ < 1)]

noncomputable local instance boundarySeminormedCommRing : SeminormedCommRing (AnnulusAlgebra a) :=
  NormedCommRing.toSeminormedCommRing

noncomputable local instance boundarySeminormedAddCommGroup : SeminormedAddCommGroup (AnnulusAlgebra a) :=
  (inferInstance : NormedAddCommGroup (AnnulusAlgebra a)).toSeminormedAddCommGroup

private theorem radial_gauss_sum_le (h0 : a ≠ 0) (r : Radius a) (S : Finset ℕ)
    (f : ℕ → AnnulusAlgebra a) (b : ℝ) (hb : 0 ≤ b)
    (bound : ∀ n ∈ S, radialGauss r (f n) ≤ b) :
    radialGauss r (∑ n ∈ S, f n) ≤ b := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, radialGauss_zero] using hb
  | insert n S hn ih =>
    rw [Finset.sum_insert hn]
    refine (radialGauss_add_le h0 r _ _).trans (max_le ?_ ?_)
    · exact bound n (Finset.mem_insert_self _ _)
    · exact ih (fun m hm => bound m (Finset.mem_insert_of_mem hm))

/--
Math Workspace anchor: #h-7624c3310c3b5f90

The radial Gauss norm of a nonempty tail is its first monomial's weight.
-/
theorem boundary_geometric_radial_tail (h0 : a ≠ 0) (r : Radius a)
    {N M : ℕ} (hNM : N < M) :
    radialGauss r (boundaryGeometricPartialSum a M - boundaryGeometricPartialSum a N) =
      (‖a‖ / (r : ℝ)) ^ (N + 1) := by
  let s : ℝ := ‖a‖ / (r : ℝ)
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) (radialRadius_pos h0 r).le
  have hs1 : s ≤ 1 := (div_le_one (radialRadius_pos h0 r)).mpr r.property.1
  rw [u_tail N M hNM.le]
  apply le_antisymm
  · refine radial_gauss_sum_le h0 r (Finset.Ico N M) (fun n => annulusU a ^ (n + 1))
      (s ^ (N + 1)) (pow_nonneg hs0 _) ?_
    intro n hn
    have hp : radialGauss r (annulusU a ^ (n + 1)) = s ^ (n + 1) := by
      change (radialBerkovichPoint h0 r).seminorm (annulusU a ^ (n + 1)) = _
      rw [map_pow]
      change radialGauss r (annulusU a) ^ (n + 1) = _
      rw [radialGauss_U h0]
    rw [hp]
    exact pow_le_pow_of_le_one hs0 hs1 (Nat.succ_le_succ (Finset.mem_Ico.mp hn).1)
  · rw [← include_u_sum h0 (Finset.Ico N M), radialGauss_laurent h0]
    let p : LaurentPolynomial K := ∑ n ∈ Finset.Ico N M,
      LaurentPolynomial.C (a ^ (n + 1)) * LaurentPolynomial.T (-(↑(n + 1) : ℤ))
    have hN : N ∈ Finset.Ico N M := Finset.mem_Ico.mpr ⟨le_rfl, hNM⟩
    have hcoeff : p (-(↑(N + 1) : ℤ)) = a ^ (N + 1) :=
      u_sum_laurent_coeff _ N hN
    have hweight := le_ciSup (bddAbove_laurentGauss_terms (radialRadius_pos h0 r) p)
      (-(↑(N + 1) : ℤ))
    change ‖p (-(↑(N + 1) : ℤ))‖ * (r : ℝ) ^ (-(↑(N + 1) : ℤ)) ≤ laurentGauss (r : ℝ) p at hweight
    rw [hcoeff, norm_pow, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow] at hweight
    exact hweight

/--
Math Workspace anchor: #h-7624c3310c3b5f90

At the inner endpoint the radial tail has norm one, so the quotient tail does too.
-/
theorem boundary_geometric_quotient_tail (h0 : a ≠ 0)
    {N M : ℕ} (hNM : N < M) :
    ‖boundaryGeometricPartialSum a M - boundaryGeometricPartialSum a N‖ = 1 := by
  rw [norm_eq_max_radialGauss h0, boundary_geometric_radial_tail h0 _ hNM,
    boundary_geometric_radial_tail h0 _ hNM]
  change max ((‖a‖ / ‖a‖) ^ (N + 1)) ((‖a‖ / 1) ^ (N + 1)) = 1
  rw [div_self (norm_ne_zero_iff.mpr h0), one_pow, div_one]
  exact max_eq_left (pow_le_one₀ (norm_nonneg _) small.out.le)

theorem boundary_geometric_not_cauchy (h0 : a ≠ 0) :
    ¬ CauchySeq (boundaryGeometricPartialSum a) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h 1 zero_lt_one
  have hdist := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm, boundary_geometric_quotient_tail h0 (Nat.lt_succ_self N)] at hdist
  exact (lt_irrefl _) hdist

/--
Math Workspace anchor: #h-7624c3310c3b5f90

There is no candidate limit for which the quotient norm error tends to zero.
-/
theorem boundary_geometric_not_convergent (h0 : a ≠ 0) :
    ¬ ∃ x : AnnulusAlgebra a, Tendsto (fun N => ‖boundaryGeometricPartialSum a N - x‖)
      atTop (𝓝 0) := by
  rintro ⟨x, hx⟩
  have hmetric : Tendsto (fun N => dist (boundaryGeometricPartialSum a N) x) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hx
  exact boundary_geometric_not_cauchy h0 (tendsto_iff_dist_tendsto_zero.mpr hmetric).cauchySeq

end Norm

section Evaluation

variable [CompleteSpace K] [small : Fact (‖a‖ < 1)]
variable {L : Type v} [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [CompleteSpace L]
variable {t : L} (h0 : a ≠ 0) (htLower : ‖a‖ ≤ ‖t‖) (htUpper : ‖t‖ ≤ 1)

omit [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra K L] small
  [IsUltrametricDist L] [CompleteSpace L] in
private theorem allowed_t_ne_zero (h0 : a ≠ 0) (htLower : ‖a‖ ≤ ‖t‖) : t ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr h0).trans_le htLower)

omit small in
private theorem boundary_evaluation_U :
    annulusEvaluation h0 htLower htUpper (annulusU a) = algebraMap K L a / t := by
  have ht0 := allowed_t_ne_zero h0 htLower
  let ev := annulusEvaluation h0 htLower htUpper
  have hcoords : ev (annulusT a) * ev (annulusU a) = algebraMap K L a := by
    rw [← map_mul, annulusT_mul_annulusU, AlgHom.commutes]
  dsimp [ev] at hcoords
  rw [annulusEvaluation_T] at hcoords
  exact (eq_div_iff ht0).mpr ((mul_comm _ _).trans hcoords)

omit small in
/-- At an admissible point, the partial sum evaluates to the finite geometric sum. -/
theorem boundary_geometric_evaluation (N : ℕ) :
    annulusEvaluation h0 htLower htUpper (boundaryGeometricPartialSum a N) =
      ∑ n ∈ Finset.range N, (algebraMap K L a / t) ^ (n + 1) := by
  simp only [boundaryGeometricPartialSum, map_sum, map_pow, boundary_evaluation_U]

omit small in
/--
Math Workspace anchor: #h-7624c3310c3b5f90

Evaluation at a point strictly above the inner radius has the stated geometric limit.
-/
theorem boundary_geometric_eval_tendsto (htInterior : ‖a‖ < ‖t‖) :
    Tendsto (fun N => annulusEvaluation h0 htLower htUpper (boundaryGeometricPartialSum a N))
      atTop (𝓝 (algebraMap K L a / (t - algebraMap K L a))) := by
  let z : L := algebraMap K L a / t
  have ht0 := allowed_t_ne_zero h0 htLower
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_div, norm_algebraMap, norm_one, mul_one]
    exact (div_lt_one (norm_pos_iff.mpr ht0)).mpr htInterior
  have hs : HasSum (fun n : ℕ => z ^ (n + 1)) (z / (1 - z)) := by
    rw [div_eq_mul_inv]
    simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have hd : 1 - z = (t - algebraMap K L a) / t := by
    dsimp [z]
    rw [← div_sub_div_same, div_self ht0]
  have hlimit : z / (1 - z) = algebraMap K L a / (t - algebraMap K L a) := by
    rw [hd]
    exact div_div_div_cancel_right₀ ht0 _ _
  rw [← hlimit]
  exact hs.tendsto_sum_nat.congr (fun N => (boundary_geometric_evaluation h0 htLower htUpper N).symm)

omit small in
/-- At the inner boundary evaluation does not even give a Cauchy sequence. -/
theorem boundary_geometric_eval_boundary_not_cauchy (htBoundary : ‖t‖ = ‖a‖) :
    ¬ CauchySeq (fun N => annulusEvaluation h0 htLower htUpper (boundaryGeometricPartialSum a N)) := by
  let z : L := algebraMap K L a / t
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_div, norm_algebraMap, norm_one, mul_one, htBoundary,
      div_self (norm_ne_zero_iff.mpr h0)]
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h 1 zero_lt_one
  have hdist := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm, boundary_geometric_evaluation, boundary_geometric_evaluation,
    Finset.sum_range_succ, add_sub_cancel_left] at hdist
  change ‖z ^ (N + 1)‖ < 1 at hdist
  rw [norm_pow, hz, one_pow] at hdist
  exact (lt_irrefl _) hdist

omit small in
/--
Math Workspace anchor: #h-7624c3310c3b5f90

Evaluation converges exactly at points strictly above the inner radius.
-/
theorem boundary_geometric_eval_converges_iff :
    (∃ y : L, Tendsto (fun N => annulusEvaluation h0 htLower htUpper
      (boundaryGeometricPartialSum a N)) atTop (𝓝 y)) ↔ ‖a‖ < ‖t‖ := by
  constructor
  · rintro ⟨y, hy⟩
    rcases lt_or_eq_of_le htLower with hlt | heq
    · exact hlt
    · exact False.elim
        (boundary_geometric_eval_boundary_not_cauchy h0 htLower htUpper heq.symm hy.cauchySeq)
  · intro h
    exact ⟨_, boundary_geometric_eval_tendsto h0 htLower htUpper h⟩

end Evaluation
end MathLibrary.NonarchimedeanGeometry.Annulus
