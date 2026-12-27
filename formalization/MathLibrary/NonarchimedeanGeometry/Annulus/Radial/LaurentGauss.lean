import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Gauss norms on Laurent polynomials

Multiplication by a monomial shifts the coefficients and scales the Gauss
norm. The ordinary polynomial Gauss theorem therefore applies after clearing
the finitely many negative powers.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NormedField K]

/-- The Gauss norm of a Laurent polynomial at a positive real radius. -/
noncomputable def laurentGauss (r : ℝ) (p : LaurentPolynomial K) : ℝ :=
  ⨆ n : ℤ, ‖p n‖ * r ^ n

theorem bddAbove_laurentGauss_terms {r : ℝ} (hr : 0 < r) (p : LaurentPolynomial K) :
    BddAbove (Set.range (fun n : ℤ => ‖p n‖ * r ^ n)) := by
  classical
  have terms_nonneg (n : ℤ) : 0 ≤ ‖p n‖ * r ^ n :=
    mul_nonneg (norm_nonneg _) (zpow_nonneg hr.le _)
  refine ⟨∑ m ∈ p.support, ‖p m‖ * r ^ m, ?_⟩
  rintro _ ⟨n, rfl⟩
  change ‖p n‖ * r ^ n ≤ _
  by_cases h : n ∈ p.support
  · exact Finset.single_le_sum (fun m _ => terms_nonneg m) h
  · rw [Finsupp.notMem_support_iff.mp h, norm_zero, zero_mul]
    exact Finset.sum_nonneg (fun m _ => terms_nonneg m)

theorem laurentGauss_nonneg {r : ℝ} (hr : 0 < r) (p : LaurentPolynomial K) :
    0 ≤ laurentGauss r p :=
  (mul_nonneg (norm_nonneg (p 0)) (zpow_nonneg hr.le 0)).trans
    (le_ciSup (bddAbove_laurentGauss_terms hr p) 0)

theorem laurentGauss_shift {r : ℝ} (hr : 0 < r) (p : LaurentPolynomial K) (m : ℤ) :
    laurentGauss r (p * LaurentPolynomial.T m) = laurentGauss r p * r ^ m := by
  rw [laurentGauss, laurentGauss, Real.iSup_mul_of_nonneg (zpow_nonneg hr.le m)]
  refine (Equiv.iSup_congr (Equiv.addRight m) ?_).symm
  intro n
  change ‖(p * LaurentPolynomial.T m : LaurentPolynomial K) (n + m)‖ * r ^ (n + m) =
    ‖p n‖ * r ^ n * r ^ m
  rw [LaurentPolynomial.T, AddMonoidAlgebra.mul_single_apply, add_neg_cancel_right,
    mul_one, zpow_add₀ hr.ne', mul_assoc]

private noncomputable def normAbs : AbsoluteValue K ℝ :=
  IsAbsoluteValue.toAbsoluteValue (fun x : K => ‖x‖)

theorem toLaurent_coeff_nat (p : Polynomial K) (n : ℕ) :
    (Polynomial.toLaurent p) (n : ℤ) = p.coeff n := by
  change (Finsupp.mapDomain Int.ofNat ((Polynomial.toFinsuppIso K) p)) (Int.ofNat n) = _
  rw [Finsupp.mapDomain_apply Int.ofNat_injective]
  rfl

theorem laurentGauss_toLaurent {r : ℝ} (hr : 0 < r) (p : Polynomial K) :
    laurentGauss r (Polynomial.toLaurent p) = Polynomial.gaussNorm normAbs r p := by
  classical
  have coeff_term (n : ℕ) :
      ‖Polynomial.toLaurent p (n : ℤ)‖ * r ^ (n : ℤ) = normAbs (p.coeff n) * r ^ n := by
    rw [toLaurent_coeff_nat, zpow_natCast]
    rfl
  have hnn : 0 ≤ Polynomial.gaussNorm normAbs r p := by
    rw [Polynomial.gaussNorm]
    split
    · rename_i hs
      obtain ⟨n, hn⟩ := hs
      exact (mul_nonneg (norm_nonneg (p.coeff n)) (pow_nonneg hr.le n)).trans
        (Finset.le_sup' (fun i => normAbs (p.coeff i) * r ^ i) hn)
    · exact le_rfl
  apply le_antisymm
  · apply ciSup_le
    intro m
    by_cases hm : m ∈ (Polynomial.toLaurent p).support
    · rw [LaurentPolynomial.toLaurent_support] at hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      change ‖Polynomial.toLaurent p (i : ℤ)‖ * r ^ (i : ℤ) ≤ _
      rw [coeff_term, Polynomial.gaussNorm, dif_pos ⟨i, hi⟩]
      exact Finset.le_sup' (fun k => normAbs (p.coeff k) * r ^ k) hi
    · rw [Finsupp.notMem_support_iff.mp hm, norm_zero, zero_mul]
      exact hnn
  · rw [Polynomial.gaussNorm]
    split
    · rename_i hs
      apply Finset.sup'_le hs
      intro n _
      rw [← coeff_term]
      exact le_ciSup (bddAbove_laurentGauss_terms hr (Polynomial.toLaurent p)) (n : ℤ)
    · exact laurentGauss_nonneg hr _

variable [IsUltrametricDist K]

/-- The Laurent Gauss norm is multiplicative at every positive real radius. -/
theorem laurentGauss_mul {r : ℝ} (hr : 0 < r) (p q : LaurentPolynomial K) :
    laurentGauss r (p * q) = laurentGauss r p * laurentGauss r q := by
  obtain ⟨m, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow q
  have hfg : Polynomial.toLaurent (f * g) = (p * q) * LaurentPolynomial.T (↑(m + n) : ℤ) := by
    rw [map_mul, hf, hg, Nat.cast_add, LaurentPolynomial.T_add]
    ac_rfl
  have shifted (z : LaurentPolynomial K) (k : ℕ) (s : Polynomial K)
      (h : Polynomial.toLaurent s = z * LaurentPolynomial.T (k : ℤ)) :
      laurentGauss r z * r ^ k = Polynomial.gaussNorm normAbs r s := by
    rw [← zpow_natCast, ← laurentGauss_shift hr, ← h, laurentGauss_toLaurent hr]
  have hna : IsNonarchimedean (normAbs : AbsoluteValue K ℝ) :=
    IsUltrametricDist.isNonarchimedean_norm
  apply mul_right_cancel₀ (pow_ne_zero (m + n) hr.ne')
  calc
    laurentGauss r (p * q) * r ^ (m + n) = Polynomial.gaussNorm normAbs r (f * g) :=
      shifted _ _ _ hfg
    _ = Polynomial.gaussNorm normAbs r f * Polynomial.gaussNorm normAbs r g :=
      Polynomial.gaussNorm_mul hna hr _ _
    _ = (laurentGauss r p * laurentGauss r q) * r ^ (m + n) := by
      rw [← shifted p m f hf, ← shifted q n g hg, pow_add]
      ac_rfl

end MathLibrary.NonarchimedeanGeometry.Annulus
