import MathLibrary.AnalyticCombinatorics.RationalTails
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false
open Polynomial
open scoped Polynomial
noncomputable section

namespace MathLibrary.AnalyticCombinatorics

private theorem binomial_poly_negative_zero {r h : ℕ} (hh : 0 < h) (hr : h < r) :
    (binomial_poly r).eval (-(h : ℂ)) = 0 := by
  rw [binomial_poly_eval_product]
  have hv : h - 1 ∈ Finset.range (r - 1) := Finset.mem_range.mpr (by omega)
  have hz : (-(h : ℂ)) + ((h - 1 : ℕ) : ℂ) + 1 = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    ring
  rw [Finset.prod_eq_zero hv hz, mul_zero]

private theorem binomial_poly_negative_last {r : ℕ} (hr : 0 < r) :
    (binomial_poly r).eval (-(r : ℂ)) = (-1 : ℂ) ^ (r - 1) := by
  have hshift : -(r : ℂ) + 1 = -((r - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    ring
  simp only [binomial_poly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one, hshift,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_self]
  have hfact : ((r - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (r - 1).factorial_ne_zero
  rw [mul_left_comm, inv_mul_cancel₀ hfact, mul_one]

private theorem binomial_poly_at_nat (r k : ℕ) :
    (binomial_poly r).eval (k : ℂ) = (((r - 1 + k).choose (r - 1) : ℕ) : ℂ) := by
  have hk : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
  simp only [binomial_poly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one, hk,
    ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (r - 1).factorial_ne_zero), one_mul,
    add_comm k]

private theorem positive_div_cast {m j n : ℕ} (hm : 0 < m) (hjn : j ≤ n)
    (hmod : j % m = n % m) :
    ((n : ℂ) - (j : ℂ)) / (m : ℂ) = (((n - j) / m : ℕ) : ℂ) := by
  have hdiv : m ∣ n - j := (Nat.modEq_iff_dvd' hjn).mp hmod
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_eq_mul_inv, mul_comm, ← Nat.cast_sub hjn,
    ← inv_mul_cancel_left₀ hmC (((n - j) / m : ℕ) : ℂ)]
  congr 1
  exact_mod_cast (Nat.mul_div_cancel' hdiv).symm

private theorem negative_div_cast {m j n : ℕ} (hm : 0 < m) (hnj : n < j)
    (hmod : j % m = n % m) :
    ((n : ℂ) - (j : ℂ)) / (m : ℂ) = -(((j - n) / m : ℕ) : ℂ) := by
  have h := positive_div_cast hm hnj.le hmod.symm
  calc
    _ = -(((j : ℂ) - (n : ℂ)) / (m : ℂ)) := by rw [← neg_div]; congr 1; ring
    _ = _ := congrArg Neg.neg h

private theorem rational_residue_deficit {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (d : ℕ) (p : ℕ → ℂ) (n : ℕ) :
    (residue_polynomial m r d p (n % m)).eval (n : ℂ) -
        PowerSeries.coeff n (rational_series m r (finite_numerator d p)) =
      ∑ j ∈ Finset.range (d + 1),
        if n < j ∧ j % m = n % m then
          p j * (binomial_poly r).eval (-(((j - n) / m : ℕ) : ℂ)) else 0 := by
  rw [residue_polynomial_eval, rational_coeff_finite_numerator hm hr, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hmod : j % m = n % m
  · by_cases hjn : j ≤ n
    · simp [hmod, hjn, not_lt.mpr hjn,
        positive_div_cast hm hjn hmod, binomial_poly_at_nat]
    · have hnj : n < j := Nat.lt_of_not_ge hjn
      simp [hmod, hjn, hnj, negative_div_cast hm hnj hmod]
  · simp [hmod]

private theorem omitted_index_div_pos_mul {m n j : ℕ} (hnj : n < j)
    (hmod : j % m = n % m) :
    0 < (j - n) / m ∧ m * ((j - n) / m) = j - n := by
  have hb : m ∣ j - n := (Nat.modEq_iff_dvd' hnj.le).mp hmod.symm
  refine ⟨?_, Nat.mul_div_cancel' hb⟩
  by_contra hn
  have he : (j - n) / m = 0 := Nat.eq_zero_of_not_pos hn
  have hc := Nat.mul_div_cancel' hb
  rw [he, mul_zero] at hc
  omega

private theorem omitted_before_limit {m r d n j : ℕ} (hnj : n < j)
    (hmod : j % m = n % m) (hj : j ≤ d) (hbound : d < n + m*r) :
    (binomial_poly r).eval (-(((j - n) / m : ℕ) : ℂ)) = 0 := by
  obtain ⟨hpos, hdiv⟩ := omitted_index_div_pos_mul hnj hmod
  apply binomial_poly_negative_zero hpos
  apply Nat.lt_of_not_ge
  intro hge
  have hmul := Nat.mul_le_mul_left m hge
  omega

theorem rational_residue_eq_after {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (d : ℕ) (p : ℕ → ℂ) (n : ℕ) (hbound : d < n + m*r) :
    (residue_polynomial m r d p (n % m)).eval (n : ℂ) =
        PowerSeries.coeff n (rational_series m r (finite_numerator d p)) := by
  apply sub_eq_zero.mp
  rw [rational_residue_deficit hm hr]
  apply Finset.sum_eq_zero
  intro j hj
  have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
  split
  · rename_i h
    rw [omitted_before_limit h.1 h.2 hjd hbound, mul_zero]
  · rfl

theorem rational_residue_last_failure {m r d : ℕ} (hm : 0 < m) (hr : 0 < r)
    (p : ℕ → ℂ) (hbound : m*r ≤ d) :
    (residue_polynomial m r d p ((d - m*r) % m)).eval ((d - m*r : ℕ) : ℂ) -
      PowerSeries.coeff (d - m*r) (rational_series m r (finite_numerator d p)) =
      p d * (-1 : ℂ) ^ (r - 1) := by
  let n := d - m*r
  change (residue_polynomial m r d p (n % m)).eval (n : ℂ) -
      PowerSeries.coeff n (rational_series m r (finite_numerator d p)) = _
  rw [rational_residue_deficit hm hr]
  have hnEq : d = n + m * r := by dsimp [n]; omega
  have hnd : n < d := by
    have hmpos := Nat.mul_pos hm hr
    omega
  rw [Finset.sum_eq_single_of_mem d (by simp)]
  · have hmod : d % m = n % m := by rw [hnEq]; simp
    have hh : (d - n) / m = r := by rw [hnEq, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ hm]
    rw [if_pos ⟨hnd, hmod⟩, hh, binomial_poly_negative_last hr]
  · intro j hj hj_ne
    have hjd : j < d := by have := Finset.mem_range.mp hj; omega
    split
    · rename_i h
      have hlt : j < n + m*r := by omega
      rw [omitted_before_limit h.1 h.2 le_rfl hlt, mul_zero]
    · rfl

def sharp_threshold (m r d : ℕ) : ℕ := d + 1 - m*r

/-- Math Workspace anchor: h-79a543613ab7ed71
The exact smallest threshold, for every nonzero actual polynomial and positive m and r. -/
theorem rational_residue_sharp_threshold {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (P : ℂ[X]) (hP : P ≠ 0) (N : ℕ) :
    (∀ n : ℕ, N ≤ n →
      PowerSeries.coeff n (rational_series m r P) =
        (residue_polynomial m r P.natDegree P.coeff (n % m)).eval (n : ℂ)) ↔
      sharp_threshold m r P.natDegree ≤ N := by
  let d := P.natDegree
  let p : ℕ → ℂ := P.coeff
  have hrep : P = finite_numerator d p := P.as_sum_range
  have hlead : p d ≠ 0 := by simpa [p, d, coeff_natDegree] using leadingCoeff_ne_zero.mpr hP
  change (∀ n, N ≤ n → PowerSeries.coeff n (rational_series m r P) =
    (residue_polynomial m r d p (n % m)).eval (n : ℂ)) ↔ d+1-m*r ≤ N
  constructor
  · intro h
    by_contra! hn
    have hb : m*r ≤ d := by omega
    have he := h (d - m*r) (by omega)
    have hl := rational_residue_last_failure hm hr p hb
    rw [← hrep, he, sub_self] at hl
    exact (mul_ne_zero hlead (pow_ne_zero _ (by norm_num))) hl.symm
  · intro h n hn
    have hb : d < n + m*r := by omega
    rw [hrep]
    exact (rational_residue_eq_after hm hr d p n hb).symm

/-- Math Workspace anchor: h-79a543613ab7ed71
In particular the formula is valid from zero precisely when the numerator degree is below mr. -/
theorem rational_residue_valid_from_zero {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (P : ℂ[X]) (hP : P ≠ 0) :
    (∀ n : ℕ, PowerSeries.coeff n (rational_series m r P) =
        (residue_polynomial m r P.natDegree P.coeff (n % m)).eval (n : ℂ)) ↔
      P.natDegree < m*r := by
  have h := rational_residue_sharp_threshold hm hr P hP 0
  simp only [Nat.zero_le, forall_true_left, sharp_threshold] at h
  exact h.trans (by omega)


private def back_diff (p : ℕ) (Q : ℂ[X]) : ℂ[X] := Q - Q.comp (X - C (p : ℂ))

private theorem back_diff_degree_lt (p : ℕ) {Q : ℂ[X]} (hQ : Q ≠ 0) :
    (back_diff p Q).degree < Q.degree := by
  unfold back_diff
  have he : (Q.comp (X - C (p : ℂ))).natDegree = Q.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have hcomp : Q.comp (X - C (p : ℂ)) ≠ 0 := by
    rw [sub_eq_add_neg, ← map_neg]
    exact comp_X_add_C_ne_zero_iff.mpr hQ
  apply degree_sub_lt _ hQ
  · rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; exact one_ne_zero),
      leadingCoeff_X_sub_C, one_pow, mul_one]
  · rw [degree_eq_natDegree hQ, degree_eq_natDegree hcomp, he]

private theorem back_diff_iterate_zero (p : ℕ) (k : ℕ) (Q : ℂ[X])
    (h : Q.natDegree < k) : (back_diff p)^[k] Q = 0 := by
  induction k generalizing Q with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hD : back_diff p Q = 0
    · rw [hD]
      have hz : Function.IsFixedPt (back_diff p) 0 := by
        change back_diff p 0 = 0
        simp [back_diff]
      exact hz.iterate k
    · have hQ : Q ≠ 0 := by
        intro he
        apply hD
        simp [he, back_diff]
      have hDlt := back_diff_degree_lt p hQ
      rw [degree_eq_natDegree hD, degree_eq_natDegree hQ, Nat.cast_lt] at hDlt
      exact ih _ (by omega)

private theorem pow_diff_series_coeff (p : ℕ) (F : PowerSeries ℂ) (N : ℕ)
    (R : ℕ → ℂ[X])
    (hR : ∀ n : ℕ, N ≤ n → F.coeff n = (R (n % p)).eval (n : ℂ))
    (k n : ℕ) (hn : N + k*p ≤ n) :
    PowerSeries.coeff n (((1 - PowerSeries.X^p)^k) * F) =
      (((back_diff p)^[k]) (R (n % p))).eval (n : ℂ) := by
  induction k generalizing n with
  | zero => simpa using hR n (by simpa using hn)
  | succ k ih =>
    have hnp : p ≤ n := by rw [Nat.succ_mul] at hn; omega
    have hn' : N + k*p ≤ n := by rw [Nat.succ_mul] at hn; omega
    have hn'' : N + k*p ≤ n-p := by rw [Nat.succ_mul] at hn; omega
    rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
      if_pos hnp, ih n hn', ih (n-p) hn'', Function.iterate_succ_apply']
    have hmod : (n-p)%p = n%p := by
      conv_rhs => rw [← Nat.sub_add_cancel hnp, Nat.add_mod_right]
    rw [hmod, back_diff, eval_sub, eval_comp, eval_sub, eval_X, eval_C, Nat.cast_sub hnp]

private theorem finite_difference_vanishes {p r : ℕ} (F : PowerSeries ℂ)
    (N : ℕ) (R : ℕ → ℂ[X]) (hdeg : ∀ s, (R s).natDegree < r)
    (hR : ∀ n : ℕ, N ≤ n → F.coeff n = (R (n % p)).eval (n : ℂ))
    (n : ℕ) (hn : N+r*p ≤ n) :
    PowerSeries.coeff n (((1 - PowerSeries.X^p)^r) * F) = 0 := by
  rw [pow_diff_series_coeff p F N R hR r n hn, back_diff_iterate_zero _ _ _ (hdeg _), eval_zero]

private theorem den_const {m : ℕ} (hm : 0 < m) (r : ℕ) :
    PowerSeries.constantCoeff ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ) = 1 := by
  simp [rational_denominator, Nat.ne_of_gt hm]

private theorem rational_as_reduced {m r : ℕ} (hm : 0 < m) (P A D : ℂ[X])
    (h : P*D = A*rational_denominator m r) :
    rational_series m r P * (D : PowerSeries ℂ) = (A : PowerSeries ℂ) := by
  have he : (P : PowerSeries ℂ) * (D : PowerSeries ℂ) =
      (A : PowerSeries ℂ) * (rational_denominator m r : ℂ[X]) := by
    exact_mod_cast h
  have hcn : PowerSeries.constantCoeff ((rational_denominator m r : ℂ[X]) :
      PowerSeries ℂ) ≠ 0 := (den_const hm r).trans_ne one_ne_zero
  calc
    _ = (P : PowerSeries ℂ) * D * ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ)⁻¹ := by
      unfold rational_series; ring
    _ = A := by rw [he, mul_assoc, PowerSeries.mul_inv_cancel _ hcn, mul_one]

private theorem rational_table_bound {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (P : ℂ[X]) :
    TailFormula (fun n => PowerSeries.coeff n (rational_series m r P))
      m (residue_polynomial m r P.natDegree P.coeff) ∧
    ∀ s, (residue_polynomial m r P.natDegree P.coeff s).natDegree ≤ r-1 := by
  have h := rational_residue_table hm hr P.natDegree P.coeff
  rw [show finite_numerator P.natDegree P.coeff = P from P.as_sum_range.symm] at h
  exact ⟨h.1,h.2.1⟩

/-- Math Workspace anchor: h-1da18ff50e9f6327
The reduced denominator divides the period-denominator exactly when the actual coefficients
have that quasiperiod. The forward construction and reverse finite-difference proof are genuine. -/
theorem quasiperiod_iff_reduced_denominator_dvd {m p r : ℕ}
    (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) (P A D : ℂ[X])
    (hcop : IsCoprime A D)
    (hcancel : P*D = A*rational_denominator m r) :
    Quasiperiod (fun n => PowerSeries.coeff n (rational_series m r P)) p ↔
      D ∣ rational_denominator p r := by
  let F := rational_series m r P
  have hf := rational_as_reduced hm P A D hcancel
  constructor
  · intro hper
    obtain ⟨hQ,hdeg⟩ := rational_table_bound hm hr P
    let Q := residue_polynomial m r P.natDegree P.coeff
    have hg := Nat.gcd_pos_of_pos_left p hm
    let g := m.gcd p
    let R (s : ℕ) := Q (s % g)
    have hmerge := (quasiperiod_iff_residue_merge hm hp hQ).mp hper
    obtain ⟨N,hN⟩ := hQ
    have hR : ∀ n : ℕ, N ≤ n → F.coeff n = (R (n%p)).eval (n : ℂ) := by
      intro n hn
      have hs : n % g < m := (Nat.mod_lt n hg).trans_le (Nat.le_of_dvd hm (Nat.gcd_dvd_left m p))
      have he := hmerge (n % m) (n % g) (Nat.mod_lt n hm) hs
        (by rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m p), Nat.mod_mod])
      change F.coeff n = (Q ((n%p)%g)).eval _
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m p)]
      exact (hN n hn).trans (congrArg (fun q : ℂ[X] => q.eval (n : ℂ)) he)
    have hRdeg : ∀ s, (R s).natDegree < r := by
      intro s
      have h := hdeg (s%g)
      change (residue_polynomial m r P.natDegree P.coeff (s%g)).natDegree < r
      omega
    let G := ((rational_denominator p r : ℂ[X]) : PowerSeries ℂ) * F
    have hG : ∀ n : ℕ, N+r*p ≤ n → G.coeff n = 0 := by
      intro n hn
      simpa [G, rational_denominator, Polynomial.coe_pow] using
        finite_difference_vanishes F N R hRdeg hR n hn
    let T := PowerSeries.trunc (N+r*p) G
    have hT : (T : PowerSeries ℂ) = G := by
      ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      by_cases hn : n < N+r*p
      · simp [hn]
      · simp [hn, hG n (Nat.le_of_not_gt hn)]
    have hTD : T*D = rational_denominator p r * A := by
      apply (Polynomial.coe_injective ℂ)
      rw [Polynomial.coe_mul, hT, Polynomial.coe_mul]
      change ((rational_denominator p r : ℂ[X]) : PowerSeries ℂ) *
        F * (D : PowerSeries ℂ) = _
      rw [mul_assoc,hf]
    exact hcop.symm.dvd_of_dvd_mul_right ⟨T, by simpa [mul_comm] using hTD.symm⟩
  · rintro ⟨E,hE⟩
    have hF : F = rational_series p r (A*E) := by
      apply (PowerSeries.eq_mul_inv_iff_mul_eq ((den_const hp r).trans_ne one_ne_zero)).mpr
      rw [hE, Polynomial.coe_mul, ← mul_assoc]
      change rational_series m r P * D * (E : PowerSeries ℂ) = _
      rw [hf, Polynomial.coe_mul]
    have htable := (rational_residue_table hp hr (A*E).natDegree (A*E).coeff).2.2
    rw [show finite_numerator (A*E).natDegree (A*E).coeff = A*E from (A*E).as_sum_range.symm,
      ← hF] at htable
    exact htable


private theorem den_ne_zero {m : ℕ} (hm : 0 < m) (r : ℕ) :
    rational_denominator m r ≠ 0 := by
  intro h
  have he := den_const hm r
  rw [h, Polynomial.coe_zero, map_zero] at he
  exact zero_ne_one he

private theorem base_den_nodup {n : ℕ} (hn : 0 < n) :
    ((1 - X^n : ℂ[X])).roots.Nodup := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (1-X^n : ℂ[X]) = -(X^n-C 1) by simp, roots_neg]
  exact nodup_roots (separable_X_pow_sub_C 1 hc one_ne_zero)

private theorem base_den_ne_zero {p : ℕ} (hp : 0 < p) :
    (1-X^p : ℂ[X]) ≠ 0 := by
  simpa [rational_denominator] using den_ne_zero hp 1

/-- Math Workspace anchor: h-1da18ff50e9f6327
For a divisor of the original denominator, the target divisibility is exactly the condition
on every complex root. Multiplicity is bounded by r because the base polynomial is separable. -/
theorem reduced_denominator_dvd_iff_roots {m p r : ℕ}
    (hm : 0 < m) (hp : 0 < p) (D : ℂ[X])
    (hD : D.coeff 0 = 1) (hdiv : D ∣ rational_denominator m r) :
    D ∣ rational_denominator p r ↔ ∀ z : ℂ, D.IsRoot z → z^p = 1 := by
  have hDn : D ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hD
    exact zero_ne_one hD
  constructor
  · intro hd z hz
    obtain ⟨E,he⟩ := hd
    have hzero : (rational_denominator p r).eval z = 0 := by
      rw [he, eval_mul, hz, zero_mul]
    simp only [rational_denominator, eval_pow, eval_sub, eval_one, eval_X] at hzero
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)).symm
  · intro hz
    classical
    apply (IsAlgClosed.splits D).dvd_of_roots_le_roots hDn
    have hle := roots.le_of_dvd (den_ne_zero hm r) hdiv
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases hzD : z ∈ D.roots
    · have hzP : z ∈ ((1 - X^p : ℂ[X])).roots := by
        rw [mem_roots (base_den_ne_zero hp), IsRoot.def, eval_sub, eval_one, eval_pow, eval_X,
          hz z ((mem_roots hDn).mp hzD), sub_self]
      have hcP := Multiset.count_eq_one_of_mem (base_den_nodup hp) hzP
      have hcM := Multiset.nodup_iff_count_le_one.mp (base_den_nodup hm) z
      have hc := Multiset.le_iff_count.mp hle z
      rw [rational_denominator, roots_pow, Multiset.count_nsmul] at hc
      calc
        D.roots.count z ≤ r * ((1-X^m : ℂ[X])).roots.count z := hc
        _ ≤ r := by simpa using Nat.mul_le_mul_left r hcM
        _ = (rational_denominator p r).roots.count z := by
          rw [rational_denominator, roots_pow, Multiset.count_nsmul, hcP, mul_one]
    · rw [Multiset.count_eq_zero.mpr hzD]
      exact Nat.zero_le _

/-- In the normalized reduced representation, the actual formal series is A/D. -/
theorem normalized_reduced_series_eq {m r : ℕ} (hm : 0 < m) (P A D : ℂ[X])
    (hD : D.coeff 0 = 1) (hc : P*D = A*rational_denominator m r) :
    rational_series m r P = (A : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by rw [Polynomial.constantCoeff_coe,hD]; exact one_ne_zero)).mpr
    (rational_as_reduced hm P A D hc)

/-- Math Workspace anchor: h-1da18ff50e9f6327
The complete three-way reduced-denominator criterion for the original normalized fraction. -/
theorem full_reduced_denominator_criterion {m p r : ℕ}
    (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) (P A D : ℂ[X])
    (hcop : IsCoprime A D) (hD : D.coeff 0 = 1)
    (hcancel : P*D = A*rational_denominator m r) :
    (Quasiperiod (fun n => PowerSeries.coeff n (rational_series m r P)) p ↔
      D ∣ rational_denominator p r) ∧
    (D ∣ rational_denominator p r ↔ ∀ z : ℂ, D.IsRoot z → z^p = 1) := by
  refine ⟨quasiperiod_iff_reduced_denominator_dvd hm hp hr P A D hcop hcancel, ?_⟩
  have hd : D ∣ rational_denominator m r :=
    hcop.symm.dvd_of_dvd_mul_left ⟨P, by simpa [mul_comm] using hcancel.symm⟩
  exact reduced_denominator_dvd_iff_roots hm hp D hD hd

end MathLibrary.AnalyticCombinatorics
