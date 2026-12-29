import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

open Polynomial
open scoped Polynomial

noncomputable section

namespace MathLibrary.AnalyticCombinatorics

/-- The table is read at the total index, not at the within-column index. -/
def TailFormula (a : ℕ → ℂ) (m : ℕ) (Q : ℕ → ℂ[X]) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n = (Q (n % m)).eval (n : ℂ)

def Quasiperiod (a : ℕ → ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ Q : ℕ → ℂ[X], TailFormula a m Q

private theorem same_polynomials_on_intersection {a : ℕ → ℂ} {m p : ℕ}
    (hm : 0 < m) (hp : 0 < p) {Q R : ℕ → ℂ[X]}
    (hQ : TailFormula a m Q) (hR : TailFormula a p R) (s : ℕ) :
    Q (s % m) = R (s % p) := by
  obtain ⟨N, hN⟩ := hQ
  obtain ⟨M, hM⟩ := hR
  let n (k : ℕ) := s + m * p * (k + (N + M))
  have hn (k : ℕ) : N + M ≤ n k := by
    have hp' : 0 < m * p := Nat.mul_pos hm hp
    have hb := Nat.mul_le_mul_right (k + (N + M)) (show 1 ≤ m * p by omega)
    simp only [one_mul] at hb
    dsimp [n]
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  let emb : ℕ → ℂ := fun k => (n k : ℂ)
  have hEmb : Function.Injective emb := by
    intro k l h
    change (n k : ℂ) = (n l : ℂ) at h
    exact (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hp)
      (Nat.add_left_cancel (Nat.cast_injective h))))
  apply (Set.infinite_range_of_injective hEmb).mono
  rintro x ⟨k, rfl⟩
  have hmodm : n k % m = s % m := by simp [n, Nat.mul_assoc]
  have hmodp : n k % p = s % p := by simp [n, Nat.mul_assoc, Nat.mul_left_comm m p]
  have hNk := hN (n k) (le_trans (Nat.le_add_right N M) (hn k))
  have hMk := hM (n k) (le_trans (Nat.le_add_left M N) (hn k))
  rw [hmodm] at hNk
  rw [hmodp] at hMk
  exact hNk.symm.trans hMk

private def shift (f : ℕ → ℂ[X]) : ℕ → ℂ[X] := fun n => f (n + 1)

private theorem shift_iterate (p : ℕ) (f : ℕ → ℂ[X]) (n : ℕ) :
    (shift^[p] f) n = f (n + p) := by
  induction p generalizing n with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    simp only [shift, ih]
    congr 1
    omega

private theorem merge_cond_of_quasiperiod {a : ℕ → ℂ} {m p : ℕ} (hm : 0 < m)
    {Q : ℕ → ℂ[X]} (hQ : TailFormula a m Q) (hp : Quasiperiod a p) :
    ∀ s t : ℕ, s < m → t < m → s % (m.gcd p) = t % (m.gcd p) → Q s = Q t := by
  obtain ⟨hp, R, hR⟩ := hp
  let f (n : ℕ) := Q (n % m)
  have hf : ∀ n, f n = R (n % p) := same_polynomials_on_intersection hm hp hQ hR
  have hfm : Function.IsPeriodicPt shift m f := by
    funext n
    rw [shift_iterate]
    simp [f]
  have hfp : Function.IsPeriodicPt shift p f := by
    funext n
    rw [shift_iterate, hf, hf]
    simp
  have hg := hfm.gcd hfp
  intro s t hs ht hst
  have one (n : ℕ) : f (n % m.gcd p) = f n := by
    have he := congrFun (hg.iterate_mod_apply n) 0
    simpa only [shift_iterate, zero_add] using he
  simpa [f, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] using
    (one s).symm.trans ((congrArg f hst).trans (one t))

private theorem quasi_of_merge {a : ℕ → ℂ} {m g p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hg : 0 < g) (hgm : g ∣ m) (hgp : g ∣ p) {Q : ℕ → ℂ[X]}
    (hQ : TailFormula a m Q)
    (h : ∀ s t : ℕ, s < m → t < m → s % g = t % g → Q s = Q t) :
    Quasiperiod a p := by
  obtain ⟨N, hN⟩ := hQ
  have hle : g ≤ m := Nat.le_of_dvd hm hgm
  refine ⟨hp, fun s => Q (s % g), N, fun n hn => ?_⟩
  have he := h (n % m) (n % g) (Nat.mod_lt n hm)
    ((Nat.mod_lt n hg).trans_le hle) (by rw [Nat.mod_mod_of_dvd n hgm, Nat.mod_mod])
  simpa only [he, Nat.mod_mod_of_dvd n hgp] using hN n hn

/-- Math Workspace anchor: h-680feefccbaa5bb6
The exact polynomial table on compatible residues, and the gcd merger in both directions. -/
theorem quasiperiod_iff_residue_merge {a : ℕ → ℂ} {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    {Q : ℕ → ℂ[X]} (hQ : TailFormula a m Q) :
    Quasiperiod a p ↔
      ∀ s t : ℕ, s < m → t < m →
        s % (m.gcd p) = t % (m.gcd p) → Q s = Q t :=
  ⟨merge_cond_of_quasiperiod hm hQ, quasi_of_merge hm hp (Nat.gcd_pos_of_pos_left p hm)
    (Nat.gcd_dvd_left m p) (Nat.gcd_dvd_right m p) hQ⟩

/-- Math Workspace anchor: h-680feefccbaa5bb6
The least positive quasiperiod divides the initial period and is the least successful divisor. -/
theorem effective_quasiperiod_of_table {a : ℕ → ℂ} {m : ℕ} (hm : 0 < m)
    {Q : ℕ → ℂ[X]} (hQ : TailFormula a m Q) :
    ∃ e : ℕ, Quasiperiod a e ∧ (∀ p, Quasiperiod a p → e ≤ p) ∧ e ∣ m ∧
      ∀ p : ℕ, 0 < p → p ∣ m →
        (∀ s t : ℕ, s < m → t < m → s % p = t % p → Q s = Q t) → e ≤ p := by
  classical
  let hex : ∃ p : ℕ, Quasiperiod a p := ⟨m, hm, Q, hQ⟩
  let e := Nat.find hex
  have he : Quasiperiod a e := Nat.find_spec hex
  have hmin : ∀ p, Quasiperiod a p → e ≤ p := fun _ h => Nat.find_min' hex h
  have hgpos := Nat.gcd_pos_of_pos_left e hm
  have hg := quasi_of_merge hm hgpos hgpos (Nat.gcd_dvd_left m e) (dvd_refl _)
    hQ ((quasiperiod_iff_residue_merge hm he.1 hQ).mp he)
  have hge : m.gcd e = e :=
    le_antisymm (Nat.le_of_dvd he.1 (Nat.gcd_dvd_right m e)) (hmin _ hg)
  refine ⟨e, he, hmin, hge ▸ Nat.gcd_dvd_left m e, ?_⟩
  intro p hp hd h
  exact hmin p (quasi_of_merge hm hp hp hd (dvd_refl p) hQ h)

def rational_denominator (m r : ℕ) : ℂ[X] := (1 - X ^ m) ^ r

def rational_series (m r : ℕ) (P : ℂ[X]) : PowerSeries ℂ :=
  (P : PowerSeries ℂ) * ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ)⁻¹

private theorem constantCoeff_rational_denominator {m : ℕ} (hm : 0 < m) (r : ℕ) :
    PowerSeries.constantCoeff ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ) = 1 := by
  simp [rational_denominator, Nat.ne_of_gt hm]

private theorem inverse_rational_cancel {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ)⁻¹ *
      ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ) = 1 :=
  PowerSeries.inv_mul_cancel _ ((constantCoeff_rational_denominator hm r).trans_ne one_ne_zero)

private theorem rational_series_mul_den {m : ℕ} (hm : 0 < m) (r : ℕ) (P : ℂ[X]) :
    rational_series m r P * ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ) = P := by
  rw [rational_series, mul_assoc, inverse_rational_cancel hm, mul_one]

private theorem rational_series_sub (m r : ℕ) (P Q : ℂ[X]) :
    rational_series m r (P - Q) = rational_series m r P - rational_series m r Q := by
  simp [rational_series, sub_mul]

/-- Math Workspace anchor: h-4030087ac17eb0c3
Eventual coefficient equality is equivalent to polynomial divisibility, as in the first part. -/
theorem rational_tail_eq_iff_dvd {m : ℕ} (hm : 0 < m) (r : ℕ) (P Q : ℂ[X]) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      PowerSeries.coeff n (rational_series m r P) =
        PowerSeries.coeff n (rational_series m r Q)) ↔
      rational_denominator m r ∣ P - Q := by
  let S := rational_series m r (P - Q)
  constructor
  · rintro ⟨N, hN⟩
    have hS : ((PowerSeries.trunc N S : ℂ[X]) : PowerSeries ℂ) = S := by
      ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      by_cases hn : n < N
      · simp [hn]
      · simp [hn, S, rational_series_sub, hN n (Nat.le_of_not_gt hn)]
    refine ⟨PowerSeries.trunc N S, ?_⟩
    apply (Polynomial.coe_injective ℂ)
    rw [Polynomial.coe_mul, hS, mul_comm, rational_series_mul_den hm]
  · rintro ⟨D, hD⟩
    have hS : S = (D : PowerSeries ℂ) := by
      rw [show S = rational_series m r (P - Q) by rfl, hD, rational_series,
        Polynomial.coe_mul, mul_comm _ (D : PowerSeries ℂ), mul_assoc,
        mul_comm _ (_⁻¹ : PowerSeries ℂ), inverse_rational_cancel hm, mul_one]
    refine ⟨D.natDegree + 1, fun n hn => ?_⟩
    have he := congrArg (PowerSeries.coeff n) hS
    rw [show S = rational_series m r (P - Q) by rfl, rational_series_sub,
      map_sub, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at he
    exact sub_eq_zero.mp he

def edited_numerator (m r : ℕ) (P : ℂ[X]) (L : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  P + rational_denominator m r *
    ∑ n ∈ Finset.range L, monomial n (c n - PowerSeries.coeff n (rational_series m r P))

/-- Math Workspace anchor: h-4030087ac17eb0c3
The explicit numerator in the solution, with the exact changed prefix and unchanged tail. -/
theorem rational_prefix_edit {m : ℕ} (hm : 0 < m) (r : ℕ) (P : ℂ[X]) (L : ℕ)
    (c : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (rational_series m r (edited_numerator m r P L c)) =
      if n < L then c n else PowerSeries.coeff n (rational_series m r P) := by
  let E : ℂ[X] :=
    ∑ k ∈ Finset.range L, monomial k (c k - PowerSeries.coeff k (rational_series m r P))
  have hE : E.coeff n =
      if n < L then c n - PowerSeries.coeff n (rational_series m r P) else 0 := by
    classical
    simp only [E, finset_sum_coeff, coeff_monomial]
    simpa only [Finset.mem_range] using
      (Finset.sum_ite_eq' (Finset.range L) n (fun k => c k - PowerSeries.coeff k (rational_series m r P)))
  have hS : rational_series m r (edited_numerator m r P L c) =
      rational_series m r P + (E : PowerSeries ℂ) := by
    change rational_series m r (P + rational_denominator m r * E) = _
    have he := rational_series_mul_den hm r E
    simp only [rational_series, Polynomial.coe_add, Polynomial.coe_mul, add_mul]
    congr 1
    calc
      ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ) * (E : PowerSeries ℂ) *
          ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ)⁻¹ =
          rational_series m r E * ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ) := by
        unfold rational_series
        ring
      _ = E := he
  rw [hS, map_add, Polynomial.coeff_coe, hE]
  split <;> ring

@[simp] theorem edited_numerator_zero (m r : ℕ) (P : ℂ[X]) (c : ℕ → ℂ) :
    edited_numerator m r P 0 c = P := by simp [edited_numerator]


/-- Standard binomial series, substituted at the degree-`m` monomial, is the actual inverse. -/
private theorem rational_denominator_inv_expanded {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ)⁻¹ =
      PowerSeries.expand m hm.ne' (PowerSeries.invOneSubPow ℂ r).val := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [constantCoeff_rational_denominator hm]; exact one_ne_zero)).mpr
  have hu := congrArg (PowerSeries.expand m hm.ne' (R := ℂ))
    (PowerSeries.invOneSubPow ℂ r).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at hu
  simpa [map_mul, map_pow, map_sub, PowerSeries.expand_X, rational_denominator,
    Polynomial.coe_pow] using hu

theorem rational_denominator_inv_coeff {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (n : ℕ) :
    PowerSeries.coeff n ((rational_denominator m r : ℂ[X]) : PowerSeries ℂ)⁻¹ =
      if m ∣ n then (((r - 1 + n / m).choose (r - 1) : ℕ) : ℂ) else 0 := by
  rw [rational_denominator_inv_expanded hm, PowerSeries.coeff_expand,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ r hr]
  simp only [PowerSeries.coeff_mk]

def finite_numerator (d : ℕ) (p : ℕ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), monomial j (p j)

private theorem series_monomial_mul_coeff (S : PowerSeries ℂ) (b : ℂ) (j n : ℕ) :
    PowerSeries.coeff n (PowerSeries.monomial j b * S) =
      if j ≤ n then b * PowerSeries.coeff (n - j) S else 0 := by
  rw [← Polynomial.coe_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split <;> simp_all

/-- Equation (3.1) before making the eventual-index assumption. -/
theorem rational_coeff_finite_numerator {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (d : ℕ) (p : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (rational_series m r (finite_numerator d p)) =
      ∑ j ∈ Finset.range (d + 1),
        if j ≤ n ∧ j % m = n % m then
          p j * (((r - 1 + (n - j) / m).choose (r - 1) : ℕ) : ℂ) else 0 := by
  unfold rational_series finite_numerator
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    series_monomial_mul_coeff, rational_denominator_inv_coeff hm hr]
  by_cases hj : j ≤ n
  · rw [if_pos hj]
    have hd : (m ∣ n - j) ↔ j % m = n % m :=
      (Nat.modEq_iff_dvd' hj).symm
    by_cases hs : j % m = n % m <;> simp [hj, hs, hd]
  · simp [hj]

def binomial_poly (r : ℕ) : ℂ[X] :=
  C (((r - 1).factorial : ℂ)⁻¹) * (ascPochhammer ℂ (r - 1)).comp (X + 1)

private theorem poch_eval_product (k : ℕ) (x : ℂ) :
    (ascPochhammer ℂ k).eval (x + 1) = ∏ j ∈ Finset.range k, (x + (j : ℂ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih, add_right_comm x 1]

theorem binomial_poly_eval_product (r : ℕ) (x : ℂ) :
    (binomial_poly r).eval x =
       (((r - 1).factorial : ℂ)⁻¹) * ∏ j ∈ Finset.range (r - 1), (x + (j : ℂ) + 1) := by
  simp [binomial_poly, poch_eval_product]

private theorem binomial_poly_eval_nat (r k : ℕ) :
    (binomial_poly r).eval (k : ℂ) = (((r - 1 + k).choose (r - 1) : ℕ) : ℂ) := by
  have hk : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
  simp only [binomial_poly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one, hk,
    ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (r - 1).factorial_ne_zero), one_mul,
    add_comm k]

def residue_polynomial (m r d : ℕ) (p : ℕ → ℂ) (s : ℕ) : ℂ[X] :=
  ∑ j ∈ (Finset.range (d + 1)).filter (fun j => j % m = s),
    C (p j) * (binomial_poly r).comp (C ((m : ℂ)⁻¹) * (X - C (j : ℂ)))

/-- Math Workspace anchor: h-ac4596ef832fe065
The exact real-index polynomial after the cutoff, with its degree bound and quasiperiod. -/
theorem rational_residue_table {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (d : ℕ) (p : ℕ → ℂ) :
    TailFormula (fun n => PowerSeries.coeff n (rational_series m r (finite_numerator d p)))
      m (residue_polynomial m r d p) ∧
    (∀ s : ℕ, (residue_polynomial m r d p s).natDegree ≤ r - 1) ∧
    Quasiperiod (fun n => PowerSeries.coeff n (rational_series m r (finite_numerator d p))) m := by
  have htail : TailFormula (fun n => PowerSeries.coeff n
      (rational_series m r (finite_numerator d p))) m (residue_polynomial m r d p) := by
    refine ⟨d, fun n hn => ?_⟩
    dsimp only
    rw [rational_coeff_finite_numerator hm hr]
    simp only [residue_polynomial, eval_finset_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    by_cases hmod : j % m = n % m
    · simp only [hjn, hmod, and_self, if_true]
      have hdiv : m ∣ n - j := (Nat.modEq_iff_dvd' hjn).mp hmod
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hquot : (m : ℂ)⁻¹ * ((n : ℂ) - (j : ℂ)) = (((n - j) / m : ℕ) : ℂ) := by
        rw [← Nat.cast_sub hjn, ← inv_mul_cancel_left₀ hmC (((n - j) / m : ℕ) : ℂ)]
        congr 1
        exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
      rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C, hquot,
        binomial_poly_eval_nat]
    · simp [hmod]
  refine ⟨htail, ?_, hm, ⟨_, htail⟩⟩
  intro s
  classical
  unfold residue_polynomial
  apply natDegree_sum_le_of_forall_le
  intro j _
  have hb : (binomial_poly r).natDegree ≤ r - 1 := by
    unfold binomial_poly
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [ascPochhammer_natDegree, ← C_1, natDegree_X_add_C, mul_one]
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  have hl : (C ((m : ℂ)⁻¹) * (X - C (j : ℂ))).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  simpa using (Nat.mul_le_mul hb hl)

/-- Math Workspace anchor: h-ac4596ef832fe065
The residue-class formula uses the stated binomial polynomial in the total index. -/
theorem residue_polynomial_eval (m r d : ℕ) (p : ℕ → ℂ) (s : ℕ) (x : ℂ) :
    (residue_polynomial m r d p s).eval x =
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j => j % m = s),
        p j * (binomial_poly r).eval ((x - (j : ℂ)) / (m : ℂ)) := by
  simp only [residue_polynomial, eval_finset_sum, eval_mul, eval_C, eval_comp, eval_sub,
    eval_X, div_eq_mul_inv, mul_comm ((m : ℂ)⁻¹)]

end MathLibrary.AnalyticCombinatorics
