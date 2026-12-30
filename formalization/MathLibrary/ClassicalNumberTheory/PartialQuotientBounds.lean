import MathLibrary.ClassicalNumberTheory.AdjacentConvergentError
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Bounds on partial quotients and normalized rational approximation error -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract Filter

noncomputable section

private theorem den_positive {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (GenContFract.of x).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den hx n)

private theorem den_previous_le (x : ℝ) (n : ℕ) :
    ((GenContFract.of x).contsAux n).b ≤ (GenContFract.of x).dens n := by
  cases n with
  | zero => rw [zeroth_contAux_eq_one_zero, zeroth_den_eq_one]; norm_num
  | succ n =>
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
    exact GenContFract.of_den_mono (v := x) (n := n)

private theorem normalized_as_distance (x : ℝ) (p q : ℤ) (hq : 0 < q) :
    (q : ℝ) * |(q : ℝ)*x-p| =
      (q : ℝ)^2 * |x-(p : ℝ)/(q : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have heq : (q : ℝ)*x-p = (q : ℝ)*(x-(p : ℝ)/(q : ℝ)) := by
    field_simp [hqR.ne']
  rw [heq, abs_mul, abs_of_pos hqR]
  ring

/-- Actual normalized error in terms of the complete quotient and previous-denominator ratio.
Math Workspace anchor: h-4807204442e88412 -/
theorem cf_normalized_error_exact {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    cfNormalizedError x n =
      1/(cfCompleteQuotient x (n+1) + (g.contsAux n).b/g.dens n) := by
  let g := GenContFract.of x
  let q := g.dens n
  let t := cfCompleteQuotient x (n+1)
  let prev := (g.contsAux n).b
  have hq : 0 < q := den_positive hx n
  have ht : 0 < t := zero_lt_one.trans (cfCompleteQuotient_succ_gt_one hx n)
  have hp : 0 ≤ prev := zero_le_of_contsAux_b
  have hD : 0 < q*t+prev := add_pos_of_pos_of_nonneg (mul_pos hq ht) hp
  have hR : 0 < t+prev/q := add_pos_of_pos_of_nonneg ht (div_nonneg hp hq.le)
  have hs := cf_signed_convergent_error hx n
  change x-g.nums n/q = (-1 : ℝ)^n/(q*(q*t+prev)) at hs
  have he : q*x-g.nums n = (-1 : ℝ)^n/(q*t+prev) := by
    calc
      _ = q*(x-g.nums n/q) := by field_simp [hq.ne']
      _ = _ := by rw [hs]; field_simp [hq.ne',hD.ne']
  change q*|q*x-g.nums n| = 1/(t+prev/q)
  rw [he,abs_div,abs_neg_one_pow,abs_of_pos hD]
  field_simp [hq.ne',hD.ne',hR.ne']

/-- A large actual partial quotient gives the sharp normalized strict upper estimate.
Math Workspace anchor: h-4807204442e88412 -/
theorem cf_normalized_error_lt_reciprocal {x : ℝ} (hx : Irrational x) (n : ℕ)
    (A : ℤ) (hA : 1 ≤ A) (hlarge : A ≤ ⌊cfCompleteQuotient x (n+1)⌋) :
    cfNormalizedError x n < 1/(A : ℝ) := by
  let g := GenContFract.of x
  let t := cfCompleteQuotient x (n+1)
  have hq : 0 < g.dens n := den_positive hx n
  have hp : 0 ≤ (g.contsAux n).b := zero_le_of_contsAux_b
  have hAreal : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t)
    ((cfCompleteQuotient_irrational hx (n+1)).ne_int ⌊t⌋).symm
  have hAfl : (A : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast hlarge
  have hD : (A : ℝ) < t + (g.contsAux n).b/g.dens n :=
    lt_of_lt_of_le (hAfl.trans_lt hlt) (le_add_of_nonneg_right (div_nonneg hp hq.le))
  rw [cf_normalized_error_exact hx n]
  exact one_div_lt_one_div_of_lt hAreal hD

/-- Infinitely many large partial quotients provide reduced rational approximants
of arbitrarily large denominator, with both scaled and unscaled bounds.
Math Workspace anchor: h-4807204442e88412 -/
theorem cf_frequent_large_partial_quotients {x : ℝ} (hx : Irrational x)
    (A : ℤ) (hA : 1 ≤ A)
    (hfreq : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ A ≤ ⌊cfCompleteQuotient x (n+1)⌋)
    (Q : ℝ) :
    ∃ p q : ℤ, 0 < q ∧ Q < (q : ℝ) ∧ IsCoprime p q ∧
      |x-(p : ℝ)/(q : ℝ)| < 1/((A : ℝ)*(q : ℝ)^2) ∧
      (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| < 1/(A : ℝ) := by
  let g := GenContFract.of x
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp (cf_denominators_tendsto_atTop hx) (Q+1)
  obtain ⟨n,hn,hlarge⟩ := hfreq N
  obtain ⟨p,q,hp,hq,hcop,hqpos,_⟩ := cf_convergent_in_lowest_terms hx n
  have hQ : Q < (q : ℝ) := by
    have hd := hN n hn
    rw [hq] at hd
    linarith
  have hsmall := cf_normalized_error_lt_reciprocal hx n A hA hlarge
  change g.dens n*|g.dens n*x-g.nums n| < 1/(A : ℝ) at hsmall
  rw [hp,hq,normalized_as_distance x p q hqpos] at hsmall
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  refine ⟨p,q,hqpos,hQ,hcop,?_,hsmall⟩
  apply (lt_div_iff₀ (show 0 < (A : ℝ)*(q : ℝ)^2 by positivity)).mpr
  have hmul := (lt_div_iff₀ hApos).mp hsmall
  calc
    _ = (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| * (A : ℝ) := by ring
    _ < 1 := hmul

/-- Unbounded actual partial quotients exceed each fixed threshold arbitrarily far out.
Math Workspace anchor: h-4807204442e88412 -/
theorem cf_unbounded_partial_quotients_cofinal (x : ℝ)
    (hunb : ∀ A : ℤ, ∃ n : ℕ, A ≤ ⌊cfCompleteQuotient x (n+1)⌋) :
    ∀ (A : ℤ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ A ≤ ⌊cfCompleteQuotient x (n+1)⌋ := by
  let a (n : ℕ) := ⌊cfCompleteQuotient x (n+1)⌋
  have hfinite : ∀ N : ℕ, ∃ B : ℤ, ∀ n : ℕ, n < N → a n ≤ B := by
    intro N
    induction N with
    | zero => exact ⟨0,fun n hn => by omega⟩
    | succ N ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨max B (a N),fun n hn => ?_⟩
      by_cases h : n < N
      · exact (hB n h).trans (le_max_left _ _)
      · have h' : n = N := by omega
        rw [h']
        exact le_max_right _ _
  intro A N
  obtain ⟨B,hB⟩ := hfinite N
  obtain ⟨n,hn⟩ := hunb (max A (B+1))
  change max A (B+1) ≤ a n at hn
  refine ⟨n,?_,(le_max_left _ _).trans hn⟩
  by_contra h
  have hlt : n < N := by omega
  have hlo : B+1 ≤ a n := (le_max_right _ _).trans hn
  have hhi := hB n hlt
  omega

/-- For unbounded partial quotients, the nonnegative normalized approximation errors
have lower limit zero: every positive threshold is crossed below at arbitrarily
large reduced denominators. Both the normalized and unnormalized forms are included.
Math Workspace anchor: h-4807204442e88412 -/
theorem cf_unbounded_partial_quotients_small_error {x : ℝ} (hx : Irrational x)
    (hunb : ∀ A : ℤ, ∃ n : ℕ, A ≤ ⌊cfCompleteQuotient x (n+1)⌋)
    (c Q : ℝ) (hc : 0 < c) :
    ∃ p q : ℤ, 0 < q ∧ Q < (q : ℝ) ∧ IsCoprime p q ∧
      |x-(p : ℝ)/(q : ℝ)| < c/(q : ℝ)^2 ∧
      0 ≤ (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| ∧
      (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| < c := by
  obtain ⟨A,hA⟩ := exists_nat_gt (1/c)
  have hApos : (0 : ℝ) < A := (one_div_pos.mpr hc).trans hA
  have hAone : 1 ≤ (A : ℤ) := by
    have hpos : 0 < A := by exact_mod_cast hApos
    exact_mod_cast (show 1 ≤ A by omega)
  obtain ⟨p,q,hq,hQ,hcop,herr,hscaled⟩ :=
    cf_frequent_large_partial_quotients hx (A : ℤ) hAone
      (cf_unbounded_partial_quotients_cofinal x hunb (A : ℤ)) Q
  have hAc : 1/(A : ℝ) < c := by
    have hm := (div_lt_iff₀ hc).mp hA
    exact (div_lt_iff₀ hApos).mpr (by simpa only [mul_comm] using hm)
  have hscaled' : (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| < c := by
    exact (show (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| < 1/(A : ℝ) from
      by simpa only [Int.cast_natCast] using hscaled).trans hAc
  refine ⟨p,q,hq,hQ,hcop,?_,by positivity,hscaled'⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  exact (lt_div_iff₀ (sq_pos_of_pos hqR)).mpr (by simpa only [mul_comm] using hscaled')

private theorem positive_partial_quotient {x : ℝ} (hx : Irrational x) (n : ℕ) :
    1 ≤ ⌊cfCompleteQuotient x (n+1)⌋ := by
  apply Int.le_floor.mpr
  exact_mod_cast (cfCompleteQuotient_succ_gt_one hx n).le

/-- Bounded actual partial quotients force a strict normalized lower bound
at every convergent.
Math Workspace anchor: h-114202fa6d52be9d -/
theorem cf_normalized_error_gt_bounded {x : ℝ} (hx : Irrational x) (n : ℕ) (A : ℤ)
    (hbound : ∀ n : ℕ, ⌊cfCompleteQuotient x (n+1)⌋ ≤ A) :
    1/((A : ℝ)+2) < cfNormalizedError x n := by
  let g := GenContFract.of x
  let t := cfCompleteQuotient x (n+1)
  have hq : 0 < g.dens n := den_positive hx n
  have hp : 0 ≤ (g.contsAux n).b := zero_le_of_contsAux_b
  have ht : 0 < t := zero_lt_one.trans (cfCompleteQuotient_succ_gt_one hx n)
  have hA : (⌊t⌋ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hbound n
  have htupper : t < (A : ℝ)+1 := lt_of_lt_of_le (Int.lt_floor_add_one t)
    (by linarith [hA])
  have hprev : (g.contsAux n).b/g.dens n ≤ 1 :=
    (div_le_iff₀ hq).mpr (by simpa using den_previous_le x n)
  have hD : t+(g.contsAux n).b/g.dens n < (A : ℝ)+2 := by linarith
  have hDpos : 0 < t+(g.contsAux n).b/g.dens n :=
    add_pos_of_pos_of_nonneg ht (div_nonneg hp hq.le)
  rw [cf_normalized_error_exact hx n]
  exact one_div_lt_one_div_of_lt hDpos hD

/-- Every positive integer denominator lies between two actual consecutive
convergent denominators; the possible equality at the first step causes no problem.
Math Workspace anchor: h-114202fa6d52be9d -/
theorem cf_denominator_bracket {x : ℝ} (hx : Irrational x) (q : ℤ) (hq : 0 < q) :
    ∃ n : ℕ, (GenContFract.of x).dens n ≤ (q : ℝ) ∧
      (q : ℝ) < (GenContFract.of x).dens (n+1) := by
  classical
  let g := GenContFract.of x
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp (cf_denominators_tendsto_atTop hx) ((q : ℝ)+1)
  have hE : ∃ n : ℕ, (q : ℝ) < g.dens (n+1) := by
    refine ⟨N,?_⟩
    have h := hN (N+1) (by omega)
    linarith
  let n := Nat.find hE
  have hu : (q : ℝ) < g.dens (n+1) := Nat.find_spec hE
  have hl : g.dens n ≤ (q : ℝ) := by
    cases hn : n with
    | zero =>
      rw [zeroth_den_eq_one]
      exact_mod_cast (show 1 ≤ q by omega)
    | succ k =>
      have hk : k < Nat.find hE := by change k < n; omega
      exact le_of_not_gt (Nat.find_min hE hk)
  exact ⟨n,hl,hu⟩

/-- The strict lower bound applies not only to convergents but to all positive
integer denominators, by the second-kind best approximation theorem.
Math Workspace anchor: h-114202fa6d52be9d -/
theorem cf_bounded_partial_quotients_all_rationals {x : ℝ} (hx : Irrational x)
    (A : ℤ) (hbound : ∀ n : ℕ, ⌊cfCompleteQuotient x (n+1)⌋ ≤ A)
    (p q : ℤ) (hq : 0 < q) :
    1/(((A : ℝ)+2)*(q : ℝ)^2) < |x-(p : ℝ)/(q : ℝ)| ∧
      1/((A : ℝ)+2) < (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| := by
  let g := GenContFract.of x
  obtain ⟨n,hlo,hhi⟩ := cf_denominator_bracket hx q hq
  have hb := (cf_second_kind_best hx n p q hq hhi).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hm : g.dens n*|g.dens n*x-g.nums n| ≤ (q : ℝ)*|(q : ℝ)*x-p| :=
    mul_le_mul hlo hb (abs_nonneg _) hqR.le
  have hsmall := cf_normalized_error_gt_bounded hx n A hbound
  change 1/((A : ℝ)+2) < g.dens n*|g.dens n*x-g.nums n| at hsmall
  have hscaled := hsmall.trans_le hm
  rw [normalized_as_distance x p q hq] at hscaled
  have hAone : 1 ≤ A := (positive_partial_quotient hx 0).trans (hbound 0)
  have hApos : (0 : ℝ) < (A : ℝ)+2 := by
    have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hAone
    linarith
  refine ⟨?_,hscaled⟩
  apply (div_lt_iff₀ (show 0 < ((A : ℝ)+2)*(q : ℝ)^2 by positivity)).mpr
  have hm2 := (div_lt_iff₀ hApos).mp hscaled
  calc
    1 < (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| * ((A : ℝ)+2) := hm2
    _ = _ := by ring

/-- Positive-index partial quotients are bounded precisely when the normalized
rational approximation errors have a uniform positive lower bound.
Math Workspace anchor: h-114202fa6d52be9d -/
theorem cf_bounded_partial_quotients_iff_uniform_lower_bound {x : ℝ} (hx : Irrational x) :
    (∃ A : ℤ, ∀ n : ℕ, ⌊cfCompleteQuotient x (n+1)⌋ ≤ A) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, 0 < q →
        c ≤ (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| := by
  classical
  constructor
  · rintro ⟨A,hA⟩
    have hAone : 1 ≤ A := (positive_partial_quotient hx 0).trans (hA 0)
    have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hAone
    refine ⟨1/((A : ℝ)+2),one_div_pos.mpr (by linarith),fun p q hq => ?_⟩
    exact (cf_bounded_partial_quotients_all_rationals hx A hA p q hq).2.le
  · rintro ⟨c,hc,huniform⟩
    by_contra hbound
    have hunb : ∀ A : ℤ, ∃ n : ℕ, A ≤ ⌊cfCompleteQuotient x (n+1)⌋ := by
      intro A
      by_contra hno
      apply hbound
      exact ⟨A,fun n => (lt_of_not_ge (not_exists.mp hno n)).le⟩
    obtain ⟨p,q,hq,_,_,_,_,hsmall⟩ := cf_unbounded_partial_quotients_small_error hx hunb c 0 hc
    exact (not_lt_of_ge (huniform p q hq)) hsmall

end
end MathLibrary.ClassicalNumberTheory
