import MathLibrary.ClassicalNumberTheory.SqrtTwoApproximationLimit
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Hurwitz approximation and sharpness of the constant -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract Filter
open scoped Topology goldenRatio

noncomputable section

private theorem den_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (GenContFract.of x).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den hx n)

private theorem phi_inv : 1/φ = φ-1 := by
  rw [one_div,Real.inv_goldenRatio,← Real.one_sub_goldenRatio]
  ring

private theorem phi_sum_inv : φ+1/φ = √5 := by
  rw [one_div,Real.inv_goldenRatio,← sub_eq_add_neg]
  exact Real.goldenRatio_sub_goldenConj

private theorem phi_fixed : 1+1/φ = φ := by rw [phi_inv]; ring

private theorem real_partial_quotient_ge_one {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (1 : ℝ) ≤ (⌊cfCompleteQuotient x (n+1)⌋ : ℝ) := by
  have h : 1 ≤ ⌊cfCompleteQuotient x (n+1)⌋ := by
    apply Int.le_floor.mpr
    exact_mod_cast (cfCompleteQuotient_succ_gt_one hx n).le
  exact_mod_cast h

/-- Ratio of adjacent actual convergent denominators. -/
def cfDenominatorGrowth (x : ℝ) (n : ℕ) : ℝ :=
  let g := GenContFract.of x
  g.dens (n+1)/g.dens n

/-- The actual adjacent denominator ratios satisfy the reciprocal recurrence.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem cf_denominator_growth_recurrence {x : ℝ} (hx : Irrational x) (n : ℕ) :
    cfDenominatorGrowth x (n+1) =
      (⌊cfCompleteQuotient x ((n+1)+1)⌋ : ℝ)+1/cfDenominatorGrowth x n := by
  let g := GenContFract.of x
  have h₀ : 0 < g.dens n := den_pos hx n
  have h₁ : 0 < g.dens (n+1) := den_pos hx (n+1)
  have hrec := (cf_continuants_step hx (n+1)).2
  change g.dens (n+1+1) =
    (⌊cfCompleteQuotient x (n+1+1)⌋ : ℝ)*g.dens (n+1)+(g.contsAux (n+1)).b at hrec
  rw [← nth_cont_eq_succ_nth_contAux,← den_eq_conts_b] at hrec
  change g.dens (n+1+1)/g.dens (n+1) =
    (⌊cfCompleteQuotient x (n+1+1)⌋ : ℝ)+1/(g.dens (n+1)/g.dens n)
  rw [hrec]
  field_simp [h₀.ne',h₁.ne']

private theorem cf_denominator_growth_ne_phi {x : ℝ} (hx : Irrational x) (n : ℕ) :
    cfDenominatorGrowth x n ≠ φ := by
  let g := GenContFract.of x
  obtain ⟨p,q,hp,hq,_,hqpos,_⟩ := cf_convergent_in_lowest_terms hx n
  obtain ⟨p',q',hp',hq',_,hqpos',_⟩ := cf_convergent_in_lowest_terms hx (n+1)
  intro heq
  change g.dens (n+1)/g.dens n = φ at heq
  rw [hq,hq'] at heq
  let r : ℚ := (q' : ℚ)/(q : ℚ)
  have hrat : φ = (r : ℝ) := by
    dsimp only [r]
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
    exact heq.symm
  exact Real.goldenRatio_irrational.ne_rat r hrat

private theorem growth_bound_from_large_adjacent {x : ℝ} (hx : Irrational x) (n : ℕ)
    (h₀ : 1/√(5 : ℝ) ≤ cfNormalizedError x n)
    (h₁ : 1/√(5 : ℝ) ≤ cfNormalizedError x (n+1)) :
    cfDenominatorGrowth x n ≤ φ := by
  let u := cfDenominatorGrowth x n
  have hu : 1 ≤ u := (cf_weighted_adjacent_error hx n).1
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hw : u*cfNormalizedError x n + cfNormalizedError x (n+1)/u = 1 :=
    (cf_weighted_adjacent_error hx n).2
  have hl := mul_le_mul_of_nonneg_left h₀ hup.le
  have hr := div_le_div_of_nonneg_right h₁ hup.le
  have hsum := add_le_add hl hr
  have hre : u*(1/√(5 : ℝ))+(1/√5)/u = (u+1/u)/√5 := by ring
  rw [hre,hw] at hsum
  have hspos : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hupper : u+1/u ≤ √5 := by
    have hh := (div_le_iff₀ hspos).mp hsum
    simpa only [one_mul] using hh
  rw [← phi_sum_inv] at hupper
  by_contra hnot
  have hgt : φ < u := lt_of_not_ge hnot
  have hm : φ < u*φ := by
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (Real.one_lt_goldenRatio.trans hgt) Real.goldenRatio_pos
  have hnum : 0 < (u-φ)*(u*φ-1) :=
    mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.one_lt_goldenRatio.trans hm))
  have hd : 0 < u*φ := mul_pos hup Real.goldenRatio_pos
  have heq : (u+1/u)-(φ+1/φ) = ((u-φ)*(u*φ-1))/(u*φ) := by
    field_simp [hup.ne',Real.goldenRatio_ne_zero]; ring
  have hpos := div_pos hnum hd
  rw [← heq] at hpos
  linarith

/-- At least one among three consecutive actual normalized errors is strictly
below the Hurwitz constant.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem cf_hurwitz_three_consecutive {x : ℝ} (hx : Irrational x) (n : ℕ) :
    cfNormalizedError x n < 1/√5 ∨
    cfNormalizedError x (n+1) < 1/√5 ∨
    cfNormalizedError x (n+1+1) < 1/√5 := by
  by_cases h₀ : cfNormalizedError x n < 1/√5
  · exact Or.inl h₀
  by_cases h₁ : cfNormalizedError x (n+1) < 1/√5
  · exact Or.inr (Or.inl h₁)
  by_cases h₂ : cfNormalizedError x (n+1+1) < 1/√5
  · exact Or.inr (Or.inr h₂)
  exfalso
  let u := cfDenominatorGrowth x n
  let v := cfDenominatorGrowth x (n+1)
  have hu₀ : u ≤ φ := growth_bound_from_large_adjacent hx n
    (le_of_not_gt h₀) (le_of_not_gt h₁)
  have hv₀ : v ≤ φ := growth_bound_from_large_adjacent hx (n+1)
    (le_of_not_gt h₁) (le_of_not_gt h₂)
  have hne : u ≠ φ := cf_denominator_growth_ne_phi hx n
  have hu : u < φ := lt_of_le_of_ne hu₀ hne
  have hup : 0 < u := zero_lt_one.trans_le (cf_weighted_adjacent_error hx n).1
  have hInv : 1/φ < 1/u := one_div_lt_one_div_of_lt hup hu
  have hrec : v = (⌊cfCompleteQuotient x (n+1+1)⌋ : ℝ)+1/u :=
    cf_denominator_growth_recurrence hx n
  have ha : (1 : ℝ) ≤ (⌊cfCompleteQuotient x (n+1+1)⌋ : ℝ) :=
    real_partial_quotient_ge_one hx (n+1)
  have hg : 1+1/φ = φ := phi_fixed
  linarith

private theorem normalized_distance (x : ℝ) (p q : ℤ) (hq : 0 < q) :
    (q : ℝ) * |(q : ℝ)*x-p| = (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (q : ℝ)*x-p = (q : ℝ)*(x-(p : ℝ)/(q : ℝ)) := by field_simp [hqR.ne']
  rw [he,abs_mul,abs_of_pos hqR]
  ring

/-- Every irrational real has reduced approximants at arbitrarily large positive
denominators satisfying the strict Hurwitz estimate.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem hurwitz_approximations {x : ℝ} (hx : Irrational x) (Q : ℝ) :
    ∃ p q : ℤ, 0 < q ∧ Q < (q : ℝ) ∧ IsCoprime p q ∧
      |x-(p : ℝ)/(q : ℝ)| < 1/(√5*(q : ℝ)^2) := by
  let g := GenContFract.of x
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp (cf_denominators_tendsto_atTop hx) (Q+1)
  obtain ⟨n,hn,hsmall⟩ : ∃ n : ℕ, N ≤ n ∧ cfNormalizedError x n < 1/√5 := by
    rcases cf_hurwitz_three_consecutive hx N with h | h | h
    · exact ⟨N,le_rfl,h⟩
    · exact ⟨N+1,by omega,h⟩
    · exact ⟨N+1+1,by omega,h⟩
  obtain ⟨p,q,hp,hq,hcop,hqpos,_⟩ := cf_convergent_in_lowest_terms hx n
  have hd := hN n hn
  rw [hq] at hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hspos : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  change g.dens n * |g.dens n*x-g.nums n| < 1/√5 at hsmall
  rw [hp,hq,normalized_distance x p q hqpos] at hsmall
  refine ⟨p,q,hqpos,by linarith,hcop,?_⟩
  apply (lt_div_iff₀ (show 0 < √5*(q : ℝ)^2 by positivity)).mpr
  have hm := (lt_div_iff₀ hspos).mp hsmall
  calc
    _ = (q : ℝ)^2*|x-(p : ℝ)/(q : ℝ)| * √5 := by ring
    _ < 1 := hm

private theorem phi_floor : ⌊φ⌋ = 1 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  exact ⟨Real.one_lt_goldenRatio.le,Real.goldenRatio_lt_two⟩

private theorem phi_complete_step : (Int.fract φ)⁻¹ = φ := by
  rw [Int.fract,phi_floor,Int.cast_one,← phi_inv,one_div,inv_inv]

/-- All actual complete quotients of the golden ratio are itself.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_complete_quotient (n : ℕ) :
    cfCompleteQuotient φ n = φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient φ n))⁻¹ = φ
    rw [ih,phi_complete_step]

/-- All actual partial quotients of the golden ratio are one.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_partial_quotient (n : ℕ) :
    ⌊cfCompleteQuotient φ n⌋ = 1 := by rw [goldenRatio_complete_quotient,phi_floor]

private theorem phi_den_recurrence (n : ℕ) :
    let g := GenContFract.of φ
    g.dens (n+1) = g.dens n+(g.contsAux n).b := by
  have h := (cf_continuants_step Real.goldenRatio_irrational n).2
  rw [goldenRatio_partial_quotient,Int.cast_one,one_mul] at h
  exact h

/-- Actual golden-ratio convergent denominators (and previous denominators)
are precisely Fibonacci numbers.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_denominators_fibonacci (n : ℕ) :
    let g := GenContFract.of φ
    (g.contsAux n).b = (Nat.fib n : ℝ) ∧ g.dens n = (Nat.fib (n+1) : ℝ) := by
  let g := GenContFract.of φ
  change (g.contsAux n).b = (Nat.fib n : ℝ) ∧ g.dens n = (Nat.fib (n+1) : ℝ)
  induction n with
  | zero => rw [zeroth_contAux_eq_one_zero,zeroth_den_eq_one]; norm_num
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih
    constructor
    · rw [← nth_cont_eq_succ_nth_contAux,← den_eq_conts_b,hq]
    · rw [phi_den_recurrence,hp,hq,Nat.fib_add_two]
      push_cast
      ring

/-- Actual previous/current denominator ratio of the golden ratio. -/
def goldenRatioDenominatorRatio (n : ℕ) : ℝ :=
  let g := GenContFract.of φ
  (g.contsAux n).b/g.dens n

private theorem phi_ratio_nonneg (n : ℕ) : 0 ≤ goldenRatioDenominatorRatio n :=
  div_nonneg zero_le_of_contsAux_b (den_pos Real.goldenRatio_irrational n).le

private theorem phi_ratio_zero : goldenRatioDenominatorRatio 0 = 0 := by
  rw [goldenRatioDenominatorRatio,zeroth_contAux_eq_one_zero,zeroth_den_eq_one]
  norm_num

/-- The actual previous/current ratios obey the golden-ratio reciprocal recurrence.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_ratio_recurrence (n : ℕ) :
    goldenRatioDenominatorRatio (n+1) = 1/(1+goldenRatioDenominatorRatio n) := by
  let g := GenContFract.of φ
  have hq : 0 < g.dens n := den_pos Real.goldenRatio_irrational n
  have hp : 0 ≤ (g.contsAux n).b := zero_le_of_contsAux_b
  change ((g.contsAux (n+1)).b)/g.dens (n+1) =
    1/(1+(g.contsAux n).b/g.dens n)
  rw [← nth_cont_eq_succ_nth_contAux,← den_eq_conts_b,phi_den_recurrence]
  have hD : 0 < g.dens n+(g.contsAux n).b := add_pos_of_pos_of_nonneg hq hp
  have hR : 0 < 1+(g.contsAux n).b/g.dens n :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hp hq.le)
  change g.dens n/(g.dens n+(g.contsAux n).b) =
    1/(1+(g.contsAux n).b/g.dens n)
  apply (div_eq_div_iff hD.ne' hR.ne').mpr
  have hcancel : g.dens n*((g.contsAux n).b/g.dens n) = (g.contsAux n).b := by
    field_simp [hq.ne']
  rw [mul_add,mul_one,one_mul,hcancel]

/-- From the first positive index, the ratios lie inside the contraction interval.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_ratio_interval (n : ℕ) :
    1/2 ≤ goldenRatioDenominatorRatio (n+1) ∧ goldenRatioDenominatorRatio (n+1) ≤ 1 := by
  induction n with
  | zero => rw [goldenRatio_ratio_recurrence,phi_ratio_zero]; norm_num
  | succ n ih =>
    rw [goldenRatio_ratio_recurrence (n+1)]
    have hp : 0 < 1+goldenRatioDenominatorRatio (n+1) := by linarith [ih.1]
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [ih.2]),
      (div_le_iff₀ hp).mpr (by linarith [ih.1])⟩

private theorem inv_phi_interval : (1/2 : ℝ) ≤ 1/φ ∧ 1/φ ≤ 1 := by
  exact ⟨(le_div_iff₀ Real.goldenRatio_pos).mpr (by linarith [Real.goldenRatio_lt_two]),
    (div_le_iff₀ Real.goldenRatio_pos).mpr (by linarith [Real.one_lt_goldenRatio])⟩

/-- On the ratio interval [1/2,1] the reciprocal map with offset at least one
is a contraction with constant at most 4/9.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem reciprocal_offset_half_contraction (a u v : ℝ)
    (ha : 1 ≤ a) (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) :
    |1/(a+u)-1/(a+v)| ≤ (4/9)*|u-v| := by
  have hu₂ : (3/2 : ℝ) ≤ a+u := by linarith
  have hv₂ : (3/2 : ℝ) ≤ a+v := by linarith
  have hup : 0 < a+u := by linarith
  have hvp : 0 < a+v := by linarith
  have hp : 0 < (a+u)*(a+v) := mul_pos hup hvp
  have h₉ : (9/4 : ℝ) ≤ (a+u)*(a+v) := by
    have hm := mul_le_mul hu₂ hv₂ (by norm_num : (0 : ℝ) ≤ 3/2) hup.le
    linarith
  have heq : 1/(a+u)-1/(a+v) = (v-u)/((a+u)*(a+v)) := by
    field_simp [hup.ne',hvp.ne']; ring
  rw [heq,abs_div,abs_of_pos hp,abs_sub_comm v u]
  calc
    _ ≤ |u-v|/(9/4) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h₉
    _ = _ := by ring

/-- The golden ratio's actual denominator ratios converge to 1/φ.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_ratio_tendsto :
    Tendsto goldenRatioDenominatorRatio atTop (𝓝 (1/φ)) := by
  let r : ℝ := 1/φ
  have hfixed : 1/(1+r) = r := by
    change 1/(1+1/φ) = 1/φ
    rw [phi_fixed]
  have hr : 1/2 ≤ r := inv_phi_interval.1
  have hgeom : ∀ n : ℕ, |goldenRatioDenominatorRatio (n+1)-r| ≤
      (4/9 : ℝ)^n * |goldenRatioDenominatorRatio 1-r| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        |goldenRatioDenominatorRatio (n+1+1)-r| =
          |1/(1+goldenRatioDenominatorRatio (n+1))-1/(1+r)| := by
            rw [goldenRatio_ratio_recurrence,hfixed]
        _ ≤ (4/9 : ℝ)*|goldenRatioDenominatorRatio (n+1)-r| :=
          reciprocal_offset_half_contraction 1 _ r (by norm_num) (goldenRatio_ratio_interval n).1 hr
        _ ≤ (4/9 : ℝ)*((4/9 : ℝ)^n*|goldenRatioDenominatorRatio 1-r|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4/9 : ℝ)^(n+1)*|goldenRatioDenominatorRatio 1-r| := by rw [pow_succ]; ring
  have hlim : Tendsto (fun n : ℕ => (4/9 : ℝ)^n*|goldenRatioDenominatorRatio 1-r|)
    atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4/9)
        (by norm_num : (4/9 : ℝ) < 1)).mul_const |goldenRatioDenominatorRatio 1-r|
  change Tendsto goldenRatioDenominatorRatio atTop (𝓝 r)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N+1,fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k =>
    have hk : N ≤ k := by omega
    have h := hN k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
    rw [Real.dist_eq]
    exact (hgeom k).trans_lt h

/-- Actual normalized approximation errors of the golden ratio converge to 1/√5.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_normalized_error_tendsto :
    Tendsto (cfNormalizedError φ) atTop (𝓝 (1/√5)) := by
  let r : ℝ := 1/φ
  have hr : 1/2 ≤ r := inv_phi_interval.1
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp goldenRatio_ratio_tendsto ε hε
  refine ⟨N+1,fun n hn => ?_⟩
  have hclose := hN n (by omega)
  rw [Real.dist_eq] at hclose
  change |goldenRatioDenominatorRatio n-r| < ε at hclose
  have hθ : cfNormalizedError φ n = 1/(φ+goldenRatioDenominatorRatio n) := by
    simpa only [goldenRatio_complete_quotient,goldenRatioDenominatorRatio] using
      cf_normalized_error_exact Real.goldenRatio_irrational n
  have hu : 1/2 ≤ goldenRatioDenominatorRatio n := by
    cases n with
    | zero => omega
    | succ k => exact (goldenRatio_ratio_interval k).1
  have heq : φ+r = √5 := phi_sum_inv
  rw [Real.dist_eq,hθ,← heq]
  exact (reciprocal_offset_half_contraction φ (goldenRatioDenominatorRatio n) r
    Real.one_lt_goldenRatio.le hu hr).trans_lt (by linarith)

/-- The exact lower limit of all golden-ratio approximation errors is 1/√5,
expressed by the eventual universal lower side and arbitrarily large reduced
denominators with errors approaching this value.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem goldenRatio_rational_error_liminf :
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, ∀ p q : ℤ, 0 < q → Q ≤ (q : ℝ) →
      1/√5-ε < (q : ℝ) * |(q : ℝ)*φ-p|) ∧
    (∀ ε Q : ℝ, 0 < ε → ∃ p q : ℤ, 0 < q ∧ Q < (q : ℝ) ∧ IsCoprime p q ∧
      |(q : ℝ) * |(q : ℝ)*φ-p| - 1/√5| < ε) := by
  let g := GenContFract.of φ
  have hx := Real.goldenRatio_irrational
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp goldenRatio_normalized_error_tendsto ε hε
    refine ⟨g.dens N,fun p q hq hQ => ?_⟩
    obtain ⟨n,hlo,hhi⟩ := cf_denominator_bracket hx q hq
    have hm : Monotone g.dens := monotone_nat_of_le_succ fun n =>
      GenContFract.of_den_mono (v := φ) (n := n)
    have hn : N ≤ n := by
      by_contra hnot
      have hh : n+1 ≤ N := by omega
      have hh' := hm hh
      change g.dens (n+1) ≤ g.dens N at hh'
      change (q : ℝ) < g.dens (n+1) at hhi
      linarith
    have hclose := hN n hn
    rw [Real.dist_eq] at hclose
    have hnear := (abs_lt.mp hclose).1
    have hb := (cf_second_kind_best hx n p q hq hhi).1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hle : cfNormalizedError φ n ≤ (q : ℝ) * |(q : ℝ)*φ-p| :=
      mul_le_mul hlo hb (abs_nonneg _) hqR.le
    linarith
  · intro ε Q hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp goldenRatio_normalized_error_tendsto ε hε
    obtain ⟨M,hM⟩ := tendsto_atTop_atTop.mp (cf_denominators_tendsto_atTop hx) (Q+1)
    let n := max N M
    obtain ⟨p,q,hp,hq,hcop,hqpos,_⟩ := cf_convergent_in_lowest_terms hx n
    have hQ := hM n (le_max_right _ _)
    rw [hq] at hQ
    have hclose := hN n (le_max_left _ _)
    rw [Real.dist_eq] at hclose
    change |g.dens n * |g.dens n*φ-g.nums n| - 1/√5| < ε at hclose
    rw [hq,hp] at hclose
    exact ⟨p,q,hqpos,by linarith,hcop,hclose⟩

/-- Sharpness: at the irrational golden ratio, any strictly smaller positive
constant fails for every sufficiently large integer denominator.
Math Workspace anchor: h-1eca44a2f365f858 -/
theorem hurwitz_sharp_at_goldenRatio (c : ℝ) (_hc : 0 < c) (hsmall : c < 1/√5) :
    Irrational φ ∧ ∃ Q : ℝ, ∀ p q : ℤ, 0 < q → Q ≤ (q : ℝ) →
      c/(q : ℝ)^2 < |φ-(p : ℝ)/(q : ℝ)| := by
  let ε : ℝ := (1/√5-c)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨Q,hQ⟩ := goldenRatio_rational_error_liminf.1 ε hε
  refine ⟨Real.goldenRatio_irrational,Q,fun p q hq hqQ => ?_⟩
  have hnear := hQ p q hq hqQ
  have hscaled : c < (q : ℝ) * |(q : ℝ)*φ-p| := by dsimp [ε] at hnear; linarith
  rw [normalized_distance φ p q hq] at hscaled
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_lt_iff₀ (sq_pos_of_pos hqR)).mpr (by simpa only [mul_comm] using hscaled)

end
end MathLibrary.ClassicalNumberTheory
