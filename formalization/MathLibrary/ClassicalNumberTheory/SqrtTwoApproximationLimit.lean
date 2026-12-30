import MathLibrary.ClassicalNumberTheory.PartialQuotientBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The exact lower approximation-error limit for square root of two. -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract Filter
open scoped Topology

noncomputable section

private theorem sqrtTwo_gt_one : (1 : ℝ) < √2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem sqrtTwo_lt_two : √(2 : ℝ) < 2 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem sqrtTwo_den_positive (n : ℕ) :
    0 < (GenContFract.of (√(2 : ℝ))).dens n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos)
    (irrational_cf_fib_le_den irrational_sqrt_two n)

/-- Every positive-index actual complete quotient of square root of two is √2+1.
Math Workspace anchor: h-47fbe755938594ef -/
theorem sqrtTwo_next_complete_quotient (n : ℕ) :
    cfCompleteQuotient (√(2 : ℝ)) (n+1) = √2+1 := by
  induction n with
  | zero => exact sqrtTwo_completeQuotients.1
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient (√(2 : ℝ)) (n+1)))⁻¹ = √2+1
    rw [ih]
    exact sqrtTwo_completeQuotients.2

/-- The actual previous/current denominator ratio. -/
def sqrtTwoDenominatorRatio (n : ℕ) : ℝ :=
  let g := GenContFract.of (√(2 : ℝ))
  (g.contsAux n).b/g.dens n

private theorem sqrtTwo_ratio_nonnegative (n : ℕ) : 0 ≤ sqrtTwoDenominatorRatio n :=
  div_nonneg zero_le_of_contsAux_b (sqrtTwo_den_positive n).le

/-- The numerator of the next ratio is the actual current denominator,
and the actual partial quotient is two.
Math Workspace anchor: h-47fbe755938594ef -/
theorem sqrtTwo_ratio_recurrence (n : ℕ) :
    sqrtTwoDenominatorRatio (n+1) = 1/(2+sqrtTwoDenominatorRatio n) := by
  let g := GenContFract.of (√(2 : ℝ))
  have h₀ : 0 < g.dens n := sqrtTwo_den_positive n
  have hp : 0 ≤ (g.contsAux n).b := zero_le_of_contsAux_b
  have hfloor : ⌊cfCompleteQuotient (√(2 : ℝ)) (n+1)⌋ = 2 := by
    rw [sqrtTwo_next_complete_quotient]
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨by linarith [sqrtTwo_gt_one],by linarith [sqrtTwo_lt_two]⟩
  have hrec := (cf_continuants_step irrational_sqrt_two n).2
  change g.dens (n+1) = (⌊cfCompleteQuotient (√(2 : ℝ)) (n+1)⌋ : ℝ)*g.dens n +
      (g.contsAux n).b at hrec
  rw [hfloor] at hrec
  norm_num at hrec
  change ((g.contsAux (n+1)).b)/g.dens (n+1) =
    1/(2+(g.contsAux n).b/g.dens n)
  rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, hrec]
  have hD : 0 < 2*g.dens n+(g.contsAux n).b :=
    add_pos_of_pos_of_nonneg (mul_pos two_pos h₀) hp
  have hR : 0 < 2+(g.contsAux n).b/g.dens n :=
    add_pos_of_pos_of_nonneg two_pos (div_nonneg hp h₀.le)
  field_simp [h₀.ne',hD.ne',hR.ne']

/-- For any offset at least two, the reciprocal offset map has Lipschitz
constant at most one fourth on the nonnegative half-line.
Math Workspace anchor: h-47fbe755938594ef -/
theorem reciprocal_offset_contraction (a u v : ℝ)
    (ha : 2 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |1/(a+u)-1/(a+v)| ≤ (1/4)*|u-v| := by
  have hu₂ : 2 ≤ a+u := by linarith
  have hv₂ : 2 ≤ a+v := by linarith
  have hup : 0 < a+u := by linarith
  have hvp : 0 < a+v := by linarith
  have hp : 0 < (a+u)*(a+v) := mul_pos hup hvp
  have h₄ : 4 ≤ (a+u)*(a+v) := by
    have hm := mul_le_mul hu₂ hv₂ (by norm_num : (0 : ℝ) ≤ 2) hup.le
    linarith
  have heq : 1/(a+u)-1/(a+v) = (v-u)/((a+u)*(a+v)) := by
    field_simp [hup.ne',hvp.ne']; ring
  rw [heq,abs_div,abs_of_pos hp,abs_sub_comm v u]
  calc
    _ ≤ |u-v|/4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h₄
    _ = _ := by ring

private theorem sqrtTwo_ratio_fixed :
    (1 : ℝ)/(2+(√2-1)) = √2-1 := by
  have h : (2 : ℝ)+(√2-1) ≠ 0 := by linarith [sqrtTwo_gt_one]
  field_simp [h]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Convergence of the actual previous/current denominator ratios, proved
by the geometric decay furnished by the one-fourth contraction.
Math Workspace anchor: h-47fbe755938594ef -/
theorem sqrtTwo_ratio_tendsto :
    Tendsto sqrtTwoDenominatorRatio atTop (𝓝 (√(2 : ℝ)-1)) := by
  let r : ℝ := √2-1
  have hr : 0 ≤ r := by dsimp [r]; linarith [sqrtTwo_gt_one]
  have hfixed : 1/(2+r) = r := sqrtTwo_ratio_fixed
  have hgeom : ∀ n : ℕ, |sqrtTwoDenominatorRatio n-r| ≤
      (1/4 : ℝ)^n * |sqrtTwoDenominatorRatio 0-r| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        |sqrtTwoDenominatorRatio (n+1)-r| =
            |1/(2+sqrtTwoDenominatorRatio n)-1/(2+r)| := by rw [sqrtTwo_ratio_recurrence,hfixed]
        _ ≤ (1/4 : ℝ)*|sqrtTwoDenominatorRatio n-r| :=
          reciprocal_offset_contraction 2 (sqrtTwoDenominatorRatio n) r (by norm_num)
            (sqrtTwo_ratio_nonnegative n) hr
        _ ≤ (1/4 : ℝ)*((1/4 : ℝ)^n*|sqrtTwoDenominatorRatio 0-r|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1/4 : ℝ)^(n+1)*|sqrtTwoDenominatorRatio 0-r| := by rw [pow_succ]; ring
  have hlim : Tendsto (fun n : ℕ => (1/4 : ℝ)^n*|sqrtTwoDenominatorRatio 0-r|)
    atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
        (by norm_num : (1/4 : ℝ) < 1)).mul_const |sqrtTwoDenominatorRatio 0-r|
  change Tendsto sqrtTwoDenominatorRatio atTop (𝓝 r)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq]
  exact (hgeom n).trans_lt h

/-- Actual convergent normalized errors converge to 1/(2√2).
Math Workspace anchor: h-47fbe755938594ef -/
theorem sqrtTwo_normalized_error_tendsto :
    Tendsto (cfNormalizedError (√(2 : ℝ))) atTop (𝓝 (1/(2*√2))) := by
  let r : ℝ := √2-1
  let a : ℝ := √2+1
  have hr : 0 ≤ r := by dsimp [r]; linarith [sqrtTwo_gt_one]
  have ha : 2 ≤ a := by dsimp [a]; linarith [sqrtTwo_gt_one]
  have heq : a+r = 2*√(2 : ℝ) := by dsimp [a,r]; ring
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp sqrtTwo_ratio_tendsto ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hclose := hN n hn
  rw [Real.dist_eq] at hclose
  change |sqrtTwoDenominatorRatio n-r| < ε at hclose
  have hθ : cfNormalizedError (√(2 : ℝ)) n = 1/(a+sqrtTwoDenominatorRatio n) := by
    simpa only [sqrtTwo_next_complete_quotient,sqrtTwoDenominatorRatio,a] using
      cf_normalized_error_exact irrational_sqrt_two n
  rw [Real.dist_eq,hθ,← heq]
  exact (reciprocal_offset_contraction a (sqrtTwoDenominatorRatio n) r ha
    (sqrtTwo_ratio_nonnegative n) hr).trans_lt (by linarith)

/-- The lower limit over all integer numerator choices and unbounded positive
denominators is exactly 1/(2√2): eventual universal lower side and arbitrarily
large reduced denominators attaining every neighborhood of this value.
Math Workspace anchor: h-47fbe755938594ef -/
theorem sqrtTwo_rational_error_liminf :
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, ∀ p q : ℤ, 0 < q → Q ≤ (q : ℝ) →
      1/(2*√(2 : ℝ))-ε < (q : ℝ) * |(q : ℝ)*√2-p|) ∧
    (∀ ε Q : ℝ, 0 < ε → ∃ p q : ℤ, 0 < q ∧ Q < (q : ℝ) ∧ IsCoprime p q ∧
      |(q : ℝ) * |(q : ℝ)*√2-p| - 1/(2*√(2 : ℝ))| < ε) := by
  let g := GenContFract.of (√(2 : ℝ))
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp sqrtTwo_normalized_error_tendsto ε hε
    refine ⟨g.dens N,fun p q hq hQ => ?_⟩
    obtain ⟨n,hlo,hhi⟩ := cf_denominator_bracket irrational_sqrt_two q hq
    have hm : Monotone g.dens := monotone_nat_of_le_succ fun n =>
      GenContFract.of_den_mono (v := √(2 : ℝ)) (n := n)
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
    have hb := (cf_second_kind_best irrational_sqrt_two n p q hq hhi).1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hle : cfNormalizedError (√(2 : ℝ)) n ≤ (q : ℝ) * |(q : ℝ)*√2-p| := by
      exact mul_le_mul hlo hb (abs_nonneg _) hqR.le
    linarith
  · intro ε Q hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp sqrtTwo_normalized_error_tendsto ε hε
    obtain ⟨M,hM⟩ := tendsto_atTop_atTop.mp
      (cf_denominators_tendsto_atTop irrational_sqrt_two) (Q+1)
    let n := max N M
    obtain ⟨p,q,hp,hq,hcop,hqpos,_⟩ := cf_convergent_in_lowest_terms irrational_sqrt_two n
    have hQ := hM n (le_max_right _ _)
    rw [hq] at hQ
    have hclose := hN n (le_max_left _ _)
    rw [Real.dist_eq] at hclose
    change |g.dens n * |g.dens n*√2-g.nums n| - 1/(2*√(2 : ℝ))| < ε at hclose
    rw [hq,hp] at hclose
    exact ⟨p,q,hqpos,by linarith,hcop,hclose⟩

/-- Comparison with the golden-ratio constant appearing in the preceding result.
Math Workspace anchor: h-47fbe755938594ef -/
theorem sqrtTwo_limit_lt_golden_constant :
    (1 : ℝ)/(2*√2) < 1/√5 := by
  have hpos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hcmp : √(5 : ℝ) < 2*√2 :=
    (Real.sqrt_lt (by norm_num) (by positivity)).mpr (by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by norm_num)) hcmp

end
end MathLibrary.ClassicalNumberTheory
