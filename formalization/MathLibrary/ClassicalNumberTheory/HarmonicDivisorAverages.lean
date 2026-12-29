import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Harmonic sums and divisor averages -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset
open scoped Asymptotics BigOperators

/-- An arithmetic mean over the initial segment with a positive cutoff.
Math Workspace anchor: h-035f27a368a70651 -/
noncomputable def finiteArithmeticAverage (f : ArithmeticFunction ℝ) (N : {n : ℕ // 0 < n}) : ℝ :=
  (∑ n ∈ Ioc 0 N.val, f n) / (N.val : ℝ)

private theorem harmonic_eq_sum_reciprocals (N : ℕ) :
    (harmonic N : ℝ) = ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) := by
  have hinterval : Icc 1 N = Ioc 0 N := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, hinterval]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]

private theorem harmonic_lt_one_add_log {N : ℕ} (hN : 1 < N) :
    (harmonic N : ℝ) < 1 + Real.log N := by
  have h := Real.strictAnti_eulerMascheroniSeq' hN
  rw [Real.eulerMascheroniSeq'_one, Real.eulerMascheroniSeq',
    if_neg (by omega : N ≠ 0)] at h
  linarith

/-- The logarithmic bounds with a strict lower bound and the exact upper equality case.
Math Workspace anchor: h-e3708783ac07bf3e -/
theorem harmonic_log_bounds {N : ℕ} (hN : 0 < N) :
    Real.log ((N : ℝ) + 1) < (harmonic N : ℝ) ∧
      (harmonic N : ℝ) ≤ 1 + Real.log N ∧
      ((harmonic N : ℝ) = 1 + Real.log N ↔ N = 1) := by
  have h := Real.strictMono_eulerMascheroniSeq hN
  rw [Real.eulerMascheroniSeq_zero, Real.eulerMascheroniSeq, sub_pos] at h
  refine ⟨h, harmonic_le_one_add_log N, ⟨?_, ?_⟩⟩
  · intro heq
    by_contra hne
    exact (ne_of_lt (harmonic_lt_one_add_log (by omega))) heq
  · rintro rfl
    norm_num [harmonic_succ, harmonic_zero]

/-- The total number of positive divisors counted over an initial segment.
Math Workspace anchor: h-65ce33e68e08dcc1 -/
def divisorPrefixTotal (N : ℕ) : ℕ :=
  ∑ n ∈ Ioc 0 N, sigma 0 n

/-- The mean divisor count uses the positive cutoff from the definition of the mean.
Math Workspace anchor: h-65ce33e68e08dcc1 -/
noncomputable def averageDivisorCount (N : {n : ℕ // 0 < n}) : ℝ :=
  finiteArithmeticAverage (sigma 0 : ArithmeticFunction ℝ) N

/-- The divisor-count average is its total divided by the number of inputs.
Math Workspace anchor: h-65ce33e68e08dcc1 -/
theorem averageDivisorCount_eq_total_div (N : {n : ℕ // 0 < n}) :
    averageDivisorCount N = (divisorPrefixTotal N.val : ℝ) / (N.val : ℝ) := by
  simp only [averageDivisorCount, finiteArithmeticAverage, divisorPrefixTotal, Nat.cast_sum,
    natCoe_apply]

private theorem quotient_gap_bounds (N d : ℕ) :
    0 ≤ (N : ℝ) / (d : ℝ) - (N / d : ℕ) ∧
      (N : ℝ) / (d : ℝ) - (N / d : ℕ) < 1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ) N d]
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
    sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Nat.lt_floor_add_one ((N : ℝ) / d))⟩

/-- The harmonic estimate minus the actual divisor count.
Math Workspace anchor: h-a008324af472cc2f -/
noncomputable def divisorPrefixError (N : ℕ) : ℝ :=
  (N : ℝ) * (harmonic N : ℝ) - (divisorPrefixTotal N : ℝ)

/-- The individual floor errors add up to the total error.
Math Workspace anchor: h-a008324af472cc2f -/
theorem divisorPrefixError_eq_sum (N : ℕ) :
    divisorPrefixError N = ∑ d ∈ Ioc 0 N, ((N : ℝ) / (d : ℝ) - (N / d : ℕ)) := by
  rw [divisorPrefixError, harmonic_eq_sum_reciprocals, divisorPrefixTotal,
    sum_Ioc_sigma0_eq_sum_div, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  simp only [div_eq_mul_inv, one_mul]

/-- The count and the normalized mean have their respective strict rounding-error bounds.
Math Workspace anchor: h-a008324af472cc2f -/
theorem divisorPrefixError_bounds {N : ℕ} (hN : 0 < N) :
    (0 ≤ divisorPrefixError N ∧ divisorPrefixError N < N) ∧
      (0 ≤ (harmonic N : ℝ) - averageDivisorCount ⟨N, hN⟩ ∧
        (harmonic N : ℝ) - averageDivisorCount ⟨N, hN⟩ < 1) := by
  have hcast : (0 : ℝ) < N := by exact_mod_cast hN
  have hnonempty : (Ioc 0 N).Nonempty := ⟨N, mem_Ioc.mpr ⟨hN, le_rfl⟩⟩
  have htotal : 0 ≤ divisorPrefixError N ∧ divisorPrefixError N < N := by
    rw [divisorPrefixError_eq_sum]
    refine ⟨sum_nonneg fun d _ => (quotient_gap_bounds N d).1, ?_⟩
    calc
      _ < ∑ _d ∈ Ioc 0 N, (1 : ℝ) :=
        sum_lt_sum_of_nonempty hnonempty fun d _ => (quotient_gap_bounds N d).2
      _ = N := by simp
  have hmean : (harmonic N : ℝ) - averageDivisorCount ⟨N, hN⟩ =
      divisorPrefixError N / (N : ℝ) := by
    rw [averageDivisorCount_eq_total_div, divisorPrefixError]
    change (harmonic N : ℝ) - (divisorPrefixTotal N : ℝ) / (N : ℝ) = _
    field_simp
  rw [hmean]
  exact ⟨htotal, div_nonneg htotal.1 hcast.le, (div_lt_one hcast).mpr htotal.2⟩

/-- The four-card count by input and by divisor, with the exact total and mean errors.
Math Workspace anchor: h-f7c2c30e402c96f0 -/
theorem divisor_averages_four :
    divisorPrefixTotal 4 = 8 ∧ (∑ d ∈ Ioc 0 4, (4 : ℕ) / d) = 8 ∧
      ([1, 2, 3, 4].map fun d => (4 : ℕ) / d) = [4, 2, 1, 1] ∧
      averageDivisorCount ⟨4, by decide⟩ = 2 ∧ divisorPrefixError 4 = 1 / 3 ∧
      (harmonic 4 : ℝ) - averageDivisorCount ⟨4, by decide⟩ = 1 / 12 := by
  have htotal : divisorPrefixTotal 4 = 8 := by decide
  have hharmonic : (harmonic 4 : ℝ) = 25 / 12 := by
    norm_num [harmonic, sum_range_succ, Rat.cast_inv]
  refine ⟨htotal, by decide, by decide, ?_, ?_, ?_⟩
  · rw [averageDivisorCount_eq_total_div]
    change (divisorPrefixTotal 4 : ℝ) / 4 = 2
    norm_num [htotal]
  · norm_num [divisorPrefixError, hharmonic, htotal]
  · rw [averageDivisorCount_eq_total_div]
    change (harmonic 4 : ℝ) - (divisorPrefixTotal 4 : ℝ) / 4 = 1 / 12
    norm_num [hharmonic, htotal]

/-- The explicit logarithmic error inequalities for the count and average.
Math Workspace anchor: h-ed6172d3cbdf35a5 -/
theorem divisor_log_error_bounds {N : ℕ} (hN : 0 < N) :
    -(N : ℝ) < (divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N ∧
      (divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N ≤ N ∧
      |averageDivisorCount ⟨N, hN⟩ - Real.log N| ≤ 1 := by
  have hcast : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hHlower, hHupper, _⟩ := harmonic_log_bounds hN
  have hHlog : Real.log N < (harmonic N : ℝ) :=
    (Real.log_lt_log hcast (by linarith : (N : ℝ) < (N : ℝ) + 1)).trans hHlower
  have hmulLower := mul_lt_mul_of_pos_left hHlog hcast
  have hmulUpper := mul_le_mul_of_nonneg_left hHupper hcast.le
  rw [mul_add, mul_one] at hmulUpper
  obtain ⟨⟨hE0, hElt⟩, -⟩ := divisorPrefixError_bounds hN
  rw [divisorPrefixError] at hE0 hElt
  have hlower : -(N : ℝ) < (divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N := by linarith
  have hupper : (divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N ≤ N := by linarith
  have hmean : averageDivisorCount ⟨N, hN⟩ - Real.log N =
      ((divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N) / (N : ℝ) := by
    rw [averageDivisorCount_eq_total_div]
    change (divisorPrefixTotal N : ℝ) / (N : ℝ) - Real.log N = _
    field_simp
  rw [hmean, abs_div, abs_of_nonneg hcast.le]
  exact ⟨hlower, hupper, (div_le_one hcast).mpr (abs_le.mpr ⟨hlower.le, hupper⟩)⟩

/-- The two asymptotic bounds use the explicit constants in the textbook proof.
Math Workspace anchor: h-ed6172d3cbdf35a5 -/
theorem divisor_prefix_isBigO :
    ((fun N : ℕ => (divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N) =O[atTop]
        fun N => (N : ℝ)) ∧
      ((fun N : ℕ => (divisorPrefixTotal N : ℝ)) =O[atTop] fun N => (N : ℝ) * Real.log N) := by
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
    have hNpos : 0 < N := by omega
    obtain ⟨hlower, hupper, -⟩ := divisor_log_error_bounds hNpos
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), one_mul] using
      (abs_le.mpr ⟨hlower.le, hupper⟩)
  · refine Asymptotics.isBigO_iff.mpr ⟨1 + 1 / Real.log 2, eventually_atTop.mpr ⟨2, fun N hN => ?_⟩⟩
    have hNpos : 0 < N := by omega
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hcut : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hcut
    have hnonneg : (0 : ℝ) ≤ (N : ℝ) * Real.log N :=
      mul_nonneg (Nat.cast_nonneg N) (hlog2.le.trans hlog)
    have hone : 1 ≤ Real.log N / Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hlog)
    have hscaled : (N : ℝ) ≤ (N : ℝ) * (Real.log N / Real.log 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    obtain ⟨-, hupper, -⟩ := divisor_log_error_bounds hNpos
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg]
    calc
      _ ≤ (N : ℝ) * Real.log N + N := by linarith
      _ ≤ (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N / Real.log 2) := add_le_add le_rfl hscaled
      _ = _ := by ring

/-- The endpoints rule out the two strengthened upper bounds.
Math Workspace anchor: h-96761d93dd535aa3 -/
theorem divisor_log_upper_bound_counterexamples :
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (divisorPrefixTotal N : ℝ) ≤ C * ((N : ℝ) * Real.log N)) ∧
      (¬ ∀ N : ℕ, 2 ≤ N → (divisorPrefixTotal N : ℝ) ≤ (N : ℝ) * Real.log N) := by
  have hS1 : divisorPrefixTotal 1 = 1 := by decide
  have hS2 : divisorPrefixTotal 2 = 3 := by decide
  constructor
  · rintro ⟨C, -, h⟩
    have h' := h 1 (by decide)
    norm_num [hS1] at h'
  · intro h
    have h' := h 2 (by decide)
    have hlog := (harmonic_log_bounds (show 0 < (1 : ℕ) by decide)).1
    norm_num [harmonic_succ, harmonic_zero] at hlog
    norm_num [hS2] at h'
    linarith

/-- The total rounding error vanishes precisely at the first two cutoffs.
Math Workspace anchor: h-04fd402ba34effb8 -/
theorem divisorPrefixError_eq_zero_iff {N : ℕ} (hN : 0 < N) :
    divisorPrefixError N = 0 ↔ N = 1 ∨ N = 2 := by
  have hS1 : divisorPrefixTotal 1 = 1 := by decide
  have hS2 : divisorPrefixTotal 2 = 3 := by decide
  constructor
  · intro he
    by_contra h
    have hN3 : 3 ≤ N := by omega
    have hd : N - 1 ∈ Ioc 0 N := mem_Ioc.mpr ⟨by omega, Nat.sub_le _ _⟩
    have hq : N / (N - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdpos : (0 : ℝ) < (↑(N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hdlt : (↑(N - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (show N - 1 < N by omega)
    have hgap : 0 < (N : ℝ) / (↑(N - 1 : ℕ) : ℝ) - (N / (N - 1) : ℕ) := by
      rw [hq, Nat.cast_one, sub_pos, lt_div_iff₀ hdpos, one_mul]
      exact hdlt
    have hsum := single_le_sum (fun d (_ : d ∈ Ioc 0 N) => (quotient_gap_bounds N d).1) hd
    rw [← divisorPrefixError_eq_sum N, he] at hsum
    exact (not_le_of_gt hgap) hsum
  · rintro (rfl | rfl)
    · norm_num [divisorPrefixError, harmonic_succ, harmonic_zero, hS1]
    · norm_num [divisorPrefixError, harmonic_succ, harmonic_zero, hS2]

/-- The absolute logarithmic error reaches the total-error bound only at one.
Math Workspace anchor: h-04fd402ba34effb8 -/
theorem abs_divisor_log_error_eq_cutoff_iff {N : ℕ} (hN : 0 < N) :
    |(divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N| = N ↔ N = 1 := by
  have hS1 : divisorPrefixTotal 1 = 1 := by decide
  constructor
  · intro he
    by_contra h
    have hn1 : 1 < N := by omega
    have hcast : (0 : ℝ) < N := by exact_mod_cast hN
    have hH := mul_lt_mul_of_pos_left (harmonic_lt_one_add_log hn1) hcast
    rw [mul_add, mul_one] at hH
    have hE := (divisorPrefixError_bounds hN).1.1
    rw [divisorPrefixError] at hE
    have hupper : (divisorPrefixTotal N : ℝ) - (N : ℝ) * Real.log N < N := by linarith
    have hlt := abs_lt.mpr ⟨(divisor_log_error_bounds hN).1, hupper⟩
    exact (ne_of_lt hlt) he
  · rintro rfl
    norm_num [hS1]

/-- The total divisor count over inputs in the interval `(L, U]`.
Math Workspace anchor: h-0e6057ecb73d9bbd -/
def intervalDivisorTotal (L U : ℕ) : ℕ :=
  ∑ n ∈ Ioc L U, sigma 0 n

/-- Subtract the two prefix counts and count the resulting interval by divisor.
Math Workspace anchor: h-0e6057ecb73d9bbd -/
theorem intervalDivisorTotal_eq_floor_sum {L U : ℕ} (hLU : L ≤ U) :
    (intervalDivisorTotal L U : ℝ) =
      ∑ d ∈ Ioc 0 U, (((U / d : ℕ) : ℝ) - (L / d : ℕ)) := by
  have hprefix (N : ℕ) : (divisorPrefixTotal N : ℝ) = ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℝ) := by
    rw [divisorPrefixTotal, sum_Ioc_sigma0_eq_sum_div, Nat.cast_sum]
  have hsplit := sum_Ioc_consecutive (sigma 0) (Nat.zero_le L) hLU
  change divisorPrefixTotal L + intervalDivisorTotal L U = divisorPrefixTotal U at hsplit
  have hreal := congrArg (fun x : ℕ => (x : ℝ)) hsplit
  push_cast at hreal
  rw [hprefix L, hprefix U] at hreal
  have hpad : (∑ d ∈ Ioc 0 L, ((L / d : ℕ) : ℝ)) = ∑ d ∈ Ioc 0 U, ((L / d : ℕ) : ℝ) := by
    refine sum_subset (Ioc_subset_Ioc_right hLU) fun d hd hnot => ?_
    have hlt : L < d := by
      have hpos := (mem_Ioc.mp hd).1
      by_contra h
      exact hnot (mem_Ioc.mpr ⟨hpos, by omega⟩)
    simp [Nat.div_eq_of_lt hlt]
  rw [hpad] at hreal
  rw [sum_sub_distrib]
  linarith

/-- The interval estimate has error strictly smaller than the upper endpoint.
Math Workspace anchor: h-0e6057ecb73d9bbd -/
theorem intervalDivisorTotal_error {L U : ℕ} (hU : 0 < U) (hLU : L ≤ U) :
    |(intervalDivisorTotal L U : ℝ) - ((U : ℝ) - L) * (harmonic U : ℝ)| < U := by
  rw [intervalDivisorTotal_eq_floor_sum hLU, harmonic_eq_sum_reciprocals, mul_sum,
    ← sum_sub_distrib]
  have hnonempty : (Ioc 0 U).Nonempty := ⟨U, mem_Ioc.mpr ⟨hU, le_rfl⟩⟩
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ < ∑ _d ∈ Ioc 0 U, (1 : ℝ) := by
      refine sum_lt_sum_of_nonempty hnonempty fun d _ => ?_
      have hterm :
          ((U / d : ℕ) : ℝ) - (L / d : ℕ) - (((U : ℝ) - L) * (1 / (d : ℝ))) =
            ((L : ℝ) / (d : ℝ) - (L / d : ℕ)) - ((U : ℝ) / (d : ℝ) - (U / d : ℕ)) := by
        simp only [div_eq_mul_inv, one_mul]
        ring
      rw [hterm]
      obtain ⟨hL0, hL1⟩ := quotient_gap_bounds L d
      obtain ⟨hU0, hU1⟩ := quotient_gap_bounds U d
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    _ = U := by simp

/-- The exercise's two examples have opposite signed errors.
Math Workspace anchor: h-0e6057ecb73d9bbd -/
theorem interval_divisor_errors_opposite_signs :
    (intervalDivisorTotal 1 2 : ℝ) - (2 - 1 : ℝ) * (harmonic 2 : ℝ) = 1 / 2 ∧
      (intervalDivisorTotal 0 3 : ℝ) - (3 - 0 : ℝ) * (harmonic 3 : ℝ) = -1 / 2 := by
  have hb12 : intervalDivisorTotal 1 2 = 2 := by decide
  have hb03 : intervalDivisorTotal 0 3 = 5 := by decide
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic, sum_range_succ, Rat.cast_inv]
  have hh3 : (harmonic 3 : ℝ) = 11 / 6 := by norm_num [harmonic, sum_range_succ, Rat.cast_inv]
  norm_num [hb12, hb03, hh2, hh3]

end MathLibrary.ClassicalNumberTheory
