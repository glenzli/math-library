import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Harmonic sums and divisor averages -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset MeasureTheory
open scoped ArithmeticFunction.zeta Asymptotics BigOperators Topology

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

private theorem reciprocal_integral_unit_bounds {a : ℝ} (ha : 0 < a) :
    (a + 1)⁻¹ < (∫ x in a..a + 1, x⁻¹) ∧ (∫ x in a..a + 1, x⁻¹) < a⁻¹ := by
  have hab : a < a + 1 := by linarith
  have hb : 0 < a + 1 := ha.trans hab
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a (a + 1)) :=
    continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne'
  have hmid₁ : a < a + 1 / 2 := by linarith
  have hmid₂ : a + 1 / 2 < a + 1 := by linarith
  have hmid₀ := ha.trans hmid₁
  constructor
  · have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_const (c := (a + 1)⁻¹)) hcont
      (fun _ hx => (inv_le_inv₀ hb (ha.trans hx.1)).mpr hx.2)
      ⟨a + 1 / 2, ⟨hmid₁.le, hmid₂.le⟩, (inv_lt_inv₀ hb hmid₀).mpr hmid₂⟩
    simpa only [integral_const_on_unit_interval] using h
  · have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      hcont (continuousOn_const (c := a⁻¹))
      (fun _ hx => (inv_le_inv₀ (ha.trans hx.1) ha).mpr hx.1.le)
      ⟨a + 1 / 2, ⟨hmid₁.le, hmid₂.le⟩, (inv_lt_inv₀ hmid₀ ha).mpr hmid₁⟩
    simpa only [integral_const_on_unit_interval] using h

private theorem reciprocal_log_step_bounds {a : ℝ} (ha : 0 < a) :
    (a + 1)⁻¹ < Real.log (a + 1) - Real.log a ∧
      Real.log (a + 1) - Real.log a < a⁻¹ := by
  have hb : 0 < a + 1 := by positivity
  have h := reciprocal_integral_unit_bounds ha
  rwa [integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne'] at h

/-- Strict bounds for a harmonic tail obtained by comparing reciprocal integrals.
Math Workspace anchor: h-545853481d2c8a78 -/
theorem harmonic_interval_log_bounds {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    Real.log (((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) <
      (harmonic n : ℝ) - (harmonic m : ℝ) ∧
    (harmonic n : ℝ) - (harmonic m : ℝ) < Real.log ((n : ℝ) / (m : ℝ)) := by
  have hmono : StrictMono (fun k : ℕ => (harmonic k : ℝ) - Real.log ((k : ℝ) + 1)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h := (reciprocal_log_step_bounds (a := (k : ℝ) + 1) (by positivity)).2
    simp only [harmonic_succ k, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hanti : StrictAnti (fun k : ℕ => (harmonic (k + 1) : ℝ) - Real.log ((k : ℝ) + 1)) := by
    apply strictAnti_nat_of_succ_lt
    intro k
    have h := (reciprocal_log_step_bounds (a := (k : ℝ) + 1) (by positivity)).1
    simp only [harmonic_succ (k + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hlower := hmono hmn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hupper := hanti (by omega : i < j)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  simp only [Nat.cast_succ] at hlower ⊢
  exact ⟨by linarith, by linarith⟩

/-- The harmonic-tail inequalities become equalities precisely when the endpoints coincide.
Math Workspace anchor: h-545853481d2c8a78 -/
theorem harmonic_interval_log_bounds_with_equality {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
        (harmonic n : ℝ) - (harmonic m : ℝ) ∧
      (harmonic n : ℝ) - (harmonic m : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) ∧
      (Real.log (((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        (harmonic n : ℝ) - (harmonic m : ℝ) ↔ m = n) ∧
      ((harmonic n : ℝ) - (harmonic m : ℝ) = Real.log ((n : ℝ) / (m : ℝ)) ↔ m = n) := by
  rcases hmn.lt_or_eq with hlt | rfl
  · obtain ⟨hl, hu⟩ := harmonic_interval_log_bounds hm hlt
    exact ⟨hl.le, hu.le, ⟨fun h => (hl.ne h).elim, fun h => (hlt.ne h).elim⟩,
      ⟨fun h => (hu.ne h).elim, fun h => (hlt.ne h).elim⟩⟩
  · have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [div_self hm₀]

/-- On the interval from two minus the width to two, the integral is at most the width.
Math Workspace anchor: h-545853481d2c8a78 -/
theorem log_two_interval_gap {width : ℝ} (hwidth₀ : 0 ≤ width) (hwidth₁ : width ≤ 1) :
    0 ≤ Real.log 2 - Real.log (2 - width) ∧ Real.log 2 - Real.log (2 - width) ≤ width := by
  have ha : 0 < 2 - width := by linarith
  have hab : 2 - width ≤ 2 := by linarith
  refine ⟨sub_nonneg.mpr (Real.log_le_log ha hab), ?_⟩
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (2 - width) 2) :=
    continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne'
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (2 - width) 2 :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab) hconst
    fun x hx => (inv_le_one₀ (ha.trans_le hx.1)).mpr (by linarith [hx.1])
  rw [integral_inv_of_pos ha (by norm_num), Real.log_div (by norm_num) ha.ne', integral_one] at h
  linarith

/-- The difference between harmonic numbers at twice the cutoff and at the cutoff tends to log two.
Math Workspace anchor: h-545853481d2c8a78 -/
theorem harmonic_double_sub_tendsto_log_two :
    Tendsto (fun m : ℕ => (harmonic (2 * m) : ℝ) - (harmonic m : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have htop : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hlim : Tendsto (fun m : ℕ => Real.log 2 - ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (Real.log 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine hlim.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have he₀ := inv_nonneg.mpr hden.le
    have he₁ := (inv_le_one₀ hden).mpr (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have hratio : (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = 2 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    have hbound := (harmonic_interval_log_bounds (by omega) (show m < 2 * m by omega)).1
    rw [hratio] at hbound
    linarith [(log_two_interval_gap he₀ he₁).2]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hratio : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hm₀]
    have hbound := (harmonic_interval_log_bounds (by omega) (show m < 2 * m by omega)).2
    rw [hratio] at hbound
    exact hbound.le

/-- Appending a value changes the mean by its difference from the old mean, divided by the new size.
Math Workspace anchor: h-007b34c1edd499dc -/
theorem finiteArithmeticAverage_succ_diff (f : ArithmeticFunction ℝ) {N : ℕ} (hN : 0 < N) :
    finiteArithmeticAverage f ⟨N + 1, by omega⟩ - finiteArithmeticAverage f ⟨N, hN⟩ =
      (f (N + 1) - finiteArithmeticAverage f ⟨N, hN⟩) / ((N : ℝ) + 1) := by
  have hlast : Ioc N (N + 1) = {N + 1} := by
    ext n
    simp only [mem_Ioc, mem_singleton]
    omega
  have hsum := sum_Ioc_consecutive (fun n => f n) (Nat.zero_le N) (Nat.le_succ N)
  rw [hlast, sum_singleton] at hsum
  simp only [finiteArithmeticAverage, Nat.cast_add, Nat.cast_one]
  rw [← hsum]
  field_simp
  ring

/-- The harmonic averages at successive positive cutoffs strictly decrease.
Math Workspace anchor: h-007b34c1edd499dc -/
theorem harmonic_average_strictAnti :
    StrictAnti (fun n : ℕ => (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  let f : ArithmeticFunction ℝ := ⟨fun k => (k : ℝ)⁻¹, by simp⟩
  have havg (k : ℕ) (hk : 0 < k) :
      finiteArithmeticAverage f ⟨k, hk⟩ = (harmonic k : ℝ) / (k : ℝ) := by
    simp only [finiteArithmeticAverage, f, coe_mk, harmonic_eq_sum_reciprocals, one_div]
  have hn : 0 < n + 1 := by omega
  have hn₀ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
  have hinv : (((n + 1 + 1 : ℕ) : ℝ))⁻¹ < (harmonic (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hn₀, harmonic_eq_sum_reciprocals]
    calc
      _ = ∑ _k ∈ Ioc 0 (n + 1), (((n + 1 + 1 : ℕ) : ℝ))⁻¹ := by simp [mul_comm]
      _ < _ := by
        refine sum_lt_sum_of_nonempty ⟨n + 1, mem_Ioc.mpr ⟨hn, le_rfl⟩⟩ fun k hk => ?_
        have hk₀ : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
        have hklt : (k : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_succ_of_le (mem_Ioc.mp hk).2)
        simpa only [one_div] using (inv_lt_inv₀ hp hk₀).mpr hklt
  have hstep := finiteArithmeticAverage_succ_diff f hn
  rw [havg, havg] at hstep
  simp only [f, coe_mk] at hstep
  have hnegative := div_neg_of_neg_of_pos (sub_neg.mpr hinv)
    (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 by positivity)
  simp only [Nat.cast_add, Nat.cast_one] at hstep hnegative ⊢
  linarith

/-- The average of the first reciprocals is positive and bounded by the reciprocal square root.
Math Workspace anchor: h-007b34c1edd499dc -/
theorem harmonic_average_sqrt_bound {N : ℕ} (hN : 0 < N) :
    0 < (harmonic N : ℝ) / (N : ℝ) ∧
      (harmonic N : ℝ) / (N : ℝ) ≤ 2 / Real.sqrt (N : ℝ) := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.2 hN₀
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hN₀.le] at hlog
  obtain ⟨hlo, hup, -⟩ := harmonic_log_bounds hN
  have hpos : 0 < (harmonic N : ℝ) := (Real.log_pos (by linarith)).trans hlo
  refine ⟨div_pos hpos hN₀, (div_le_div_iff₀ hN₀ hs).mpr ?_⟩
  calc
    _ ≤ (2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hN₀.le]

/-- The average of the first `N` reciprocals tends to zero.
Math Workspace anchor: h-007b34c1edd499dc -/
theorem harmonic_average_tendsto_zero :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (harmonic_average_sqrt_bound (by omega : 0 < N)).1.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (harmonic_average_sqrt_bound (by omega : 0 < N)).2

/-- Count the divisors at most `M` over the inputs from one to `N`.
Math Workspace anchor: h-03fb5b667e89d010 -/
def truncatedDivisorTotal (M N : ℕ) : ℕ :=
  ∑ n ∈ Ioc 0 N, (n.divisors.filter fun d => d ≤ M).card

private def divisorCutoffWeight (M : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun d => if d ≠ 0 ∧ d ≤ M then 1 else 0, by simp⟩

/-- Group the selected divisor incidences by divisor to obtain the truncated floor sum.
Math Workspace anchor: h-03fb5b667e89d010 -/
theorem truncatedDivisorTotal_eq_floor_sum {M N : ℕ} (hMN : M ≤ N) :
    truncatedDivisorTotal M N = ∑ d ∈ Ioc 0 M, N / d := by
  have hfilter : ((Ioc 0 N).filter fun d : ℕ => d ≠ 0 ∧ d ≤ M) = Ioc 0 M := by
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  calc
    _ = ∑ n ∈ Ioc 0 N, (divisorCutoffWeight M * ζ) n := by
      apply sum_congr rfl
      intro n _
      rw [mul_zeta_apply, card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun d hd => ?_
      simp [divisorCutoffWeight, (Nat.pos_of_mem_divisors hd).ne']
    _ = ∑ d ∈ Ioc 0 N, divisorCutoffWeight M d * (N / d) :=
      sum_Ioc_mul_zeta_eq_sum (divisorCutoffWeight M) N
    _ = _ := by
      rw [← hfilter, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      simp [divisorCutoffWeight, ite_mul]

/-- The truncated total error is the sum of the corresponding floor errors.
Math Workspace anchor: h-03fb5b667e89d010 -/
theorem truncatedDivisorTotal_error_eq_sum {M N : ℕ} (hMN : M ≤ N) :
    (N : ℝ) * (harmonic M : ℝ) - (truncatedDivisorTotal M N : ℝ) =
      ∑ d ∈ Ioc 0 M, ((N : ℝ) / (d : ℝ) - (N / d : ℕ)) := by
  rw [harmonic_eq_sum_reciprocals, truncatedDivisorTotal_eq_floor_sum hMN,
    Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  simp only [div_eq_mul_inv, one_mul]

/-- The normalized truncation error is nonnegative and strictly less than the cutoff ratio.
Math Workspace anchor: h-03fb5b667e89d010 -/
theorem truncated_divisor_average_error {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    0 ≤ (harmonic M : ℝ) - (truncatedDivisorTotal M N : ℝ) / (N : ℝ) ∧
      (harmonic M : ℝ) - (truncatedDivisorTotal M N : ℝ) / (N : ℝ) < (M : ℝ) / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hMN
  have hne : (Ioc 0 M).Nonempty := ⟨M, mem_Ioc.mpr ⟨hM, le_rfl⟩⟩
  have htotal : 0 ≤ (∑ d ∈ Ioc 0 M, ((N : ℝ) / (d : ℝ) - (N / d : ℕ))) ∧
      (∑ d ∈ Ioc 0 M, ((N : ℝ) / (d : ℝ) - (N / d : ℕ))) < M := by
    refine ⟨sum_nonneg fun d _ => (quotient_gap_bounds N d).1, ?_⟩
    calc
      _ < ∑ _d ∈ Ioc 0 M, (1 : ℝ) :=
        sum_lt_sum_of_nonempty hne fun d _ => (quotient_gap_bounds N d).2
      _ = M := by simp
  rw [← truncatedDivisorTotal_error_eq_sum hMN] at htotal
  have hscale : (harmonic M : ℝ) - (truncatedDivisorTotal M N : ℝ) / (N : ℝ) =
      ((N : ℝ) * (harmonic M : ℝ) - (truncatedDivisorTotal M N : ℝ)) / (N : ℝ) := by
    field_simp
  rw [hscale]
  exact ⟨div_nonneg htotal.1 hN.le, div_lt_div_of_pos_right htotal.2 hN⟩

/-- A vanishing cutoff ratio forces the difference from the corresponding harmonic sum to vanish.
Math Workspace anchor: h-03fb5b667e89d010 -/
theorem truncated_divisor_average_varying_cutoff {M : ℕ → ℕ}
    (hM : ∀ᶠ N in atTop, 0 < M N ∧ M N ≤ N)
    (hratio : Tendsto (fun N => (M N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => (harmonic (M N) : ℝ) - (truncatedDivisorTotal (M N) N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' hratio ?_ ?_
  · filter_upwards [hM] with N hN
    exact (truncated_divisor_average_error hN.1 hN.2).1
  · filter_upwards [hM] with N hN
    exact (truncated_divisor_average_error hN.1 hN.2).2.le

/-- A fixed positive cutoff gives the corresponding harmonic sum as the limiting average.
Math Workspace anchor: h-03fb5b667e89d010 -/
theorem truncated_divisor_average_fixed_cutoff {M : ℕ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => (truncatedDivisorTotal M N : ℝ) / (N : ℝ)) atTop (𝓝 (harmonic M : ℝ)) := by
  have hratio : Tendsto (fun N : ℕ => (M : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiff := truncated_divisor_average_varying_cutoff
    (M := fun _ => M) (eventually_atTop.mpr ⟨M, fun _ hN => ⟨hM, hN⟩⟩) hratio
  have hconst : Tendsto (fun _ : ℕ => (harmonic M : ℝ)) atTop (𝓝 (harmonic M : ℝ)) :=
    tendsto_const_nhds
  simpa only [sub_sub_cancel, sub_zero] using hconst.sub hdiff

/-- At full cutoff, no divisor is omitted and the error bound has upper endpoint one.
Math Workspace anchor: h-03fb5b667e89d010 -/
theorem truncated_divisor_average_full_cutoff {N : ℕ} (hN : 0 < N) :
    truncatedDivisorTotal N N = divisorPrefixTotal N ∧ (N : ℝ) / (N : ℝ) = 1 := by
  refine ⟨?_, div_self (by exact_mod_cast hN.ne')⟩
  rw [truncatedDivisorTotal_eq_floor_sum le_rfl, divisorPrefixTotal, sum_Ioc_sigma0_eq_sum_div]

end MathLibrary.ClassicalNumberTheory
