import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions

open Filter
open scoped BigOperators Topology

/-- The integer triangular exponent appearing in the Jacobi Laurent series. -/
def jacobiLaurentExponent (n : ℤ) : ℤ := n * (n - 1) / 2

private theorem exponent_succ (n : ℤ) :
    jacobiLaurentExponent (n + 1) = jacobiLaurentExponent n + n := by
  unfold jacobiLaurentExponent
  rw [show (n + 1) * (n + 1 - 1) = n * (n - 1) + n * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num)]

/-- The unnormalized coefficient of the Laurent series. -/
noncomputable def jacobiLaurentCoefficient (q : ℝ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * (q : ℂ) ^ jacobiLaurentExponent n

private theorem coefficient_succ (q : ℝ) (hq : 0 < q) (n : ℤ) :
    jacobiLaurentCoefficient q (n+1) = -(q : ℂ)^n * jacobiLaurentCoefficient q n := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold jacobiLaurentCoefficient
  rw [exponent_succ, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), zpow_add₀ hq', zpow_one]
  ring

/-- Solution of the bilateral coefficient recursion, with free constant c(0). -/
private theorem jacobi_laurent_coefficients (q : ℝ) (hq : 0 < q) (c : ℤ → ℂ)
    (h : ∀ n, (q : ℂ)^n * c n = -c (n+1)) (n : ℤ) :
    c n = c 0 * jacobiLaurentCoefficient q n := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  induction n using Int.induction_on with
  | zero => simp [jacobiLaurentCoefficient, jacobiLaurentExponent]
  | succ n ih =>
    rw [coefficient_succ q hq, ← neg_eq_iff_eq_neg.mpr (h (n : ℤ)), ih]
    ring
  | pred n ih =>
    let k : ℤ := -(n : ℤ) - 1
    have hk : k+1 = -(n : ℤ) := by dsimp [k]; omega
    have hrec := h k
    rw [hk, ih] at hrec
    have hcoef := coefficient_succ q hq k
    rw [hk] at hcoef
    change c k = c 0 * jacobiLaurentCoefficient q k
    apply mul_left_cancel₀ (zpow_ne_zero k hq')
    rw [hrec, hcoef]
    ring

/-- Math Workspace anchor: h-1e708c358aac944d. The recurrence is equivalent to the bilateral coefficient formula. -/
theorem jacobi_laurent_coefficients_iff (q : ℝ) (hq : 0 < q) (c : ℤ → ℂ) :
    (∀ n : ℤ, (q : ℂ)^n * c n = -c (n+1)) ↔
      ∀ n : ℤ, c n = c 0 * jacobiLaurentCoefficient q n := by
  constructor
  · exact jacobi_laurent_coefficients q hq c
  · intro hc n
    rw [hc (n+1), hc n, coefficient_succ q hq]
    ring

private noncomputable def jacobiRadialWeight (q R : ℝ) (n : ℤ) : ℝ :=
  q ^ jacobiLaurentExponent n * R ^ n

private theorem jacobiRadialWeight_nonneg {q R : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) (n : ℤ) :
    0 ≤ jacobiRadialWeight q R n :=
  mul_nonneg (zpow_nonneg hq _) (zpow_nonneg hR _)

private theorem radial_succ {q R : ℝ} (hq : 0 < q) (hR : 0 < R) (n : ℤ) :
    jacobiRadialWeight q R (n+1) = (q^n * R) * jacobiRadialWeight q R n := by
  unfold jacobiRadialWeight
  rw [exponent_succ, zpow_add₀ hq.ne', zpow_add₀ hR.ne', zpow_one]
  ring

private theorem radial_neg_succ {q R : ℝ} (hq : 0 < q) (hR : 0 < R) (n : ℕ) :
    jacobiRadialWeight q R (-(↑(n+1) : ℤ)) =
      (q^(n+1) * R⁻¹) * jacobiRadialWeight q R (-(↑n : ℤ)) := by
  let k : ℤ := -(↑(n+1) : ℤ)
  have hk : k+1 = -(n : ℤ) := by dsimp [k]; omega
  have hs := radial_succ hq hR k
  rw [hk] at hs
  change jacobiRadialWeight q R k = _
  have hqpow : q ^ (n+1) ≠ 0 := pow_ne_zero _ hq.ne'
  have hk' : q ^ k = (q^(n+1))⁻¹ := by change q ^ (-(↑(n+1) : ℤ)) = _; rw [zpow_neg, zpow_natCast]
  rw [hk'] at hs
  calc
    jacobiRadialWeight q R k =
        (q^(n+1) * R⁻¹) * ((q^(n+1))⁻¹ * R * jacobiRadialWeight q R k) := by
      field_simp
    _ = _ := by rw [← hs]

private theorem summable_radialWeight {q R : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hR : 0 < R) : Summable (jacobiRadialWeight q R) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hlim : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  constructor
  · apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
    have hlim' : Tendsto (fun n : ℕ => q^n * R) atTop (𝓝 0) := by
      simpa using hlim.mul_const R
    filter_upwards [hlim'.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (jacobiRadialWeight_nonneg hq.le hR.le _)]
    rw [Int.natCast_succ, radial_succ hq hR, zpow_natCast]
    exact mul_le_mul_of_nonneg_right hn.le (jacobiRadialWeight_nonneg hq.le hR.le _)
  · apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
    have hlim' : Tendsto (fun n : ℕ => q^(n+1) * R⁻¹) atTop (𝓝 0) := by
      simp only [pow_succ]
      simpa using (hlim.mul_const q).mul_const (R⁻¹)
    filter_upwards [hlim'.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (jacobiRadialWeight_nonneg hq.le hR.le _)]
    rw [radial_neg_succ hq hR]
    exact mul_le_mul_of_nonneg_right hn.le (jacobiRadialWeight_nonneg hq.le hR.le _)

private theorem norm_laurent_term {q : ℝ} (hq : 0 < q) (z : ℂ) (n : ℤ) :
    ‖jacobiLaurentCoefficient q n * z^n‖ = jacobiRadialWeight q ‖z‖ n := by
  unfold jacobiLaurentCoefficient jacobiRadialWeight
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one,
    one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]

private theorem radial_le_annulus {q r R s : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hrs : r ≤ s) (hsR : s ≤ R) (n : ℤ) :
    jacobiRadialWeight q s n ≤ jacobiRadialWeight q R n + jacobiRadialWeight q r n := by
  by_cases hn : 0 ≤ n
  · have hle : s ^ n ≤ R ^ n := zpow_le_zpow_left₀ hn (hr.le.trans hrs) hsR
    have hw : jacobiRadialWeight q s n ≤ jacobiRadialWeight q R n :=
      mul_le_mul_of_nonneg_left hle (zpow_nonneg hq.le _)
    exact hw.trans (le_add_of_nonneg_right (jacobiRadialWeight_nonneg hq.le hr.le _))
  · have hneg : 0 ≤ -n := by omega
    have hle : s ^ (-n) ≥ r ^ (-n) := zpow_le_zpow_left₀ hneg hr.le hrs
    have hi := inv_anti₀ (zpow_pos hr (-n)) hle
    simp only [← zpow_neg, neg_neg] at hi
    have hw : jacobiRadialWeight q s n ≤ jacobiRadialWeight q r n :=
      mul_le_mul_of_nonneg_left hi (zpow_nonneg hq.le _)
    exact hw.trans (le_add_of_nonneg_left (jacobiRadialWeight_nonneg hq.le (hr.le.trans (hrs.trans hsR)) _))

/-- Math Workspace anchor: h-2305b8163789bcfc. A summable nonnegative majorant on a compact annulus. -/
theorem jacobi_laurent_annulus_majorant {q r R : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ n (z : ℂ), r ≤ ‖z‖ → ‖z‖ ≤ R → ‖jacobiLaurentCoefficient q n * z^n‖ ≤ M n := by
  refine ⟨fun n => jacobiRadialWeight q R n + jacobiRadialWeight q r n,
    (summable_radialWeight hq hq1 (hr.trans_le hrR)).add (summable_radialWeight hq hq1 hr),
    fun n => add_nonneg (jacobiRadialWeight_nonneg hq.le (hr.le.trans hrR) n)
       (jacobiRadialWeight_nonneg hq.le hr.le n), ?_⟩
  intro n z hz₁ hz₂
  rw [norm_laurent_term hq]
  exact radial_le_annulus hq hr hz₁ hz₂ n

/-- Math Workspace anchor: h-2305b8163789bcfc. Uniform convergence of complex Laurent sums. -/
theorem jacobi_laurent_annulus_uniform {q r R : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) (hrR : r ≤ R) :
    TendstoUniformlyOn (fun s : Finset ℤ => fun z : ℂ => ∑ n ∈ s, jacobiLaurentCoefficient q n * z^n)
      (fun z : ℂ => ∑' n : ℤ, jacobiLaurentCoefficient q n * z^n) atTop
      {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  obtain ⟨M, hM, _, hbound⟩ := jacobi_laurent_annulus_majorant hq hq1 hr hrR
  exact tendstoUniformlyOn_tsum hM (fun n z hz => hbound n z hz.1 hz.2)

/-- Math Workspace anchor: h-2305b8163789bcfc. Uniform convergence of the sums of absolute values. -/
theorem jacobi_laurent_annulus_uniform_norm {q r R : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) (hrR : r ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset ℤ => fun z : ℂ => ∑ n ∈ s, ‖jacobiLaurentCoefficient q n * z^n‖)
      (fun z : ℂ => ∑' n : ℤ, ‖jacobiLaurentCoefficient q n * z^n‖) atTop
      {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  obtain ⟨M, hM, _, hbound⟩ := jacobi_laurent_annulus_majorant hq hq1 hr hrR
  exact tendstoUniformlyOn_tsum hM (fun n z hz => by simpa only [norm_norm] using hbound n z hz.1 hz.2)

/-- The series itself satisfies the Jacobi Laurent shift equation on the punctured plane. -/
theorem jacobi_laurent_series_shift {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ≠ 0) :
    (∑' n : ℤ, jacobiLaurentCoefficient q n * ((q : ℂ) * z)^n) =
      -z⁻¹ * (∑' n : ℤ, jacobiLaurentCoefficient q n * z^n) := by
  calc
    _ = ∑' n : ℤ, -z⁻¹ * (jacobiLaurentCoefficient q (n+1) * z^(n+1)) := by
      apply tsum_congr
      intro n
      rw [mul_zpow, coefficient_succ q hq, zpow_add₀ hz, zpow_one]
      field_simp
    _ = -z⁻¹ * (∑' n : ℤ, jacobiLaurentCoefficient q (n+1) * z^(n+1)) := tsum_mul_left
    _ = _ := by
      congr 1
      exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => jacobiLaurentCoefficient q n * z^n)

end MathLibrary.SpecialFunctions
