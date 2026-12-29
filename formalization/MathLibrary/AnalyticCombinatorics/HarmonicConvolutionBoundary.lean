import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries

namespace MathLibrary.AnalyticCombinatorics

open Filter Finset
open scoped Topology BigOperators

noncomputable section

/-- The actual harmonic boundary sequence, including its zero constant term. Math Workspace anchor: h-fd1363066b751d33 -/
def harmonicBoundaryWeight (n : ℕ) : ℝ := (n : ℝ)⁻¹

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundaryWeight_zero : harmonicBoundaryWeight 0 = 0 := by
  simp [harmonicBoundaryWeight]

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundaryWeight_pos (n : ℕ) (hn : 0 < n) :
    0 < harmonicBoundaryWeight n := by
  simp [harmonicBoundaryWeight, hn]

/-- Actual binary Cauchy convolution. Math Workspace anchor: h-fd1363066b751d33 -/
def harmonicBoundaryConvolution (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), harmonicBoundaryWeight j * harmonicBoundaryWeight (n - j)

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundaryConvolution_ratio (n : ℕ) (hn : 2 ≤ n) :
    harmonicBoundaryConvolution n / harmonicBoundaryWeight n =
      2 * (harmonic (n - 1) : ℝ) := by
  unfold harmonicBoundaryConvolution
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, harmonicBoundaryWeight_zero, mul_zero, add_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Finset.sum_range_succ']
  simp only [harmonicBoundaryWeight_zero, zero_mul, add_zero]
  simp only [harmonicBoundaryWeight, div_eq_mul_inv, inv_inv]
  have hp (i : ℕ) (hi : i ∈ Finset.range m) :
      (↑(i + 1) : ℝ)⁻¹ * (↑(m + 1 - (i + 1)) : ℝ)⁻¹ * (↑(m + 1) : ℝ) =
      (↑(i+1) : ℝ)⁻¹ + (↑(m-i) : ℝ)⁻¹ := by
    have h1 : i < m := Finset.mem_range.mp hi
    have hs : m + 1 - (i+1) = m-i := by omega
    rw [hs]
    have h2 : (↑(i+1) : ℝ) ≠ 0 := by positivity
    have h3 : (↑(m-i) : ℝ) ≠ 0 := by exact_mod_cast (show m-i ≠ 0 by omega)
    have h4 : (↑(m+1) : ℝ) = (↑(i+1) : ℝ) + (↑(m-i) : ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [h4]
    field_simp; ring
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib]
  have hreflect : (∑ i ∈ Finset.range m, (↑(m-i):ℝ)⁻¹) =
      ∑ i ∈ Finset.range m, (↑(i+1):ℝ)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun i => (↑(i+1):ℝ)⁻¹)]
    apply Finset.sum_congr rfl
    intro i hi
    have h : i<m := Finset.mem_range.mp hi
    congr 2
    omega
  rw [hreflect]
  push_cast [harmonic]
  ring

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundaryWeight_not_summable : ¬ Summable harmonicBoundaryWeight := by
  have h : ¬ Summable (fun n : ℕ => (n:ℝ)^(-1:ℝ)) := by
    rw [Real.summable_nat_rpow]
    norm_num
  simpa only [Real.rpow_neg_one, harmonicBoundaryWeight] using h

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundary_harmonic_atTop :
    Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  have h := Real.tendsto_harmonic_sub_log
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  convert hlog.atTop_add h using 1
  ext n
  ring

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundaryConvolution_ratio_atTop :
    Tendsto (fun n : ℕ => harmonicBoundaryConvolution n / harmonicBoundaryWeight n) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (harmonic (n-1) : ℝ)) atTop atTop :=
    harmonicBoundary_harmonic_atTop.comp (tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n/2 ≤ n-1) (by
      apply tendsto_atTop_atTop.mpr
      intro b
      refine ⟨2*b, ?_⟩
      intro n hn
      omega))
  have he : (fun n : ℕ => harmonicBoundaryConvolution n / harmonicBoundaryWeight n) =ᶠ[atTop]
      fun n => 2 * (harmonic (n-1) : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn using harmonicBoundaryConvolution_ratio n hn
  exact (ht.const_mul_atTop (by norm_num : 0 < (2:ℝ))).congr' he.symm

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundary_no_uniform_bound :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → harmonicBoundaryConvolution n ≤ C * harmonicBoundaryWeight n := by
  rintro ⟨C,hC⟩
  have hev := harmonicBoundaryConvolution_ratio_atTop.eventually_gt_atTop C
  obtain ⟨n, hn, hR⟩ := (eventually_ge_atTop (1:ℕ)).and hev |>.exists
  exact (not_lt_of_ge ((div_le_iff₀ (harmonicBoundaryWeight_pos n hn)).mpr (hC n hn))) hR

/-- Math Workspace anchor: h-fd1363066b751d33 -/
theorem harmonicBoundary_no_finite_limit :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => harmonicBoundaryConvolution n / harmonicBoundaryWeight n) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL harmonicBoundaryConvolution_ratio_atTop

end
end MathLibrary.AnalyticCombinatorics
