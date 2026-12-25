import MathLibrary.Analysis.UniformImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Conditional convergence of a Darboux improper integral -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- A sine wave of period one with reciprocal amplitude. -/
noncomputable def periodicSineOverX (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x) / x

private noncomputable def periodicAbsoluteSine (x : ℝ) : ℝ := |Real.sin (2 * Real.pi * x)|

private theorem periodicAbsoluteSine_continuous : Continuous periodicAbsoluteSine := by
  unfold periodicAbsoluteSine
  fun_prop

private theorem periodicAbsoluteSine_add_nat (n : ℕ) (x : ℝ) :
    periodicAbsoluteSine (x + n) = periodicAbsoluteSine x := by
  unfold periodicAbsoluteSine
  rw [show 2 * Real.pi * (x + n) = 2 * Real.pi * x + n * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]

private theorem periodicAbsoluteSine_unit_integral_pos :
    0 < ∫ x in (0 : ℝ)..1, periodicAbsoluteSine x := by
  refine intervalIntegral.integral_pos zero_lt_one periodicAbsoluteSine_continuous.continuousOn
    (fun _ _ ↦ abs_nonneg _) ⟨1 / 4, by norm_num, ?_⟩
  rw [periodicAbsoluteSine, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, abs_one]
  exact zero_lt_one

private theorem periodicAbsoluteSine_shifted_unit_integral (n : ℕ) :
    ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), periodicAbsoluteSine x =
      ∫ x in (0 : ℝ)..1, periodicAbsoluteSine x := by
  have h := intervalIntegral.integral_comp_add_right (f := periodicAbsoluteSine)
    (a := (0 : ℝ)) (b := 1) ((n : ℝ) + 1)
  have he (x : ℝ) : periodicAbsoluteSine (x + ((n : ℝ) + 1)) = periodicAbsoluteSine x := by
    simpa only [Nat.cast_add, Nat.cast_one] using periodicAbsoluteSine_add_nat (n + 1) x
  simp_rw [he, zero_add, show (1 : ℝ) + (↑n + 1) = ↑n + 2 by ring] at h
  exact h.symm

private theorem periodic_sine_over_x_integral_converges :
    ∃ L, HasTailImproperIntegral periodicSineOverX 1 L := by
  let ω : ℝ := 2 * Real.pi
  let h (x : ℝ) := Real.sin (ω * x)
  let H (x : ℝ) := -Real.cos (ω * x) / ω
  let g : ℝ → ℝ := Inv.inv
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hh : Continuous h := by dsimp [h]; fun_prop
  have hDeriv (x : ℝ) : HasDerivAt H (h x) x := by
    have hcos := (Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω)
    convert hcos.neg.div_const ω using 1
    dsimp [h]
    field_simp [hω.ne']
  have hH (x : ℝ) : |H x| ≤ 1 / ω := by
    dsimp only [H]
    rw [abs_div, abs_neg, abs_of_pos hω]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le
  have hg : ContDiffOn ℝ 1 g (Ici 1) := by
    have hinv : ContDiffOn ℝ 1 (Inv.inv : ℝ → ℝ) {0}ᶜ := contDiffOn_inv ℝ
    apply hinv.mono
    intro x hx
    change x ≠ 0
    exact (zero_lt_one.trans_le hx).ne'
  have hAnt : AntitoneOn g (Ici 1) := fun _ hx _ _ hxy ↦ inv_anti₀ (zero_lt_one.trans_le hx) hxy
  have hNonneg (x : ℝ) (hx : 1 ≤ x) : 0 ≤ g x := inv_nonneg.mpr (zero_le_one.trans hx)
  obtain ⟨L,hL⟩ := (darboux_oscillatory_improper_tail hh.continuousOn
    (fun x _ ↦ (hDeriv x).hasDerivWithinAt) (fun x _ ↦ hH x) hg hAnt hNonneg
    tendsto_inv_atTop_zero).2
  refine ⟨L, ?_⟩
  have he : (fun x ↦ g x * h x) = periodicSineOverX := by
    funext x
    simp [g, h, ω, periodicSineOverX, div_eq_mul_inv, mul_comm]
  rwa [he] at hL

private theorem periodicSineOverX_abs_continuous :
    ContinuousOn (fun x ↦ |periodicSineOverX x|) (Ici 1) := by
  have h : Continuous (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) := by fun_prop
  exact (h.continuousOn.div continuousOn_id (fun _ hx ↦ (zero_lt_one.trans_le hx).ne')).abs

private theorem periodicSineOverX_unit_lower_bound (n : ℕ) :
    ((n : ℝ) + 2)⁻¹ * (∫ x in (0 : ℝ)..1, periodicAbsoluteSine x) ≤
    orientedIntegral (fun x ↦ |periodicSineOverX x|) ((n : ℝ) + 1) ((n : ℝ) + 2) := by
  let a : ℝ := n + 1
  let b : ℝ := n + 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub : uIcc a b ⊆ Ici (1 : ℝ) := by
    rw [uIcc_of_le hab]
    exact fun _ hx ↦ ha.trans hx.1
  have hcont := periodicSineOverX_abs_continuous.mono hsub
  have hweight : Continuous (fun x ↦ b⁻¹ * periodicAbsoluteSine x) :=
    continuous_const.mul periodicAbsoluteSine_continuous
  have hcompare (x : ℝ) (hx : x ∈ Icc a b) : b⁻¹ * periodicAbsoluteSine x ≤ |periodicSineOverX x| := by
    have hxpos : 0 < x := zero_lt_one.trans_le (ha.trans hx.1)
    rw [periodicSineOverX, abs_div, abs_of_pos hxpos, div_eq_mul_inv, periodicAbsoluteSine, mul_comm b⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hxpos hx.2) (abs_nonneg _)
  change b⁻¹ * (∫ x in (0 : ℝ)..1, periodicAbsoluteSine x) ≤
    orientedIntegral (fun x ↦ |periodicSineOverX x|) a b
  rw [← periodicAbsoluteSine_shifted_unit_integral n]
  change b⁻¹ * (∫ x in a..b, periodicAbsoluteSine x) ≤ _
  rw [← intervalIntegral.integral_const_mul, orientedIntegral_eq_intervalIntegral_of_continuousOn hcont]
  exact intervalIntegral.integral_mono_on hab (hweight.intervalIntegrable a b) hcont.intervalIntegrable hcompare

/-- An explicit locally continuous integrand for which Darboux truncations
converge, while their absolute-value truncations diverge. -/
theorem periodic_sine_over_x_conditional :
    (∃ L, HasTailImproperIntegral periodicSineOverX 1 L) ∧
      ¬ ∃ L, HasTailImproperIntegral (fun x ↦ |periodicSineOverX x|) 1 L := by
  refine ⟨periodic_sine_over_x_integral_converges, ?_⟩
  rintro ⟨L, _, hL⟩
  let f (x : ℝ) := |periodicSineOverX x|
  let C (n : ℕ) := orientedIntegral f 1 ((n : ℝ) + 1)
  let K := ∫ x in (0 : ℝ)..1, periodicAbsoluteSine x
  have hK : 0 < K := periodicAbsoluteSine_unit_integral_pos
  have hstep (n : ℕ) : C (n + 1) = C n + orientedIntegral f ((n : ℝ) + 1) ((n : ℝ) + 2) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
    have hi : Darboux.IntegrableOn f 1 ((n : ℝ) + 2) :=
      Darboux.integrableOn_of_continuousOn (h1.trans h2)
        (periodicSineOverX_abs_continuous.mono fun _ hx ↦ hx.1)
    have hadd := Darboux.orientedIntegral_add hi
      ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩
    simpa only [C, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hadd.symm
  have hPartial (n : ℕ) : K * (∑ j ∈ Finset.range n, (((j : ℝ) + 2)⁻¹)) ≤ C n := by
    induction n with
    | zero => simp [C, Darboux.orientedIntegral_same]
    | succ n ih =>
        change K * (∑ j ∈ Finset.range (n + 1), (((j : ℝ) + 2)⁻¹)) ≤ C (n + 1)
        rw [Finset.sum_range_succ, mul_add, hstep]
        exact add_le_add ih (by simpa only [mul_comm K] using periodicSineOverX_unit_lower_bound n)
  have hindex : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by norm_num) tendsto_natCast_atTop_atTop
  have hC : Tendsto C atTop (𝓝 L) := hL.comp hindex
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hC)
  have hb (n : ℕ) : (∑ j ∈ Finset.range n, (((j : ℝ) + 2)⁻¹)) ≤ M / K := by
    apply (le_div_iff₀ hK).mpr
    rw [mul_comm]
    exact (hPartial n).trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM _ (mem_range_self n)))
  have hs : Summable (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hb
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 2).mp
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hs

end MathLibrary.Analysis
