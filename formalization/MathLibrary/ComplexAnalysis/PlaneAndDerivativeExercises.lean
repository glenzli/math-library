import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Exercises on the complex plane and the complex derivative

The equidistant locus is computed in coordinates centered at the midpoint.
The differentiability exercise uses the punctured difference quotient along
the real and imaginary axes and then along all complex increments at zero.
-/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Set
open scoped ComplexConjugate InnerProductSpace Topology

/-- Math Workspace anchor: h-3a7180172d59e32f
For coinciding endpoints, the equidistant locus is the whole plane. -/
theorem equidistant_same (a : ℂ) : {z : ℂ | ‖z - a‖ = ‖z - a‖} = univ := by
  ext z
  simp

/-- Math Workspace anchor: h-3a7180172d59e32f
The equidistant locus for distinct endpoints is the line through their midpoint
with direction `I * (b - a)`. -/
theorem equidistant_iff_exists (a b z : ℂ) (hab : a ≠ b) :
    ‖z - a‖ = ‖z - b‖ ↔ ∃ t : ℝ, z = (a + b) / 2 + (t : ℂ) * I * (b - a) := by
  let m : ℂ := (a + b) / 2
  let w : ℂ := (z - m) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hw : (b - a) * w = z - m := by
    rw [mul_comm, show w = (z - m) / (b - a) from rfl, div_mul_cancel₀ _ hba]
  have hza : z - a = (b - a) * (w + (1 / 2 : ℂ)) := by
    rw [mul_add, hw]
    dsimp [m]
    ring
  have hzb : z - b = (b - a) * (w - (1 / 2 : ℂ)) := by
    rw [mul_sub, hw]
    dsimp [m]
    ring
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hplus : ‖w + (1 / 2 : ℂ)‖ ^ 2 = (w.re + 1 / 2) ^ 2 + w.im ^ 2 := by
    rw [hhalf, Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hminus : ‖w - (1 / 2 : ℂ)‖ ^ 2 = (w.re - 1 / 2) ^ 2 + w.im ^ 2 := by
    rw [hhalf, Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hre : ‖z - a‖ = ‖z - b‖ ↔ w.re = 0 := by
    rw [hza, hzb, norm_mul, norm_mul]
    constructor
    · intro h
      have heq := mul_left_cancel₀ (norm_ne_zero_iff.mpr hba) h
      have hsq : ‖w + (1 / 2 : ℂ)‖ ^ 2 = ‖w - (1 / 2 : ℂ)‖ ^ 2 :=
        congrArg (fun r : ℝ => r ^ 2) heq
      rw [hplus, hminus] at hsq
      nlinarith
    · intro h
      have hsq : ‖w + (1 / 2 : ℂ)‖ ^ 2 = ‖w - (1 / 2 : ℂ)‖ ^ 2 := by
        rw [hplus, hminus, h]
        ring
      have heq : ‖w + (1 / 2 : ℂ)‖ = ‖w - (1 / 2 : ℂ)‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [heq]
  change ‖z - a‖ = ‖z - b‖ ↔ ∃ t : ℝ, z = m + (t : ℂ) * I * (b - a)
  rw [hre]
  constructor
  · intro hz
    have hwi : w = (w.im : ℂ) * I := by
      simpa [hz] using (Complex.re_add_im w).symm
    refine ⟨w.im, ?_⟩
    calc
      z = m + (z - m) := by ring
      _ = m + (b - a) * w := by rw [hw]
      _ = m + (b - a) * ((w.im : ℂ) * I) := congrArg (fun v => m + (b - a) * v) hwi
      _ = m + (w.im : ℂ) * I * (b - a) := by ring
  · rintro ⟨t, hz⟩
    have hwi : w = (t : ℂ) * I := by
      apply mul_left_cancel₀ hba
      rw [hw, hz]
      ring
    rw [hwi]
    simp

/-- Math Workspace anchor: h-3a7180172d59e32f
The line direction is nonzero and perpendicular to the endpoint displacement
for the real Euclidean inner product. -/
theorem perpendicularBisector_direction (a b : ℂ) (hab : a ≠ b) :
    I * (b - a) ≠ 0 ∧ ⟪b - a, I * (b - a)⟫_ℝ = 0 := by
  exact ⟨mul_ne_zero I_ne_zero (sub_ne_zero.mpr hab.symm), real_inner_I_smul_self ℂ (b - a)⟩

/-- The function in Exercise 1.2. -/
noncomputable def normSquarePlusLinear (z : ℂ) : ℂ :=
  (↑(‖z‖ ^ 2) : ℂ) + (2 - I) * z

/-- Math Workspace anchor: h-35b95021d9386587
The exact difference quotient at each nonzero complex increment. -/
theorem normSquarePlusLinear_differenceQuotient (z h : ℂ) (hh : h ≠ 0) :
    (normSquarePlusLinear (z + h) - normSquarePlusLinear z) / h =
      2 - I + conj z + z * (conj h / h) + conj h := by
  have hvalue (w : ℂ) : normSquarePlusLinear w = w * conj w + (2 - I) * w := by
    rw [normSquarePlusLinear, Complex.sq_norm, Complex.mul_conj]
  rw [hvalue, hvalue, map_add]
  field_simp [hh]
  ring

private theorem tendsto_complex_punctured_along_real_line (u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) * u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ => (t : ℂ) * u) :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · refine eventually_mem_nhdsWithin.mono fun t ht => ?_
    simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hu

private theorem tendsto_normSquarePlusLinear_quotient_along_real_line
    (z u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun t : ℝ =>
      (normSquarePlusLinear (z + (t : ℂ) * u) - normSquarePlusLinear z) / ((t : ℂ) * u))
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 - I + conj z + z * (conj u / u))) := by
  have hconj : Tendsto (fun t : ℝ => conj ((t : ℂ) * u)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (Complex.continuous_conj.continuousAt.tendsto.comp
        ((tendsto_complex_punctured_along_real_line u hu).mono_right nhdsWithin_le_nhds))
  have hconst : Tendsto (fun _ : ℝ => 2 - I + conj z + z * (conj u / u))
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 - I + conj z + z * (conj u / u))) := tendsto_const_nhds
  have hsum := hconst.add hconj
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [normSquarePlusLinear_differenceQuotient _ _ (mul_ne_zero htC hu)]
  have hratio : conj ((t : ℂ) * u) / ((t : ℂ) * u) = conj u / u := by
    rw [map_mul, Complex.conj_ofReal, mul_div_mul_left _ _ htC]
  rw [hratio]

/-- Math Workspace anchor: h-35b95021d9386587
The derivative exists precisely at zero and has the stated value there. -/
theorem hasDerivAt_normSquarePlusLinear_iff (z L : ℂ) :
    HasDerivAt normSquarePlusLinear L z ↔ z = 0 ∧ L = 2 - I := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  constructor
  · intro h
    have hreal := tendsto_nhds_unique
      (h.comp (tendsto_complex_punctured_along_real_line 1 one_ne_zero))
      (tendsto_normSquarePlusLinear_quotient_along_real_line z 1 one_ne_zero)
    have himag := tendsto_nhds_unique
      (h.comp (tendsto_complex_punctured_along_real_line I I_ne_zero))
      (tendsto_normSquarePlusLinear_quotient_along_real_line z I I_ne_zero)
    have hI : conj I / I = -1 := by rw [Complex.conj_I, neg_div, div_self I_ne_zero]
    have hz : z = 0 := by
      simp only [map_one, div_one, mul_one] at hreal
      rw [hI, mul_neg_one] at himag
      exact CharZero.eq_neg_self_iff.mp (add_left_cancel (hreal.symm.trans himag))
    exact ⟨hz, by simpa [hz] using hreal⟩
  · rintro ⟨rfl, rfl⟩
    have hcont : Continuous (fun h : ℂ => 2 - I + conj h) :=
      continuous_const.add Complex.continuous_conj
    have hlim : Tendsto (fun h : ℂ => 2 - I + conj h) (𝓝[≠] (0 : ℂ)) (𝓝 (2 - I)) := by
      simpa only [map_zero, add_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    simpa using (normSquarePlusLinear_differenceQuotient 0 h hh).symm

/-- Math Workspace anchor: h-35b95021d9386587
The set of complex differentiability points is the singleton `{0}`. -/
theorem differentiableAt_normSquarePlusLinear_iff (z : ℂ) :
    DifferentiableAt ℂ normSquarePlusLinear z ↔ z = 0 := by
  constructor
  · intro h
    exact ((hasDerivAt_normSquarePlusLinear_iff z _).mp h.hasDerivAt).1
  · intro hz
    exact ((hasDerivAt_normSquarePlusLinear_iff z _).mpr ⟨hz, rfl⟩).differentiableAt

/-- Math Workspace anchor: h-35b95021d9386587
Every nonempty open set contains a point where the function is not holomorphic. -/
theorem not_differentiableOn_normSquarePlusLinear {s : Set ℂ} (hs : IsOpen s) (hne : s.Nonempty) :
    ¬ DifferentiableOn ℂ normSquarePlusLinear s := by
  intro hdiff
  have heq (z : ℂ) (hz : z ∈ s) : z = 0 :=
    (differentiableAt_normSquarePlusLinear_iff z).mp ((hdiff z hz).differentiableAt (hs.mem_nhds hz))
  obtain ⟨z, hz⟩ := hne
  have hz0 : (0 : ℂ) ∈ s := heq z hz ▸ hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs 0 hz0
  have hmem : ((ε / 2 : ℝ) : ℂ) ∈ s := hball (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  exact (half_pos hε).ne' (Complex.ofReal_eq_zero.mp (heq _ hmem))

end MathLibrary.ComplexAnalysis
