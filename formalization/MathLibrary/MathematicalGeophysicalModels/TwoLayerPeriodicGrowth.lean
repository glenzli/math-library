import MathLibrary.MathematicalGeophysicalModels.TwoLayerGrowthBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MathLibrary.MathematicalGeophysicalModels

/-- On the periodic wavenumber lattice, the fundamental positive along-flow wavenumber
and the zero cross-flow wavenumber minimize the squared wavenumber.

Math Workspace anchor: h-fc4cb799c16be891
Math Workspace anchor: h-e218b7e07d51aaf7
-/
theorem twoLayer_periodic_growth_iff (F U mean Lx Ly : ℝ)
    (hF : 0 < F) (hU : U ≠ 0) (hLx : 0 < Lx) (_hLy : 0 < Ly) :
    (∃ m : ℕ, 0 < m ∧ ∃ (n : ℤ) (c : ℂ),
      twoLayerZeroBetaGrowingMode F U mean ((m : ℝ) * (2 * Real.pi / Lx))
        ((n : ℝ) * (2 * Real.pi / Ly)) c) ↔ (2 * Real.pi / Lx) ^ 2 < 2 * F := by
  let base : ℝ := 2 * Real.pi / Lx
  have hbase : 0 < base := div_pos (mul_pos (by norm_num) Real.pi_pos) hLx
  constructor
  · rintro ⟨m, hm, n, c, hc⟩
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    have hmin : base ≤ (m : ℝ) * base := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm₁ hbase.le
    have hk : 0 < (m : ℝ) * base := hbase.trans_le hmin
    have hmode := (twoLayer_zero_beta_growth_band F U mean ((m : ℝ) * base)
      ((n : ℝ) * (2 * Real.pi / Ly)) hF hU hk).1.mp ⟨c, hc⟩
    have hmin_sq := (sq_le_sq₀ hbase.le hk.le).mpr hmin
    exact (hmin_sq.trans (le_add_of_nonneg_right (sq_nonneg _))).trans_lt hmode.2
  · intro h
    have hmode := (twoLayer_zero_beta_growth_band F U mean base 0 hF hU hbase).1.mpr
      ⟨add_pos_of_pos_of_nonneg (pow_pos hbase 2) (sq_nonneg _), by simpa only [zero_pow two_ne_zero, add_zero] using h⟩
    obtain ⟨c, hc⟩ := hmode
    exact ⟨1, by decide, 0, c, by simpa [base] using hc⟩

/-- At zero along-flow wavenumber, the spatial Fourier factor and the growth rate vanish.

Math Workspace anchor: h-e218b7e07d51aaf7
-/
theorem twoLayer_zero_zonal_wavenumber (coefficient c : ℂ) :
    Complex.I * (0 : ℂ) * coefficient = 0 ∧ (0 : ℝ) * c.im = 0 := by
  simp

end MathLibrary.MathematicalGeophysicalModels
