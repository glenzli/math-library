import MathLibrary.LinearAlgebra.MatrixCayleySpectrum
import MathLibrary.LinearAlgebra.MatrixNewtonCayleyStep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem cayley_pow_shift_isUnit (R : Matrix ι ι ℂ)
    (hR : spectrum ℂ R ⊆ Metric.ball 0 1) {m : ℕ} (hm : 0 < m) :
    IsUnit (1 - R ^ m) ∧ IsUnit (1 + R ^ m) := by
  have hspec (z : ℂ) (hz : z ∈ spectrum ℂ (R ^ m)) : ‖z‖ < 1 := by
    rw [spectrum.map_pow_of_pos R hm] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hnorm : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hR hw
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hnorm hm.ne'
  have hpos : (1 : ℂ) ∉ spectrum ℂ (R ^ m) := fun h => by simpa using hspec 1 h
  have hneg : (-1 : ℂ) ∉ spectrum ℂ (R ^ m) := fun h => by simpa using hspec (-1) h
  constructor
  · simpa only [map_one] using spectrum.notMem_iff.mp hpos
  · simpa only [map_neg, map_one, neg_sub, sub_neg_eq_add, add_comm] using
      (spectrum.notMem_iff.mp hneg).neg

private theorem matrix_eq_of_cayley_transform (X D : Matrix ι ι ℂ)
    (hX : IsUnit (X + 1)) (hD : IsUnit (1 - D))
    (h : (X - 1) * (X + 1)⁻¹ = D) : X = (1 + D) * (1 - D)⁻¹ := by
  have hdx : D * (X + 1) = X - 1 := by
    rw [← h, mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX), mul_one]
  have hl : (1 - D) * X = 1 + D := by
    calc
      (1 - D) * X = X - D * (X + 1) + D := by noncomm_ring
      _ = 1 + D := by rw [hdx]; abel
  have hComm : (1 - D) * (1 + D) = (1 + D) * (1 - D) := by noncomm_ring
  apply hD.mul_right_inj.mp
  rw [hl, ← mul_assoc, hComm, mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD), mul_one]

private theorem matrix_inverse_cayley_units (D : Matrix ι ι ℂ)
    (hm : IsUnit (1 - D)) (hp : IsUnit (1 + D)) :
    let X := (1 + D) * (1 - D)⁻¹
    IsUnit X ∧ IsUnit (X + 1) ∧ (X - 1) * (X + 1)⁻¹ = D := by
  intro X
  have hmI := Matrix.isUnit_nonsing_inv_iff.mpr hm
  have hmL := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hm)
  have hmR := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hm)
  have hx : X * (1 - D) = 1 + D := by
    change ((1 + D) * (1 - D)⁻¹) * (1 - D) = _
    rw [mul_assoc, hmL, mul_one]
  have hxp : (X + 1) * (1 - D) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [add_mul, one_mul, hx, two_smul]
    abel
  have htwo : IsUnit ((2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map (algebraMap ℂ _)
  have hprod : IsUnit ((X + 1) * (1 - D)) := by rw [hxp]; exact htwo
  have hxunit : IsUnit (X + 1) := by
    simpa only [mul_assoc, hmR, mul_one] using hprod.mul hmI
  have hdx : D * (X + 1) = X - 1 := hm.mul_left_inj.mp <| by
    rw [mul_assoc, hxp, sub_mul, hx, one_mul, two_smul]
    noncomm_ring
  refine ⟨hp.mul hmI, hxunit, ?_⟩
  rw [← hdx, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hxunit),
    mul_one]

private theorem matrix_powers_tendsto_zero (R : Matrix ι ι ℂ) (hR : spectralRadius ℂ R < 1) :
    Tendsto (fun n : ℕ => R ^ n) atTop (𝓝 0) := by
  have hr : spectralRadius ℂ R ≠ ⊤ := ne_top_of_lt (hR.trans_le le_top)
  have hReal : (spectralRadius ℂ R).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hr ENNReal.one_ne_top).mpr hR
  let q : ℝ := ((spectralRadius ℂ R).toReal + 1) / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqRadius : spectralRadius ℂ R < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal hr]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr (by dsimp [q]; linarith)
  have hRoots := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius R).eventually
    (gt_mem_nhds hqRadius)
  have hNorm : ∀ᶠ n : ℕ in atTop, ‖R ^ n‖ ≤ q ^ n := by
    filter_upwards [hRoots, eventually_ge_atTop (1 : ℕ)] with n hn hpos
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hpos
    have hroot : ‖R ^ n‖ ^ (1 / (n : ℝ)) < q := (ENNReal.ofReal_lt_ofReal_iff hq).mp hn
    have hh := Real.rpow_lt_rpow (by positivity : 0 ≤ ‖R ^ n‖ ^ (1 / (n : ℝ))) hroot hnpos
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hnpos.ne', Real.rpow_one,
      Real.rpow_natCast] at hh
    exact hh.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1)
    (Eventually.of_forall fun n => norm_nonneg (R ^ n)) hNorm

/-- The actual single-matrix Newton sign iteration, with its conventional starting matrix.
Math Workspace anchor: h-eff104ea68a2196c -/
noncomputable def matrix_sign_newton_iterate (B : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => B
  | j + 1 => (2 : ℂ)⁻¹ • (matrix_sign_newton_iterate B j + (matrix_sign_newton_iterate B j)⁻¹)

/-- The right-half-plane Newton iterates are all defined, have the exact inverse-Cayley
formula, and converge to the identity in matrix topology.
Math Workspace anchor: h-eff104ea68a2196c -/
theorem matrix_newton_right_half_plane (B : Matrix ι ι ℂ)
    (hB : spectrum ℂ B ⊆ {z | 0 < z.re}) :
    let R := (B - 1) * (B + 1)⁻¹
    (∀ j : ℕ, IsUnit (matrix_sign_newton_iterate B j) ∧
      matrix_sign_newton_iterate B j = (1 + R ^ (2 ^ j)) * (1 - R ^ (2 ^ j))⁻¹) ∧
      Tendsto (matrix_sign_newton_iterate B) atTop (𝓝 1) := by
  intro R
  obtain ⟨hBplus, hRspec, hRradius⟩ := matrix_cayley_right_half_plane_spectrum B hB
  have hShift (j : ℕ) := cayley_pow_shift_isUnit R hRspec
    (show 0 < (2 : ℕ) ^ j from pow_pos (by decide) j)
  have hFormula (j : ℕ) :
      matrix_sign_newton_iterate B j = (1 + R ^ (2 ^ j)) * (1 - R ^ (2 ^ j))⁻¹ := by
    induction j with
    | zero =>
      simpa only [matrix_sign_newton_iterate, pow_zero, pow_one] using
        matrix_eq_of_cayley_transform B R hBplus (by simpa using (hShift 0).1) rfl
    | succ j ih =>
      let X := matrix_sign_newton_iterate B j
      let D := R ^ (2 ^ j)
      obtain ⟨hX, hXplus, hXCayley⟩ := matrix_inverse_cayley_units D (hShift j).1 (hShift j).2
      rw [← ih] at hX hXplus hXCayley
      obtain ⟨hYplus, hYCayley⟩ := matrix_newton_cayley_square X hX hXplus
      change IsUnit (matrix_sign_newton_iterate B (j + 1) + 1) at hYplus
      change (matrix_sign_newton_iterate B (j + 1) - 1) *
        (matrix_sign_newton_iterate B (j + 1) + 1)⁻¹ = ((X - 1) * (X + 1)⁻¹) ^ 2 at hYCayley
      change (X - 1) * (X + 1)⁻¹ = D at hXCayley
      have hSquare : D ^ 2 = R ^ (2 ^ (j + 1)) := by
        change (R ^ (2 ^ j)) ^ 2 = R ^ (2 ^ (j + 1))
        rw [← pow_mul, pow_succ (2 : ℕ) j]
      rw [hXCayley, hSquare] at hYCayley
      exact matrix_eq_of_cayley_transform _ _ hYplus (hShift (j + 1)).1 hYCayley
  refine ⟨fun j => ⟨?_, hFormula j⟩, ?_⟩
  · rw [hFormula j]
    exact (matrix_inverse_cayley_units (R ^ (2 ^ j)) (hShift j).1 (hShift j).2).1
  · have hExp : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
      tendsto_atTop_mono (fun _ => (Nat.lt_pow_self (by decide : 1 < 2)).le) tendsto_id
    have hPow := (matrix_powers_tendsto_zero R hRradius).comp hExp
    have hDen : Tendsto (fun j : ℕ => 1 - R ^ (2 ^ j)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hPow
    have hNum : Tendsto (fun j : ℕ => 1 + R ^ (2 ^ j)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hPow
    have hInv : Tendsto (fun j : ℕ => (1 - R ^ (2 ^ j))⁻¹) atTop (𝓝 1) := by
      simp only [Matrix.nonsing_inv_eq_ringInverse]
      have hContinuous := NormedRing.inverse_continuousAt (1 : (Matrix ι ι ℂ)ˣ)
      simpa only [Units.val_one, Ring.inverse_one, Function.comp_apply] using hContinuous.tendsto.comp hDen
    rw [show matrix_sign_newton_iterate B = fun j => (1 + R ^ (2 ^ j)) * (1 - R ^ (2 ^ j))⁻¹
      from funext hFormula]
    simpa only [mul_one] using hNum.mul hInv

end MathLibrary.LinearAlgebra
