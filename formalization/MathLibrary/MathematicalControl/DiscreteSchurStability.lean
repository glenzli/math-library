import MathLibrary.MathematicalControl.SampledSpectrum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete spectral stability and matrix powers

The Euclidean operator norms of the powers of a real matrix are geometrically bounded
for any rate strictly larger than the complex spectral radius.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Topology

noncomputable section

variable {n m : ℕ}

/-- The complex eigenvalues of a discrete state update lie in the open unit disk.
Math Workspace anchor: h-faffccfdc0a01cb5. -/
def IsSchurStable (F : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (complexLift F), ‖z‖ < 1

/-- A real discrete system is stabilizable when some fixed state feedback is Schur stable.
Math Workspace anchor: h-faffccfdc0a01cb5. -/
def IsDiscreteStabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ L : Matrix (Fin m) (Fin n) ℝ, IsSchurStable (A - B * L)

/-- The Schur spectral condition gives spectral radius strictly below one.
Math Workspace anchor: h-faffccfdc0a01cb5. -/
theorem IsSchurStable.spectralRadius_lt_one {F : Matrix (Fin n) (Fin n) ℝ} (h : IsSchurStable F) :
    spectralRadius ℂ (complexLift F) < 1 := by
  by_cases hn : 0 < n
  · letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply spectrum.spectralRadius_lt_of_forall_lt
    intro z hz
    exact_mod_cast h z hz
  · have he : n = 0 := by omega
    subst n
    simp [spectralRadius]

/-- Every rate above the spectral radius bounds the powers in the Euclidean operator norm.
Math Workspace anchor: h-faffccfdc0a01cb5. -/
theorem discretePowers_geometric (F : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (hr : 0 < r)
    (hρ : spectralRadius ℂ (complexLift F) < ENNReal.ofReal r) :
    ∃ C > 0, ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k := by
  let M := complexLift F
  have hlim := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M).eventually (gt_mem_nhds hρ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  let K := 1 + ∑ j ∈ Finset.range (N + 1), ‖M ^ j‖ / r ^ j
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hbound (k : ℕ) : ‖M ^ k‖ ≤ K * r ^ k := by
    by_cases hk : N + 1 ≤ k
    · have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hroot := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hN k (by omega))
      have hrpow : (r ^ k) ^ (1 / (k : ℝ)) = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel hkpos.ne', Real.rpow_one]
      have hrootlt : ‖M ^ k‖ ^ (1 / (k : ℝ)) < (r ^ k) ^ (1 / (k : ℝ)) := by
        rwa [hrpow]
      have hpow : ‖M ^ k‖ < r ^ k :=
        (Real.rpow_lt_rpow_iff (norm_nonneg _) (pow_nonneg hr.le _) (one_div_pos.mpr hkpos)).1
          hrootlt
      exact hpow.le.trans (le_mul_of_one_le_left (pow_nonneg hr.le _) hK)
    · have hsum : ‖M ^ k‖ / r ^ k ≤ ∑ j ∈ Finset.range (N + 1), ‖M ^ j‖ / r ^ j :=
        Finset.single_le_sum (f := fun j : ℕ => ‖M ^ j‖ / r ^ j) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (lt_of_not_ge hk))
      exact (div_le_iff₀ (pow_pos hr _)).1 (hsum.trans (le_add_of_nonneg_left zero_le_one))
  let realPart : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap
  have hreal (k : ℕ) : realPart (M ^ k) = F ^ k := by
    have hp : M ^ k = complexLift (F ^ k) := (map_pow (Complex.ofRealHom.mapMatrix (m := Fin n)) F k).symm
    rw [hp]
    ext i j
    exact Complex.ofReal_re _
  let C := 1 + ‖realPart‖ * K
  have hC : ‖realPart‖ * K ≤ C := le_add_of_nonneg_left zero_le_one
  have hpos : 0 < C := zero_lt_one.trans_le (le_add_of_nonneg_right
    (mul_nonneg realPart.opNorm_nonneg (zero_le_one.trans hK)))
  refine ⟨C, hpos, fun k => ?_⟩
  calc
    ‖F ^ k‖ ≤ ‖realPart‖ * ‖M ^ k‖ := by rw [← hreal k]; exact realPart.le_opNorm _
    _ ≤ ‖realPart‖ * (K * r ^ k) := mul_le_mul_of_nonneg_left (hbound k) realPart.opNorm_nonneg
    _ = (‖realPart‖ * K) * r ^ k := (mul_assoc _ _ _).symm
    _ ≤ C * r ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le _)

/-- Every discrete Schur-stable matrix has a uniform geometric operator bound.
Math Workspace anchor: h-faffccfdc0a01cb5. -/
theorem IsSchurStable.powers_geometric {F : Matrix (Fin n) (Fin n) ℝ} (h : IsSchurStable F) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ k : ℕ, ‖F ^ k‖ ≤ C * r ^ k := by
  have hρ := h.spectralRadius_lt_one
  have hfinite : spectralRadius ℂ (complexLift F) ≠ ∞ := (hρ.trans (by simp)).ne
  have hρreal : (spectralRadius ℂ (complexLift F)).toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top).2 hρ
  obtain ⟨r, hrρ, hr1⟩ := exists_between hρreal
  have hr₀ : 0 < r := ENNReal.toReal_nonneg.trans_lt hrρ
  have hr : spectralRadius ℂ (complexLift F) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfinite, ENNReal.ofReal_lt_ofReal_iff hr₀]
    exact hrρ
  exact ⟨r, ⟨hr₀, hr1⟩, discretePowers_geometric F r hr₀ hr⟩

end

end MathLibrary.MathematicalControl
