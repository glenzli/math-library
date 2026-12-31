import MathLibrary.StochasticControl.RiskSensitiveResidual
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The spectral-radius representation of the actual stationary risk growth rate. -/

open scoped ENNReal Matrix.Norms.Operator NNReal Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost Discounted Matrix

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- Math Workspace anchor: h-0639eca81723496a

The actual fixed policy yields the stated exponentially cost-weighted transition matrix. -/
def stationaryExponentialMatrix (θ : ℝ) (m : Stage.{u, v} S) (a : (x : S) → m.Action x) :
    Matrix S S ℝ :=
  fun x y => Real.exp (θ * m.cost x (a x)) * (m.transition x (a x)).weight y

/-- Math Workspace anchor: h-0639eca81723496a

The positive exponential coordinates solve the actual fixed-policy matrix eigen-equation. -/
theorem stationaryExponentialMatrix_eigenvector {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {a : (x : S) → m.Action x} {h : S → ℝ}
    (hh : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate)) :
    (stationaryExponentialMatrix θ m a) *ᵥ (fun x => Real.exp (θ * h x)) =
      fun x => Real.exp (θ * rate) * Real.exp (θ * h x) := by
  have he : LogBellmanSolution θ (fixedActionStage m a) rate h :=
    (stationaryLogarithmicBellman_eq_restriction hθ m a h).symm.trans hh
  funext x
  obtain ⟨b, hb⟩ := (logarithmicBellman_positive_eigenvector hθ he x).1
  change Real.exp (θ * m.cost x (a x)) * (m.transition x (a x)).mean
    (fun y => Real.exp (θ * h y)) = _ at hb
  rw [Distribution.mean, Finset.mul_sum] at hb
  change (∑ y, (Real.exp (θ * m.cost x (a x)) * (m.transition x (a x)).weight y) *
    Real.exp (θ * h y)) = _
  refine (Finset.sum_congr rfl fun y _ => mul_assoc _ _ _).trans hb

variable [DecidableEq S]

private def exponentialDiagonalUnit (θ : ℝ) (h : S → ℝ) : (Matrix S S ℂ)ˣ where
  val := diagonal fun x => (Real.exp (θ * h x) : ℂ)
  inv := diagonal fun x => (Real.exp (θ * h x) : ℂ)⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact mul_inv_cancel₀ (by exact_mod_cast Real.exp_ne_zero (θ * h x))
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact inv_mul_cancel₀ (by exact_mod_cast Real.exp_ne_zero (θ * h x))

/-- Math Workspace anchor: h-0639eca81723496a

Diagonal conjugation uses the positive eigenvector coordinates. -/
def scaledStationaryExponentialMatrix (θ : ℝ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (h : S → ℝ) : Matrix S S ℂ :=
  let d := exponentialDiagonalUnit θ h
  (↑(d⁻¹) : Matrix S S ℂ) * (stationaryExponentialMatrix θ m a).map (fun r : ℝ => (r : ℂ)) *
    (↑d : Matrix S S ℂ)

private def scaledWeight (θ : ℝ) (m : Stage.{u, v} S) (a : (x : S) → m.Action x)
    (h : S → ℝ) (x y : S) : ℝ :=
  (Real.exp (θ * h x))⁻¹ * stationaryExponentialMatrix θ m a x y * Real.exp (θ * h y)

omit [DecidableEq S] in
private theorem scaledWeight_nonneg (θ : ℝ) (m : Stage.{u, v} S) (a : (x : S) → m.Action x)
    (h : S → ℝ) (x y : S) : 0 ≤ scaledWeight θ m a h x y := by
  unfold scaledWeight stationaryExponentialMatrix
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le ((m.transition x (a x)).nonneg y))) (Real.exp_pos _).le

private theorem scaledStationaryExponentialMatrix_apply (θ : ℝ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (h : S → ℝ) (x y : S) :
    scaledStationaryExponentialMatrix θ m a h x y = (scaledWeight θ m a h x y : ℂ) := by
  change (diagonal (fun x => (Real.exp (θ * h x) : ℂ)⁻¹) *
    (stationaryExponentialMatrix θ m a).map (fun r : ℝ => (r : ℂ)) *
    diagonal (fun x => (Real.exp (θ * h x) : ℂ))) x y = _
  rw [mul_diagonal, diagonal_mul]
  simp only [Matrix.map_apply, scaledWeight, Complex.ofReal_mul, Complex.ofReal_inv]

/-- Math Workspace anchor: h-0639eca81723496a

All conjugated rows sum to the same positive eigenvalue. -/
theorem scaledStationaryExponentialMatrix_rowSum {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {a : (x : S) → m.Action x} {h : S → ℝ}
    (hh : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate)) (x : S) :
    ∑ y, scaledStationaryExponentialMatrix θ m a h x y = (Real.exp (θ * rate) : ℂ) := by
  simp_rw [scaledStationaryExponentialMatrix_apply]
  rw [← Complex.ofReal_sum]
  congr 1
  have he := congrFun (stationaryExponentialMatrix_eigenvector hθ hh) x
  change (∑ y, stationaryExponentialMatrix θ m a x y * Real.exp (θ * h y)) =
    Real.exp (θ * rate) * Real.exp (θ * h x) at he
  simp_rw [scaledWeight, mul_assoc]
  rw [← Finset.mul_sum, he]
  field_simp [Real.exp_ne_zero (θ * h x)]

/-- Math Workspace anchor: h-0639eca81723496a

The conjugation leaves the full complex spectrum unchanged. -/
theorem stationaryExponentialMatrix_spectrum_eq {θ : ℝ} {m : Stage.{u, v} S}
    (a : (x : S) → m.Action x) (h : S → ℝ) :
    spectrum ℂ (scaledStationaryExponentialMatrix θ m a h) =
      spectrum ℂ ((stationaryExponentialMatrix θ m a).map fun r : ℝ => (r : ℂ)) := by
  unfold scaledStationaryExponentialMatrix
  exact spectrum.units_conjugate' (R := ℂ) (u := exponentialDiagonalUnit θ h)

variable [Nonempty S]

/-- Math Workspace anchor: h-0639eca81723496a

The infinity operator norm equals the common positive row sum. -/
theorem scaledStationaryExponentialMatrix_opNorm {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {a : (x : S) → m.Action x} {h : S → ℝ}
    (hh : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate)) :
    ‖scaledStationaryExponentialMatrix θ m a h‖ = Real.exp (θ * rate) := by
  let r : ℝ≥0 := ⟨Real.exp (θ * rate), (Real.exp_pos _).le⟩
  have hrow (x : S) : ∑ y, ‖scaledStationaryExponentialMatrix θ m a h x y‖₊ = r := by
    have hn : (∑ y, ‖scaledStationaryExponentialMatrix θ m a h x y‖) = (r : ℝ) := by
      simp_rw [scaledStationaryExponentialMatrix_apply, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (scaledWeight_nonneg θ m a h _ _)]
      have hs := scaledStationaryExponentialMatrix_rowSum hθ hh x
      simp_rw [scaledStationaryExponentialMatrix_apply] at hs
      exact_mod_cast hs
    apply NNReal.coe_injective
    exact (NNReal.coe_sum Finset.univ fun y => ‖scaledStationaryExponentialMatrix θ m a h x y‖₊).trans hn
  rw [Matrix.linfty_opNorm_def]
  simp_rw [hrow]
  exact congrArg (fun t : ℝ≥0 => (t : ℝ)) (Finset.sup_const Finset.univ_nonempty r)

private theorem scaled_exponential_eigenvalue {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {a : (x : S) → m.Action x} {h : S → ℝ}
    (hh : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate)) :
    (Real.exp (θ * rate) : ℂ) ∈ spectrum ℂ (scaledStationaryExponentialMatrix θ m a h) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.toLin'_apply]
    funext x
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    exact scaledStationaryExponentialMatrix_rowSum hθ hh x
  · intro hz
    have ho := congrFun hz (Classical.arbitrary S)
    exact one_ne_zero ho

/-- Math Workspace anchor: h-0639eca81723496a

The full complex spectral radius equals the exponential one-stage multiplier. -/
theorem stationaryExponentialMatrix_spectralRadius {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {a : (x : S) → m.Action x} {h : S → ℝ}
    (hh : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate)) :
    spectralRadius ℂ ((stationaryExponentialMatrix θ m a).map fun r : ℝ => (r : ℂ)) =
      ENNReal.ofReal (Real.exp (θ * rate)) := by
  let A := scaledStationaryExponentialMatrix θ m a h
  have hs : spectralRadius ℂ A =
      spectralRadius ℂ ((stationaryExponentialMatrix θ m a).map fun r : ℝ => (r : ℂ)) := by
    unfold spectralRadius
    rw [stationaryExponentialMatrix_spectrum_eq]
  rw [← hs]
  have hnorm : ‖A‖ = Real.exp (θ * rate) := scaledStationaryExponentialMatrix_opNorm hθ hh
  refine le_antisymm ?_ ?_
  · letI := FiniteDimensional.complete ℂ (Matrix S S ℂ)
    have hle := spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) A
    change spectralRadius ℂ A ≤ ‖A‖ₑ at hle
    exact hle.trans_eq ((ofReal_norm A).symm.trans (congrArg ENNReal.ofReal hnorm))
  · have hlow : (‖(Real.exp (θ * rate) : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A :=
      le_iSup₂ (α := ℝ≥0∞) (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ A) => (‖k‖₊ : ℝ≥0∞))
        (Real.exp (θ * rate) : ℂ) (scaled_exponential_eigenvalue hθ hh)
    change ‖(Real.exp (θ * rate) : ℂ)‖ₑ ≤ spectralRadius ℂ A at hlow
    rwa [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hlow

/-- Math Workspace anchor: h-0639eca81723496a

The fixed-policy growth rate is the logarithm of this spectral radius divided by risk aversion. -/
theorem stationary_risk_growth_log_spectralRadius {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {a : (x : S) → m.Action x} {h : S → ℝ}
    (hh : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate)) :
    rate = Real.log ((spectralRadius ℂ ((stationaryExponentialMatrix θ m a).map
      fun r : ℝ => (r : ℂ))).toReal) / θ := by
  rw [stationaryExponentialMatrix_spectralRadius hθ hh, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp, mul_div_cancel_left₀ _ hθ.ne']

/-- Math Workspace anchor: h-0639eca81723496a

The actual fixed-policy risk averages converge to the log spectral rate at every initial state. -/
theorem stationary_risk_growth_tendsto_log_spectralRadius {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y)
    (a : (x : S) → m.Action x) (x : S) :
    Filter.Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) Filter.atTop
      (𝓝 (Real.log ((spectralRadius ℂ ((stationaryExponentialMatrix θ m a).map
        fun r : ℝ => (r : ℂ))).toReal) / θ)) := by
  obtain ⟨h, rate, _, he, hl⟩ := stationaryLogarithmicBellman_exists_growth hθ m hrows a x
  rw [← stationary_risk_growth_log_spectralRadius hθ he]
  exact hl x

/-- Math Workspace anchor: h-0639eca81723496a

The optimal additive rate is attained as the least of the fixed-policy log spectral rates. -/
theorem optimal_stationary_log_spectralRadius {θ rate : ℝ} (hθ : 0 < θ) {m : Stage.{u, v} S}
    {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y) :
    IsLeast (Set.range fun a : (x : S) → m.Action x =>
      Real.log ((spectralRadius ℂ ((stationaryExponentialMatrix θ m a).map
        fun r : ℝ => (r : ℂ))).toReal) / θ) rate := by
  obtain ⟨b, hb⟩ := exists_logarithmicBellman_minimizer hθ m h
  refine ⟨⟨b, (stationary_risk_growth_log_spectralRadius hθ (hb.trans hh)).symm⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  let z := Classical.arbitrary S
  have hr := history_risk_liminf_ge_growth hθ hh (Strategy.stationary a : Strategy m z)
  rwa [(stationary_risk_growth_tendsto_log_spectralRadius hθ m hrows a z).liminf_eq] at hr

end

end MathLibrary.StochasticControl.ExponentialRisk
