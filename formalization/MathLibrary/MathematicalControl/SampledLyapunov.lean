import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set
open scoped Asymptotics Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

private def lyapunovTransport (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  exp (t • Aᵀ) * P * exp (t • A)

private theorem lyapunovTransport_continuous (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (lyapunovTransport A P) := by
  have hE (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (fun t : ℝ => exp (t • M)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact ((hE Aᵀ).mul continuous_const).mul (hE A)

private theorem lyapunovTransport_derivative (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (lyapunovTransport A P) (lyapunovTransport A (Aᵀ * P + P * A) t) t := by
  have hd := ((hasDerivAt_exp_smul_const Aᵀ t).mul_const P).mul (hasDerivAt_exp_smul_const' A t)
  simpa only [lyapunovTransport, mul_add, add_mul, mul_assoc] using hd

/-- The time-step dissipation is the integral of the transported continuous dissipation.
Math Workspace anchor: h-5a978ef333decab8 -/
def sampledLyapunovDissipation (Q : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ t in 0..h, lyapunovTransport A Q t

/-- Exact balance between a continuous Lyapunov equation and its sampled quadratic form.
Math Workspace anchor: h-5a978ef333decab8 -/
theorem sampledLyapunov_balance (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (h : ℝ) :
    (exp (h • A))ᵀ * P * exp (h • A) - P = -sampledLyapunovDissipation A Q h := by
  have hi : IntervalIntegrable (lyapunovTransport A (-Q)) volume 0 h :=
    (lyapunovTransport_continuous A (-Q)).intervalIntegrable _ _
  have hd (t : ℝ) : HasDerivAt (lyapunovTransport A P) (lyapunovTransport A (-Q) t) t := by
    rw [← hPQ]
    exact lyapunovTransport_derivative A P t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  simpa only [sampledLyapunovDissipation, lyapunovTransport, Matrix.mul_neg, Matrix.neg_mul,
    intervalIntegral.integral_neg, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
    using he.symm

private def evaluateQuadratic (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun M := z ⬝ᵥ (M *ᵥ z)
      map_add' := fun M N => by
        rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M => by
        rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }

private theorem lyapunovTransport_conjugation (Q : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    lyapunovTransport A Q t = (exp (t • A))ᴴ * Q * exp (t • A) := by
  rw [lyapunovTransport, ← Matrix.transpose_smul, Matrix.exp_transpose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem lyapunovTransport_posDef (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (t : ℝ) :
    (lyapunovTransport A Q t).PosDef := by
  rw [lyapunovTransport_conjugation]
  exact hQ.conjTranspose_mul_mul_same (B := exp (t • A))
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp (t • A)))

private theorem sampledDissipation_isHermitian (Q : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (hQ : ∀ t, (lyapunovTransport A Q t).IsHermitian) :
    (sampledLyapunovDissipation A Q h).IsHermitian := by
  have hi : IntervalIntegrable (lyapunovTransport A Q) volume 0 h :=
    (lyapunovTransport_continuous A Q).intervalIntegrable _ _
  let T := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have he := T.intervalIntegral_comp_comm hi
  change (∫ t in 0..h, (lyapunovTransport A Q t)ᵀ) = (∫ t in 0..h, lyapunovTransport A Q t)ᵀ at he
  have hsym (t : ℝ) : (lyapunovTransport A Q t)ᵀ = lyapunovTransport A Q t := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ t
  simp_rw [hsym] at he
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact he.symm

private theorem sampledDissipation_quadratic (Q : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ (sampledLyapunovDissipation A Q h *ᵥ z) =
      ∫ t in 0..h, evaluateQuadratic z (lyapunovTransport A Q t) :=
  ((evaluateQuadratic z).intervalIntegral_comp_comm
    ((lyapunovTransport_continuous A Q).intervalIntegrable (μ := volume) 0 h)).symm

/-- Positive semidefinite continuous dissipation remains positive semidefinite after sampling.
Math Workspace anchor: h-5a978ef333decab8 -/
theorem sampledLyapunovDissipation_posSemidef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (h : ℝ) (hh : 0 ≤ h) : (sampledLyapunovDissipation A Q h).PosSemidef := by
  have hpos (t : ℝ) : (lyapunovTransport A Q t).PosSemidef := by
    rw [lyapunovTransport_conjugation]
    exact hQ.conjTranspose_mul_mul_same _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (sampledDissipation_isHermitian A Q h (fun t => (hpos t).1)) ?_
  intro z
  rw [star_trivial, sampledDissipation_quadratic]
  apply intervalIntegral.integral_nonneg hh
  intro t _
  simpa only [evaluateQuadratic, star_trivial] using (hpos t).dotProduct_mulVec_nonneg z

/-- A positive definite continuous dissipation gives positive definite sampled dissipation.
Math Workspace anchor: h-5a978ef333decab8 -/
theorem sampledLyapunovDissipation_posDef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (h : ℝ) (hh : 0 < h) : (sampledLyapunovDissipation A Q h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (sampledDissipation_isHermitian A Q h (fun t => (lyapunovTransport_posDef A Q hQ t).1)) ?_
  intro z hz
  rw [star_trivial, sampledDissipation_quadratic]
  apply intervalIntegral.intervalIntegral_pos_of_pos
    (((evaluateQuadratic z).continuous.comp (lyapunovTransport_continuous A Q)).intervalIntegrable _ _)
  · intro t
    simpa only [evaluateQuadratic, star_trivial] using (lyapunovTransport_posDef A Q hQ t).dotProduct_mulVec_pos hz
  · exact hh

/-- The quadratic change matrix is strictly negative on every nonzero sampled state.
Math Workspace anchor: h-5a978ef333decab8 -/
theorem sampledLyapunov_strict_decrease (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hQ : Q.PosDef) (h : ℝ) (hh : 0 < h)
    (z : Fin n → ℝ) (hz : z ≠ 0) :
    z ⬝ᵥ (((exp (h • A))ᵀ * P * exp (h • A) - P) *ᵥ z) < 0 := by
  rw [sampledLyapunov_balance A P Q hPQ h, Matrix.neg_mulVec, dotProduct_neg, neg_lt_zero]
  simpa only [star_trivial] using (sampledLyapunovDissipation_posDef A Q hQ h hh).dotProduct_mulVec_pos hz

/-- The integrated dissipation for the scalar equation with A = -1 and Q = 2.
Math Workspace anchor: h-6e92c00683840277 -/
def scalarSampledDissipation (h : ℝ) : ℝ :=
  ∫ t in 0..h, 2 * Real.exp (-2 * t)

private theorem continuous_scalar_dissipation : Continuous (fun t : ℝ => 2 * Real.exp (-2 * t)) := by
  fun_prop

/-- The scalar homogeneous transition for A = -1 is e raised to minus the step size.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledLyapunov_transition (h : ℝ) : exp (h • (-1 : ℝ)) = Real.exp (-h) := by
  simp [← Real.exp_eq_exp_ℝ, smul_eq_mul]

/-- Evaluation of the scalar dissipation integral.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledDissipation_value (h : ℝ) : scalarSampledDissipation h = 1 - Real.exp (-2 * h) := by
  have hprim (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    have ht : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    have hd := (hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp (-2 * t)).comp t ht)
    convert hd using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
    (continuous_scalar_dissipation.intervalIntegrable (μ := volume) 0 h)
  simpa only [scalarSampledDissipation, mul_zero, Real.exp_zero, sub_self, sub_zero] using he

/-- The exact scalar multiplier and dissipation satisfy the sampled Lyapunov equation.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledLyapunov_balance (h : ℝ) :
    Real.exp (h * (-1)) ^ 2 - 1 = -scalarSampledDissipation h := by
  rw [mul_neg_one, pow_two, ← Real.exp_add, scalarSampledDissipation_value]
  have he : -h + -h = -2 * h := by ring
  rw [he]
  ring

/-- The single-sample approximation hQ overestimates dissipation at every positive step.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledDissipation_lt_linear (h : ℝ) (hh : 0 < h) :
    scalarSampledDissipation h < 2 * h := by
  rw [scalarSampledDissipation_value]
  linarith [Real.add_one_lt_exp (show -2 * h ≠ 0 by linarith)]

/-- The discrepancy from the linear approximation is at most quadratic in a nonnegative step.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledDissipation_error_bound (h : ℝ) (hh : 0 ≤ h) :
    |scalarSampledDissipation h - 2 * h| ≤ 2 * h ^ 2 := by
  have he : scalarSampledDissipation h - 2 * h ≤ 0 := by
    rw [scalarSampledDissipation_value]
    linarith [Real.add_one_le_exp (-2 * h)]
  rw [abs_of_nonpos he, neg_sub]
  have hconst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 h :=
    continuous_const.intervalIntegrable _ _
  have hscalar := continuous_scalar_dissipation.intervalIntegrable (μ := volume) 0 h
  have hlin : Continuous (fun t : ℝ => 4 * t) := continuous_const.mul continuous_id
  have hm := intervalIntegral.integral_mono_on hh (hconst.sub hscalar)
    (hlin.intervalIntegrable _ _) (fun t _ => by linarith [Real.add_one_le_exp (-2 * t)])
  rw [intervalIntegral.integral_sub hconst hscalar, ← scalarSampledDissipation,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at hm
  simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 2 ≠ 0)] at hm
  linarith

/-- The two scalar dissipation formulas agree to first order as the step decreases to zero.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledDissipation_asymptotic :
    (fun h : ℝ => scalarSampledDissipation h - 2 * h) =O[𝓝[>] 0] (fun h => h ^ 2) := by
  refine Asymptotics.isBigO_iff.2 ⟨2, ?_⟩
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with h hh
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact scalarSampledDissipation_error_bound h hh.le

/-- Long steps give bounded integrated dissipation, while the linear approximation diverges.
Math Workspace anchor: h-6e92c00683840277 -/
theorem scalarSampledDissipation_large_steps :
    Tendsto scalarSampledDissipation atTop (𝓝 1) ∧ Tendsto (fun h : ℝ => 2 * h) atTop atTop := by
  constructor
  · rw [funext scalarSampledDissipation_value]
    have hmul : Tendsto (fun h : ℝ => -2 * h) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (show (-2 : ℝ) < 0 by norm_num)).2 tendsto_id
    have he := Real.tendsto_exp_atBot.comp hmul
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  · exact (tendsto_const_mul_atTop_of_pos (show (0 : ℝ) < 2 by norm_num)).2 tendsto_id

end

end MathLibrary.MathematicalControl
