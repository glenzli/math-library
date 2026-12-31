import MathLibrary.MathematicalControl.SingularReachabilityGramian
import Mathlib.Analysis.Complex.Trigonometric

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {n m : ℕ}

/-- The discrete input matrix for controls held constant over each sampling interval.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
def zeroOrderHoldInput (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => ∫ t in 0..h, (exp (t • A) * B) i j

/-- The constant-input variation formula gives the zero-order-hold state update.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem zeroOrderHold_step (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    exp (h • A) *ᵥ x +
        (fun i => ∫ s in 0..h, (exp ((h - s) • A) *ᵥ (B *ᵥ u)) i) =
      exp (h • A) *ᵥ x + zeroOrderHoldInput A B h *ᵥ u := by
  congr 1
  funext i
  have hΦ : Continuous (fun t : ℝ => exp (t • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hentry (j : Fin m) : Continuous (fun t : ℝ => (exp (t • A) * B) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp ((continuous_apply i).comp hΦ)).mul continuous_const
  simp only [Matrix.mulVec_mulVec]
  rw [intervalIntegral.integral_comp_sub_left (fun t => ((exp (t • A) * B) *ᵥ u) i) h,
    sub_self, sub_zero]
  simp only [Matrix.mulVec, dotProduct, zeroOrderHoldInput, Matrix.of_apply]
  rw [intervalIntegral.integral_finset_sum]
  · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_mul_const (u j) _
  · exact fun j _ => ((hentry j).mul continuous_const).intervalIntegrable _ _

/-- The rotation generator from the sampling example.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
def rotationControlGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private def complexMatrix : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.zero_apply]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Complex.add_re, Complex.add_im, neg_add, add_comm]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem continuous_complexMatrix : Continuous complexMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_re
  · exact Complex.continuous_im.neg
  · exact Complex.continuous_im
  · exact Complex.continuous_re

/-- The continuous transition of the rotation system is the planar rotation matrix.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_transition (t : ℝ) :
    exp (t • rotationControlGenerator) = !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := by
  have h : complexMatrix ((t : ℂ) * Complex.I) = t • rotationControlGenerator := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [complexMatrix, rotationControlGenerator, Complex.mul_im, Complex.mul_re]
  rw [← h, ← NormedSpace.map_exp complexMatrix continuous_complexMatrix, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexMatrix, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]

/-- Under a full-turn hold, the sampled state transition is the identity.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_full_turn_transition :
    exp ((2 * Real.pi) • rotationControlGenerator) = 1 := by
  rw [rotationControl_transition]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Real.sin_two_pi, Real.cos_two_pi]

/-- The continuous response direction at elapsed time t.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
def rotationInputDirection (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

/-- The rotating system acts on a scalar input along the cosine and sine coordinates.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_input_response (t u : ℝ) :
    exp (t • rotationControlGenerator) *ᵥ (firstCoordinateInput *ᵥ ![u]) =
      fun i => rotationInputDirection t i * u := by
  rw [rotationControl_transition]
  ext i
  fin_cases i <;>
    norm_num [firstCoordinateInput, rotationInputDirection, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one]

/-- The two continuous reachability columns B and AB form the identity.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_reachability_columns (i j : Fin 2) :
    reachabilityMatrix rotationControlGenerator firstCoordinateInput 2 i (j, 0) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [reachabilityMatrix, rotationControlGenerator, firstCoordinateInput,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- The full-turn sampled input matrix is zero.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_full_turn_input :
    zeroOrderHoldInput rotationControlGenerator firstCoordinateInput (2 * Real.pi) = 0 := by
  have hcol (t : ℝ) :
      exp (t • rotationControlGenerator) * firstCoordinateInput = !![Real.cos t; Real.sin t] := by
    rw [rotationControl_transition]
    ext i j
    fin_cases j
    fin_cases i <;> norm_num [firstCoordinateInput, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  fin_cases j
  fin_cases i
  · simp only [zeroOrderHoldInput, Matrix.of_apply, hcol]
    change (∫ t in 0..2 * Real.pi, Real.cos t) = 0
    simp [integral_cos, Real.sin_two_pi]
  · simp only [zeroOrderHoldInput, Matrix.of_apply, hcol]
    change (∫ t in 0..2 * Real.pi, Real.sin t) = 0
    simp [integral_sin, Real.cos_two_pi]

/-- Any number of full-turn sampled updates leaves each starting state fixed.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_sampled_state (x : Fin 2 → ℝ) (N : ℕ) (u : Fin N → Fin 1 → ℝ) :
    stateAt (exp ((2 * Real.pi) • rotationControlGenerator))
      (zeroOrderHoldInput rotationControlGenerator firstCoordinateInput (2 * Real.pi)) x N u = x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [stateAt, ih, rotationControl_full_turn_transition, rotationControl_full_turn_input]
    simp [discreteStep]

private theorem rotationInputDirection_continuous (i : Fin 2) :
    Continuous (fun t => rotationInputDirection t i) := by
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- The outer-product integral of the rotating input direction.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
def rotationControlGramian (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ t in 0..T, rotationInputDirection t i * rotationInputDirection t j

private theorem rotationControlGramian_eq (T : ℝ) :
    rotationControlGramian T =
      !![(T + Real.cos T * Real.sin T) / 2, Real.sin T ^ 2 / 2;
          Real.sin T ^ 2 / 2, (T - Real.cos T * Real.sin T) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (∫ t in 0..T, Real.cos t * Real.cos t) = (T + Real.cos T * Real.sin T) / 2
    simp_rw [← pow_two, integral_cos_sq]
    simp [add_comm]
  · change (∫ t in 0..T, Real.cos t * Real.sin t) = Real.sin T ^ 2 / 2
    simp_rw [mul_comm (Real.cos _), integral_sin_mul_cos₁]
    simp
  · change (∫ t in 0..T, Real.sin t * Real.cos t) = Real.sin T ^ 2 / 2
    simp [integral_sin_mul_cos₁]
  · change (∫ t in 0..T, Real.sin t * Real.sin t) = (T - Real.cos T * Real.sin T) / 2
    simp_rw [← pow_two, integral_sin_sq]
    simp [mul_comm, add_comm, sub_eq_add_neg]

private theorem rotationControlGramian_isUnit (T : ℝ) (hT : 0 < T) :
    IsUnit (rotationControlGramian T) := by
  apply (Matrix.isUnit_iff_isUnit_det (rotationControlGramian T)).mpr
  apply isUnit_iff_ne_zero.mpr
  apply ne_of_gt
  rw [rotationControlGramian_eq, Matrix.det_fin_two_of]
  have htrig : (Real.cos T * Real.sin T) ^ 2 + Real.sin T ^ 4 = Real.sin T ^ 2 := by
    calc
      _ = Real.sin T ^ 2 * (Real.sin T ^ 2 + Real.cos T ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hsin := Real.sin_sq_lt_sq hT.ne'
  nlinarith

/-- The continuous endpoint from zero, expressed by the two output-coordinate integrals.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
def rotationContinuousEndpoint (T : ℝ) (u : ℝ → ℝ) : Fin 2 → ℝ :=
  fun i => ∫ s in 0..T,
    (exp ((T - s) • rotationControlGenerator) *ᵥ (firstCoordinateInput *ᵥ ![u s])) i

private def rotationMatchedControl (T : ℝ) (z : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  rotationInputDirection (T - s) ⬝ᵥ z

private theorem rotationMatchedControl_admissible (T : ℝ) (z : Fin 2 → ℝ) :
    scalarControlAdmissible T (rotationMatchedControl T z) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hcont : Continuous (rotationMatchedControl T z) := by
    change Continuous (fun s => ∑ i, rotationInputDirection (T - s) i * z i)
    exact continuous_finset_sum _ fun i _ =>
      ((rotationInputDirection_continuous i).comp (continuous_const.sub continuous_id)).mul
        continuous_const
  refine MemLp.of_bound hcont.aestronglyMeasurable (|z 0| + |z 1|) ?_
  apply ae_of_all
  intro s
  simp only [rotationMatchedControl, dotProduct, Fin.sum_univ_two, rotationInputDirection,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)

private theorem rotationMatchedControl_endpoint (T : ℝ) (z : Fin 2 → ℝ) :
    rotationContinuousEndpoint T (rotationMatchedControl T z) = rotationControlGramian T *ᵥ z := by
  funext i
  simp only [rotationContinuousEndpoint, rotationControl_input_response, rotationMatchedControl]
  rw [intervalIntegral.integral_comp_sub_left
    (fun t => rotationInputDirection t i * (rotationInputDirection t ⬝ᵥ z)) T, sub_self, sub_zero]
  simp only [rotationControlGramian, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finset_sum]
  · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_mul_const (z j) _
  · intro j _
    exact (((rotationInputDirection_continuous i).mul (rotationInputDirection_continuous j)).mul
      continuous_const).intervalIntegrable _ _

/-- The continuous rotation system reaches every target from zero in any positive time.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_continuous_reachable (T : ℝ) (hT : 0 < T) (y : Fin 2 → ℝ) :
    ∃ u, scalarControlAdmissible T u ∧ rotationContinuousEndpoint T u = y := by
  obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (rotationControlGramian_isUnit T hT) y
  exact ⟨rotationMatchedControl T z, rotationMatchedControl_admissible T z,
    (rotationMatchedControl_endpoint T z).trans hz⟩

/-- Every initial state can reach every target of the continuous rotation system in positive time.
Math Workspace anchor: h-ee1c9dcd4599f25e -/
theorem rotationControl_continuous_reachable_from (T : ℝ) (hT : 0 < T) (x y : Fin 2 → ℝ) :
    ∃ u, scalarControlAdmissible T u ∧
      exp (T • rotationControlGenerator) *ᵥ x + rotationContinuousEndpoint T u = y := by
  obtain ⟨u, hu, hy⟩ :=
    rotationControl_continuous_reachable T hT (y - exp (T • rotationControlGenerator) *ᵥ x)
  exact ⟨u, hu, by rw [hy, add_comm, sub_add_cancel]⟩

end

end MathLibrary.MathematicalControl
