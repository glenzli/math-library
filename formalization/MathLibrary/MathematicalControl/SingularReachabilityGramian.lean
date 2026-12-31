import MathLibrary.MathematicalControl.DiscreteReachabilityExamples
import MathLibrary.MathematicalControl.JordanTransition
import Mathlib.MeasureTheory.Function.L2Space

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- The decay-rate matrix in the exercise with a one-dimensional reachable direction.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def diagonalDecayGenerator : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]

/-- The diagonal decay transition acts by the two scalar exponentials.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_transition (t : ℝ) :
    exp (t • diagonalDecayGenerator) =
      Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)] := by
  have hcoord (v : Fin 2 → ℝ) (i : Fin 2) : exp v i = Real.exp (v i) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 2 => ℝ) i) (continuous_apply i) v
  rw [diagonalDecayGenerator, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [hcoord]
  fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem diagonal_decay_action (t : ℝ) (x : Fin 2 → ℝ) :
    exp (t • diagonalDecayGenerator) *ᵥ x =
      ![Real.exp (-t) * x 0, Real.exp (-2 * t) * x 1] := by
  rw [diagonal_decay_transition]
  ext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- A scalar input remains in the first coordinate and decays with rate one.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_input_response (t a : ℝ) :
    exp (t • diagonalDecayGenerator) *ᵥ (firstCoordinateInput *ᵥ ![a]) =
      ![Real.exp (-t) * a, 0] := by
  rw [diagonal_decay_action]
  ext i
  fin_cases i <;>
    norm_num [firstCoordinateInput, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

/-- The squared impulse-response mass on a horizon T.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def diagonalDecayMass (T : ℝ) : ℝ := (1 - Real.exp (-2 * T)) / 2

/-- The reachability Gramian of the diagonal decay system, integrated entry by entry.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def diagonalDecayGramian (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ t in 0..T,
    (exp (t • diagonalDecayGenerator) * firstCoordinateInput * firstCoordinateInputᵀ *
      exp (t • diagonalDecayGeneratorᵀ)) i j

/-- The Gramian has a single nonzero diagonal entry at positive horizons.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_gramian (T : ℝ) :
    diagonalDecayGramian T = !![diagonalDecayMass T, 0; 0, 0] := by
  have hG (t : ℝ) :
      exp (t • diagonalDecayGenerator) * firstCoordinateInput * firstCoordinateInputᵀ *
        exp (t • diagonalDecayGeneratorᵀ) = !![Real.exp (-2 * t), 0; 0, 0] := by
    have hsymm : diagonalDecayGeneratorᵀ = diagonalDecayGenerator := by
      simp [diagonalDecayGenerator]
    rw [hsymm, diagonal_decay_transition]
    have hexp : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [firstCoordinateInput, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, hexp]
  ext i j
  fin_cases i <;> fin_cases j
  · change (∫ t in 0..T, _) = diagonalDecayMass T
    simp_rw [hG]
    change (∫ t in 0..T, Real.exp (-2 * t)) = _
    exact integral_exp_neg_two_mul T
  all_goals
    simp [diagonalDecayGramian, hG]

/-- The unit endpoint weight is the remaining decay after the input time.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def diagonalDecayWeight (T s : ℝ) : ℝ := Real.exp (-(T - s))

/-- An admissible scalar control is square integrable on the horizon.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def scalarControlAdmissible (T : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ioc 0 T))

private theorem diagonalDecayWeight_admissible (T : ℝ) :
    scalarControlAdmissible T (diagonalDecayWeight T) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hcont : Continuous (diagonalDecayWeight T) := by unfold diagonalDecayWeight; fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [diagonalDecayWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith [hs.2])

private theorem integral_decayWeight_sq (T : ℝ) :
    (∫ s in 0..T, diagonalDecayWeight T s ^ 2) = diagonalDecayMass T := by
  simp only [diagonalDecayWeight]
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => Real.exp (-s) ^ 2) T,
    sub_self, sub_zero]
  have h (s : ℝ) : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  exact integral_exp_neg_two_mul T

private theorem diagonalDecayMass_pos (T : ℝ) (hT : 0 < T) : 0 < diagonalDecayMass T := by
  have h := Real.exp_lt_one_iff.mpr (show -2 * T < 0 by linarith)
  unfold diagonalDecayMass
  linarith

/-- The endpoint is the free state plus the coordinatewise variation-of-constants integral.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def diagonalDecayEndpoint (T : ℝ) (x : Fin 2 → ℝ) (u : ℝ → ℝ) : Fin 2 → ℝ :=
  exp (T • diagonalDecayGenerator) *ᵥ x + fun i => ∫ s in 0..T,
    (exp ((T - s) • diagonalDecayGenerator) *ᵥ (firstCoordinateInput *ᵥ ![u s])) i

/-- The first endpoint coordinate is shifted by the weighted input integral.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_endpoint (T : ℝ) (x : Fin 2 → ℝ) (u : ℝ → ℝ) :
    diagonalDecayEndpoint T x u =
      ![Real.exp (-T) * x 0 + ∫ s in 0..T, diagonalDecayWeight T s * u s,
        Real.exp (-2 * T) * x 1] := by
  rw [diagonalDecayEndpoint, diagonal_decay_action]
  simp_rw [diagonal_decay_input_response]
  ext i
  fin_cases i
  · rfl
  · change Real.exp (-2 * T) * x 1 + (∫ s in 0..T, (0 : ℝ)) = _
    simp

/-- The input proportional to the endpoint weight, with displacement a.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
def diagonalDecayOptimalInput (T a s : ℝ) : ℝ :=
  (a / diagonalDecayMass T) * diagonalDecayWeight T s

/-- The optimal control in the textbook normalization.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_optimal_input_formula (T a s : ℝ) (hT : 0 < T) :
    diagonalDecayOptimalInput T a s =
      (2 * a / (1 - Real.exp (-2 * T))) * Real.exp (-(T - s)) := by
  have h : 1 - Real.exp (-2 * T) ≠ 0 := by
    have := diagonalDecayMass_pos T hT
    unfold diagonalDecayMass at this
    exact ne_of_gt (by linarith)
  unfold diagonalDecayOptimalInput diagonalDecayMass diagonalDecayWeight
  field_simp

/-- The stated optimal input belongs to the square-integrable class.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_optimal_admissible (T a : ℝ) :
    scalarControlAdmissible T (diagonalDecayOptimalInput T a) :=
  (diagonalDecayWeight_admissible T).const_mul (a / diagonalDecayMass T)

/-- The optimal control supplies the prescribed first-coordinate displacement.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_optimal_displacement (T a : ℝ) (hT : 0 < T) :
    (∫ s in 0..T, diagonalDecayWeight T s * diagonalDecayOptimalInput T a s) = a := by
  have h (s : ℝ) : diagonalDecayWeight T s * diagonalDecayOptimalInput T a s =
      (a / diagonalDecayMass T) * diagonalDecayWeight T s ^ 2 := by
    unfold diagonalDecayOptimalInput
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_decayWeight_sq,
    div_mul_cancel₀ _ (diagonalDecayMass_pos T hT).ne']

/-- From every initial state the reachable set is the claimed translated horizontal line.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_reachable_line (T : ℝ) (x : Fin 2 → ℝ) (hT : 0 < T) :
    {y | ∃ u, scalarControlAdmissible T u ∧ diagonalDecayEndpoint T x u = y} =
      Set.range (fun a : ℝ => ![Real.exp (-T) * x 0 + a, Real.exp (-2 * T) * x 1]) := by
  ext y
  constructor
  · rintro ⟨u, _, rfl⟩
    exact ⟨_, (diagonal_decay_endpoint T x u).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨diagonalDecayOptimalInput T a, diagonal_decay_optimal_admissible T a, ?_⟩
    rw [diagonal_decay_endpoint, diagonal_decay_optimal_displacement T a hT]

/-- The stated control achieves exactly the quoted squared cost.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_optimal_cost (T a : ℝ) (hT : 0 < T) :
    (∫ s in 0..T, diagonalDecayOptimalInput T a s ^ 2) =
      2 * a ^ 2 / (1 - Real.exp (-2 * T)) := by
  simp_rw [diagonalDecayOptimalInput, mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_decayWeight_sq]
  have h : 1 - Real.exp (-2 * T) ≠ 0 := by
    have := diagonalDecayMass_pos T hT
    unfold diagonalDecayMass at this
    exact ne_of_gt (by linarith)
  unfold diagonalDecayMass
  field_simp

/-- The product of two square-integrable controls is interval integrable.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem scalarControl_intervalIntegrable_mul (T : ℝ) (hT : 0 ≤ T) {u v : ℝ → ℝ}
    (hu : scalarControlAdmissible T u) (hv : scalarControlAdmissible T v) :
    IntervalIntegrable (fun s => u s * v s) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (show MemLp u 2 (volume.restrict (Ioc 0 T)) from hu).integrable_mul hv

private theorem intervalIntegrable_control_sq (T : ℝ) (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : scalarControlAdmissible T u) : IntervalIntegrable (fun s => u s ^ 2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (show MemLp u 2 (volume.restrict (Ioc 0 T)) from hu).integrable_sq

/-- A change orthogonal to an admissible control can only increase its squared cost.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem scalarControl_cost_le_of_orthogonal_difference (T : ℝ) (hT : 0 ≤ T) {u v : ℝ → ℝ}
    (hu : scalarControlAdmissible T u) (hv : scalarControlAdmissible T v)
    (hur : (∫ s in 0..T, u s * (v s - u s)) = 0) :
    (∫ s in 0..T, u s ^ 2) ≤ ∫ s in 0..T, v s ^ 2 := by
  let r := fun s => v s - u s
  have hr : scalarControlAdmissible T r :=
    (show MemLp v 2 (volume.restrict (Ioc 0 T)) from hv).sub hu
  have hsquares (s : ℝ) : v s ^ 2 = u s ^ 2 + r s ^ 2 + 2 * (u s * r s) := by
    dsimp [r]
    ring
  have hu2 := intervalIntegrable_control_sq T hT hu
  have hr2 := intervalIntegrable_control_sq T hT hr
  have hur2 := (scalarControl_intervalIntegrable_mul T hT hu hr).const_mul 2
  simp_rw [hsquares]
  rw [intervalIntegral.integral_add (hu2.add hr2) hur2, intervalIntegral.integral_add hu2 hr2,
    intervalIntegral.integral_const_mul, hur, mul_zero, add_zero]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _)

/-- Every square-integrable control with displacement a has at least the stated optimal cost.
Math Workspace anchor: h-3e3f632a4ac4a57f -/
theorem diagonal_decay_optimal_min (T a : ℝ) (hT : 0 < T) (v : ℝ → ℝ)
    (hv : scalarControlAdmissible T v)
    (hreach : (∫ s in 0..T, diagonalDecayWeight T s * v s) = a) :
    (∫ s in 0..T, diagonalDecayOptimalInput T a s ^ 2) ≤ ∫ s in 0..T, v s ^ 2 := by
  let u := diagonalDecayOptimalInput T a
  let w := diagonalDecayWeight T
  let r := fun s => v s - u s
  have hu := diagonal_decay_optimal_admissible T a
  have hw := diagonalDecayWeight_admissible T
  have hwr : (∫ s in 0..T, w s * r s) = 0 := by
    have h (s : ℝ) : w s * r s = w s * v s - w s * u s := by dsimp [r]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub (scalarControl_intervalIntegrable_mul T hT.le hw hv)
      (scalarControl_intervalIntegrable_mul T hT.le hw hu), hreach,
      diagonal_decay_optimal_displacement T a hT, sub_self]
  have hur : (∫ s in 0..T, u s * r s) = 0 := by
    have h (s : ℝ) : u s * r s = (a / diagonalDecayMass T) * (w s * r s) := by
      unfold u diagonalDecayOptimalInput w
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, hwr, mul_zero]
  exact scalarControl_cost_le_of_orthogonal_difference T hT.le hu hv hur

end

end MathLibrary.MathematicalControl
