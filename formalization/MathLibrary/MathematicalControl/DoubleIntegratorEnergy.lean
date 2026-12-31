import MathLibrary.MathematicalControl.SingularReachabilityGramian

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- The generator sends the second state coordinate to the derivative of the first.
Math Workspace anchor: h-3924e274ad7ed7fd -/
def doubleIntegratorGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The double-integrator transition has upper-right entry equal to elapsed time.
Math Workspace anchor: h-3924e274ad7ed7fd -/
theorem doubleIntegrator_transition (t : ℝ) :
    exp (t • doubleIntegratorGenerator) = !![1, t; 0, 1] := by
  have h : t • doubleIntegratorGenerator =
      (2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • jordanControlGenerator := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [doubleIntegratorGenerator, jordanControlGenerator, Matrix.one_apply, mul_comm]
  have hscalar : exp ((2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.exp (2 * t) • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (algebraMap_exp_comm (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) (2 * t)).symm
  have hcomm : Commute ((2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • jordanControlGenerator) :=
    (Commute.one_left _).smul_left _
  rw [h, Matrix.exp_add_of_commute _ _ hcomm, hscalar, jordan_transition, smul_mul_assoc,
    one_mul, smul_smul, ← Real.exp_add]
  simp

/-- At elapsed time t, the scalar input contributes in direction (t, 1).
Math Workspace anchor: h-3924e274ad7ed7fd -/
theorem doubleIntegrator_input_response (t u : ℝ) :
    exp (t • doubleIntegratorGenerator) *ᵥ (jordanControlInput *ᵥ ![u]) = ![t * u, u] := by
  rw [doubleIntegrator_transition]
  ext i
  fin_cases i <;>
    norm_num [jordanControlInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]

/-- The double-integrator Gramian, integrated entry by entry.
Math Workspace anchor: h-3924e274ad7ed7fd -/
def doubleIntegratorGramian (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ t in 0..T,
    (exp (t • doubleIntegratorGenerator) * jordanControlInput * jordanControlInputᵀ *
      exp (t • doubleIntegratorGeneratorᵀ)) i j

/-- The exact Gramian evaluated by integrating the moments of the residual time.
Math Workspace anchor: h-3924e274ad7ed7fd -/
theorem doubleIntegrator_gramian (T : ℝ) :
    doubleIntegratorGramian T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := by
  have hG (t : ℝ) :
      exp (t • doubleIntegratorGenerator) * jordanControlInput * jordanControlInputᵀ *
        exp (t • doubleIntegratorGeneratorᵀ) = !![t ^ 2, t; t, 1] := by
    have hB : jordanControlInputᵀ = !![0, 1] := by
      ext i j
      fin_cases i
      fin_cases j <;> rfl
    have hΦ : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; t, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.transpose_smul, Matrix.exp_transpose, doubleIntegrator_transition, hB, hΦ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jordanControlInput, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, pow_two]
  ext i j
  fin_cases i <;> fin_cases j
  · change (∫ t in 0..T, _) = T ^ 3 / 3
    simp_rw [hG]
    change (∫ t in 0..T, t ^ 2) = _
    norm_num
  · change (∫ t in 0..T, _) = T ^ 2 / 2
    simp_rw [hG]
    change (∫ t in 0..T, t) = _
    simp
  · change (∫ t in 0..T, _) = T ^ 2 / 2
    simp_rw [hG]
    change (∫ t in 0..T, t) = _
    simp
  · change (∫ t in 0..T, _) = T
    simp_rw [hG]
    change (∫ t in 0..T, (1 : ℝ)) = _
    simp

/-- The determinant of the double-integrator Gramian is T to the fourth power divided by twelve.
Math Workspace anchor: h-3924e274ad7ed7fd -/
theorem doubleIntegrator_gramian_det (T : ℝ) : (doubleIntegratorGramian T).det = T ^ 4 / 12 := by
  rw [doubleIntegrator_gramian, Matrix.det_fin_two_of]
  ring

/-- The inverse Gramian has the four entries in the exercise's solution.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_gramian_inverse (T : ℝ) (hT : 0 < T) :
    (doubleIntegratorGramian T)⁻¹ = !![12 / T ^ 3, -6 / T ^ 2; -6 / T ^ 2, 4 / T] := by
  apply Matrix.inv_eq_right_inv
  rw [doubleIntegrator_gramian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
    field_simp [hT.ne'] <;> ring

/-- The endpoint from zero is the coordinatewise variation-of-constants integral.
Math Workspace anchor: h-3924e274ad7ed7fd -/
def doubleIntegratorEndpoint (T : ℝ) (u : ℝ → ℝ) : Fin 2 → ℝ :=
  fun i => ∫ s in 0..T,
    (exp ((T - s) • doubleIntegratorGenerator) *ᵥ (jordanControlInput *ᵥ ![u s])) i

/-- The first coordinate is the weighted moment and the second is the unweighted one.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_endpoint_moments (T : ℝ) (u : ℝ → ℝ) :
    doubleIntegratorEndpoint T u = ![∫ s in 0..T, (T - s) * u s, ∫ s in 0..T, u s] := by
  ext i
  simp only [doubleIntegratorEndpoint, doubleIntegrator_input_response]
  fin_cases i <;> rfl

private theorem integral_time_left (T : ℝ) :
    (∫ s in 0..T, T - s) = T ^ 2 / 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s) T, sub_self, sub_zero]
  simp

private theorem integral_time_left_sq (T : ℝ) :
    (∫ s in 0..T, (T - s) ^ 2) = T ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ 2) T, sub_self, sub_zero]
  norm_num

private theorem admissible_constant (T c : ℝ) : scalarControlAdmissible T (fun _ => c) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact memLp_const c

private theorem admissible_time_left (T : ℝ) : scalarControlAdmissible T (fun s => T - s) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hcont : Continuous (fun s : ℝ => T - s) := by fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable |T| ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith [hs.1, le_abs_self T]

private theorem intervalIntegrable_control (T : ℝ) (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : scalarControlAdmissible T u) : IntervalIntegrable u volume 0 T := by
  simpa using scalarControl_intervalIntegrable_mul T hT (admissible_constant T 1) hu

private theorem affine_control_moments (T c d : ℝ) :
    (∫ s in 0..T, (T - s) * (c * (T - s) + d)) = c * (T ^ 3 / 3) + d * (T ^ 2 / 2) ∧
    (∫ s in 0..T, c * (T - s) + d) = c * (T ^ 2 / 2) + d * T := by
  have h₁ : Continuous (fun s : ℝ => T - s) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => (T - s) ^ 2) := by fun_prop
  have hi₁ : IntervalIntegrable (fun s => T - s) volume 0 T := h₁.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s => (T - s) ^ 2) volume 0 T := h₂.intervalIntegrable _ _
  constructor
  · have h (s : ℝ) : (T - s) * (c * (T - s) + d) = c * (T - s) ^ 2 + d * (T - s) := by ring
    simp_rw [h]
    rw [intervalIntegral.integral_add (hi₂.const_mul c) (hi₁.const_mul d),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_time_left_sq, integral_time_left]
  · rw [intervalIntegral.integral_add (hi₁.const_mul c) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_time_left, intervalIntegral.integral_const]
    simp [mul_comm]

/-- The source optimal control for target (a, b).
Math Workspace anchor: h-3549c27717d5854b -/
def doubleIntegratorOptimalInput (T a b s : ℝ) : ℝ :=
  (12 * a / T ^ 3 - 6 * b / T ^ 2) * (T - s) + (4 * b / T - 6 * a / T ^ 2)

/-- The prescribed affine control is square integrable.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_optimal_admissible (T a b : ℝ) :
    scalarControlAdmissible T (doubleIntegratorOptimalInput T a b) :=
  ((show MemLp (fun s => T - s) 2 (volume.restrict (Ioc 0 T)) from admissible_time_left T).const_mul
    (12 * a / T ^ 3 - 6 * b / T ^ 2)).add (admissible_constant T (4 * b / T - 6 * a / T ^ 2))

/-- The prescribed input has exactly the two required moments at a positive horizon.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_optimal_moments (T a b : ℝ) (hT : 0 < T) :
    (∫ s in 0..T, (T - s) * doubleIntegratorOptimalInput T a b s) = a ∧
    (∫ s in 0..T, doubleIntegratorOptimalInput T a b s) = b := by
  unfold doubleIntegratorOptimalInput
  have h := affine_control_moments T (12 * a / T ^ 3 - 6 * b / T ^ 2) (4 * b / T - 6 * a / T ^ 2)
  constructor
  · rw [h.1]
    field_simp [hT.ne']
    ring
  · rw [h.2]
    field_simp [hT.ne']
    ring

/-- Every target is reached in positive time by an admissible scalar input.
Math Workspace anchor: h-3924e274ad7ed7fd -/
theorem doubleIntegrator_reaches_target (T a b : ℝ) (hT : 0 < T) :
    ∃ u, scalarControlAdmissible T u ∧ doubleIntegratorEndpoint T u = ![a, b] := by
  refine ⟨doubleIntegratorOptimalInput T a b, doubleIntegrator_optimal_admissible T a b, ?_⟩
  rw [doubleIntegrator_endpoint_moments, (doubleIntegrator_optimal_moments T a b hT).1,
    (doubleIntegrator_optimal_moments T a b hT).2]

/-- The squared cost of the affine input is the displayed quadratic form in the target.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_optimal_cost (T a b : ℝ) (hT : 0 < T) :
    (∫ s in 0..T, doubleIntegratorOptimalInput T a b s ^ 2) =
      12 * a ^ 2 / T ^ 3 - 12 * a * b / T ^ 2 + 4 * b ^ 2 / T := by
  let u := doubleIntegratorOptimalInput T a b
  let c := 12 * a / T ^ 3 - 6 * b / T ^ 2
  let d := 4 * b / T - 6 * a / T ^ 2
  have hu := doubleIntegrator_optimal_admissible T a b
  have hw := scalarControl_intervalIntegrable_mul T hT.le (admissible_time_left T) hu
  have hi := intervalIntegrable_control T hT.le hu
  have h (s : ℝ) : u s ^ 2 = c * ((T - s) * u s) + d * u s := by
    dsimp [u, c, d, doubleIntegratorOptimalInput]
    ring
  change (∫ s in 0..T, u s ^ 2) = _
  simp_rw [h]
  rw [intervalIntegral.integral_add (hw.const_mul c) (hi.const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    (doubleIntegrator_optimal_moments T a b hT).1, (doubleIntegrator_optimal_moments T a b hT).2]
  dsimp [c, d]
  ring

/-- Every admissible input reaching the target has at least the affine control's cost.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_optimal_min (T a b : ℝ) (hT : 0 < T) (v : ℝ → ℝ)
    (hv : scalarControlAdmissible T v) (hend : doubleIntegratorEndpoint T v = ![a, b]) :
    (∫ s in 0..T, doubleIntegratorOptimalInput T a b s ^ 2) ≤ ∫ s in 0..T, v s ^ 2 := by
  let u := doubleIntegratorOptimalInput T a b
  let c := 12 * a / T ^ 3 - 6 * b / T ^ 2
  let d := 4 * b / T - 6 * a / T ^ 2
  let r := fun s => v s - u s
  have hu := doubleIntegrator_optimal_admissible T a b
  have hr : scalarControlAdmissible T r :=
    (show MemLp v 2 (volume.restrict (Ioc 0 T)) from hv).sub hu
  rw [doubleIntegrator_endpoint_moments] at hend
  have hv₁ : (∫ s in 0..T, (T - s) * v s) = a := congrFun hend (0 : Fin 2)
  have hv₂ : (∫ s in 0..T, v s) = b := congrFun hend (1 : Fin 2)
  have hw := admissible_time_left T
  have hr₁ : (∫ s in 0..T, (T - s) * r s) = 0 := by
    have h (s : ℝ) : (T - s) * r s = (T - s) * v s - (T - s) * u s := by dsimp [r]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub (scalarControl_intervalIntegrable_mul T hT.le hw hv)
      (scalarControl_intervalIntegrable_mul T hT.le hw hu), hv₁,
      (doubleIntegrator_optimal_moments T a b hT).1, sub_self]
  have hr₂ : (∫ s in 0..T, r s) = 0 := by
    unfold r
    rw [intervalIntegral.integral_sub (intervalIntegrable_control T hT.le hv)
      (intervalIntegrable_control T hT.le hu), hv₂,
      (doubleIntegrator_optimal_moments T a b hT).2, sub_self]
  refine scalarControl_cost_le_of_orthogonal_difference T hT.le hu hv ?_
  change (∫ s in 0..T, u s * r s) = 0
  have h (s : ℝ) : u s * r s = c * ((T - s) * r s) + d * r s := by
    change (c * (T - s) + d) * r s = _
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add
      ((scalarControl_intervalIntegrable_mul T hT.le hw hr).const_mul c)
      ((intervalIntegrable_control T hT.le hr).const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hr₁, hr₂]
  ring

/-- For the unit first-coordinate target, the optimal input has zero time integral.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_unit_first_moments (T : ℝ) (hT : 0 < T) :
    (∫ s in 0..T, doubleIntegratorOptimalInput T 1 0 s) = 0 ∧
    (∫ s in 0..T, (T - s) * doubleIntegratorOptimalInput T 1 0 s) = 1 :=
  (doubleIntegrator_optimal_moments T 1 0 hT).symm

/-- The optimal input for the unit first-coordinate target in its simplified form.
Math Workspace anchor: h-3549c27717d5854b -/
theorem doubleIntegrator_unit_first_input (T s : ℝ) (hT : 0 < T) :
    doubleIntegratorOptimalInput T 1 0 s = 6 / T ^ 2 - 12 * s / T ^ 3 := by
  unfold doubleIntegratorOptimalInput
  field_simp [hT.ne']
  ring

/-- The minimum cost for reaching one unit in the first coordinate is 12 divided by T cubed.
Math Workspace anchor: h-3924e274ad7ed7fd -/
theorem doubleIntegrator_unit_first_cost (T : ℝ) (hT : 0 < T) :
    (∫ s in 0..T, doubleIntegratorOptimalInput T 1 0 s ^ 2) = 12 / T ^ 3 := by
  simpa using doubleIntegrator_optimal_cost T 1 0 hT

end

end MathLibrary.MathematicalControl
