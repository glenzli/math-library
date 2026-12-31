import MathLibrary.MathematicalControl.DiscreteReachabilityExercises
import MathLibrary.MathematicalControl.FiniteObservability

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

/-- The output row that reads the first coordinate of a two-state model.
Math Workspace anchor: h-2d52aac90f0ced47 -/
def firstCoordinateOutput : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

private theorem firstCoordinateOutput_mulVec (x : Fin 2 → ℝ) :
    firstCoordinateOutput *ᵥ x = ![x 0] := by
  ext i
  fin_cases i
  norm_num [firstCoordinateOutput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem outputAt_eq_of_record_eq {n p m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {x y : Fin n → ℝ} (h : observationRecord A C x m = observationRecord A C y m) (k : Fin m) :
    outputAt A C x k = outputAt A C y k := by
  funext i
  exact congrFun h (k, i)

/-- Measuring only the first state coordinate leaves a hidden state at zero or one reading.
Math Workspace anchor: h-2d52aac90f0ced47 -/
theorem firstCoordinate_not_observable_lt_two (A : Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ}
    (hm : m < 2) : ¬ observableWithin A firstCoordinateOutput m := by
  have hx : ![0, 1] ∈ observationKernel A firstCoordinateOutput 1 := by
    rw [mem_observationKernel_iff]
    intro k
    fin_cases k
    ext i
    fin_cases i
    norm_num [outputAt_eq_power, firstCoordinateOutput_mulVec]
  have hm' : m ≤ 1 := by omega
  have hmem := observationKernel_antitone A firstCoordinateOutput hm' hx
  intro h
  rw [(observableWithin_iff_kernel_bot A firstCoordinateOutput m).mp h, Submodule.mem_bot] at hmem
  have hsecond := congrFun hmem (1 : Fin 2)
  norm_num at hsecond

/-- The upper-triangular example observes the first coordinate and then the coordinate sum.
Math Workspace anchor: h-2d52aac90f0ced47 -/
theorem upperTriangular_observationMatrix_two (i j : Fin 2) :
    observationMatrix upperTriangularStateMatrix firstCoordinateOutput 2 (i, 0) j =
      !![1, 0; 1, 1] i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [observationMatrix, upperTriangularStateMatrix, firstCoordinateOutput, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The first two outputs in the upper-triangular example.
Math Workspace anchor: h-2d52aac90f0ced47 -/
theorem upperTriangular_first_readings (x : Fin 2 → ℝ) :
    outputAt upperTriangularStateMatrix firstCoordinateOutput x 0 = ![x 0] ∧
    outputAt upperTriangularStateMatrix firstCoordinateOutput x 1 = ![x 0 + x 1] := by
  constructor
  · simp [outputAt_eq_power, firstCoordinateOutput_mulVec]
  · simp only [outputAt_eq_power, pow_one, firstCoordinateOutput_mulVec]
    ext i
    fin_cases i
    norm_num [upperTriangularStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The readings r and s have exactly the initial state (r, s - r).
Math Workspace anchor: h-2d52aac90f0ced47 -/
theorem upperTriangular_initial_of_readings (x : Fin 2 → ℝ) (r s : ℝ) :
    (outputAt upperTriangularStateMatrix firstCoordinateOutput x 0 = ![r] ∧
      outputAt upperTriangularStateMatrix firstCoordinateOutput x 1 = ![s]) ↔
      x = ![r, s - r] := by
  rw [(upperTriangular_first_readings x).1, (upperTriangular_first_readings x).2]
  constructor
  · rintro ⟨h₀, h₁⟩
    have ha : x 0 = r := congrFun h₀ 0
    have hab : x 0 + x 1 = s := congrFun h₁ 0
    ext i
    fin_cases i
    · exact ha
    · change x 1 = s - r
      linarith
  · rintro rfl
    simp

/-- Two readings are necessary and sufficient in the upper-triangular example.
Math Workspace anchor: h-2d52aac90f0ced47 -/
theorem upperTriangular_minimum_readings :
    observableWithin upperTriangularStateMatrix firstCoordinateOutput 2 ∧
      ∀ m < 2, ¬ observableWithin upperTriangularStateMatrix firstCoordinateOutput m := by
  refine ⟨?_, fun _ hm => firstCoordinate_not_observable_lt_two upperTriangularStateMatrix hm⟩
  intro x y h
  have h₀ := outputAt_eq_of_record_eq h 0
  have h₁ := outputAt_eq_of_record_eq h 1
  change outputAt _ _ x 0 = outputAt _ _ y 0 at h₀
  change outputAt _ _ x 1 = outputAt _ _ y 1 at h₁
  rw [(upperTriangular_first_readings x).1, (upperTriangular_first_readings y).1] at h₀
  rw [(upperTriangular_first_readings x).2, (upperTriangular_first_readings y).2] at h₁
  have hx : x 0 = y 0 := congrFun h₀ 0
  have hsum : x 0 + x 1 = y 0 + y 1 := congrFun h₁ 0
  ext i
  fin_cases i
  · exact hx
  · change x 1 = y 1
    linarith

/-- In the lower-triangular example, every observation row is the first-coordinate row.
Math Workspace anchor: h-76c11bb69678349d -/
theorem lowerTriangular_observation_row (k : ℕ) :
    firstCoordinateOutput * twoInputStateMatrix ^ k = firstCoordinateOutput := by
  have hCA : firstCoordinateOutput * twoInputStateMatrix = firstCoordinateOutput := by
    ext i j
    fin_cases i
    fin_cases j <;>
      norm_num [firstCoordinateOutput, twoInputStateMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hCA]

/-- Every output of the lower-triangular example is the first initial coordinate.
Math Workspace anchor: h-76c11bb69678349d -/
theorem lowerTriangular_output (x : Fin 2 → ℝ) (k : ℕ) :
    outputAt twoInputStateMatrix firstCoordinateOutput x k = ![x 0] := by
  rw [outputAt_eq_power, Matrix.mulVec_mulVec, lowerTriangular_observation_row,
    firstCoordinateOutput_mulVec]

/-- At every positive horizon, the kernel consists of states with first coordinate zero.
Math Workspace anchor: h-76c11bb69678349d -/
theorem lowerTriangular_kernel_positive (m : ℕ) (x : Fin 2 → ℝ) :
    x ∈ observationKernel twoInputStateMatrix firstCoordinateOutput (m + 1) ↔ x 0 = 0 := by
  rw [mem_observationKernel_iff]
  constructor
  · intro h
    simpa [lowerTriangular_output] using congrFun (h 0) (0 : Fin 1)
  · intro h k
    rw [lowerTriangular_output, h]
    ext i
    fin_cases i
    rfl

/-- The two specified initial states give output 2 at every time.
Math Workspace anchor: h-76c11bb69678349d -/
theorem lowerTriangular_same_outputs :
    (![2, 1] : Fin 2 → ℝ) ≠ ![2, 3] ∧
      ∀ k, outputAt twoInputStateMatrix firstCoordinateOutput ![2, 1] k = ![2] ∧
        outputAt twoInputStateMatrix firstCoordinateOutput ![2, 3] k = ![2] := by
  refine ⟨?_, fun k => ?_⟩
  · intro h
    have hsecond := congrFun h (1 : Fin 2)
    norm_num at hsecond
  · simp [lowerTriangular_output]

/-- The lower-triangular example admits no finite number of identifying readings.
Math Workspace anchor: h-76c11bb69678349d -/
theorem lowerTriangular_not_observable : ¬ observable twoInputStateMatrix firstCoordinateOutput := by
  rintro ⟨m, hm⟩
  apply lowerTriangular_same_outputs.1
  apply hm
  funext row
  have h := lowerTriangular_same_outputs.2 row.1
  exact congrFun (h.1.trans h.2.symm) row.2

/-- The state difference in the indistinguishable pair is always (0, 2).
Math Workspace anchor: h-76c11bb69678349d -/
theorem lowerTriangular_state_difference (k : ℕ) :
    twoInputStateMatrix ^ k *ᵥ ![2, 3] - twoInputStateMatrix ^ k *ᵥ ![2, 1] = ![0, 2] := by
  have hinit : (![2, 3] : Fin 2 → ℝ) - ![2, 1] = ![0, 2] := by
    ext i
    fin_cases i <;> norm_num
  rw [← Matrix.mulVec_sub, hinit]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;>
      norm_num [twoInputStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The state matrix for the exercise on which triples of readings can occur.
Math Workspace anchor: h-50b9d311493f3a99 -/
def companionObservationStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, 3]

/-- The three rows of the observation matrix are (1, 0), (0, 1), and (-2, 3).
Math Workspace anchor: h-50b9d311493f3a99 -/
theorem companion_observationMatrix_three (i : Fin 3) (j : Fin 2) :
    observationMatrix companionObservationStateMatrix firstCoordinateOutput 3 (i, 0) j =
      !![1, 0; 0, 1; -2, 3] i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [observationMatrix, companionObservationStateMatrix, firstCoordinateOutput,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- The first three readings of the companion-matrix system.
Math Workspace anchor: h-50b9d311493f3a99 -/
theorem companion_readings (x : Fin 2 → ℝ) :
    outputAt companionObservationStateMatrix firstCoordinateOutput x 0 = ![x 0] ∧
    outputAt companionObservationStateMatrix firstCoordinateOutput x 1 = ![x 1] ∧
    outputAt companionObservationStateMatrix firstCoordinateOutput x 2 = ![-2 * x 0 + 3 * x 1] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [outputAt_eq_power, Matrix.mulVec_mulVec]
    ext i
    fin_cases i
    norm_num [companionObservationStateMatrix, firstCoordinateOutput, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- The companion-matrix system first identifies the initial state after two readings.
Math Workspace anchor: h-50b9d311493f3a99 -/
theorem companion_minimum_readings :
    observableWithin companionObservationStateMatrix firstCoordinateOutput 2 ∧
      ∀ m < 2, ¬ observableWithin companionObservationStateMatrix firstCoordinateOutput m := by
  refine ⟨?_, fun _ hm => firstCoordinate_not_observable_lt_two companionObservationStateMatrix hm⟩
  intro x y h
  have h₀ := outputAt_eq_of_record_eq h 0
  have h₁ := outputAt_eq_of_record_eq h 1
  change outputAt _ _ x 0 = outputAt _ _ y 0 at h₀
  change outputAt _ _ x 1 = outputAt _ _ y 1 at h₁
  rw [(companion_readings x).1, (companion_readings y).1] at h₀
  rw [(companion_readings x).2.1, (companion_readings y).2.1] at h₁
  ext i
  fin_cases i
  · exact congrFun h₀ 0
  · exact congrFun h₁ 0

/-- A triple of readings is realized precisely under the stated constraint and initial state.
Math Workspace anchor: h-50b9d311493f3a99 -/
theorem companion_three_readings_iff (x : Fin 2 → ℝ) (r s t : ℝ) :
    observationRecord companionObservationStateMatrix firstCoordinateOutput x 3 =
        (fun row => ![r, s, t] row.1) ↔
      t = -2 * r + 3 * s ∧ x = ![r, s] := by
  constructor
  · intro h
    have h₀ := congrFun h (0, 0)
    have h₁ := congrFun h (1, 0)
    have h₂ := congrFun h (2, 0)
    change outputAt _ _ x 0 0 = r at h₀
    change outputAt _ _ x 1 0 = s at h₁
    change outputAt _ _ x 2 0 = t at h₂
    rw [(companion_readings x).1] at h₀
    rw [(companion_readings x).2.1] at h₁
    rw [(companion_readings x).2.2] at h₂
    have hx₀ : x 0 = r := h₀
    have hx₁ : x 1 = s := h₁
    have hx₂ : -2 * x 0 + 3 * x 1 = t := h₂
    refine ⟨by rw [← hx₀, ← hx₁, hx₂], ?_⟩
    ext i
    fin_cases i
    · exact hx₀
    · exact hx₁
  · rintro ⟨ht, rfl⟩
    funext row
    obtain ⟨k, i⟩ := row
    fin_cases i
    fin_cases k
    · exact congrFun (companion_readings ![r, s]).1 0
    · exact congrFun (companion_readings ![r, s]).2.1 0
    · exact (congrFun (companion_readings ![r, s]).2.2 0).trans ht.symm

end

end MathLibrary.MathematicalControl
