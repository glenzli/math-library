import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Finite-horizon quadratic control

Finite input lists determine the original trajectory cost. Completing the square at each
Riccati step yields both the attained Bellman minimum and the exact trajectory excess.
-/

namespace MathLibrary.MathematicalControl

open Matrix
open scoped BigOperators Matrix

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- Evaluate a real matrix quadratic form.
Math Workspace anchor: h-a6706175a215a2b7. -/
def controlQuadratic {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- The input weight in the one-step Bellman minimization.
Math Workspace anchor: h-43559b775aa0356a. -/
def riccatiInputWeight (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := R + Bᵀ * P * B

/-- The feedback matrix obtained by inverting the input weight.
Math Workspace anchor: h-43559b775aa0356a. -/
def riccatiFeedback (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := (riccatiInputWeight B R P)⁻¹ * (Bᵀ * P * A)

/-- One backwards Riccati step from the next value matrix.
Math Workspace anchor: h-43559b775aa0356a. -/
def riccatiStep (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + Aᵀ * P * A - (riccatiFeedback A B R P)ᵀ * riccatiInputWeight B R P * riccatiFeedback A B R P

variable {A B}
variable {Q P : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

/-- Positive input weights make the Riccati input matrix positive definite.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccatiInputWeight_posDef (B : Matrix (Fin n) (Fin m) ℝ) (hR : R.PosDef) (hP : P.PosSemidef) :
    (riccatiInputWeight B R P).PosDef := by
  simpa only [riccatiInputWeight, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.add_posSemidef (hP.conjTranspose_mul_mul_same B)

/-- The feedback solves the input-weight linear system.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccatiFeedback_equation (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hR : R.PosDef) (hP : P.PosSemidef) :
    riccatiInputWeight B R P * riccatiFeedback A B R P = Bᵀ * P * A := by
  have hdet : IsUnit (riccatiInputWeight B R P).det :=
    isUnit_iff_ne_zero.mpr (riccatiInputWeight_posDef B hR hP).det_pos.ne'
  rw [riccatiFeedback, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private theorem riccatiStep_closedLoop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hR : R.PosDef) (hP : P.PosSemidef) :
    riccatiStep A B Q R P =
      Q + (riccatiFeedback A B R P)ᵀ * R * riccatiFeedback A B R P +
        (A - B * riccatiFeedback A B R P)ᵀ * P * (A - B * riccatiFeedback A B R P) := by
  let S := riccatiInputWeight B R P
  let K := riccatiFeedback A B R P
  have hK : S * K = Bᵀ * P * A := riccatiFeedback_equation A B hR hP
  have hs : Sᵀ = S := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (riccatiInputWeight_posDef B hR hP).1
  have hp : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have htK : Kᵀ * S = Aᵀ * P * B := by
    have heq := congrArg Matrix.transpose hK
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, hp] at heq
    simpa only [Matrix.mul_assoc] using heq
  have hclosed : Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) =
      Q + Aᵀ * P * A - Kᵀ * (Bᵀ * P * A) - (Aᵀ * P * B) * K + Kᵀ * S * K := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul]
    unfold S riccatiInputWeight
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  change Q + Aᵀ * P * A - Kᵀ * S * K = _
  rw [hclosed, ← hK, ← htK]
  simp only [Matrix.mul_assoc]
  abel

/-- The Riccati step preserves nonnegative value matrices.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccatiStep_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) : (riccatiStep A B Q R P).PosSemidef := by
  rw [riccatiStep_closedLoop A B hR hP]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hQ.add (hR.posSemidef.conjTranspose_mul_mul_same (riccatiFeedback A B R P))).add
      (hP.conjTranspose_mul_mul_same (A - B * riccatiFeedback A B R P))

private theorem controlQuadratic_add_matrix {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    controlQuadratic (M + N) x = controlQuadratic M x + controlQuadratic N x := by
  rw [controlQuadratic, Matrix.add_mulVec, dotProduct_add]
  rfl

private theorem controlQuadratic_sub_matrix {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    controlQuadratic (M - N) x = controlQuadratic M x - controlQuadratic N x := by
  rw [controlQuadratic, Matrix.sub_mulVec, dotProduct_sub]
  rfl

private theorem controlQuadratic_conjugation {d e : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin e) ℝ) (x : Fin e → ℝ) :
    controlQuadratic (Mᵀ * P * M) x = controlQuadratic P (M *ᵥ x) := by
  rw [controlQuadratic, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

private theorem controlQuadratic_add_vector {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : Pᵀ = P) (u v : Fin d → ℝ) :
    controlQuadratic P (u + v) =
      controlQuadratic P u + controlQuadratic P v + 2 * (u ⬝ᵥ (P *ᵥ v)) := by
  have hsym : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← hP, Matrix.vecMul_transpose, hP, dotProduct_comm]
  simp only [controlQuadratic, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]
  ring

/-- The Riccati identity completes the square in the original one-step cost.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccati_completion (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hR : R.PosDef) (hP : P.PosSemidef) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    controlQuadratic Q x + controlQuadratic R u + controlQuadratic P (A *ᵥ x + B *ᵥ u) =
      controlQuadratic (riccatiStep A B Q R P) x +
        controlQuadratic (riccatiInputWeight B R P) (u + riccatiFeedback A B R P *ᵥ x) := by
  let S := riccatiInputWeight B R P
  let K := riccatiFeedback A B R P
  have hK : S * K = Bᵀ * P * A := riccatiFeedback_equation A B hR hP
  have hs : Sᵀ = S := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (riccatiInputWeight_posDef B hR hP).1
  have hp : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have hcross : u ⬝ᵥ (S *ᵥ (K *ᵥ x)) = (B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
    rw [Matrix.mulVec_mulVec, hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hS : controlQuadratic S u = controlQuadratic R u + controlQuadratic P (B *ᵥ u) := by
    rw [show S = R + Bᵀ * P * B from rfl, controlQuadratic_add_matrix, controlQuadratic_conjugation]
  change _ = controlQuadratic (Q + Aᵀ * P * A - Kᵀ * S * K) x + controlQuadratic S (u + K *ᵥ x)
  rw [add_comm (A *ᵥ x) (B *ᵥ u), controlQuadratic_add_vector P hp,
    controlQuadratic_add_vector S hs, hS, hcross, controlQuadratic_sub_matrix,
    controlQuadratic_add_matrix, controlQuadratic_conjugation, controlQuadratic_conjugation]
  ring

section Horizon

variable (A B) (stateWeight : ℕ → Matrix (Fin n) (Fin n) ℝ)
  (inputWeight : ℕ → Matrix (Fin m) (Fin m) ℝ) (terminal : Matrix (Fin n) (Fin n) ℝ)

/-- The cost of a finite sequence of inputs starting at round k.
Math Workspace anchor: h-a6706175a215a2b7. -/
def finiteQuadraticCost : List (Fin m → ℝ) → ℕ → (Fin n → ℝ) → ℝ
  | [], _, x => controlQuadratic terminal x
  | u :: inputs, k, x => controlQuadratic (stateWeight k) x + controlQuadratic (inputWeight k) u +
      finiteQuadraticCost inputs (k + 1) (A *ᵥ x + B *ᵥ u)

/-- The backwards Riccati value matrix for the specified number of remaining rounds.
Math Workspace anchor: h-43559b775aa0356a. -/
def riccatiValueMatrix : ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => terminal
  | N + 1, k => riccatiStep A B (stateWeight k) (inputWeight k) (riccatiValueMatrix N (k + 1))

/-- The sequence obtained by applying the backwards-computed feedback at each state.
Math Workspace anchor: h-43559b775aa0356a. -/
def riccatiOptimalSequence : ℕ → ℕ → (Fin n → ℝ) → List (Fin m → ℝ)
  | 0, _, _ => []
  | N + 1, k, x =>
      let Pnext := riccatiValueMatrix A B stateWeight inputWeight terminal N (k + 1)
      let u := -(riccatiFeedback A B (inputWeight k) Pnext *ᵥ x)
      u :: riccatiOptimalSequence N (k + 1) (A *ᵥ x + B *ᵥ u)

/-- The sum of the feedback deviations along the trajectory generated by the supplied inputs.
Math Workspace anchor: h-43559b775aa0356a. -/
def riccatiExcessCost : List (Fin m → ℝ) → ℕ → (Fin n → ℝ) → ℝ
  | [], _, _ => 0
  | u :: inputs, k, x =>
      let Pnext := riccatiValueMatrix A B stateWeight inputWeight terminal inputs.length (k + 1)
      controlQuadratic (riccatiInputWeight B (inputWeight k) Pnext)
        (u + riccatiFeedback A B (inputWeight k) Pnext *ᵥ x) +
      riccatiExcessCost inputs (k + 1) (A *ᵥ x + B *ᵥ u)

/-- The feedback produces exactly the specified number of controls.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccatiOptimalSequence_length (N k : ℕ) (x : Fin n → ℝ) :
    (riccatiOptimalSequence A B stateWeight inputWeight terminal N k x).length = N := by
  induction N generalizing k x with
  | zero => rfl
  | succ N ih => simp [riccatiOptimalSequence, ih]

private abbrev PositiveInputWeights (k N : ℕ) := ∀ j, k ≤ j → j < k + N → (inputWeight j).PosDef

private abbrev NonnegativeStateWeights (k N : ℕ) := ∀ j, k ≤ j → j < k + N → (stateWeight j).PosSemidef

/-- Each Riccati value matrix is positive semidefinite on the finite horizon.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccatiValueMatrix_posSemidef (N k : ℕ) (hf : terminal.PosSemidef)
    (hQ : NonnegativeStateWeights stateWeight k N) (hR : PositiveInputWeights inputWeight k N) :
    (riccatiValueMatrix A B stateWeight inputWeight terminal N k).PosSemidef := by
  induction N generalizing k with
  | zero => exact hf
  | succ N ih =>
    exact riccatiStep_posSemidef A B (hQ k le_rfl (by omega)) (hR k le_rfl (by omega))
      (ih (k + 1) (fun j hj hj' => hQ j (by omega) (by omega))
        (fun j hj hj' => hR j (by omega) (by omega)))

/-- Every backward step has a positive definite input weight.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem riccatiValueInputWeight_posDef (N k : ℕ) (hf : terminal.PosSemidef)
    (hQ : NonnegativeStateWeights stateWeight k (N + 1))
    (hR : PositiveInputWeights inputWeight k (N + 1)) :
    (riccatiInputWeight B (inputWeight k)
      (riccatiValueMatrix A B stateWeight inputWeight terminal N (k + 1))).PosDef := by
  exact riccatiInputWeight_posDef B (hR k le_rfl (by omega))
    (riccatiValueMatrix_posSemidef A B stateWeight inputWeight terminal N (k + 1) hf
      (fun j hj hj' => hQ j (by omega) (by omega)) (fun j hj hj' => hR j (by omega) (by omega)))

/-- Summing the one-step identities leaves the exact trajectory excess formula.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem finiteQuadraticCost_eq_value_add_excess (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef) (hQ : NonnegativeStateWeights stateWeight k inputs.length)
    (hR : PositiveInputWeights inputWeight k inputs.length) :
    finiteQuadraticCost A B stateWeight inputWeight terminal inputs k x =
      controlQuadratic (riccatiValueMatrix A B stateWeight inputWeight terminal inputs.length k) x +
      riccatiExcessCost A B stateWeight inputWeight terminal inputs k x := by
  induction inputs generalizing k x with
  | nil => simp [finiteQuadraticCost, riccatiValueMatrix, riccatiExcessCost]
  | cons u inputs ih =>
    let Pnext := riccatiValueMatrix A B stateWeight inputWeight terminal inputs.length (k + 1)
    let y := A *ᵥ x + B *ᵥ u
    have hQ' : NonnegativeStateWeights stateWeight (k + 1) inputs.length := fun j hj hj' =>
      hQ j (by omega) (by simp only [List.length_cons]; omega)
    have hR' : PositiveInputWeights inputWeight (k + 1) inputs.length := fun j hj hj' =>
      hR j (by omega) (by simp only [List.length_cons]; omega)
    have hP : Pnext.PosSemidef := riccatiValueMatrix_posSemidef A B stateWeight inputWeight terminal
      inputs.length (k + 1) hf hQ' hR'
    have hs := riccati_completion (Q := stateWeight k) A B
      (hR k le_rfl (by simp only [List.length_cons]; omega)) hP x u
    change controlQuadratic (stateWeight k) x + controlQuadratic (inputWeight k) u +
      finiteQuadraticCost A B stateWeight inputWeight terminal inputs (k + 1) y =
      controlQuadratic (riccatiStep A B (stateWeight k) (inputWeight k) Pnext) x +
        (controlQuadratic (riccatiInputWeight B (inputWeight k) Pnext)
          (u + riccatiFeedback A B (inputWeight k) Pnext *ᵥ x) +
          riccatiExcessCost A B stateWeight inputWeight terminal inputs (k + 1) y)
    rw [ih (k + 1) y hQ' hR']
    linarith

private theorem riccatiExcessCost_nonneg (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef) (hQ : NonnegativeStateWeights stateWeight k inputs.length)
    (hR : PositiveInputWeights inputWeight k inputs.length) :
    0 ≤ riccatiExcessCost A B stateWeight inputWeight terminal inputs k x := by
  induction inputs generalizing k x with
  | nil => exact le_rfl
  | cons u inputs ih =>
    let Pnext := riccatiValueMatrix A B stateWeight inputWeight terminal inputs.length (k + 1)
    have hQ' : NonnegativeStateWeights stateWeight (k + 1) inputs.length := fun j hj hj' =>
      hQ j (by omega) (by simp only [List.length_cons]; omega)
    have hR' : PositiveInputWeights inputWeight (k + 1) inputs.length := fun j hj hj' =>
      hR j (by omega) (by simp only [List.length_cons]; omega)
    have hP : Pnext.PosSemidef := riccatiValueMatrix_posSemidef A B stateWeight inputWeight terminal
      inputs.length (k + 1) hf hQ' hR'
    have hS := riccatiInputWeight_posDef B (hR k le_rfl (by simp only [List.length_cons]; omega)) hP
    have hhead := hS.posSemidef.dotProduct_mulVec_nonneg
      (u + riccatiFeedback A B (inputWeight k) Pnext *ᵥ x)
    exact add_nonneg (by simpa only [controlQuadratic, star_trivial] using hhead)
      (ih (k + 1) (A *ᵥ x + B *ᵥ u) hQ' hR')

private theorem riccatiExcessCost_zero_iff (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ)
    (hf : terminal.PosSemidef) (hQ : NonnegativeStateWeights stateWeight k inputs.length)
    (hR : PositiveInputWeights inputWeight k inputs.length) :
    riccatiExcessCost A B stateWeight inputWeight terminal inputs k x = 0 ↔
      inputs = riccatiOptimalSequence A B stateWeight inputWeight terminal inputs.length k x := by
  induction inputs generalizing k x with
  | nil => simp [riccatiExcessCost, riccatiOptimalSequence]
  | cons u inputs ih =>
    let Pnext := riccatiValueMatrix A B stateWeight inputWeight terminal inputs.length (k + 1)
    let S := riccatiInputWeight B (inputWeight k) Pnext
    let Kx := riccatiFeedback A B (inputWeight k) Pnext *ᵥ x
    let next (v : Fin m → ℝ) := A *ᵥ x + B *ᵥ v
    have hQ' : NonnegativeStateWeights stateWeight (k + 1) inputs.length := fun j hj hj' =>
      hQ j (by omega) (by simp only [List.length_cons]; omega)
    have hR' : PositiveInputWeights inputWeight (k + 1) inputs.length := fun j hj hj' =>
      hR j (by omega) (by simp only [List.length_cons]; omega)
    have hP : Pnext.PosSemidef := riccatiValueMatrix_posSemidef A B stateWeight inputWeight terminal
      inputs.length (k + 1) hf hQ' hR'
    have hS : S.PosDef := riccatiInputWeight_posDef B (hR k le_rfl (by simp only [List.length_cons]; omega)) hP
    have hhead : 0 ≤ controlQuadratic S (u + Kx) := by
      simpa only [controlQuadratic, star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (u + Kx)
    have htail := riccatiExcessCost_nonneg A B stateWeight inputWeight terminal inputs (k + 1) (next u) hf hQ' hR'
    let tailOptimal (v : Fin m → ℝ) :=
      riccatiOptimalSequence A B stateWeight inputWeight terminal inputs.length (k + 1) (next v)
    change controlQuadratic S (u + Kx) + riccatiExcessCost A B stateWeight inputWeight terminal inputs (k + 1) (next u) = 0 ↔
      u :: inputs = (-Kx) :: tailOptimal (-Kx)
    rw [List.cons.injEq]
    constructor
    · intro hz
      have hhead₀ : controlQuadratic S (u + Kx) = 0 := by linarith
      have hw : u + Kx = 0 := by
        by_contra hne
        have hp : 0 < controlQuadratic S (u + Kx) := by
          simpa only [controlQuadratic, star_trivial] using hS.dotProduct_mulVec_pos hne
        exact hp.ne' hhead₀
      have hu : u = -Kx := eq_neg_of_add_eq_zero_left hw
      have htail₀ : riccatiExcessCost A B stateWeight inputWeight terminal inputs (k + 1) (next u) = 0 := by linarith
      have he : inputs = tailOptimal u := (ih (k + 1) (next u) hQ' hR').mp htail₀
      exact ⟨hu, he.trans (congrArg tailOptimal hu)⟩
    · rintro ⟨hu, htailEq⟩
      have he : inputs = tailOptimal u := htailEq.trans (congrArg tailOptimal hu.symm)
      have htail₀ := (ih (k + 1) (next u) hQ' hR').mpr he
      rw [htail₀, hu]
      simp [controlQuadratic]

/-- The value is the attained minimum, with equality precisely for the feedback sequence.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem finiteQuadraticCost_optimal (N k : ℕ) (x : Fin n → ℝ) (hf : terminal.PosSemidef)
    (hQ : NonnegativeStateWeights stateWeight k N) (hR : PositiveInputWeights inputWeight k N)
    (inputs : List (Fin m → ℝ)) (hl : inputs.length = N) :
    controlQuadratic (riccatiValueMatrix A B stateWeight inputWeight terminal N k) x ≤
      finiteQuadraticCost A B stateWeight inputWeight terminal inputs k x ∧
      (finiteQuadraticCost A B stateWeight inputWeight terminal inputs k x =
        controlQuadratic (riccatiValueMatrix A B stateWeight inputWeight terminal N k) x ↔
        inputs = riccatiOptimalSequence A B stateWeight inputWeight terminal N k x) := by
  have hQ' : NonnegativeStateWeights stateWeight k inputs.length := hl ▸ hQ
  have hR' : PositiveInputWeights inputWeight k inputs.length := hl ▸ hR
  have he := finiteQuadraticCost_eq_value_add_excess A B stateWeight inputWeight terminal inputs k x hf hQ' hR'
  rw [hl] at he
  have hnonneg := riccatiExcessCost_nonneg A B stateWeight inputWeight terminal inputs k x hf hQ' hR'
  have hzero := riccatiExcessCost_zero_iff A B stateWeight inputWeight terminal inputs k x hf hQ' hR'
  rw [hl] at hzero
  rw [he]
  refine ⟨le_add_of_nonneg_right hnonneg, ?_⟩
  simpa only [add_eq_left] using hzero

/-- The minimum over all sequences of the prescribed length is exactly the Riccati value form.
Math Workspace anchor: h-43559b775aa0356a. -/
theorem finiteQuadraticCost_isLeast (N k : ℕ) (x : Fin n → ℝ) (hf : terminal.PosSemidef)
    (hQ : NonnegativeStateWeights stateWeight k N) (hR : PositiveInputWeights inputWeight k N) :
    IsLeast ((fun inputs => finiteQuadraticCost A B stateWeight inputWeight terminal inputs k x) ''
      {inputs | inputs.length = N})
      (controlQuadratic (riccatiValueMatrix A B stateWeight inputWeight terminal N k) x) := by
  let optimal := riccatiOptimalSequence A B stateWeight inputWeight terminal N k x
  have hl : optimal.length = N := riccatiOptimalSequence_length A B stateWeight inputWeight terminal N k x
  refine ⟨⟨optimal, hl, (finiteQuadraticCost_optimal A B stateWeight inputWeight terminal N k x hf hQ hR optimal hl).2.mpr rfl⟩, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  exact (finiteQuadraticCost_optimal A B stateWeight inputWeight terminal N k x hf hQ hR u hu).1

/-- The Bellman relation adds the current state cost to an attained one-input minimum.
Math Workspace anchor: h-c63dbe3b79d5675c. -/
theorem finiteQuadraticCost_bellman (N k : ℕ) (x : Fin n → ℝ) (hf : terminal.PosSemidef)
    (hQ : NonnegativeStateWeights stateWeight k (N + 1))
    (hR : PositiveInputWeights inputWeight k (N + 1)) :
    IsLeast (Set.range fun u => controlQuadratic (inputWeight k) u +
      controlQuadratic (riccatiValueMatrix A B stateWeight inputWeight terminal N (k + 1))
        (A *ᵥ x + B *ᵥ u))
      (controlQuadratic (riccatiValueMatrix A B stateWeight inputWeight terminal (N + 1) k) x -
        controlQuadratic (stateWeight k) x) := by
  let Pnext := riccatiValueMatrix A B stateWeight inputWeight terminal N (k + 1)
  let Pcurrent := riccatiValueMatrix A B stateWeight inputWeight terminal (N + 1) k
  let S := riccatiInputWeight B (inputWeight k) Pnext
  let Kx := riccatiFeedback A B (inputWeight k) Pnext *ᵥ x
  have hP := riccatiValueMatrix_posSemidef A B stateWeight inputWeight terminal N (k + 1) hf
    (fun j hj hj' => hQ j (by omega) (by omega)) (fun j hj hj' => hR j (by omega) (by omega))
  have hS : S.PosDef := riccatiValueInputWeight_posDef A B stateWeight inputWeight terminal N k hf hQ hR
  have hstep (u : Fin m → ℝ) :
      controlQuadratic (inputWeight k) u + controlQuadratic Pnext (A *ᵥ x + B *ᵥ u) =
        controlQuadratic Pcurrent x - controlQuadratic (stateWeight k) x +
          controlQuadratic S (u + Kx) := by
    have hc := riccati_completion (Q := stateWeight k) A B (hR k le_rfl (by omega)) hP x u
    change controlQuadratic (stateWeight k) x + controlQuadratic (inputWeight k) u +
      controlQuadratic Pnext (A *ᵥ x + B *ᵥ u) =
        controlQuadratic Pcurrent x + controlQuadratic S (u + Kx) at hc
    linarith
  change IsLeast (Set.range fun u => controlQuadratic (inputWeight k) u +
    controlQuadratic Pnext (A *ᵥ x + B *ᵥ u))
      (controlQuadratic Pcurrent x - controlQuadratic (stateWeight k) x)
  refine ⟨⟨-Kx, ?_⟩, ?_⟩
  · dsimp only
    rw [hstep]
    simp [controlQuadratic]
  · rintro _ ⟨u, rfl⟩
    dsimp only
    rw [hstep]
    exact le_add_of_nonneg_right (by
      simpa only [controlQuadratic, star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (u + Kx))

end Horizon

end

end MathLibrary.MathematicalControl
