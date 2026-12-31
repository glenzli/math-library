import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix NormedSpace Set WithLp
open scoped Matrix

noncomputable section

section Diagonal

open scoped Matrix.Norms.L2Operator

/-- The diagonal generator for the two independent rates in the exercise.
Math Workspace anchor: h-65444b356b026a16 -/
def diagonalLyapunovGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, -3]

/-- The requested rate of dissipation in the Lyapunov equation.
Math Workspace anchor: h-65444b356b026a16 -/
def diagonalLyapunovDissipation : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 4]

/-- The Lyapunov matrix obtained from the two diagonal equations.
Math Workspace anchor: h-65444b356b026a16 -/
def diagonalLyapunovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2 / 3]

/-- The stated certificate solves the Lyapunov equation.
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunovMatrix_solves :
    diagonalLyapunovGeneratorᵀ * diagonalLyapunovMatrix +
      diagonalLyapunovMatrix * diagonalLyapunovGenerator = -diagonalLyapunovDissipation := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalLyapunovGenerator, diagonalLyapunovMatrix, diagonalLyapunovDissipation,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Matching entries determines the certificate uniquely among all real matrices.
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunovMatrix_unique (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : diagonalLyapunovGeneratorᵀ * P + P * diagonalLyapunovGenerator =
      -diagonalLyapunovDissipation) : P = diagonalLyapunovMatrix := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hP
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalLyapunovGenerator, diagonalLyapunovMatrix, diagonalLyapunovDissipation,
      Matrix.mul_apply, Fin.sum_univ_two] at h ⊢ <;> linarith

/-- The certificate and the dissipation matrix are positive definite.
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunov_positive :
    diagonalLyapunovMatrix.PosDef ∧ diagonalLyapunovDissipation.PosDef := by
  unfold diagonalLyapunovMatrix diagonalLyapunovDissipation
  constructor <;> rw [Matrix.posDef_diagonal_iff] <;> intro i <;> fin_cases i <;> norm_num

private theorem spectrum_diagonal_pair (a b : ℝ) :
    spectrum ℝ (Matrix.diagonal (![a, b] : Fin 2 → ℝ)) = {a, b} := by
  rw [spectrum_diagonal]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- The spectra give p_min = 2/3, p_max = 1, and q_min = 2.
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunov_spectra :
    spectrum ℝ diagonalLyapunovMatrix = {1, 2 / 3} ∧
      spectrum ℝ diagonalLyapunovDissipation = {2, 4} :=
  ⟨spectrum_diagonal_pair 1 (2 / 3), spectrum_diagonal_pair 2 4⟩

/-- The exact matrix exponential multiplies the two coordinates by their separate rates.
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunov_transition (t : ℝ) :
    exp (t • diagonalLyapunovGenerator) =
      Matrix.diagonal ![Real.exp (-t), Real.exp (-3 * t)] := by
  rw [diagonalLyapunovGenerator, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [← Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm]

/-- The exact Euclidean operator norm for all nonnegative times.
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunov_exact_norm (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • diagonalLyapunovGenerator)‖ = Real.exp (-t) := by
  rw [diagonalLyapunov_transition, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (Real.exp_pos (-t)).le).mpr fun i => ?_
    fin_cases i
    · simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · change ‖Real.exp (-3 * t)‖ ≤ Real.exp (-t)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith)
  · have h := norm_le_pi_norm (![Real.exp (-t), Real.exp (-3 * t)] : Fin 2 → ℝ) (0 : Fin 2)
    simpa only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h

/-- The Lyapunov estimate has the same exponential rate and the factor sqrt(3/2).
Math Workspace anchor: h-65444b356b026a16 -/
theorem diagonalLyapunov_norm_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • diagonalLyapunovGenerator)‖ ≤ Real.sqrt (3 / 2) * Real.exp (-t) := by
  rw [diagonalLyapunov_exact_norm t ht]
  have hs : 1 ≤ Real.sqrt (3 / 2) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact le_trans (by rw [one_mul]) (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)

end Diagonal

section Shear

open scoped Matrix.Norms.Operator

/-- The generator with decay rates minus one and an upper triangular coupling.
Math Workspace anchor: h-2cfb64252685623d -/
def shearLyapunovGenerator (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1, k; 0, -1]

/-- The solution of the Lyapunov equation with identity dissipation.
Math Workspace anchor: h-2cfb64252685623d -/
def shearLyapunovMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, k / 4; k / 4, 1 / 2 + k ^ 2 / 4]

/-- The three independent entries solve the Lyapunov equation with right side minus identity.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovMatrix_solves (k : ℝ) :
    (shearLyapunovGenerator k)ᵀ * shearLyapunovMatrix k +
      shearLyapunovMatrix k * shearLyapunovGenerator k = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shearLyapunovGenerator, shearLyapunovMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The entry equations determine the displayed matrix uniquely.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovMatrix_unique (k : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : (shearLyapunovGenerator k)ᵀ * P + P * shearLyapunovGenerator k =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ)) : P = shearLyapunovMatrix k := by
  have hentry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hP
  have h00 := hentry 0 0
  have h01 := hentry 0 1
  have h10 := hentry 1 0
  have h11 := hentry 1 1
  norm_num [shearLyapunovGenerator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  have hp00 : P 0 0 = 1 / 2 := by linarith
  rw [hp00] at h01 h10
  have hp01 : P 0 1 = k / 4 := by linarith
  have hp10 : P 1 0 = k / 4 := by linarith
  rw [hp01, hp10] at h11
  have hp11 : P 1 1 = 1 / 2 + k ^ 2 / 4 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shearLyapunovMatrix, hp00, hp01, hp10, hp11]

/-- The determinant is strictly positive for all real coupling constants.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovMatrix_det (k : ℝ) : (shearLyapunovMatrix k).det = 1 / 4 + k ^ 2 / 16 := by
  rw [Matrix.det_fin_two]
  norm_num [shearLyapunovMatrix]
  ring

private theorem shearLyapunov_quadratic (k : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (shearLyapunovMatrix k *ᵥ x) =
      (x 0 + k * x 1 / 2) ^ 2 / 2 + (1 / 2 + k ^ 2 / 8) * (x 1) ^ 2 := by
  norm_num [dotProduct, Matrix.mulVec, shearLyapunovMatrix, Fin.sum_univ_two]
  ring

/-- The resulting quadratic form is positive definite, including when the coupling vanishes.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovMatrix_posDef (k : ℝ) : (shearLyapunovMatrix k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shearLyapunovMatrix, Matrix.conjTranspose_apply]
  · intro x hx
    rw [star_trivial, shearLyapunov_quadratic]
    by_cases h : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro hzero
        apply hx
        funext i
        fin_cases i <;> assumption
      simpa [h] using div_pos (sq_pos_of_ne_zero h0) (by norm_num : (0 : ℝ) < 2)
    · have hp : 0 < (1 / 2 + k ^ 2 / 8) * (x 1) ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero h)
      exact add_pos_of_nonneg_of_pos (by positivity) hp

private def shearShift (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, k; 0, 0]

private theorem exp_shearShift (k t : ℝ) :
    exp (t • shearShift k) = 1 + t • shearShift k := by
  have hsquare : (t • shearShift k) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, shearShift, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [exp_eq_tsum_rat]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro p hp
    have hle : 2 ≤ p := Nat.le_of_not_lt (fun hlt => hp (Finset.mem_range.mpr hlt))
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp [pow_add, hsquare]

/-- The homogeneous flow at time t has the expected upper triangular exponential.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunov_transition (k t : ℝ) :
    exp (t • shearLyapunovGenerator k) = Real.exp (-t) • !![1, k * t; 0, 1] := by
  have hd : t • shearLyapunovGenerator k =
      (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • shearShift k := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shearLyapunovGenerator, shearShift, Matrix.one_apply, mul_comm]
  have hexp : exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.exp (-t) • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (algebraMap_exp_comm (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) (-t)).symm
  have hc : Commute ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • shearShift k) :=
    ((Commute.one_left (shearShift k)).smul_left (-t)).smul_right t
  rw [hd, Matrix.exp_add_of_commute _ _ hc,
    hexp, exp_shearShift, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shearShift, Matrix.one_apply, mul_comm]

/-- The homogeneous trajectory from the second coordinate vector.
Math Workspace anchor: h-2cfb64252685623d -/
def shearLyapunovState (k t : ℝ) : Fin 2 → ℝ :=
  exp (t • shearLyapunovGenerator k) *ᵥ ![0, 1]

/-- The trajectory has the two components e^(-t) times (k t, 1).
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovState_formula (k t : ℝ) :
    shearLyapunovState k t = Real.exp (-t) • ![k * t, 1] := by
  rw [shearLyapunovState, shearLyapunov_transition, Matrix.smul_mulVec]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem shearLyapunovState_norm_sq (k t : ℝ) :
    ‖toLp 2 (shearLyapunovState k t)‖ ^ 2 =
      (Real.exp (-t)) ^ 2 * (1 + (k * t) ^ 2) := by
  rw [shearLyapunovState_formula, EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_two, Real.norm_eq_abs, mul_pow]
  ring

/-- When sqrt(1 + k²) exceeds e, ordinary Euclidean length increases by time one.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovState_amplifies (k : ℝ) (hk : Real.exp 1 < Real.sqrt (1 + k ^ 2)) :
    ‖toLp 2 (shearLyapunovState k 0)‖ < ‖toLp 2 (shearLyapunovState k 1)‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shearLyapunovState_norm_sq, shearLyapunovState_norm_sq]
  have hsq := (sq_lt_sq₀ (Real.exp_pos 1).le (Real.sqrt_nonneg _)).mpr hk
  rw [Real.sq_sqrt (by positivity)] at hsq
  simp only [neg_zero, Real.exp_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    one_pow, mul_one, Real.exp_neg, inv_pow]
  exact (lt_inv_mul_iff₀ (sq_pos_of_pos (Real.exp_pos 1))).2 (by simpa using hsq)

/-- The Lyapunov quadratic form along this trajectory.
Math Workspace anchor: h-2cfb64252685623d -/
def shearLyapunovEnergy (k t : ℝ) : ℝ :=
  shearLyapunovState k t ⬝ᵥ (shearLyapunovMatrix k *ᵥ shearLyapunovState k t)

private theorem shearLyapunovEnergy_formula (k t : ℝ) :
    shearLyapunovEnergy k t =
      (Real.exp (-t)) ^ 2 * ((k * t) ^ 2 / 2 + k ^ 2 * t / 2 + (1 / 2 + k ^ 2 / 4)) := by
  rw [shearLyapunovEnergy, shearLyapunov_quadratic, shearLyapunovState_formula]
  norm_num
  ring

/-- The derivative of the Lyapunov energy is minus the squared Euclidean norm.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovEnergy_derivative (k t : ℝ) :
    HasDerivAt (shearLyapunovEnergy k) (-‖toLp 2 (shearLyapunovState k t)‖ ^ 2) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hk : HasDerivAt (fun s => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hlin : HasDerivAt (fun s => k ^ 2 * s / 2) (k ^ 2 / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (k ^ 2)).div_const 2
  have hp := (((hk.pow 2).div_const 2).add hlin).add_const (1 / 2 + k ^ 2 / 4)
  convert (he.pow 2).mul hp using 1
  · funext s
    rw [shearLyapunovEnergy_formula]
    rfl
  · rw [shearLyapunovState_norm_sq]
    simp only [Pi.pow_apply, Pi.add_apply]
    ring

/-- The Lyapunov energy strictly decreases along the nonzero trajectory.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunovEnergy_strictAnti (k : ℝ) : StrictAnti (shearLyapunovEnergy k) := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(shearLyapunovEnergy_derivative k t).deriv, shearLyapunovState_norm_sq, neg_lt_zero]
  positivity

/-- A positive coupling can amplify the Euclidean length while the Lyapunov energy falls.
Math Workspace anchor: h-2cfb64252685623d -/
theorem shearLyapunov_amplification_exists :
    ∃ k > 0, ‖toLp 2 (shearLyapunovState k 0)‖ < ‖toLp 2 (shearLyapunovState k 1)‖ ∧
      StrictAnti (shearLyapunovEnergy k) := by
  refine ⟨Real.exp 1, Real.exp_pos _, shearLyapunovState_amplifies _ ?_, shearLyapunovEnergy_strictAnti _⟩
  exact (Real.lt_sqrt (Real.exp_pos _).le).2 (by linarith)

end Shear

end

end MathLibrary.MathematicalControl
