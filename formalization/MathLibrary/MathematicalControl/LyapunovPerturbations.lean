import MathLibrary.MathematicalControl.SampledLyapunov
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix MeasureTheory NormedSpace Set Unitary WithLp
open scoped Matrix Matrix.Norms.Operator

noncomputable section

section Semidefinite

variable {n : ℕ}

private def lyapunovEigenvalues (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) : Finset ℝ :=
  Finset.univ.image hP.1.eigenvalues

private theorem lyapunovEigenvalues_nonempty (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hn : 0 < n) : (lyapunovEigenvalues P hP).Nonempty :=
  ⟨hP.1.eigenvalues ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The least real eigenvalue of the positive definite Lyapunov matrix.
Math Workspace anchor: h-bdb8aa54af76d001 -/
def leastLyapunovEigenvalue (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hn : 0 < n) : ℝ :=
  (lyapunovEigenvalues P hP).min' (lyapunovEigenvalues_nonempty P hP hn)

/-- The greatest real eigenvalue of the positive definite Lyapunov matrix.
Math Workspace anchor: h-bdb8aa54af76d001 -/
def greatestLyapunovEigenvalue (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hn : 0 < n) : ℝ :=
  (lyapunovEigenvalues P hP).max' (lyapunovEigenvalues_nonempty P hP hn)

/-- The least eigenvalue of the positive definite certificate is strictly positive.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem leastLyapunovEigenvalue_pos (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hn : 0 < n) : 0 < leastLyapunovEigenvalue P hP hn := by
  have hm := Finset.min'_mem (lyapunovEigenvalues P hP) (lyapunovEigenvalues_nonempty P hP hn)
  have ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  change 0 < (lyapunovEigenvalues P hP).min' (lyapunovEigenvalues_nonempty P hP hn)
  rw [← hi]
  exact hP.eigenvalues_pos i

/-- Each eigenvalue lies between the least and greatest eigenvalues.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem lyapunovEigenvalue_bounds (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hn : 0 < n) (i : Fin n) :
    leastLyapunovEigenvalue P hP hn ≤ hP.1.eigenvalues i ∧
      hP.1.eigenvalues i ≤ greatestLyapunovEigenvalue P hP hn := by
  have hm : hP.1.eigenvalues i ∈ lyapunovEigenvalues P hP :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩

private theorem unitary_conjugation_preserves_posSemidef
    (U : unitary (Matrix (Fin n) (Fin n) ℝ)) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    (Unitary.conjStarAlgAut ℝ _ U M).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ)
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose] using h

private theorem diagonal_const_smul_one (a : ℝ) :
    Matrix.diagonal (fun _ : Fin n => a) = a • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

private theorem norm_sq_euclidean_eq_dot (z : Fin n → ℝ) : ‖toLp 2 z‖ ^ 2 = z ⬝ᵥ z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, dotProduct, pow_two]

/-- The extremal eigenvalues bound the Lyapunov form above and below.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem lyapunov_quadratic_bounds (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hn : 0 < n) (z : Fin n → ℝ) :
    leastLyapunovEigenvalue P hP hn * ‖toLp 2 z‖ ^ 2 ≤ z ⬝ᵥ (P *ᵥ z) ∧
      z ⬝ᵥ (P *ᵥ z) ≤ greatestLyapunovEigenvalue P hP hn * ‖toLp 2 z‖ ^ 2 := by
  let a := leastLyapunovEigenvalue P hP hn
  let b := greatestLyapunovEigenvalue P hP hn
  let d := hP.1.eigenvalues
  let U := hP.1.eigenvectorUnitary
  have hdiag : P = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) := hP.1.spectral_theorem
  have hlo : (P - a • 1).PosSemidef := by
    have hD : (Matrix.diagonal (fun i => d i - a)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (lyapunovEigenvalue_bounds P hP hn i).1)
    have hU := unitary_conjugation_preserves_posSemidef U _ hD
    rw [show Matrix.diagonal (fun i => d i - a) = Matrix.diagonal d - a • 1 by
      rw [← diagonal_const_smul_one a, ← Matrix.diagonal_sub]] at hU
    rwa [map_sub, map_smul, map_one, ← hdiag] at hU
  have hhi : (b • 1 - P).PosSemidef := by
    have hD : (Matrix.diagonal (fun i => b - d i)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (lyapunovEigenvalue_bounds P hP hn i).2)
    have hU := unitary_conjugation_preserves_posSemidef U _ hD
    rw [show Matrix.diagonal (fun i => b - d i) = b • 1 - Matrix.diagonal d by
      rw [← diagonal_const_smul_one b, ← Matrix.diagonal_sub]] at hU
    rwa [map_sub, map_smul, map_one, ← hdiag] at hU
  rw [norm_sq_euclidean_eq_dot]
  constructor
  · have h := hlo.dotProduct_mulVec_nonneg z
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    exact sub_nonneg.mp h
  · have h := hhi.dotProduct_mulVec_nonneg z
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    exact sub_nonneg.mp h

private theorem lyapunov_quadratic_nonincrease (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hQ : Q.PosSemidef) (t : ℝ) (ht : 0 ≤ t) (z : Fin n → ℝ) :
    (exp (t • A) *ᵥ z) ⬝ᵥ (P *ᵥ (exp (t • A) *ᵥ z)) ≤ z ⬝ᵥ (P *ᵥ z) := by
  let E := exp (t • A)
  have hpos := (sampledLyapunovDissipation_posSemidef A Q hQ t ht).dotProduct_mulVec_nonneg z
  have hb : Eᵀ * P * E - P = -sampledLyapunovDissipation A Q t :=
    sampledLyapunov_balance A P Q hPQ t
  have he : z ⬝ᵥ ((Eᵀ * P * E) *ᵥ z) = (E *ᵥ z) ⬝ᵥ (P *ᵥ (E *ᵥ z)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (M *ᵥ z)) hb
  change z ⬝ᵥ ((Eᵀ * P * E - P) *ᵥ z) = z ⬝ᵥ ((-sampledLyapunovDissipation A Q t) *ᵥ z) at hd
  simp only [Matrix.sub_mulVec, dotProduct_sub, he, Matrix.neg_mulVec, dotProduct_neg] at hd
  rw [star_trivial] at hpos
  linarith

/-- Semidefinite dissipation gives the textbook uniform Euclidean bound.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem semidefiniteLyapunov_state_bound (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hP : P.PosDef) (hQ : Q.PosSemidef) (hn : 0 < n)
    (t : ℝ) (ht : 0 ≤ t) (z : Fin n → ℝ) :
    ‖toLp 2 (exp (t • A) *ᵥ z)‖ ≤
      Real.sqrt (greatestLyapunovEigenvalue P hP hn / leastLyapunovEigenvalue P hP hn) * ‖toLp 2 z‖ := by
  let a := leastLyapunovEigenvalue P hP hn
  let b := greatestLyapunovEigenvalue P hP hn
  let x := exp (t • A) *ᵥ z
  have ha : 0 < a := leastLyapunovEigenvalue_pos P hP hn
  have hb : 0 ≤ b := (hP.eigenvalues_pos ⟨0, hn⟩).le.trans (lyapunovEigenvalue_bounds P hP hn ⟨0, hn⟩).2
  have hq : a * ‖toLp 2 x‖ ^ 2 ≤ b * ‖toLp 2 z‖ ^ 2 :=
    (lyapunov_quadratic_bounds P hP hn x).1.trans
      ((lyapunov_quadratic_nonincrease A P Q hPQ hQ t ht z).trans (lyapunov_quadratic_bounds P hP hn z).2)
  change ‖toLp 2 x‖ ≤ Real.sqrt (b / a) * ‖toLp 2 z‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hb ha.le), div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).2 (by rwa [mul_comm])

/-- The uniform bound gives Lyapunov stability of the zero state.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem semidefiniteLyapunov_stable (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPQ : Aᵀ * P + P * A = -Q) (hP : P.PosDef) (hQ : Q.PosSemidef) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Fin n → ℝ, ‖toLp 2 z‖ < δ → ∀ t : ℝ, 0 ≤ t →
      ‖toLp 2 (exp (t • A) *ᵥ z)‖ < ε := by
  let a := leastLyapunovEigenvalue P hP hn
  let b := greatestLyapunovEigenvalue P hP hn
  let c := Real.sqrt (b / a)
  have ha : 0 < a := leastLyapunovEigenvalue_pos P hP hn
  have hb : 0 < b := (hP.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds P hP hn ⟨0, hn⟩).2
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hb ha)
  refine ⟨ε / c, div_pos hε hc, fun z hz t ht => ?_⟩
  have hbnd : ‖toLp 2 (exp (t • A) *ᵥ z)‖ ≤ c * ‖toLp 2 z‖ :=
    semidefiniteLyapunov_state_bound A P Q hPQ hP hQ hn t ht z
  exact hbnd.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hc).mp hz)

/-- The two-coordinate example with one stable and one stationary direction.
Math Workspace anchor: h-bdb8aa54af76d001 -/
def semidefiniteLyapunovGenerator : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]

/-- The identity certificate gives Q = diag(2,0) in the textbook example.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem semidefiniteLyapunov_example_equation :
    semidefiniteLyapunovGeneratorᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      1 * semidefiniteLyapunovGenerator = -Matrix.diagonal ![2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [semidefiniteLyapunovGenerator]

/-- The example dissipation is semidefinite and vanishes on the stationary direction.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem semidefiniteLyapunov_example_dissipation :
    (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).PosSemidef ∧
      Matrix.diagonal (![2, 0] : Fin 2 → ℝ) *ᵥ ![0, 1] = 0 := by
  constructor
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- The second canonical coordinate is fixed by the flow and is nonzero.
Math Workspace anchor: h-bdb8aa54af76d001 -/
theorem semidefiniteLyapunov_stationary :
    (![0, 1] : Fin 2 → ℝ) ≠ 0 ∧
      ∀ t : ℝ, exp (t • semidefiniteLyapunovGenerator) *ᵥ ![0, 1] = ![0, 1] := by
  constructor
  · intro h
    have he := congrFun h (1 : Fin 2)
    norm_num at he
  · intro t
    rw [semidefiniteLyapunovGenerator, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]

end Semidefinite

section ScalarPerturbed

/-- With A = -2 and P = 1, the Lyapunov equation is equivalent to Q = 4.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedLyapunov_dissipation (Q : ℝ) :
    ((-2 : ℝ) * 1 + 1 * (-2) = -Q) ↔ Q = 4 := by
  constructor <;> intro h <;> linarith

private def scalarPerturbationExponent (d : ℝ → ℝ) (s t : ℝ) : ℝ :=
  -2 * (t - s) + ∫ r in s..t, d r

/-- The scalar solution from x₀ at time s with the perturbation d.
Math Workspace anchor: h-46045997e10b0020 -/
def scalarPerturbedState (d : ℝ → ℝ) (s x₀ t : ℝ) : ℝ :=
  x₀ * Real.exp (scalarPerturbationExponent d s t)

private theorem scalarPerturbationExponent_derivative (d : ℝ → ℝ) (hd : Continuous d) (s t : ℝ) :
    HasDerivAt (scalarPerturbationExponent d s) (-2 + d t) t := by
  have hlin : HasDerivAt (fun u : ℝ => -2 * (u - s)) (-2) t := by
    simpa using ((hasDerivAt_id t).sub_const s).const_mul (-2)
  have hi := intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable (μ := volume) s t)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  exact hlin.add hi

/-- The explicit solution has the required initial value.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedState_initial (d : ℝ → ℝ) (s x₀ : ℝ) :
    scalarPerturbedState d s x₀ s = x₀ := by
  simp [scalarPerturbedState, scalarPerturbationExponent]

/-- The explicit solution solves the perturbed scalar equation for continuous d.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedState_derivative (d : ℝ → ℝ) (hd : Continuous d) (s x₀ t : ℝ) :
    HasDerivAt (scalarPerturbedState d s x₀) ((-2 + d t) * scalarPerturbedState d s x₀ t) t := by
  have he := (Real.hasDerivAt_exp (scalarPerturbationExponent d s t)).comp t
    (scalarPerturbationExponent_derivative d hd s t)
  convert he.const_mul x₀ using 1
  simp only [scalarPerturbedState]
  ring

/-- Integrating the scalar differential equation gives the stated solution for every trajectory.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedState_unique (d : ℝ → ℝ) (hd : Continuous d) (s : ℝ) (x : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x ((-2 + d t) * x t) t) (t : ℝ) :
    x t = scalarPerturbedState d s (x s) t := by
  let f := scalarPerturbationExponent d s
  let y (u : ℝ) := Real.exp (-f u) * x u
  have hy (u : ℝ) : HasDerivAt y 0 u := by
    have hn : HasDerivAt (fun v => -f v) (-(-2 + d u)) u :=
      (scalarPerturbationExponent_derivative d hd s u).neg
    have he := (Real.hasDerivAt_exp (-f u)).comp u hn
    simp only [Function.comp_def] at he
    convert he.mul (hx u) using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hy u)
    (continuous_const.intervalIntegrable (μ := volume) s t : IntervalIntegrable (fun _ => (0 : ℝ)) volume s t)
  have hconst : y t = y s := sub_eq_zero.mp (by simpa using he.symm)
  calc
    x t = Real.exp (f t) * y t := by
      change x t = Real.exp (f t) * (Real.exp (-f t) * x t)
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = scalarPerturbedState d s (x s) t := by
      rw [hconst]
      simp [y, f, scalarPerturbationExponent, scalarPerturbedState, mul_comm]

/-- The scalar certificate gives exponential decay at rate 2 - δ when δ < 2.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedState_decay (d : ℝ → ℝ) (hd : Continuous d)
    (δ s t x₀ : ℝ) (hδ : δ < 2) (hst : s ≤ t) (hbound : ∀ r ∈ Icc s t, |d r| ≤ δ) :
    0 < 2 - δ ∧ |scalarPerturbedState d s x₀ t| ≤ Real.exp (-(2 - δ) * (t - s)) * |x₀| := by
  have hi := intervalIntegral.integral_mono_on hst (hd.intervalIntegrable (μ := volume) s t)
    (continuous_const.intervalIntegrable (μ := volume) s t)
    (fun r hr => (le_abs_self (d r)).trans (hbound r hr))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  refine ⟨sub_pos.mpr hδ, ?_⟩
  rw [scalarPerturbedState, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |x₀|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith [show scalarPerturbationExponent d s t = -2 * (t - s) + ∫ r in s..t, d r from rfl]

/-- The decay estimate is attained for the constant perturbation d = δ.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedState_decay_sharp (δ s t x₀ : ℝ) :
    |scalarPerturbedState (fun _ => δ) s x₀ t| = Real.exp (-(2 - δ) * (t - s)) * |x₀| := by
  rw [scalarPerturbedState, abs_mul, abs_of_pos (Real.exp_pos _), scalarPerturbationExponent,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm |x₀|]
  congr 1
  apply congrArg Real.exp
  ring

/-- At the threshold, the constant perturbation d = 2 leaves the state unchanged.
Math Workspace anchor: h-46045997e10b0020 -/
theorem scalarPerturbedState_threshold (s t x₀ : ℝ) :
    scalarPerturbedState (fun _ => 2) s x₀ t = x₀ := by
  rw [scalarPerturbedState, scalarPerturbationExponent, intervalIntegral.integral_const, smul_eq_mul]
  have he : -2 * (t - s) + (t - s) * 2 = 0 := by ring
  rw [he, Real.exp_zero, mul_one]

end ScalarPerturbed

end

end MathLibrary.MathematicalControl
