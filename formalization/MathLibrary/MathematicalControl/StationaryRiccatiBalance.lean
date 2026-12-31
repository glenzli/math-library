import MathLibrary.MathematicalControl.FiniteHorizonRiccati
import MathLibrary.MathematicalControl.LyapunovPerturbations
import MathLibrary.MathematicalControl.SampledSpectrum
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The stationary Riccati balance

A fixed point of the time-independent Riccati update yields the discrete Lyapunov
identity for the feedback determined by that value matrix.
-/

namespace MathLibrary.MathematicalControl

open Matrix WithLp
open scoped Matrix

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

/-- A fixed point of the constant-weight backward Riccati update.
Math Workspace anchor: h-c15b771ef72e2617. -/
def IsStationaryRiccati : Prop := P = riccatiStep A B Q R P

private theorem riccatiFeedback_transpose_equation (hR : R.PosDef) (hP : P.PosSemidef) :
    (riccatiFeedback A B R P)ᵀ * riccatiInputWeight B R P = Aᵀ * P * B := by
  let S := riccatiInputWeight B R P
  let K := riccatiFeedback A B R P
  have hS : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (riccatiInputWeight_posDef B hR hP).1
  have hPt : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have h := congrArg Matrix.transpose (riccatiFeedback_equation A B hR hP)
  change (S * K)ᵀ = (Bᵀ * P * A)ᵀ at h
  simpa only [Matrix.transpose_mul, hS, hPt, Matrix.transpose_transpose, Matrix.mul_assoc] using h

/-- The fixed-point equation in the explicitly inverted matrix form.
Math Workspace anchor: h-c15b771ef72e2617. -/
theorem isStationaryRiccati_iff_inverse (hR : R.PosDef) (hP : P.PosSemidef) :
    IsStationaryRiccati A B Q P R ↔
      P = Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A := by
  have ht := riccatiFeedback_transpose_equation A B P R hR hP
  unfold IsStationaryRiccati riccatiStep
  rw [ht]
  simp only [riccatiFeedback, riccatiInputWeight, Matrix.mul_assoc]

/-- The Lyapunov balance for the closed loop of a stationary Riccati solution.
Math Workspace anchor: h-d218138bbe1aa147. -/
theorem stationaryRiccati_lyapunov (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) :
    let K := riccatiFeedback A B R P
    let F := A - B * K
    P - Fᵀ * P * F = Q + Kᵀ * R * K := by
  let S := riccatiInputWeight B R P
  let K := riccatiFeedback A B R P
  let F := A - B * K
  have hK : S * K = Bᵀ * P * A := riccatiFeedback_equation A B hR hP
  have ht : Kᵀ * S = Aᵀ * P * B := riccatiFeedback_transpose_equation A B P R hR hP
  have hS : Bᵀ * P * B = S - R := by
    change Bᵀ * P * B = R + Bᵀ * P * B - R
    abel
  have hclosed : Fᵀ * P * F = Aᵀ * P * A - Kᵀ * (Bᵀ * P * A) - (Aᵀ * P * B) * K +
      Kᵀ * (Bᵀ * P * B) * K := by
    unfold F
    rw [Matrix.transpose_sub, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hc : Fᵀ * P * F = Aᵀ * P * A - Kᵀ * S * K - Kᵀ * R * K := by
    rw [hclosed, hS, ← hK, ← ht]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hp : P = Q + Aᵀ * P * A - Kᵀ * S * K := h
  change P - Fᵀ * P * F = Q + Kᵀ * R * K
  calc
    _ = (Q + Aᵀ * P * A - Kᵀ * S * K) - Fᵀ * P * F := congrArg (· - Fᵀ * P * F) hp
    _ = _ := by rw [hc]; abel

/-- Any nonnegative stationary solution dominates the state-cost matrix.
Math Workspace anchor: h-963340080ff061cc. -/
theorem stationaryRiccati_dominates (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) : (P - Q).PosSemidef := by
  let K := riccatiFeedback A B R P
  let F := A - B * K
  have he : P - Fᵀ * P * F = Q + Kᵀ * R * K := stationaryRiccati_lyapunov A B Q P R hR hP h
  have hh := congrArg (· + Fᵀ * P * F - Q) he
  have hform : P - Q = Fᵀ * P * F + Kᵀ * R * K := by
    calc
      _ = P - Fᵀ * P * F + Fᵀ * P * F - Q := by abel
      _ = Q + Kᵀ * R * K + Fᵀ * P * F - Q := hh
      _ = _ := by abel
  rw [hform]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hP.conjTranspose_mul_mul_same F).add (hR.posSemidef.conjTranspose_mul_mul_same K)

/-- A positive state weight forces every nonnegative stationary solution to be positive definite.
Math Workspace anchor: h-963340080ff061cc. -/
theorem stationaryRiccati_posDef (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) : P.PosDef := by
  have hp := hQ.add_posSemidef (stationaryRiccati_dominates A B Q P R hR hP h)
  have he : Q + (P - Q) = P := by abel
  rwa [he] at hp

/-- The Lyapunov balance evaluated on one feedback step.
Math Workspace anchor: h-d218138bbe1aa147. -/
theorem stationaryRiccati_quadratic_balance (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) (x : Fin n → ℝ) :
    let K := riccatiFeedback A B R P
    let F := A - B * K
    controlQuadratic P x - controlQuadratic P (F *ᵥ x) = controlQuadratic Q x + controlQuadratic R (K *ᵥ x) := by
  let K := riccatiFeedback A B R P
  let F := A - B * K
  have hconj {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin d) (Fin n) ℝ) :
      controlQuadratic (Lᵀ * M * L) x = controlQuadratic M (L *ᵥ x) := by
    rw [controlQuadratic, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rfl
  have he : P - Fᵀ * P * F = Q + Kᵀ * R * K := stationaryRiccati_lyapunov A B Q P R hR hP h
  have heq := congrArg (fun M => controlQuadratic M x) he
  have hs : controlQuadratic (P - Fᵀ * P * F) x = controlQuadratic P x - controlQuadratic P (F *ᵥ x) := by
    rw [← hconj P F]
    simp only [controlQuadratic, Matrix.sub_mulVec, dotProduct_sub]
  have ha : controlQuadratic (Q + Kᵀ * R * K) x = controlQuadratic Q x + controlQuadratic R (K *ᵥ x) := by
    rw [← hconj R K]
    simp only [controlQuadratic, Matrix.add_mulVec, dotProduct_add]
  change controlQuadratic (P - Fᵀ * P * F) x = controlQuadratic (Q + Kᵀ * R * K) x at heq
  rw [hs, ha] at heq
  exact heq

/-- The exact extremal-eigenvalue factor contracts the Riccati quadratic form.
Math Workspace anchor: h-963340080ff061cc. -/
theorem stationaryRiccati_contraction (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) :
    let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
    let θ := leastLyapunovEigenvalue Q hQ hn / greatestLyapunovEigenvalue P hPd hn
    let F := A - B * riccatiFeedback A B R P
    0 < θ ∧ θ ≤ 1 ∧
      (∀ x, controlQuadratic P (F *ᵥ x) ≤ (1 - θ) * controlQuadratic P x) ∧
      (θ = 1 → F = 0) := by
  let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
  let a := leastLyapunovEigenvalue Q hQ hn
  let b := greatestLyapunovEigenvalue P hPd hn
  let θ := a / b
  let K := riccatiFeedback A B R P
  let F := A - B * K
  have ha : 0 < a := leastLyapunovEigenvalue_pos Q hQ hn
  have hb : 0 < b := (hPd.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds P hPd hn ⟨0, hn⟩).2
  have hθ : 0 < θ := div_pos ha hb
  have hd := stationaryRiccati_dominates A B Q P R hR hP h
  have horder (x : Fin n → ℝ) : controlQuadratic Q x ≤ controlQuadratic P x := by
    have hx := hd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hx
    exact sub_nonneg.mp hx
  let i : Fin n := ⟨0, hn⟩
  let e : Fin n → ℝ := Pi.single i 1
  have he : WithLp.toLp 2 e ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
    intro hzero
    have heq := congrArg (fun y : EuclideanSpace ℝ (Fin n) => WithLp.ofLp y i) hzero
    simp [e] at heq
  have hab : a ≤ b := by
    have hl := (lyapunov_quadratic_bounds Q hQ hn e).1
    have hu := (lyapunov_quadratic_bounds P hPd hn e).2
    exact le_of_mul_le_mul_right (hl.trans ((horder e).trans hu)) (sq_pos_of_pos (norm_pos_iff.mpr he))
  have hθ₁ : θ ≤ 1 := (div_le_one hb).mpr hab
  have hc (x : Fin n → ℝ) : controlQuadratic P (F *ᵥ x) ≤ (1 - θ) * controlQuadratic P x := by
    have hbound : θ * controlQuadratic P x ≤ controlQuadratic Q x := by
      calc
        _ ≤ θ * (b * ‖WithLp.toLp 2 x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (lyapunov_quadratic_bounds P hPd hn x).2 hθ.le
        _ = a * ‖WithLp.toLp 2 x‖ ^ 2 := by rw [← mul_assoc, show θ * b = a from div_mul_cancel₀ a hb.ne']
        _ ≤ _ := (lyapunov_quadratic_bounds Q hQ hn x).1
    have hbalance := stationaryRiccati_quadratic_balance A B Q P R hR hP h x
    have hinput : 0 ≤ controlQuadratic R (K *ᵥ x) := by
      simpa only [controlQuadratic, star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ x)
    change controlQuadratic P x - controlQuadratic P (F *ᵥ x) =
      controlQuadratic Q x + controlQuadratic R (K *ᵥ x) at hbalance
    linarith
  change 0 < θ ∧ θ ≤ 1 ∧ (∀ x, controlQuadratic P (F *ᵥ x) ≤ (1 - θ) * controlQuadratic P x) ∧
    (θ = 1 → F = 0)
  refine ⟨hθ, hθ₁, hc, ?_⟩
  intro hθeq
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.zero_mulVec]
  by_contra hx
  have hp : 0 < controlQuadratic P (F *ᵥ x) := by
    simpa only [controlQuadratic, star_trivial] using hPd.dotProduct_mulVec_pos hx
  have hle := hc x
  simp only [hθeq, sub_self, zero_mul] at hle
  exact hp.not_ge hle

/-- Powers of the feedback matrix contract the value form geometrically.
Math Workspace anchor: h-963340080ff061cc. -/
theorem stationaryRiccati_quadratic_decay (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n) (k : ℕ) (x : Fin n → ℝ) :
    let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
    let θ := leastLyapunovEigenvalue Q hQ hn / greatestLyapunovEigenvalue P hPd hn
    let F := A - B * riccatiFeedback A B R P
    controlQuadratic P (F ^ k *ᵥ x) ≤ (1 - θ) ^ k * controlQuadratic P x := by
  let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
  let θ := leastLyapunovEigenvalue Q hQ hn / greatestLyapunovEigenvalue P hPd hn
  let F := A - B * riccatiFeedback A B R P
  obtain ⟨_, hθ, hc, _⟩ := stationaryRiccati_contraction A B Q P R hQ hR hP h hn
  change controlQuadratic P (F ^ k *ᵥ x) ≤ (1 - θ) ^ k * controlQuadratic P x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' F, ← Matrix.mulVec_mulVec, pow_succ' (1 - θ), mul_assoc]
    exact (hc (F ^ k *ᵥ x)).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hθ))

private def complexQuadraticValue (z : Fin n → ℂ) : ℝ :=
  controlQuadratic P (fun i => (z i).re) + controlQuadratic P (fun i => (z i).im)

private theorem controlQuadratic_two_smul (x y : Fin n → ℝ) (a b : ℝ) :
    controlQuadratic P (a • x + b • y) = a ^ 2 * controlQuadratic P x + b ^ 2 * controlQuadratic P y +
      a * b * (x ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ x)) := by
  simp only [controlQuadratic, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem complexQuadraticValue_smul (eig : ℂ) (z : Fin n → ℂ) :
    complexQuadraticValue P (eig • z) = ‖eig‖ ^ 2 * complexQuadraticValue P z := by
  let x : Fin n → ℝ := fun i => (z i).re
  let y : Fin n → ℝ := fun i => (z i).im
  have hre : (fun i => ((eig • z) i).re) = eig.re • x + (-eig.im) • y := by
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_re, x, y]
    ring
  have him : (fun i => ((eig • z) i).im) = eig.im • x + eig.re • y := by
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im, x, y]
    ring
  unfold complexQuadraticValue
  rw [hre, him, controlQuadratic_two_smul, controlQuadratic_two_smul, Complex.sq_norm, Complex.normSq_apply]
  change _ = (eig.re * eig.re + eig.im * eig.im) * (controlQuadratic P x + controlQuadratic P y)
  ring

private theorem complexLift_mulVec_re (F : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (fun i => (((complexLift F) *ᵥ z) i).re) = F *ᵥ (fun i => (z i).re) := by
  funext i
  change (∑ j : Fin n, (F i j : ℂ) * z j).re = ∑ j : Fin n, F i j * (z j).re
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem complexLift_mulVec_im (F : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (fun i => (((complexLift F) *ᵥ z) i).im) = F *ᵥ (fun i => (z i).im) := by
  funext i
  change (∑ j : Fin n, (F i j : ℂ) * z j).im = ∑ j : Fin n, F i j * (z j).im
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Every complex eigenvalue of the Riccati closed-loop matrix lies in the open unit disk.
Math Workspace anchor: h-963340080ff061cc. -/
theorem stationaryRiccati_spectrum_lt_one (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) (hn : 0 < n)
    {eig : ℂ} (heig : eig ∈ spectrum ℂ (complexLift (A - B * riccatiFeedback A B R P))) : ‖eig‖ < 1 := by
  let hPd := stationaryRiccati_posDef A B Q P R hQ hR hP h
  let θ := leastLyapunovEigenvalue Q hQ hn / greatestLyapunovEigenvalue P hPd hn
  let F := A - B * riccatiFeedback A B R P
  let FC := complexLift F
  have hs : eig ∈ spectrum ℂ FC.toLin' := by
    rw [Matrix.spectrum_toLin']
    exact heig
  obtain ⟨z, hz⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hs).exists_hasEigenvector
  obtain ⟨hzmem, hz0⟩ := Module.End.hasEigenvector_iff.mp hz
  have hmul := Module.End.mem_eigenspace_iff.mp hzmem
  rw [Matrix.toLin'_apply] at hmul
  let x : Fin n → ℝ := fun i => (z i).re
  let y : Fin n → ℝ := fun i => (z i).im
  have hqnonneg (w : Fin n → ℝ) : 0 ≤ controlQuadratic P w := by
    simpa only [controlQuadratic, star_trivial] using hP.dotProduct_mulVec_nonneg w
  have hqpos (w : Fin n → ℝ) (hw : w ≠ 0) : 0 < controlQuadratic P w := by
    simpa only [controlQuadratic, star_trivial] using hPd.dotProduct_mulVec_pos hw
  have hzpos : 0 < complexQuadraticValue P z := by
    change 0 < controlQuadratic P x + controlQuadratic P y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro he
        apply hz0
        funext i
        apply Complex.ext
        · exact congrFun hx i
        · exact congrFun he i
      exact add_pos_of_nonneg_of_pos (hqnonneg x) (hqpos y hy)
    · exact add_pos_of_pos_of_nonneg (hqpos x hx) (hqnonneg y)
  obtain ⟨hθ, _, hc, _⟩ := stationaryRiccati_contraction A B Q P R hQ hR hP h hn
  have hbound : complexQuadraticValue P (FC *ᵥ z) ≤ (1 - θ) * complexQuadraticValue P z := by
    simp only [complexQuadraticValue, FC, complexLift_mulVec_re, complexLift_mulVec_im, mul_add]
    exact add_le_add (hc x) (hc y)
  rw [hmul, complexQuadraticValue_smul] at hbound
  have hsq := le_of_mul_le_mul_right hbound hzpos
  nlinarith [norm_nonneg eig]

end

end MathLibrary.MathematicalControl
