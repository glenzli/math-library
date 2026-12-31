import MathLibrary.MathematicalControl.DiscreteSchurStability
import MathLibrary.MathematicalControl.InfiniteQuadraticCost
import MathLibrary.MathematicalControl.StationaryRiccatiBalance
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The infinite-horizon cost gap of a stabilizing policy

The sum of the transported one-step square residuals is exactly the difference of
value matrices. The matrix series are justified by the Schur bound on the powers.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator goldenRatio Topology

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

private def policyPowerTerm (F D : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (F ^ j)ᵀ * D * F ^ j

private theorem policyPowerTerm_summable (F D : Matrix (Fin n) (Fin n) ℝ) (hF : IsSchurStable F) :
    Summable (policyPowerTerm F D) := by
  obtain ⟨r, hr, C, hC, hb⟩ := hF.powers_geometric
  have hr₀ : 0 < r := hr.1
  have hr₁ : r < 1 := hr.2
  have hr₂ : r ^ 2 < 1 := by nlinarith
  have hg := (summable_geometric_of_lt_one (sq_nonneg r) hr₂).mul_left (‖D‖ * C ^ 2)
  apply Summable.of_norm_bounded hg
  intro j
  have htrans : ‖(F ^ j)ᵀ‖ = ‖F ^ j‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc
    ‖policyPowerTerm F D j‖ ≤ (‖(F ^ j)ᵀ‖ * ‖D‖) * ‖F ^ j‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖D‖ * ‖F ^ j‖ ^ 2 := by rw [htrans]; ring
    _ ≤ ‖D‖ * (C * r ^ j) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb j) 2) (norm_nonneg _)
    _ = _ := by rw [mul_pow, ← pow_mul r j 2, Nat.mul_comm j 2, pow_mul, mul_assoc]

/-- The actual total-cost matrix of a fixed stabilizing policy.
Math Workspace anchor: h-e2aecd5f2f94c1e9. -/
def fixedFeedbackCostMatrix (L : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' j, policyPowerTerm (A - B * L) (Q + Lᵀ * R * L) j

private def controlQuadraticCLM (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun D => controlQuadratic D x
     map_add' := fun D E => by simp only [controlQuadratic, Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun r D => by simp only [controlQuadratic, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem controlQuadratic_transport {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) :
    controlQuadratic (Mᵀ * D * M) x = controlQuadratic D (M *ᵥ x) := by
  rw [controlQuadratic, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

/-- The fixed-policy matrix evaluates to the original infinite-horizon cost.
Math Workspace anchor: h-e2aecd5f2f94c1e9. -/
theorem fixedFeedbackCostMatrix_cost (L : Matrix (Fin m) (Fin n) ℝ) (hL : IsSchurStable (A - B * L))
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : Fin n → ℝ) :
    infiniteQuadraticCost A B Q R x (infiniteFeedbackInputs A B L x) =
      ENNReal.ofReal (controlQuadratic (fixedFeedbackCostMatrix A B Q R L) x) := by
  let F := A - B * L
  let D := Q + Lᵀ * R * L
  let u := infiniteFeedbackInputs A B L x
  let f (j : ℕ) := controlQuadratic Q (infiniteStateAt A B x u j) + controlQuadratic R (u j)
  have hf (j : ℕ) : controlQuadraticCLM x (policyPowerTerm F D j) = f j := by
    change controlQuadratic ((F ^ j)ᵀ * D * F ^ j) x = f j
    rw [controlQuadratic_transport]
    unfold f u
    rw [infiniteStateAt_feedback, infiniteFeedbackInputs]
    change controlQuadratic D (F ^ j *ᵥ x) =
      controlQuadratic Q (F ^ j *ᵥ x) + controlQuadratic R (-(L *ᵥ (F ^ j *ᵥ x)))
    have hsum : controlQuadratic D (F ^ j *ᵥ x) =
        controlQuadratic Q (F ^ j *ᵥ x) + controlQuadratic (Lᵀ * R * L) (F ^ j *ᵥ x) := by
      simp only [D, controlQuadratic, Matrix.add_mulVec, dotProduct_add]
    rw [hsum, controlQuadratic_transport]
    simp only [controlQuadratic, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hs := policyPowerTerm_summable F D hL
  have hfs := (controlQuadraticCLM x).summable hs
  simp only [hf] at hfs
  have hnonneg (j : ℕ) : 0 ≤ f j := by
    apply add_nonneg
    · simpa only [controlQuadratic, star_trivial] using hQ.dotProduct_mulVec_nonneg (infiniteStateAt A B x u j)
    · simpa only [controlQuadratic, star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u j)
  change (∑' j, ENNReal.ofReal (f j)) = ENNReal.ofReal ((controlQuadraticCLM x) (∑' j, policyPowerTerm F D j))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hfs, (controlQuadraticCLM x).map_tsum hs]
  simp only [hf]

private theorem policy_square_identity (L : Matrix (Fin m) (Fin n) ℝ) (hR : R.PosDef) (hP : P.PosSemidef)
    (h : IsStationaryRiccati A B Q P R) :
    let F := A - B * L
    let K := riccatiFeedback A B R P
    let S := riccatiInputWeight B R P
    Q + Lᵀ * R * L - (L - K)ᵀ * S * (L - K) = P - Fᵀ * P * F := by
  let F := A - B * L
  let K := riccatiFeedback A B R P
  let S := riccatiInputWeight B R P
  have hK : S * K = Bᵀ * P * A := riccatiFeedback_equation A B hR hP
  have hS : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (riccatiInputWeight_posDef B hR hP).1
  have hPt : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have ht : Kᵀ * S = Aᵀ * P * B := by
    simpa only [Matrix.transpose_mul, hS, hPt, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hK
  have hS' : Bᵀ * P * B = S - R := by
    change Bᵀ * P * B = R + Bᵀ * P * B - R
    abel
  have hF : Fᵀ * P * F = Aᵀ * P * A - Lᵀ * (Bᵀ * P * A) - (Aᵀ * P * B) * L +
      Lᵀ * (Bᵀ * P * B) * L := by
    unfold F
    rw [Matrix.transpose_sub, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hp : P = Q + Aᵀ * P * A - Kᵀ * S * K := h
  change Q + Lᵀ * R * L - (L - K)ᵀ * S * (L - K) = P - Fᵀ * P * F
  symm
  calc
    _ = Q + Aᵀ * P * A - Kᵀ * S * K - Fᵀ * P * F := congrArg (· - Fᵀ * P * F) hp
    _ = _ := by
      rw [hF, hS', ← hK, ← ht, Matrix.transpose_sub]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel

/-- The exact matrix cost gap is the sum of the transported deviations from the optimal feedback.
Math Workspace anchor: h-e2aecd5f2f94c1e9. -/
theorem fixedFeedbackCostMatrix_gap (L : Matrix (Fin m) (Fin n) ℝ) (hL : IsSchurStable (A - B * L))
    (hR : R.PosDef) (hP : P.PosSemidef) (h : IsStationaryRiccati A B Q P R) :
    let F := A - B * L
    let K := riccatiFeedback A B R P
    let S := riccatiInputWeight B R P
    fixedFeedbackCostMatrix A B Q R L - P = ∑' j : ℕ, (F ^ j)ᵀ * ((L - K)ᵀ * S * (L - K)) * F ^ j := by
  let F := A - B * L
  let K := riccatiFeedback A B R P
  let S := riccatiInputWeight B R P
  let D := Q + Lᵀ * R * L
  let E := (L - K)ᵀ * S * (L - K)
  have hbal : D - E = P - Fᵀ * P * F := policy_square_identity A B Q P R L hR hP h
  have hterm (j : ℕ) : policyPowerTerm F D j - policyPowerTerm F E j =
      policyPowerTerm F P j - policyPowerTerm F P (j + 1) := by
    unfold policyPowerTerm
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hbal, pow_succ' F, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hsum (N : ℕ) : (∑ j ∈ Finset.range N, policyPowerTerm F D j) - (∑ j ∈ Finset.range N, policyPowerTerm F E j) =
      P - policyPowerTerm F P N := by
    induction N with
    | zero => simp [policyPowerTerm]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have he := congrArg₂ (· + ·) ih (hterm N)
      calc
        _ = ((∑ j ∈ Finset.range N, policyPowerTerm F D j) - (∑ j ∈ Finset.range N, policyPowerTerm F E j)) +
            (policyPowerTerm F D N - policyPowerTerm F E N) := by abel
        _ = _ := he.trans (by abel)
  obtain ⟨r, hr, C, _, hb⟩ := hL.powers_geometric
  have hpow : Tendsto (fun j : ℕ => F ^ j) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hg : Tendsto (fun j : ℕ => C * r ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hb hg
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => Mᵀ * P * M) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  have hzero : Tendsto (policyPowerTerm F P) atTop (𝓝 0) := by
    simpa only [Matrix.transpose_zero, Matrix.zero_mul] using hcont.continuousAt.tendsto.comp hpow
  have hd := (policyPowerTerm_summable F D hL).hasSum.tendsto_sum_nat
  have he := (policyPowerTerm_summable F E hL).hasSum.tendsto_sum_nat
  have hl : Tendsto (fun N => (∑ j ∈ Finset.range N, policyPowerTerm F D j) -
      (∑ j ∈ Finset.range N, policyPowerTerm F E j)) atTop (𝓝 (P : Matrix (Fin n) (Fin n) ℝ)) := by
    simp only [hsum]
    simpa only [sub_zero] using hzero.const_sub P
  change (∑' j, policyPowerTerm F D j) - P = ∑' j, policyPowerTerm F E j
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp (tendsto_nhds_unique (hd.sub he) hl))

/-- The scalar policy L = 1 has original cost 2x², and its single residual equals 2 − φ.
Math Workspace anchor: h-e2aecd5f2f94c1e9. -/
theorem scalarUnitPolicy_one_cost_gap (x : ℝ) :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    infiniteQuadraticCost I I I I ![x] (infiniteFeedbackInputs I I I ![x]) = ENNReal.ofReal (2 * x ^ 2) ∧
      (1 + φ) * (1 - φ / (1 + φ)) ^ 2 = 1 / (1 + φ) ∧ 1 / (1 + φ) = 2 - φ := by
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hF : I - I * I = 0 := by simp [I]
  have hstable : IsSchurStable (I - I * I) := by
    rw [hF]
    intro eig he
    have he0 : eig = 0 := by
      by_contra hne
      apply spectrum.mem_iff.mp he
      simpa [complexLift] using (isUnit_iff_ne_zero.mpr hne).map
        (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ))
    norm_num [he0]
  have hmatrix : fixedFeedbackCostMatrix I I I I I = I + I := by
    rw [fixedFeedbackCostMatrix, hF, tsum_eq_single 0]
    · simp [policyPowerTerm, I]
    · intro j hj
      simp [policyPowerTerm, zero_pow hj]
  have hvalue : controlQuadratic (I + I) ![x] = 2 * x ^ 2 := by
    simp [I, controlQuadratic, Matrix.add_mulVec, dotProduct, pow_two]
    ring
  let p : ℝ := φ
  have hp : 0 < p := Real.goldenRatio_pos
  have hd : 1 + p ≠ 0 := (by linarith : 0 < 1 + p).ne'
  change infiniteQuadraticCost I I I I ![x] (infiniteFeedbackInputs I I I ![x]) = ENNReal.ofReal (2 * x ^ 2) ∧
    (1 + p) * (1 - p / (1 + p)) ^ 2 = 1 / (1 + p) ∧ 1 / (1 + p) = 2 - p
  constructor
  · rw [fixedFeedbackCostMatrix_cost I I I I I hstable Matrix.PosSemidef.one Matrix.PosDef.one, hmatrix, hvalue]
  constructor
  · field_simp [hd]
    ring
  · have hs : p ^ 2 = p + 1 := Real.goldenRatio_sq
    field_simp [hd]
    nlinarith

end

end MathLibrary.MathematicalControl
