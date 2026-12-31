import MathLibrary.MathematicalControl.ContinuousLyapunovStability
import MathLibrary.MathematicalControl.FiniteObservability
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Gram construction of a Luenberger observer

The shifted homogeneous dynamics produce the observer Gram matrix. Its semidefinite
kernel is invariant under the plant and invisible at the output; observability
therefore makes the Gram matrix positive definite.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set WithLp
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

noncomputable section

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)

/-- The positive shift used to construct the observer gain.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
def observerShiftedMatrix (α : ℝ) : Matrix (Fin n) (Fin n) ℝ := A + α • 1

/-- The improper observer Gram integral, as the continuous Lyapunov solution.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
def observerGram (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  continuousLyapunovSolution (-(observerShiftedMatrix A α)) (Cᵀ * C)

/-- The full-order gain given by the observable Gram matrix.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
def observerGramGain (α : ℝ) : Matrix (Fin n) (Fin p) ℝ := (observerGram A C α)⁻¹ * Cᵀ

private theorem matrix_norm_exp_le (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) : ‖exp M‖ ≤ Real.exp ‖M‖ := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖
  rw [← hm.tsum_eq, Real.exp_eq_exp_ℝ, ← hr.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M)).trans ?_
  apply Summable.tsum_le_tsum _ (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) M) hr.summable
  intro k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial k : ℝ)⁻¹), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le M k) (by positivity)

/-- The specified Euclidean norm shift makes the negative shifted generator Hurwitz.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerShiftedMatrix_neg_hurwitz (α : ℝ) (hα : ‖A‖ < α) (hn : 0 < n) :
    IsHurwitz (-(observerShiftedMatrix A α)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (isHurwitz_iff_uniform_exponential_decay _ hn).2 ⟨1, le_rfl, α - ‖A‖, sub_pos.mpr hα, ?_⟩
  intro t ht
  let s := -α * t
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hs : t • (-(observerShiftedMatrix A α)) =
      (-t) • A + algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) s := by
    rw [observerShiftedMatrix, Algebra.algebraMap_eq_smul_one, smul_neg, smul_add, smul_smul, neg_add,
      ← neg_smul, ← neg_smul]
    change (-t) • A + (-(t * α)) • I = (-t) • A + s • I
    congr 2
    unfold s
    ring
  have hComm : Commute ((-t) • A) (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) s) :=
    (Algebra.commutes s ((-t) • A)).symm
  rw [hs, Matrix.exp_add_of_commute _ _ hComm, ← NormedSpace.algebraMap_exp_comm]
  rw [← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, one_mul]
  have hnorm : ‖exp ((-t) • A)‖ ≤ Real.exp (t * ‖A‖) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht] using matrix_norm_exp_le hn ((-t) • A)
  calc
    _ ≤ ‖exp ((-t) • A)‖ * ‖Real.exp s • I‖ := norm_mul_le _ _
    _ = ‖exp ((-t) • A)‖ * Real.exp s := by
      simp only [I, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (t * ‖A‖) * Real.exp s := mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold s; ring

private def gramIntegrand (G : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (exp (t • G))ᵀ * (Cᵀ * C) * exp (t • G)

/-- The gain uses exactly the improper transpose-product integral in the statement.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_eq_integral (α : ℝ) :
    observerGram A C α = ∫ t in Ioi (0 : ℝ), gramIntegrand C (-(observerShiftedMatrix A α)) t := by
  unfold observerGram continuousLyapunovSolution
  congr 1
  funext t
  unfold gramIntegrand
  rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rfl

private theorem gramIntegrand_integrable (G : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) (hG : IsHurwitz G) :
    IntegrableOn (gramIntegrand C G) (Ioi 0) := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  obtain ⟨M, hM, β, hβ, hdecay⟩ := (isHurwitz_iff_uniform_exponential_decay G hn).1 hG
  have hcontExp : Continuous (fun t : ℝ => exp (t • G)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcont : Continuous (gramIntegrand C G) :=
    (hcontExp.matrix_transpose.mul continuous_const).mul hcontExp
  have hf := (integrableOn_exp_mul_Ioi (a := -(2 * β)) (by linarith) 0).const_mul (M ^ 2 * ‖Cᵀ * C‖)
  refine hf.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with t ht
  rw [gramIntegrand]
  calc
    _ ≤ ‖(exp (t • G))ᵀ‖ * ‖Cᵀ * C‖ * ‖exp (t • G)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (M * Real.exp (-β * t) * ‖Cᵀ * C‖) * (M * Real.exp (-β * t)) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hdecay t ht.le) (norm_nonneg _)) (hdecay t ht.le)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [show -(2 * β) * t = (-β * t) + (-β * t) by ring, Real.exp_add]; ring

private def gramQuadraticEval (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun P := x ⬝ᵥ (P *ᵥ x)
      map_add' := fun M N => by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }

/-- The shifted observer integral is always positive semidefinite under the Hurwitz condition.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_posSemidef (α : ℝ) (hn : 0 < n) (hG : IsHurwitz (-(observerShiftedMatrix A α))) :
    (observerGram A C α).PosSemidef := by
  let G := -(observerShiftedMatrix A α)
  have hi := gramIntegrand_integrable C G hn hG
  have hCTC : (Cᵀ * C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)).conjTranspose_mul_mul_same C
  have hp (t : ℝ) : (gramIntegrand C G t).PosSemidef := by
    simpa only [gramIntegrand, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hCTC.conjTranspose_mul_mul_same (exp (t • G))
  rw [observerGram_eq_integral]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · let transpose := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have he := transpose.integral_comp_comm hi
    change (∫ t in Ioi 0, (gramIntegrand C G t)ᵀ) = (∫ t in Ioi 0, gramIntegrand C G t)ᵀ at he
    have hs (t : ℝ) : (gramIntegrand C G t)ᵀ = gramIntegrand C G t := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hp t).1
    simp_rw [hs] at he
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact he.symm
  · intro x
    have hq := (gramQuadraticEval x).integral_comp_comm hi
    change (∫ t in Ioi 0, x ⬝ᵥ (gramIntegrand C G t *ᵥ x)) =
      x ⬝ᵥ ((∫ t in Ioi 0, gramIntegrand C G t) *ᵥ x) at hq
    rw [star_trivial, ← hq]
    exact integral_nonneg (fun t => by simpa only [star_trivial] using (hp t).dotProduct_mulVec_nonneg x)

/-- The Gram matrix satisfies the shifted Lyapunov equation.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_equation (α : ℝ) (hn : 0 < n) (hG : IsHurwitz (-(observerShiftedMatrix A α))) :
    (observerShiftedMatrix A α)ᵀ * observerGram A C α + observerGram A C α * observerShiftedMatrix A α = Cᵀ * C := by
  have h := continuousLyapunovSolution_solves (-(observerShiftedMatrix A α)) hn hG (Cᵀ * C)
  change (-(observerShiftedMatrix A α))ᵀ * observerGram A C α + observerGram A C α * -(observerShiftedMatrix A α) =
    -(Cᵀ * C) at h
  apply neg_injective
  simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add] using h

private theorem observerGram_kernel_step (α : ℝ) (hn : 0 < n) (hG : IsHurwitz (-(observerShiftedMatrix A α)))
    (x : Fin n → ℝ) (hx : observerGram A C α *ᵥ x = 0) :
    C *ᵥ x = 0 ∧ observerGram A C α *ᵥ (A *ᵥ x) = 0 := by
  let P := observerGram A C α
  let D := observerShiftedMatrix A α
  have hP := observerGram_posSemidef A C α hn hG
  have hPt : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have he : Dᵀ * P + P * D = Cᵀ * C := observerGram_equation A C α hn hG
  have h := congrArg (· *ᵥ x) he
  change (Dᵀ * P + P * D) *ᵥ x = (Cᵀ * C) *ᵥ x at h
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero, zero_add] at h
  have hdot : x ⬝ᵥ (P *ᵥ (D *ᵥ x)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← hPt, Matrix.vecMul_transpose, hx, zero_dotProduct]
  have hc : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = 0 := by
    rw [h, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
    exact hdot
  have hCx : C *ᵥ x = 0 := dotProduct_self_eq_zero.mp hc
  change P *ᵥ ((A + α • 1) *ᵥ x) = Cᵀ *ᵥ (C *ᵥ x) at h
  rw [hCx, Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, hx, smul_zero, add_zero] at h
  exact ⟨hCx, h⟩

/-- Observability removes the kernel of the semidefinite Gram integral.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_posDef (α : ℝ) (hn : 0 < n) (hα : ‖A‖ < α) (hObs : observationKernel A C n = ⊥) :
    (observerGram A C α).PosDef := by
  have hG := observerShiftedMatrix_neg_hurwitz A α hα hn
  have hP := observerGram_posSemidef A C α hn hG
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hP.1 fun x hx => ?_
  have hq := hP.dotProduct_mulVec_nonneg x
  refine hq.lt_of_ne' fun he => ?_
  have hPx := (hP.dotProduct_mulVec_zero_iff x).1 he
  have hpowers (j : ℕ) : observerGram A C α *ᵥ (A ^ j *ᵥ x) = 0 := by
    induction j with
    | zero => simpa only [pow_zero, Matrix.one_mulVec] using hPx
    | succ j ih =>
      rw [pow_succ' A, ← Matrix.mulVec_mulVec]
      exact (observerGram_kernel_step A C α hn hG (A ^ j *ᵥ x) ih).2
  have hmem : x ∈ observationKernel A C n := (mem_observationKernel_iff A C x n).2 (fun j => by
    rw [outputAt_eq_power]
    exact (observerGram_kernel_step A C α hn hG (A ^ (j : ℕ) *ᵥ x) (hpowers j)).1)
  rw [hObs, Submodule.mem_bot] at hmem
  exact hx hmem

/-- The observer gain yields the exact Lyapunov equation for the error generator.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_error_balance (α : ℝ) (hn : 0 < n) (hα : ‖A‖ < α)
    (hObs : observationKernel A C n = ⊥) :
    let P := observerGram A C α
    let F := A - observerGramGain A C α * C
    Fᵀ * P + P * F = -(2 * α) • P - Cᵀ * C := by
  let P := observerGram A C α
  let L := observerGramGain A C α
  let F := A - L * C
  have hP : P.PosDef := observerGram_posDef A C α hn hα hObs
  have hPt : Pᵀ = P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
  have hPL : P * L = Cᵀ := by
    change P * (P⁻¹ * Cᵀ) = Cᵀ
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), Matrix.one_mul]
  have hLP : Lᵀ * P = C := by
    simpa only [Matrix.transpose_mul, hPt, Matrix.transpose_transpose] using congrArg Matrix.transpose hPL
  have he := observerGram_equation A C α hn (observerShiftedMatrix_neg_hurwitz A α hα hn)
  change (A + α • 1)ᵀ * P + P * (A + α • 1) = Cᵀ * C at he
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one] at he
  have hA : Aᵀ * P + P * A = Cᵀ * C - (2 * α) • P := by
    have h := congrArg (· - (2 * α) • P) he
    simp only [two_mul, add_smul] at h ⊢
    exact (show Aᵀ * P + P * A = Aᵀ * P + α • P + (P * A + α • P) - (α • P + α • P) by abel).trans h
  have hl : (L * C)ᵀ * P = Cᵀ * C := by rw [Matrix.transpose_mul, Matrix.mul_assoc, hLP]
  have hr : P * (L * C) = Cᵀ * C := by rw [← Matrix.mul_assoc, hPL]
  change Fᵀ * P + P * F = -(2 * α) • P - Cᵀ * C
  calc
    _ = Aᵀ * P + P * A - Cᵀ * C - Cᵀ * C := by
      rw [show F = A - L * C from rfl, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hl, hr]
      abel
    _ = _ := by rw [hA, neg_smul]; abel

/-- The Euclidean representation of the quadratic energy used in the observer estimate.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
def observerQuadraticEnergy (P : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪z, P.toEuclideanLin z⟫_ℝ

/-- The observer energy agrees with the source's matrix quadratic form.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerQuadraticEnergy_eq (P : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    observerQuadraticEnergy P z = WithLp.ofLp z ⬝ᵥ (P *ᵥ WithLp.ofLp z) := by
  simpa only [observerQuadraticEnergy, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
    using EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) z (P.toEuclideanLin z)

/-- The Gram energy of every error trajectory decays at the rate in the theorem.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_error_energy_bound (α : ℝ) (hn : 0 < n) (hα : ‖A‖ < α)
    (hObs : observationKernel A C n = ⊥) (e : ℝ → EuclideanSpace ℝ (Fin n))
    (he : ∀ t ≥ 0, HasDerivAt e ((A - observerGramGain A C α * C).toEuclideanLin (e t)) t)
    (t : ℝ) (ht : 0 ≤ t) :
    observerQuadraticEnergy (observerGram A C α) (e t) ≤
      Real.exp (-(2 * α) * t) * observerQuadraticEnergy (observerGram A C α) (e 0) := by
  let P := observerGram A C α
  let F := A - observerGramGain A C α * C
  let Q := Cᵀ * C
  let V (s : ℝ) := observerQuadraticEnergy P (e s)
  let W (s : ℝ) := Real.exp (2 * α * s) * V s
  have hbal : Fᵀ * P + P * F = -(2 * α) • P - Q := observerGram_error_balance A C α hn hα hObs
  have hQ : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)).conjTranspose_mul_mul_same C
  have hnonneg (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ observerQuadraticEnergy Q z := by
    rw [observerQuadraticEnergy_eq]
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (WithLp.ofLp z)
  have hV (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt V (-(2 * α) * V s - observerQuadraticEnergy Q (e s)) s := by
    let z := e s
    let Pmap := P.toEuclideanLin.toContinuousLinearMap
    have hx : HasDerivAt e (F.toEuclideanLin z) s := he s hs
    have hpx := Pmap.hasFDerivAt.comp_hasDerivAt s hx
    have hsum : ⟪z, P.toEuclideanLin (F.toEuclideanLin z)⟫_ℝ +
          ⟪F.toEuclideanLin z, P.toEuclideanLin z⟫_ℝ =
        -(2 * α) * V s - observerQuadraticEnergy Q z := by
      have hm (M N : Matrix (Fin n) (Fin n) ℝ) :
          M.toEuclideanLin (N.toEuclideanLin z) = (M * N).toEuclideanLin z := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have had : F.toEuclideanLin.adjoint = Fᵀ.toEuclideanLin :=
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) F).symm.trans
          (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.toEuclideanLin)
            (Matrix.conjTranspose_eq_transpose_of_trivial F))
      rw [← LinearMap.adjoint_inner_right (𝕜 := ℝ) F.toEuclideanLin z (P.toEuclideanLin z), had,
        ← inner_add_right, hm, hm, ← LinearMap.add_apply, ← map_add, add_comm (P * F), hbal,
        map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, inner_smul_right]
      rfl
    rw [← hsum]
    exact HasDerivAt.inner ℝ hx hpx
  have hW (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt W (-(Real.exp (2 * α * s)) * observerQuadraticEnergy Q (e s)) s := by
    have hlin : HasDerivAt (fun u : ℝ => 2 * α * u) (2 * α) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * α)
    have hExp := (Real.hasDerivAt_exp (2 * α * s)).comp s hlin
    convert hExp.mul (hV s hs) using 1
    simp only [Function.comp_apply]
    ring
  have hanti : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (hW s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hW s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hW s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (hnonneg _)
  have hWt : W t ≤ V 0 := by simpa [W] using hanti (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hExp : Real.exp (-(2 * α) * t) * Real.exp (2 * α * t) = 1 := by
    rw [← Real.exp_add, show -(2 * α) * t + 2 * α * t = 0 by ring, Real.exp_zero]
  change V t ≤ Real.exp (-(2 * α) * t) * V 0
  calc
    _ = Real.exp (-(2 * α) * t) * W t := by unfold W; rw [← mul_assoc, hExp, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWt (Real.exp_pos _).le

/-- The Gram gain makes the entire observable error generator Hurwitz.
Math Workspace anchor: h-08d5e2a9fdd9c7da. -/
theorem observerGram_error_hurwitz (α : ℝ) (hn : 0 < n) (hα : ‖A‖ < α)
    (hObs : observationKernel A C n = ⊥) : IsHurwitz (A - observerGramGain A C α * C) := by
  let P := observerGram A C α
  let Q := Cᵀ * C
  have hP : P.PosDef := observerGram_posDef A C α hn hα hObs
  have hQ : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)).conjTranspose_mul_mul_same C
  have hαp : 0 < α := (norm_nonneg A).trans_lt hα
  have hs : ((2 * α) • P).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hP.1.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by positivity) (hP.dotProduct_mulVec_pos hx)
  refine (isHurwitz_iff_positiveLyapunov_solution _ hn).2
    ⟨P, (2 * α) • P + Q, hP, hs.add_posSemidef hQ, ?_⟩
  simpa only [neg_add, neg_smul, sub_eq_add_neg] using observerGram_error_balance A C α hn hα hObs

end

end MathLibrary.MathematicalControl
