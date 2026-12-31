import MathLibrary.MathematicalControl.ContinuousReachability
import Mathlib.Analysis.Matrix.PosDef

namespace MathLibrary.MathematicalControl

open Matrix MeasureTheory NormedSpace Set Unitary WithLp
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

private abbrev EnergyControls (m : ℕ) (T : ℝ) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc 0 T))

private def spectralReciprocal (r : ℝ) : ℝ := if 0 < r then r⁻¹ else 0

/-- The Gramian pseudoinverse in an orthonormal eigenbasis, reciprocating positive eigenvalues.
Math Workspace anchor: h-52528a2c27c41fa1 -/
def horizonGramianPseudoinverse (T : ℝ) (hT : 0 ≤ T) : Matrix (Fin n) (Fin n) ℝ :=
  let h := (horizonGramian_posSemidef A B T hT).1
  Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
    (Matrix.diagonal (spectralReciprocal ∘ h.eigenvalues))

/-- The Gramian followed by its pseudoinverse and then the Gramian equals the Gramian.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonGramian_pseudoinverse_inner_inverse (T : ℝ) (hT : 0 ≤ T) :
    horizonGramian A B T * horizonGramianPseudoinverse A B T hT * horizonGramian A B T =
      horizonGramian A B T := by
  let G := horizonGramian A B T
  let hG := horizonGramian_posSemidef A B T hT
  let U := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hG.1.eigenvectorUnitary
  let eigenvalues := hG.1.eigenvalues
  have hG' : G = U (Matrix.diagonal eigenvalues) := hG.1.spectral_theorem
  change G * U (Matrix.diagonal (spectralReciprocal ∘ eigenvalues)) * G = G
  rw [hG', ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  have hli : 0 ≤ eigenvalues i := hG.eigenvalues_nonneg i
  by_cases hp : 0 < eigenvalues i
  · simp [spectralReciprocal, hp, hp.ne']
  · have hz : eigenvalues i = 0 := le_antisymm (le_of_not_gt hp) hli
    simp [hz]

/-- The control obtained by applying the adjoint to the Gramian pseudoinverse of the displacement.
Math Workspace anchor: h-52528a2c27c41fa1 -/
def horizonMinimumControl (T : ℝ) (hT : 0 ≤ T) (d : EuclideanSpace ℝ (Fin n)) :
    EnergyControls m T :=
  (horizonInputOperator A B T).adjoint ((horizonGramianPseudoinverse A B T hT).toEuclideanLin d)

/-- The minimum control is given a.e. by the transposed response acting on the pseudoinverse.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonMinimumControl_formula (T : ℝ) (hT : 0 ≤ T) (d : EuclideanSpace ℝ (Fin n)) :
    horizonMinimumControl A B T hT d =ᵐ[volume.restrict (Ioc 0 T)]
      fun s => toLp 2 (Bᵀ *ᵥ (exp ((T - s) • Aᵀ) *ᵥ
        (horizonGramianPseudoinverse A B T hT *ᵥ WithLp.ofLp d))) := by
  let v := (horizonGramianPseudoinverse A B T hT).toEuclideanLin d
  filter_upwards [horizonInputOperator_adjoint_ae A B T v] with s hs
  apply WithLp.ofLp_injective 2
  change WithLp.ofLp ((horizonInputOperator A B T).adjoint v s) =
    Bᵀ *ᵥ (exp ((T - s) • Aᵀ) *ᵥ WithLp.ofLp v)
  rw [hs, reachabilityAdjointSignal_transpose]

/-- The pseudoinverse control reaches every displacement in the range of the Gramian.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonMinimumControl_reaches (T : ℝ) (hT : 0 ≤ T) (d : EuclideanSpace ℝ (Fin n))
    (hd : d ∈ (horizonGramian A B T).toEuclideanLin.range) :
    horizonInputOperator A B T (horizonMinimumControl A B T hT d) = d := by
  obtain ⟨v, hv⟩ := hd
  rw [← hv, horizonMinimumControl]
  let G := (horizonGramian A B T).toEuclideanLin
  let P := (horizonGramianPseudoinverse A B T hT).toEuclideanLin
  let W := horizonInputOperator A B T
  have hOp : W (W.adjoint (P (G v))) = G (P (G v)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L (P (G v)))
      (horizonInputOperator_gramian A B T hT)
  change W (W.adjoint (P (G v))) = G v
  rw [hOp]
  unfold G P
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    horizonGramian_pseudoinverse_inner_inverse]

private theorem horizonControlCost_eq_norm_sq (T : ℝ) (u : EnergyControls m T) :
    horizonControlCost T u = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, horizonControlCost]
  simp only [real_inner_self_eq_norm_sq]

/-- Adding any feasible perturbation adds exactly its squared Hilbert-space norm to the energy.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonMinimumControl_energy_decomposition (T : ℝ) (hT : 0 ≤ T)
    (d : EuclideanSpace ℝ (Fin n)) (hd : d ∈ (horizonGramian A B T).toEuclideanLin.range)
    (u : EnergyControls m T) (hu : horizonInputOperator A B T u = d) :
    horizonControlCost T u = horizonControlCost T (horizonMinimumControl A B T hT d) +
      ‖u - horizonMinimumControl A B T hT d‖ ^ 2 := by
  let W := horizonInputOperator A B T
  let u₀ := horizonMinimumControl A B T hT d
  let w := u - u₀
  have hw : W w = 0 := by
    rw [show W w = W u - W u₀ from map_sub W _ _, hu,
      horizonMinimumControl_reaches A B T hT d hd, sub_self]
  have horth : ⟪u₀, w⟫_ℝ = 0 := by
    change ⟪W.adjoint ((horizonGramianPseudoinverse A B T hT).toEuclideanLin d), w⟫_ℝ = 0
    rw [W.adjoint_inner_left, hw, inner_zero_right]
  have he : u₀ + w = u := by
    dsimp only [w]
    abel
  rw [horizonControlCost_eq_norm_sq, horizonControlCost_eq_norm_sq]
  refine (congrArg (fun a : EnergyControls m T => ‖a‖ ^ 2) he.symm).trans ?_
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth

/-- Feasible controls have no smaller cost and equality specifies a unique L² control.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonMinimumControl_optimal (T : ℝ) (hT : 0 ≤ T) (d : EuclideanSpace ℝ (Fin n))
    (hd : d ∈ (horizonGramian A B T).toEuclideanLin.range) (u : EnergyControls m T)
    (hu : horizonInputOperator A B T u = d) :
    horizonControlCost T (horizonMinimumControl A B T hT d) ≤ horizonControlCost T u ∧
      (horizonControlCost T u = horizonControlCost T (horizonMinimumControl A B T hT d) ↔
        u = horizonMinimumControl A B T hT d) := by
  have h := horizonMinimumControl_energy_decomposition A B T hT d hd u hu
  constructor
  · rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · constructor
    · intro he
      have hz : ‖u - horizonMinimumControl A B T hT d‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    · rintro rfl
      rfl

/-- The attained squared cost is the quadratic form of the Gramian pseudoinverse.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonMinimumControl_cost (T : ℝ) (hT : 0 ≤ T) (d : EuclideanSpace ℝ (Fin n))
    (hd : d ∈ (horizonGramian A B T).toEuclideanLin.range) :
    horizonControlCost T (horizonMinimumControl A B T hT d) =
      WithLp.ofLp d ⬝ᵥ (horizonGramianPseudoinverse A B T hT *ᵥ WithLp.ofLp d) := by
  let v := (horizonGramianPseudoinverse A B T hT).toEuclideanLin d
  let u₀ := horizonMinimumControl A B T hT d
  let W := horizonInputOperator A B T
  have hreach : W u₀ = d := horizonMinimumControl_reaches A B T hT d hd
  calc
    _ = ⟪u₀, u₀⟫_ℝ := (horizonControlCost_eq_norm_sq T u₀).trans (real_inner_self_eq_norm_sq _).symm
    _ = ⟪v, W u₀⟫_ℝ := W.adjoint_inner_left u₀ v
    _ = ⟪v, d⟫_ℝ := by rw [hreach]
    _ = _ := by
      simpa only [v, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial] using
        EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) v d

/-- A control meets the prescribed endpoint exactly when it attains the required displacement.
Math Workspace anchor: h-52528a2c27c41fa1 -/
theorem horizonInputOperator_endpoint_iff (T : ℝ) (hT : 0 ≤ T) (x₀ y : Fin n → ℝ)
    (u : EnergyControls m T) :
    continuousControlState A B x₀ u T = y ↔
      horizonInputOperator A B T u = toLp 2 (y - exp (T • A) *ᵥ x₀) := by
  rw [continuousControlState_formula A B T hT x₀ u (Lp.memLp u) T ⟨hT, le_rfl⟩,
    ← horizonInputOperator_apply]
  constructor
  · intro he
    apply WithLp.ofLp_injective 2
    change WithLp.ofLp (horizonInputOperator A B T u) = y - exp (T • A) *ᵥ x₀
    apply eq_sub_iff_add_eq.mpr
    rwa [add_comm]
  · intro he
    rw [he, WithLp.ofLp_toLp, add_comm, sub_add_cancel]

end

end MathLibrary.MathematicalControl
