import MathLibrary.OpticalCoherence.DisplacedProjectionIntensity
import MathLibrary.OpticalCoherence.SumDifferencePortExposure
import Mathlib.Analysis.Matrix.PosDef

open MeasureTheory ProbabilityTheory Filter InnerProductSpace Matrix
open scoped ComplexConjugate ComplexOrder ProbabilityTheory BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

def quadraticFieldCoordinates (b : HilbertBasis ι ℂ H) (x : H) (i : ι) : ℂ := inner ℂ (b i) x

def quadraticFieldCovariance (b : HilbertBasis ι ℂ H) (μ : Measure Ω) (A : Ω → H) : Matrix ι ι ℂ :=
  Matrix.of fun i j => inner ℂ (b i) (covariance μ A (b j))

/-- The quadratic reading `x* P x` in the supplied finite orthonormal basis. -/
def quadraticFieldExposure (b : HilbertBasis ι ℂ H) (P : Matrix ι ι ℂ) (x : H) : ℝ :=
  (star (quadraticFieldCoordinates b x) ⬝ᵥ P *ᵥ quadraticFieldCoordinates b x).re

private def rowProjectionVector (b : HilbertBasis ι ℂ H) (L : Matrix ι ι ℂ) (i : ι) : H :=
  ∑ k, conj (L i k) • b k

omit [CompleteSpace H] [DecidableEq ι] in
private theorem rowProjection_inner (b : HilbertBasis ι ℂ H) (L : Matrix ι ι ℂ) (i : ι) (x : H) :
    inner ℂ (rowProjectionVector b L i) x = (L *ᵥ quadraticFieldCoordinates b x) i := by
  unfold rowProjectionVector Matrix.mulVec dotProduct quadraticFieldCoordinates
  simp [sum_inner, inner_smul_left]

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
private theorem covariance_matrix_hermitian (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : MemLp A 2 μ) :
    (quadraticFieldCovariance b μ A)ᴴ = quadraticFieldCovariance b μ A := by
  ext i j
  change conj (inner ℂ (b j) (covariance μ A (b i))) = inner ℂ (b i) (covariance μ A (b j))
  rw [covariance_weak_form hA (b i) (b j), covariance_weak_form hA (b j) (b i)]
  calc
    _ = ∫ ω, conj (inner ℂ (b j) (A ω) * inner ℂ (A ω) (b i)) ∂μ := integral_conj.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [map_mul, inner_conj_symm]
      exact mul_comm _ _)

omit [CompleteSpace H] [DecidableEq ι] [IsProbabilityMeasure μ] in
private theorem rowProjection_covariance (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (L M : Matrix ι ι ℂ) (i j : ι) :
    inner ℂ (rowProjectionVector b L i) (covariance μ A (rowProjectionVector b M j)) =
      (L * quadraticFieldCovariance b μ A * Mᴴ) i j := by
  rw [rowProjection_inner, Matrix.mul_assoc]
  unfold Matrix.mulVec dotProduct
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  unfold rowProjectionVector quadraticFieldCoordinates
  rw [map_sum, inner_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, inner_smul_right, Matrix.conjTranspose_apply]
  exact mul_comm _ _

omit [CompleteSpace H] [DecidableEq ι] in
private theorem quadraticFieldExposure_gram (b : HilbertBasis ι ℂ H) (L : Matrix ι ι ℂ) (x : H) :
    quadraticFieldExposure b (Lᴴ * L) x = ∑ i, ‖inner ℂ (rowProjectionVector b L i) x‖ ^ 2 := by
  unfold quadraticFieldExposure
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  simp_rw [rowProjection_inner]
  change Complex.reCLM (dotProduct (star (L *ᵥ quadraticFieldCoordinates b x)) (L *ᵥ quadraticFieldCoordinates b x)) = _
  rw [dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let z := (L *ᵥ quadraticFieldCoordinates b x) i
  change (conj z * z).re = ‖z‖ ^ 2
  rw [Complex.sq_norm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private theorem projection_intensity_memLp {A : Ω → H} (hA : ProperHilbertGaussian μ A) (u m : H) :
    MemLp (fun ω => ‖inner ℂ u (m + A ω)‖ ^ 2) 2 μ := by
  have hPair : HasGaussianLaw (fun ω => (fieldScalarCoord A u 0 ω, fieldScalarCoord A u 1 ω)) μ :=
    hA.jointlyGaussian.hasGaussianLaw_prodMk (s := (u, 0)) (t := (u, 1))
  have hProj : HasGaussianLaw (fun ω => inner ℂ u (A ω)) μ :=
    hPair.map Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have h := (sumDifferencePortExposure_memLp hProj (inner ℂ u m)).const_smul (2 : ℝ)
  convert h using 1
  funext ω
  rw [inner_add_right]
  change ‖inner ℂ u m + inner ℂ u (A ω)‖ ^ 2 = 2 * (‖inner ℂ u m + inner ℂ u (A ω)‖ ^ 2 / 2)
  ring

omit [DecidableEq ι] in
private theorem trace_cross_gram (L M K : Matrix ι ι ℂ) (hK : Kᴴ = K) :
    Matrix.trace (Lᴴ * L * K * (Mᴴ * M) * K) = (↑(∑ i, ∑ j, ‖(L * K * Mᴴ) i j‖ ^ 2) : ℂ) := by
  let C := L * K * Mᴴ
  have hTrace : Matrix.trace (Lᴴ * L * K * (Mᴴ * M) * K) = Matrix.trace (C * Cᴴ) := by
    unfold C
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hK]
    have hMove : L * K * Mᴴ * (M * (K * Lᴴ)) = (L * K * (Mᴴ * M) * K) * Lᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hMove, Matrix.trace_mul_comm (L * K * (Mᴴ * M) * K) Lᴴ]
    simp only [Matrix.mul_assoc]
  rw [hTrace, Matrix.trace, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (C * Cᴴ) i i = _
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply]
  change C i j * conj (C i j) = (↑(‖C i j‖ ^ 2) : ℂ)
  rw [Complex.sq_norm, Complex.mul_conj]

omit [DecidableEq ι] in
private theorem displacement_cross_gram (L M K : Matrix ι ι ℂ) (z : ι → ℂ) :
    (star z ⬝ᵥ (Lᴴ * L * K * (Mᴴ * M)) *ᵥ z).re =
      ∑ i, ∑ j, (conj ((L *ᵥ z) i) * (L * K * Mᴴ) i j * (M *ᵥ z) j).re := by
  let C := L * K * Mᴴ
  have hDot : star z ⬝ᵥ (Lᴴ * L * K * (Mᴴ * M)) *ᵥ z =
      star (L *ᵥ z) ⬝ᵥ C *ᵥ (M *ᵥ z) := by
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    unfold C
    simp only [Matrix.mul_assoc]
  rw [hDot]
  change Complex.reCLM (star (L *ᵥ z) ⬝ᵥ C *ᵥ (M *ᵥ z)) = _
  rw [dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (conj ((L *ᵥ z) i) * (C i j * (M *ᵥ z) j)).re = _
  rw [mul_assoc]
  rfl

private theorem positive_matrix_gram {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    ∃ L : Matrix ι ι ℂ, P = Lᴴ * L := by
  let U : Matrix ι ι ℂ := hP.isHermitian.eigenvectorUnitary
  let d (i : ι) := hP.isHermitian.eigenvalues i
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (√(d i) : ℂ)
  have hDiag : Dᴴ = D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hSquare : D * D = Matrix.diagonal fun i => (d i : ℂ) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hP.eigenvalues_nonneg i)]
  have hSpectral : P = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d] using hP.isHermitian.spectral_theorem
  refine ⟨D * Uᴴ, ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hDiag, hSpectral, ← hSquare]
  simp only [Matrix.mul_assoc]

/-- Math Workspace anchor: h-f883fa58b46acb7d.
Proposition 15.2 for the actual quadratic readings of any two positive
semidefinite forms, with the thermal trace term nonnegative. -/
theorem displaced_quadratic_exposure_covariance_source (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (m : H) (P B : Matrix ι ι ℂ)
    (hP : P.PosSemidef) (hB : B.PosSemidef) :
    let K := quadraticFieldCovariance b μ A
    let z := quadraticFieldCoordinates b m
    let Q₁ := fun ω => quadraticFieldExposure b P (m + A ω)
    let Q₂ := fun ω => quadraticFieldExposure b B (m + A ω)
    cov[Q₁, Q₂; μ] = (Matrix.trace (P * K * B * K)).re +
      2 * (star z ⬝ᵥ (P * K * B) *ᵥ z).re ∧
    (Matrix.trace (P * K * B * K)).im = 0 ∧
    0 ≤ (Matrix.trace (P * K * B * K)).re ∧ (m = 0 → 0 ≤ cov[Q₁, Q₂; μ]) := by
  obtain ⟨L, hL⟩ := positive_matrix_gram hP
  obtain ⟨M, hM⟩ := positive_matrix_gram hB
  let K := quadraticFieldCovariance b μ A
  let z := quadraticFieldCoordinates b m
  have hTube₁ (i : ι) : MemLp (fun ω => ‖inner ℂ (rowProjectionVector b L i) (m + A ω)‖ ^ 2) 2 μ :=
    projection_intensity_memLp hA (rowProjectionVector b L i) m
  have hTube₂ (j : ι) : MemLp (fun ω => ‖inner ℂ (rowProjectionVector b M j) (m + A ω)‖ ^ 2) 2 μ :=
    projection_intensity_memLp hA (rowProjectionVector b M j) m
  have hC : cov[fun ω => quadraticFieldExposure b P (m + A ω), fun ω => quadraticFieldExposure b B (m + A ω); μ] =
      (Matrix.trace (P * K * B * K)).re + 2 * (star z ⬝ᵥ (P * K * B) *ᵥ z).re := by
    simp_rw [hL, hM, quadraticFieldExposure_gram]
    rw [covariance_fun_sum_fun_sum hTube₁ hTube₂,
      trace_cross_gram L M K (covariance_matrix_hermitian b hA.memLp), Complex.ofReal_re,
      displacement_cross_gram L M K z]
    have hOne (i j : ι) := (displaced_projection_intensity_exercise hA
      (rowProjectionVector b L i) (rowProjectionVector b M j) m).1
    simp_rw [hOne, rowProjection_covariance, rowProjection_inner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hTrace := trace_cross_gram L M K (covariance_matrix_hermitian b hA.memLp)
  have hImag : (Matrix.trace (P * K * B * K)).im = 0 := by
    rw [hL, hM, hTrace, Complex.ofReal_im]
  have hNonnegTrace : 0 ≤ (Matrix.trace (P * K * B * K)).re := by
    rw [hL, hM, hTrace, Complex.ofReal_re]
    positivity
  refine ⟨hC, hImag, hNonnegTrace, ?_⟩
  intro hm
  have hz : z = 0 := by funext i; simp [z, quadraticFieldCoordinates, hm]
  rw [hC, hz]
  simpa using hNonnegTrace

end MathLibrary.OpticalCoherence
