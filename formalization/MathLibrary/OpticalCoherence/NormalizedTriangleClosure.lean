import MathLibrary.OpticalCoherence.GaussianIntensityMoments
import MathLibrary.OpticalCoherence.GaussianPhaseAmbiguity
import MathLibrary.OpticalCoherence.TrianglePSDExamples

open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder Matrix

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The normalized coherence matrix of three actual complex optical channels. -/
def normalizedOpticalTriangle (μ : Measure Ω) (A : Ω → EuclideanSpace ℂ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => normalizedOpticalCoherence μ (fun p => (A p).ofLp i) (fun p => (A p).ofLp j)

private theorem normalizedOpticalTriangle_psd (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : MemLp A 2 μ)
    (hI : ∀ i, 0 < intensity μ (fun p => (A p).ofLp i)) : (normalizedOpticalTriangle μ A).PosSemidef := by
  let d (i : Fin 3) := (↑(Real.sqrt (intensity μ (fun p => (A p).ofLp i))) : ℂ)⁻¹
  let D := Matrix.diagonal d
  have hD : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, d, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hM : normalizedOpticalTriangle μ A = D * finiteRowCovariance μ A * D := by
    ext i j
    unfold D
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change normalizedOpticalCoherence μ (fun p => (A p).ofLp i) (fun p => (A p).ofLp j) =
      d i * cross μ (fun p => (A p).ofLp i) (fun p => (A p).ofLp j) * d j
    rw [normalizedOpticalCoherence, Real.sqrt_mul (hI i).le, Complex.ofReal_mul, div_eq_mul_inv, _root_.mul_inv_rev]
    unfold d
    ring
  rw [hM]
  simpa only [hD] using (finite_row_cov_psd A hA).mul_mul_conjTranspose_same D

private theorem normalizedOpticalTriangle_as_triangle (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : MemLp A 2 μ)
    (hI : ∀ i, 0 < intensity μ (fun p => (A p).ofLp i)) :
    let Γ := normalizedOpticalTriangle μ A
    Γ = triangleMatrix (Γ 0 1) (Γ 1 2) (Γ 0 2) := by
  let Γ := normalizedOpticalTriangle μ A
  have hHerm := (normalizedOpticalTriangle_psd A hA hI).isHermitian
  have hDiag (i : Fin 3) : Γ i i = 1 := by
    change normalizedOpticalCoherence μ (fun p => (A p).ofLp i) (fun p => (A p).ofLp i) = _
    rw [normalizedOpticalCoherence, cross_self, ← pow_two, Real.sqrt_sq (hI i).le]
    exact div_self (Complex.ofReal_ne_zero.mpr (hI i).ne')
  have h10 : Γ 1 0 = conj (Γ 0 1) := (hHerm.apply 1 0).symm
  have h20 : Γ 2 0 = conj (Γ 0 2) := (hHerm.apply 2 0).symm
  have h21 : Γ 2 1 = conj (Γ 1 2) := (hHerm.apply 2 1).symm
  change Γ = triangleMatrix (Γ 0 1) (Γ 1 2) (Γ 0 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangleMatrix, hDiag, h10, h20, h21]

/-- Math Workspace anchor: h-730a1d74e4e85994.
Equation 8.3 for the actual normalized covariance of three optical channels. -/
theorem normalizedOpticalTriangle_determinant (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : MemLp A 2 μ)
    (hI : ∀ i, 0 < intensity μ (fun p => (A p).ofLp i)) :
    let Γ := normalizedOpticalTriangle μ A
    0 ≤ Γ.det.re ∧ Γ.det =
      ((1 - ‖Γ 0 1‖ ^ 2 - ‖Γ 1 2‖ ^ 2 - ‖Γ 2 0‖ ^ 2 + 2 * (triangleLoopProduct Γ).re : ℝ) : ℂ) := by
  let Γ := normalizedOpticalTriangle μ A
  have hps := normalizedOpticalTriangle_psd A hA hI
  have hHerm := hps.isHermitian
  have h20 : Γ 2 0 = conj (Γ 0 2) := (hHerm.apply 2 0).symm
  refine ⟨(Complex.nonneg_iff.mp hps.det_nonneg).1, ?_⟩
  change Γ.det =
    ((1 - ‖Γ 0 1‖ ^ 2 - ‖Γ 1 2‖ ^ 2 - ‖Γ 2 0‖ ^ 2 + 2 * (triangleLoopProduct Γ).re : ℝ) : ℂ)
  calc
    _ = (triangleMatrix (Γ 0 1) (Γ 1 2) (Γ 0 2)).det :=
      congrArg Matrix.det (normalizedOpticalTriangle_as_triangle A hA hI)
    _ = _ := by simp only [triangle_det_formula, Complex.normSq_eq_norm_sq,
      triangleLoopProduct, h20, Complex.norm_conj]

/-- Math Workspace anchor: h-730a1d74e4e85994.
When all three actual baselines have magnitude four fifths, the closure cosine
has the stated lower bound. -/
theorem normalizedOpticalTriangle_fourFifths_bound (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : MemLp A 2 μ)
    (hI : ∀ i, 0 < intensity μ (fun p => (A p).ofLp i)) :
    let Γ := normalizedOpticalTriangle μ A
    ‖Γ 0 1‖ = 4 / 5 → ‖Γ 1 2‖ = 4 / 5 → ‖Γ 2 0‖ = 4 / 5 →
      115 / 128 ≤ Real.cos (Complex.arg (triangleLoopProduct Γ)) := by
  let Γ := normalizedOpticalTriangle μ A
  change ‖Γ 0 1‖ = 4 / 5 → ‖Γ 1 2‖ = 4 / 5 → ‖Γ 2 0‖ = 4 / 5 → _
  intro h₁ h₂ h₃
  have hNorm : ‖triangleLoopProduct Γ‖ = (4 / 5) ^ 3 := by
    simp only [triangleLoopProduct, norm_mul, h₁, h₂, h₃]
    ring
  obtain ⟨hNonneg, hDet⟩ := normalizedOpticalTriangle_determinant A hA hI
  change 0 ≤ Γ.det.re at hNonneg
  change Γ.det = _ at hDet
  rw [hDet, Complex.ofReal_re, h₁, h₂, h₃, ← Complex.norm_mul_cos_arg, hNorm] at hNonneg
  nlinarith

/-- Math Workspace anchor: h-a20fe5e0be2e97d8.
Math Workspace anchor: h-cbd191d1dc02e1a6.
The matrix constructed by the paired solution has its exact determinant and
is positive semidefinite precisely at the stated threshold. -/
theorem opticalFourFifths_constructed (φ : ℝ) :
    let M := triangleMatrix (4 / 5) (4 / 5) ((4 / 5 : ℂ) * conj (triangleUnit φ))
    M.det = ((-23 / 25 + (128 / 125) * Real.cos φ : ℝ) : ℂ) ∧
      (M.PosSemidef ↔ 115 / 128 ≤ Real.cos φ) := by
  let c : ℂ := (4 / 5 : ℂ) * conj (triangleUnit φ)
  let M := triangleMatrix (4 / 5) (4 / 5) c
  have hr : ‖(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num [norm_div]
  have hc : ‖c‖ = 4 / 5 := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_conj, triangle_unit_norm, mul_one, hr]
  have he : ((4 / 5 : ℂ) * (4 / 5 : ℂ) * conj c).re = (64 / 125) * Real.cos φ := by
    simp [c, triangleUnit, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.div_re, Complex.div_im, Complex.cos_ofReal_re]
    ring
  have hDet : M.det = ((-23 / 25 + (128 / 125) * Real.cos φ : ℝ) : ℂ) := by
    dsimp only [M]
    simp only [triangle_det_formula, Complex.normSq_eq_norm_sq, hr, hc, he]
    congr 1
    ring
  refine ⟨hDet, ?_⟩
  change (triangleMatrix (4 / 5) (4 / 5) c).PosSemidef ↔ _
  rw [triangle_psd_iff_nonnegative_det _ _ _ (by rw [hr]; norm_num) (by rw [hr]; norm_num)]
  change 0 ≤ M.det ↔ _
  rw [hDet, Complex.nonneg_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  constructor <;> intro h <;> linarith

/-- Math Workspace anchor: h-a20fe5e0be2e97d8.
Math Workspace anchor: h-cbd191d1dc02e1a6.
The exact necessity and sufficiency for a closure angle modulo a full turn. -/
theorem opticalFourFifths_phase_feasible (φ : Real.Angle) :
    (∃ a b c : ℂ, ‖a‖ = 4 / 5 ∧ ‖b‖ = 4 / 5 ∧ ‖c‖ = 4 / 5 ∧
      (Complex.arg (a * b * conj c) : Real.Angle) = φ ∧ (triangleMatrix a b c).PosSemidef) ↔
        115 / 128 ≤ Real.Angle.cos φ := by
  let r : ℝ := 4 / 5
  have hr : 0 < r := by norm_num [r]
  have hr₁ : r ≤ 1 := by norm_num [r]
  have h := triangle_angle_exists_iff r r r φ.toReal hr hr hr hr₁ hr₁ φ.toReal_mem_Ioc
  have hThreshold : triangleThreshold r r r = 115 / 128 := by norm_num [triangleThreshold, r]
  rw [hThreshold, Real.Angle.cos_toReal] at h
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hArg, hP⟩
    have hArg' := congrArg Real.Angle.toReal hArg
    rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _)] at hArg'
    exact h.mp ⟨a, b, c, ha, hb, hc, hArg', hP⟩
  · intro hCos
    obtain ⟨a, b, c, ha, hb, hc, hArg, hP⟩ := h.mpr hCos
    refine ⟨a, b, c, ha, hb, hc, ?_, hP⟩
    rw [hArg, Real.Angle.coe_toReal]

end MathLibrary.OpticalCoherence
