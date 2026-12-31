import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace MathLibrary.MathematicalControl

open Filter Matrix NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

variable {n : ℕ}

private abbrev ComplexMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def complexMatrixAction (v : Fin n → ℂ) : ComplexMatrix n →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }

private theorem matrix_exp_mulVec_of_eigenvector (M : ComplexMatrix n) (eig : ℂ)
    (v : Fin n → ℂ) (hv : M *ᵥ v = eig • v) :
    exp M *ᵥ v = exp eig • v := by
  have hp (k : ℕ) : M ^ k *ᵥ v = eig ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  let L := complexMatrixAction v
  let C := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  change L (exp M) = C (exp eig)
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ,
    L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) M),
    C.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) eig)]
  congr 1
  funext k
  rw [map_smul, map_smul]
  exact congrArg (fun x => ((k.factorial : ℂ)⁻¹) • x) (hp k)

private theorem matrix_hasEigenvalue_iff (M : ComplexMatrix n) (eig : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' M) eig ↔ eig ∈ spectrum ℂ M := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, AlgEquiv.spectrum_eq]

private theorem matrix_exp_common_eigenvalue (M : ComplexMatrix n) (z : ℂ)
    (hz : z ∈ spectrum ℂ (exp M)) :
    ∃ eig ∈ spectrum ℂ M, z = exp eig := by
  let A : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' M
  let E : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' (exp M)
  let W := E.eigenspace z
  have hnonbot : W ≠ ⊥ := (matrix_hasEigenvalue_iff (exp M) z).2 hz
  obtain ⟨w, hmem, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonbot
  letI : Nontrivial W := ⟨⟨⟨w, hmem⟩, 0, fun h => hw (congrArg Subtype.val h)⟩⟩
  have hcomm : Commute A E := ((Commute.refl M).exp_right).map Matrix.toLinAlgEquiv'
  have hInvariant : ∀ v ∈ W, A v ∈ W := by
    intro v hv
    change v ∈ E.eigenspace z at hv
    change A v ∈ E.eigenspace z
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hc : E (A v) = A (E v) := congrArg (fun f : Module.End ℂ (Fin n → ℂ) => f v) hcomm.eq.symm
    rw [hc, hv, map_smul]
  let R : Module.End ℂ W := A.restrict hInvariant
  obtain ⟨eig, heig⟩ := Module.End.exists_eigenvalue R
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv₀ : (v : Fin n → ℂ) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hvA : A v = eig • (v : Fin n → ℂ) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)
  have hvE : E v = z • (v : Fin n → ℂ) := Module.End.mem_eigenspace_iff.mp v.2
  have hve : A.HasEigenvector eig (v : Fin n → ℂ) := ⟨Module.End.mem_eigenspace_iff.mpr hvA, hv₀⟩
  refine ⟨eig, (matrix_hasEigenvalue_iff M eig).1 (Module.End.hasEigenvalue_of_hasEigenvector hve), ?_⟩
  have he := matrix_exp_mulVec_of_eigenvector M eig (v : Fin n → ℂ) hvA
  exact smul_left_injective ℂ hv₀ (hvE.symm.trans he)

/-- The complex eigenvalues of a matrix exponential are exactly the exponentials of its eigenvalues.
Math Workspace anchor: h-5764054f5675a9e1 -/
theorem matrix_exp_spectrum (M : ComplexMatrix n) :
    spectrum ℂ (exp M) = (exp : ℂ → ℂ) '' spectrum ℂ M := by
  ext z
  constructor
  · intro hz
    obtain ⟨eig, heig, rfl⟩ := matrix_exp_common_eigenvalue M z hz
    exact ⟨eig, heig, rfl⟩
  · rintro ⟨eig, heig, rfl⟩
    exact spectrum.exp_mem_exp M heig

/-- The complexification of a finite real matrix is its entrywise scalar extension.
Math Workspace anchor: h-31a7ed482f35c365 -/
def complexLift (A : Matrix (Fin n) (Fin n) ℝ) : ComplexMatrix n :=
  A.map Complex.ofReal

private def complexLiftCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ComplexMatrix n :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

/-- Entrywise scalar extension commutes with the matrix exponential.
Math Workspace anchor: h-5764054f5675a9e1 -/
theorem complexLift_exp (A : Matrix (Fin n) (Fin n) ℝ) :
    complexLift (exp A) = exp (complexLift A) := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (ComplexMatrix n) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp Complex.ofRealHom.mapMatrix complexLiftCLM.continuous A

/-- Real scalar multiplication extends to multiplication by the associated complex scalar.
Math Workspace anchor: h-5764054f5675a9e1 -/
theorem complexLift_smul (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    complexLift (t • A) = (t : ℂ) • complexLift A := by
  ext i j
  simp [complexLift, smul_eq_mul]

/-- A real generator is Hurwitz when all eigenvalues of its complex matrix have negative real part.
Math Workspace anchor: h-31a7ed482f35c365 -/
def IsHurwitz (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (complexLift A), z.re < 0

/-- Exact sampling sends each complex eigenvalue eig to exp(h eig).
Math Workspace anchor: h-5764054f5675a9e1 -/
theorem sampledSpectrum_image (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hh : 0 < h) :
    spectrum ℂ (complexLift (exp (h • A))) =
      (fun eig : ℂ => Complex.exp ((h : ℂ) * eig)) '' spectrum ℂ (complexLift A) := by
  let u := Units.mk0 (h : ℂ) (Complex.ofReal_ne_zero.mpr hh.ne')
  rw [complexLift_exp, complexLift_smul, matrix_exp_spectrum]
  change (exp : ℂ → ℂ) '' spectrum ℂ (u • complexLift A) = _
  rw [spectrum.unit_smul_eq_smul]
  ext eig
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp [u, Complex.exp_eq_exp_ℂ, smul_eq_mul]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨u • z, ⟨z, hz, rfl⟩, by simp [u, Complex.exp_eq_exp_ℂ, Units.smul_def, smul_eq_mul]⟩

/-- For every positive time step, sampled eigenvalues have modulus less than one exactly for
generators with strictly negative spectral real parts.
Math Workspace anchor: h-5764054f5675a9e1 -/
theorem sampledSpectrum_stable_iff (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hh : 0 < h) :
    (∀ z ∈ spectrum ℂ (complexLift (exp (h • A))), ‖z‖ < 1) ↔ IsHurwitz A := by
  rw [sampledSpectrum_image A h hh, IsHurwitz]
  constructor
  · intro hs z hz
    have he := hs _ ⟨z, hz, rfl⟩
    rw [Complex.norm_exp, Complex.mul_re] at he
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
    have hlt : h * z.re < 0 := Real.exp_lt_one_iff.mp he
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hh.le hn)) hlt
  · rintro hs _ ⟨z, hz, rfl⟩
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hh (hs z hz))

end

end MathLibrary.MathematicalControl
