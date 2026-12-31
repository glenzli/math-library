import MathLibrary.OpticalCoherence.GaussianThirdIntensity
import MathLibrary.OpticalCoherence.CactusCycleReversal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate ComplexOrder Matrix ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem cos_signed_pi_div_three (φ : ℝ)
    (hφ : φ = Real.pi / 3 ∨ φ = -(Real.pi / 3)) : Real.cos φ = 1 / 2 := by
  rcases hφ with rfl | rfl <;> simp [Real.cos_pi_div_three]

private theorem signed_pi_div_three_mem (φ : ℝ)
    (hφ : φ = Real.pi / 3 ∨ φ = -(Real.pi / 3)) : φ ∈ Set.Ioc (-Real.pi) Real.pi := by
  rcases hφ with rfl | rfl <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The unit-diagonal two-fifths coherence matrix with the prescribed phase. -/
def opticalTwoFifthsMatrix (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  triangleMatrix (2 / 5) (2 / 5) ((2 / 5 : ℂ) * conj (triangleUnit φ))

private theorem opticalTwoFifths_baselines (φ : ℝ) :
    ‖opticalTwoFifthsMatrix φ 0 1‖ = 2 / 5 ∧ ‖opticalTwoFifthsMatrix φ 1 2‖ = 2 / 5 ∧
      ‖opticalTwoFifthsMatrix φ 2 0‖ = 2 / 5 := by
  simp [opticalTwoFifthsMatrix, triangleMatrix, triangle_unit_norm]

/-- Math Workspace anchor: h-582166f2a9a86c80.
Math Workspace anchor: h-f16835be028146eb.
The prescribed coherences are strictly positive definite at both phases.
Their quadratic forms satisfy the bound in the paired solution. -/
theorem opticalTwoFifths_positive (φ : ℝ) (hφ : φ = Real.pi / 3 ∨ φ = -(Real.pi / 3)) :
    let Γ := opticalTwoFifthsMatrix φ
    Γ.PosDef ∧ (triangleLoopProduct Γ).arg = φ ∧
      ∀ v : Fin 3 → ℂ, (1 / 5 : ℝ) * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ (Γ *ᵥ v)).re := by
  let c := (2 / 5 : ℂ) * conj (triangleUnit φ)
  let Γ := opticalTwoFifthsMatrix φ
  have hr : ‖(2 / 5 : ℂ)‖ = (2 / 5 : ℝ) := by norm_num [norm_div]
  have hc : ‖c‖ = 2 / 5 := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_conj, triangle_unit_norm, mul_one, hr]
  have hp : Γ.PosDef := by
    change (triangleMatrix (2 / 5) (2 / 5) c).PosDef
    have hlt : ‖(2 / 5 : ℂ)‖ < 1 := by rw [hr]; norm_num
    apply (triangle_posdef_disk _ _ _ hlt hlt).mpr
    have hRadius : Real.sqrt ((1 - (2 / 5 : ℝ) ^ 2) * (1 - (2 / 5 : ℝ) ^ 2)) = 21 / 25 := by
      rw [show (1 - (2 / 5 : ℝ) ^ 2) = 21 / 25 by norm_num, ← pow_two, Real.sqrt_sq (by norm_num)]
    rw [hr, hRadius]
    calc
      _ ≤ ‖c‖ + ‖(2 / 5 : ℂ) * (2 / 5 : ℂ)‖ := norm_sub_le _ _
      _ < 21 / 25 := by rw [hc, norm_mul, hr]; norm_num
  have hArg := (triangle_angle_realization (2 / 5) (2 / 5) (2 / 5) φ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (signed_pi_div_three_mem φ hφ)).2.2.2.1
  refine ⟨hp, ?_, ?_⟩
  · simpa [Γ, opticalTwoFifthsMatrix, triangleLoopProduct, triangleMatrix] using hArg
  · let Δ := triangleMatrix (1 / 2) (1 / 2) ((1 / 2 : ℂ) * conj (triangleUnit φ))
    have hΔ : Δ.PosSemidef := by
      have ht : triangleThreshold (1 / 2) (1 / 2) (1 / 2) ≤ Real.cos φ := by
        rw [cos_signed_pi_div_three φ hφ]
        norm_num [triangleThreshold]
      have hpos := ((triangle_angle_realization (1 / 2) (1 / 2) (1 / 2) φ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (signed_pi_div_three_mem φ hφ)).2.2.2.2).mpr ht
      simpa [Δ, Complex.ofReal_div] using hpos
    have hsplit : Γ = (1 / 5 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (4 / 5 : ℂ) • Δ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Γ, Δ, opticalTwoFifthsMatrix, triangleMatrix, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, map_ofNat] <;> ring
    intro v
    have hnorm : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (conj (v i) * v i).re = ‖v i‖ ^ 2
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hnonneg : 0 ≤ (star v ⬝ᵥ (Δ *ᵥ v)).re := hΔ.re_dotProduct_nonneg v
    change _ ≤ (star v ⬝ᵥ (Γ *ᵥ v)).re
    rw [hsplit, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re]
    norm_num [Complex.div_re, Complex.div_im, hnorm]
    linarith

/-- Reversing the sign of the phase conforms to entrywise and closure conjugation. -/
theorem opticalTwoFifths_reverse (φ : ℝ) :
    opticalTwoFifthsMatrix (-φ) = finiteEntryConjugate (opticalTwoFifthsMatrix φ) ∧
      triangleLoopProduct (opticalTwoFifthsMatrix (-φ)) =
        conj (triangleLoopProduct (opticalTwoFifthsMatrix φ)) := by
  have hu : triangleUnit (-φ) = conj (triangleUnit φ) := by
    simp only [triangleUnit, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hM : opticalTwoFifthsMatrix (-φ) = finiteEntryConjugate (opticalTwoFifthsMatrix φ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opticalTwoFifthsMatrix, triangleMatrix, finiteEntryConjugate, hu, map_ofNat]
  exact ⟨hM, (congrArg triangleLoopProduct hM).trans (triangle_loop_conj _)⟩

/-- Math Workspace anchor: h-582166f2a9a86c80.
Math Workspace anchor: h-f16835be028146eb.
Both signs of the phase give the same actual pair, third and centered
normalized intensity moments for any matching nondegenerate marginals. -/
theorem opticalTwoFifths_intensity_values [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0)
    (hI : ∀ i, 0 < intensity μ (fun p => (A p).ofLp i))
    (h₁ : ‖normalizedOpticalTriangle μ A 0 1‖ = 2 / 5)
    (h₂ : ‖normalizedOpticalTriangle μ A 1 2‖ = 2 / 5)
    (h₃ : ‖normalizedOpticalTriangle μ A 2 0‖ = 2 / 5)
    (φ : ℝ) (hSign : φ = Real.pi / 3 ∨ φ = -(Real.pi / 3))
    (hφ : (triangleLoopProduct (normalizedOpticalTriangle μ A)).arg = φ) :
    let E (i : Fin 3) (p : Ω) := (A p).ofLp i
    let I (i : Fin 3) (p : Ω) := ‖E i p‖ ^ 2
    let d (i : Fin 3) := intensity μ (E i)
    let B := triangleLoopProduct (normalizedOpticalTriangle μ A)
    ‖B‖ = 8 / 125 ∧
      (∀ i j, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) →
        opticalIntensityCorrelation μ (E i) (E j) = 29 / 25) ∧
      (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / (d 0 * d 1 * d 2) = 193 / 125 ∧
      (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) / (d 0 * d 1 * d 2) = 8 / 125 := by
  let E (i : Fin 3) (p : Ω) := (A p).ofLp i
  let Γ := normalizedOpticalTriangle μ A
  let B := triangleLoopProduct Γ
  have hNorm : ‖B‖ = 8 / 125 := by
    simp only [B, triangleLoopProduct, norm_mul, Γ, h₁, h₂, h₃]
    norm_num
  have hRe : 2 * B.re = 8 / 125 := by
    rw [← Complex.norm_mul_cos_arg, hNorm, show B.arg = φ from hφ, cos_signed_pi_div_three φ hSign]
    norm_num
  let L (i : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℂ) i
  have hPair (i j : Fin 3) (h : ‖Γ i j‖ = 2 / 5) : opticalIntensityCorrelation μ (E i) (E j) = 29 / 25 := by
    have hEF : HasGaussianLaw (fun p => (E i p, E j p)) μ := hA.map ((L i).prod (L j))
    rw [centeredProperComplexGaussian_intensity_correlation hEF (hm i) (hm j) (hp i j)
      (mul_pos (hI i) (hI j)), ← show Γ i j = normalizedOpticalCoherence μ (E i) (E j) from rfl, h]
    norm_num
  obtain ⟨hTriple, hCentered⟩ := gaussianTripleIntensity_closure A hA hm hp hI
  dsimp only at hTriple hCentered
  change _ = 1 + ‖Γ 0 1‖ ^ 2 + ‖Γ 1 2‖ ^ 2 + ‖Γ 2 0‖ ^ 2 + 2 * B.re at hTriple
  change _ = 2 * B.re at hCentered
  rw [show ‖Γ 0 1‖ = 2 / 5 from h₁, show ‖Γ 1 2‖ = 2 / 5 from h₂, show ‖Γ 2 0‖ = 2 / 5 from h₃, hRe] at hTriple
  rw [hRe] at hCentered
  refine ⟨hNorm, ?_, hTriple.trans (by norm_num), hCentered⟩
  rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hPair 0 1 h₁
  · exact hPair 1 2 h₂
  · exact hPair 2 0 h₃

private theorem properTriangle_hasGaussianLaw (A : Ω → EuclideanSpace ℂ (Fin 3))
    (hA : ProperHilbertGaussian μ A) : HasGaussianLaw A μ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let C (j : Fin 3 × Fin 2) := fieldScalarCoord A (b j.1) j.2
  have hg : IsGaussianProcess C μ := hA.jointlyGaussian.comp_right (fun j : Fin 3 × Fin 2 => (b j.1, j.2))
  let S : Finset (Fin 3 × Fin 2) := Finset.univ
  let L (i : Fin 3) : (S → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj ⟨(i, 0), Finset.mem_univ _⟩).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj ⟨(i, 1), Finset.mem_univ _⟩).smulRight Complex.I
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap
  have hG := (hg.hasGaussianLaw S).map_fun (P.comp (ContinuousLinearMap.pi L))
  apply hG.congr
  refine Filter.Eventually.of_forall fun p => ?_
  ext i
  change fieldScalarCoord A (b i) 0 p • (1 : ℂ) + fieldScalarCoord A (b i) 1 p • Complex.I = (A p).ofLp i
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [fieldScalarCoord, if_true, if_neg h10, b, EuclideanSpace.basisFun_inner,
    Complex.real_smul, mul_one, Complex.re_add_im]

/-- Math Workspace anchor: h-582166f2a9a86c80.
Math Workspace anchor: h-f16835be028146eb.
Each phase is realized by an actual centered proper Gaussian field of unit
mean intensities, with the prescribed positive-definite normalized coherence. -/
theorem opticalTwoFifths_actual_realization (φ : ℝ)
    (hφ : φ = Real.pi / 3 ∨ φ = -(Real.pi / 3)) :
    let G := EuclideanSpace ℂ (Fin 3)
    let ν := stdGaussian G
    let Γ := opticalTwoFifthsMatrix φ
    ∃ A : G → G, ProperHilbertGaussian ν A ∧ HasGaussianLaw A ν ∧
      (∀ i, intensity ν (fun p => (A p).ofLp i) = 1) ∧ normalizedOpticalTriangle ν A = Γ ∧
      ‖Γ 0 1‖ = 2 / 5 ∧ ‖Γ 1 2‖ = 2 / 5 ∧ ‖Γ 2 0‖ = 2 / 5 ∧
      (triangleLoopProduct Γ).arg = φ ∧ Γ.PosDef := by
  let G := EuclideanSpace ℂ (Fin 3)
  let ν := stdGaussian G
  let Γ := opticalTwoFifthsMatrix φ
  have hp : Γ.PosDef := (opticalTwoFifths_positive φ hφ).1
  obtain ⟨A, hA, hK⟩ := gaussian_realizes_every_psd Γ hp.posSemidef
  have hDiag (i : Fin 3) : Γ i i = 1 := by
    fin_cases i <;> rfl
  have hRaw (i j : Fin 3) : cross ν (fun p => (A p).ofLp i) (fun p => (A p).ofLp j) = Γ i j :=
    congrArg (fun K : Matrix (Fin 3) (Fin 3) ℂ => K i j) hK
  have hd (i : Fin 3) : intensity ν (fun p => (A p).ofLp i) = 1 := by
    have h := hRaw i i
    rw [cross_self, hDiag] at h
    exact_mod_cast h
  have hΓ : normalizedOpticalTriangle ν A = Γ := by
    ext i j
    simp [normalizedOpticalTriangle, normalizedOpticalCoherence, hRaw, hd]
  obtain ⟨h₁, h₂, h₃⟩ := opticalTwoFifths_baselines φ
  exact ⟨A, hA, properTriangle_hasGaussianLaw A hA, hd, hΓ, h₁, h₂, h₃,
    (opticalTwoFifths_positive φ hφ).2.1, hp⟩

end MathLibrary.OpticalCoherence
