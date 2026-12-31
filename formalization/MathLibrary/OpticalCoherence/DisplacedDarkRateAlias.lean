import MathLibrary.OpticalCoherence.DisplacedCountIdentifiability

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ProbabilityTheory BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompleteSpace H] in
theorem displaced_zero_block_rate_bound (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (m : H) (dark : NNReal)
    (hRate : (dark : ℝ) + 2 * displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 = 6) :
    displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 ∈ Icc (0 : ℝ) 3 := by
  classical
  have hEnergy : 0 ≤ displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨hEnergy, by linarith [dark.coe_nonneg]⟩

/-- Math Workspace anchor: h-f653a03e3c85fd7b.
Math Workspace anchor: h-049a6c40c321f563.
Exercise 16.3. Every energy in the feasible interval can be realized along one
null mode, preserving all positive modes and the entire photocount law. -/
theorem displaced_dark_zero_block_alias_exercise
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H)
    (hNoZero : ∀ i, lam i = 0 → inner ℂ (b i) m = 0) (j : ι) (hj : lam j = 0) (R : ℝ) :
    R ∈ Icc (0 : ℝ) 3 ↔ ∃ (m' : H) (dark : NNReal),
      (∀ i, 0 < lam i → inner ℂ (b i) m' = inner ℂ (b i) m) ∧
      displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m'‖ ^ 2) 0 = R ∧
      (dark : ℝ) + 2 * R = 6 ∧
      backgroundPhotocountLaw (fun ω => ‖m' + A ω‖ ^ 2) (displaced_exposure_aeMeasurable hA m') 2 dark =
        backgroundPhotocountLaw (fun ω => ‖m + A ω‖ ^ 2) (displaced_exposure_aeMeasurable hA m) 2 6 := by
  classical
  constructor
  · intro hR
    let m' : H := m + (Real.sqrt R : ℂ) • b j
    let dark : NNReal := ⟨6 - 2 * R, by have := hR.2; linarith⟩
    have hCoord (i : ι) : inner ℂ (b i) m' = inner ℂ (b i) m + (if i = j then (Real.sqrt R : ℂ) else 0) := by
      simp only [m', inner_add_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      split_ifs <;> simp
    have hEnergy : displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m'‖ ^ 2) 0 = R := by
      unfold displacedSpectralEnergy
      rw [Finset.sum_eq_single_of_mem j (by simp [hj])]
      · rw [hCoord, if_pos rfl, hNoZero j hj, zero_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hR.1]
      · intro i hi hij
        simp [hCoord, hij, hNoZero i (Finset.mem_filter.mp hi).2]
    have hBase : displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hNoZero i (Finset.mem_filter.mp hi).2]
    have hRate : (dark : ℝ) + 2 * R = 6 := by dsimp [dark]; ring
    refine ⟨m', dark, fun i hi => ?_, hEnergy, hRate, ?_⟩
    · have hij : i ≠ j := by rintro rfl; exact hi.ne' hj
      simp [hCoord, hij]
    · apply (displaced_photocount_distribution_identifiability_source b b hA hA lam lam he he
        m' m 2 2 dark 6 (by norm_num) (by norm_num)).mpr
      refine ⟨rfl, ?_, fun x hx => ⟨rfl, ?_⟩⟩
      · simpa [hEnergy, hBase] using hRate
      · have hxPos := (positive_displaced_spectrum_value (fun i => (2 : ℝ) * lam i) hx).1
        apply Finset.sum_congr rfl
        intro i hi
        have hEig : (2 : ℝ) * lam i = x := (Finset.mem_filter.mp hi).2
        have hij : i ≠ j := by rintro rfl; rw [hj, mul_zero] at hEig; exact hxPos.ne' hEig.symm
        simp [hCoord, hij]
  · rintro ⟨m', dark, _, hEnergy, hRate, _⟩
    rw [← hEnergy] at hRate ⊢
    exact displaced_zero_block_rate_bound b lam m' dark hRate

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-f653a03e3c85fd7b.
Math Workspace anchor: h-049a6c40c321f563.
Positive definite covariance forces the observed constant rate to come entirely from dark counts. -/
theorem displaced_dark_rate_of_positive_definite_covariance
    (b : HilbertBasis ι ℂ H) (A : Ω → H) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (hPos : ∀ v : H, v ≠ 0 → 0 < (inner ℂ v (covariance μ A v)).re) (m : H) (dark : NNReal)
    (hRate : (dark : ℝ) + 2 * displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 = 6) :
    displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 = 0 ∧ dark = 6 := by
  classical
  have hSpectrum (i : ι) : 0 < lam i := by
    have hn : b i ≠ 0 := by intro h; simpa [h] using b.orthonormal.norm_eq_one i
    have h := hPos (b i) hn
    rwa [he i, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, if_pos rfl, mul_one, Complex.ofReal_re] at h
  have hZero : displacedSpectralEnergy lam (fun i => ‖inner ℂ (b i) m‖ ^ 2) 0 = 0 := by
    unfold displacedSpectralEnergy
    simp [fun i => (hSpectrum i).ne']
  refine ⟨hZero, NNReal.eq ?_⟩
  simpa [hZero] using hRate

end MathLibrary.OpticalCoherence
