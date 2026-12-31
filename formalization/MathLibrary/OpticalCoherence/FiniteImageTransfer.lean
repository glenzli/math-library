import MathLibrary.OpticalCoherence.FiniteModes

open MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Mean image intensity for a finite list of object positions and a translated amplitude response. -/
def finiteImageIntensity [Fintype ι] (μ : Measure Ω) (h : ℝ → ℂ) (s : ι → ℝ)
    (A : ι → Ω → ℂ) (x : ℝ) : ℝ :=
  intensity μ (fun ω => ∑ j, h (x - s j) * A j ω)

private theorem imageIntensity_const_mul (μ : Measure Ω) (c : ℂ) (f : Ω → ℂ) :
    intensity μ (fun ω => c * f ω) = ‖c‖ ^ 2 * intensity μ f := by
  simp only [intensity, norm_mul, mul_pow, integral_const_mul]

/-- Math Workspace anchor: h-e6a49597ab30a2e6. Equation (5.1) with the chapter 4 convention. -/
theorem finiteImageIntensity_eq_sum [Fintype ι] (μ : Measure Ω) (h : ℝ → ℂ)
    (s : ι → ℝ) (A : ι → Ω → ℂ) (hA : ∀ j, MemLp (A j) 2 μ) (x : ℝ) :
    (finiteImageIntensity μ h s A x : ℂ) =
      ∑ j, ∑ k, conj (h (x - s j)) * h (x - s k) * coherence μ A j k := by
  classical
  rw [finiteImageIntensity, ← (coherence_quadratic hA (fun j => h (x - s j))).1]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Math Workspace anchor: h-e6a49597ab30a2e6. A common random coefficient preserves coherent addition. -/
theorem finiteImageIntensity_commonCoefficient [Fintype ι] (μ : Measure Ω) (h : ℝ → ℂ)
    (s : ι → ℝ) (a : ι → ℂ) (Z : Ω → ℂ) (hZ : intensity μ Z = 1) (x : ℝ) :
    finiteImageIntensity μ h s (fun j ω => a j * Z ω) x =
      ‖∑ j, h (x - s j) * a j‖ ^ 2 := by
  unfold finiteImageIntensity
  simp only [← mul_assoc, ← Finset.sum_mul, imageIntensity_const_mul, hZ, mul_one]

/-- Math Workspace anchor: h-e6a49597ab30a2e6. Only cross moments are assumed to vanish. -/
theorem finiteImageIntensity_uncorrelated [Fintype ι] (μ : Measure Ω) (h : ℝ → ℂ)
    (s : ι → ℝ) (A : ι → Ω → ℂ) (hA : ∀ j, MemLp (A j) 2 μ)
    (hoff : ∀ j k, j ≠ k → cross μ (A j) (A k) = 0) (x : ℝ) :
    finiteImageIntensity μ h s A x = ∑ j, ‖h (x - s j)‖ ^ 2 * intensity μ (A j) := by
  classical
  apply Complex.ofReal_injective
  rw [finiteImageIntensity_eq_sum μ h s A hA]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · change conj (h (x - s j)) * h (x - s j) * cross μ (A j) (A j) = _
    rw [Complex.conj_mul', cross_self]
  · intro k _ hkj
    change conj (h (x - s j)) * h (x - s k) * cross μ (A j) (A k) = 0
    rw [hoff j k hkj.symm, mul_zero]
  · simp

/-- Mean intensity at a specified image point, with transfer values `a`, `b` and a phase shift `u`. -/
def twoPointImageIntensity (μ : Measure Ω) (a b u : ℂ) (A B : Ω → ℂ) : ℝ :=
  intensity μ (combined (fun ω => a * A ω) (fun ω => b * B ω) u)

theorem twoPointImageIntensity_coherent (μ : Measure Ω) (a b u : ℂ) (Z : Ω → ℂ)
    (hZ : intensity μ Z = 1) :
    twoPointImageIntensity μ a b u Z Z = ‖a + u * b‖ ^ 2 := by
  unfold twoPointImageIntensity combined
  simp only [← mul_assoc, ← add_mul, imageIntensity_const_mul, hZ, mul_one]

theorem twoPointImageIntensity_uncorrelated (μ : Measure Ω) (a b u : ℂ) (A B : Ω → ℂ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hAB : cross μ A B = 0) (hu : ‖u‖ = 1) :
    twoPointImageIntensity μ a b u A B =
      ‖a‖ ^ 2 * intensity μ A + ‖b‖ ^ 2 * intensity μ B := by
  have hc : cross μ (fun ω => a * A ω) (fun ω => b * B ω) = 0 := by
    calc
      _ = ∫ ω, (conj a * b) * (conj (A ω) * B ω) ∂μ := by
        unfold cross
        congr 1
        funext ω
        rw [map_mul]
        ring
      _ = (conj a * b) * cross μ A B := integral_const_mul _ _
      _ = 0 := by rw [hAB, mul_zero]
  have ha : MemLp (fun ω => a * A ω) 2 μ := hA.const_smul a
  have hb : MemLp (fun ω => b * B ω) 2 μ := hB.const_smul b
  rw [twoPointImageIntensity, combined_intensity ha hb, hc, hu]
  simp [imageIntensity_const_mul]

/-- Math Workspace anchor: h-5ef54a3f7b39c142. Three distinct intensities for the same nonzero response. -/
theorem evenImageResponse_two_points (μ : Measure Ω) (h : ℝ → ℂ) (s : ℝ)
    (heven : Function.Even h) (hs : h s ≠ 0) (Z A B : Ω → ℂ)
    (hZ : intensity μ Z = 1) (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (hab : cross μ A B = 0) (ha₁ : intensity μ A = 1) (hb₁ : intensity μ B = 1) :
    twoPointImageIntensity μ (h (0 - s)) (h (0 - (-s))) 1 Z Z = 4 * ‖h s‖ ^ 2 ∧
      twoPointImageIntensity μ (h (0 - s)) (h (0 - (-s))) (phase Real.pi) Z Z = 0 ∧
      ∀ u : ℂ, ‖u‖ = 1 →
        twoPointImageIntensity μ (h (0 - s)) (h (0 - (-s))) u A B = 2 * ‖h s‖ ^ 2 ∧
        0 < twoPointImageIntensity μ (h (0 - s)) (h (0 - (-s))) u A B := by
  simp only [zero_sub, neg_neg, heven s]
  have hπ : phase Real.pi = -1 := Complex.exp_pi_mul_I
  constructor
  · rw [twoPointImageIntensity_coherent μ _ _ _ _ hZ, one_mul, ← two_mul, norm_mul]
    norm_num [mul_pow]
  constructor
  · rw [twoPointImageIntensity_coherent μ _ _ _ _ hZ, hπ]
    simp
  intro u hu
  rw [twoPointImageIntensity_uncorrelated μ _ _ _ A B ha hb hab hu, ha₁, hb₁]
  simpa only [mul_one, ← two_mul, true_and] using
    (mul_pos two_pos (pow_pos (norm_pos_iff.mpr hs) 2))

/-- Math Workspace anchor: h-c1f4a7283e5906d2. The phase switch at the given pixel. -/
theorem phaseSwitchImageIntensities (μ : Measure Ω) (Z A B : Ω → ℂ)
    (hZ : intensity μ Z = 1) (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (hab : cross μ A B = 0) (ha₁ : intensity μ A = 1) (hb₁ : intensity μ B = 1) :
    twoPointImageIntensity μ 2 (1 + Complex.I) 1 Z Z = 10 ∧
      twoPointImageIntensity μ 2 (1 + Complex.I) (phase (Real.pi / 2)) Z Z = 2 ∧
      ∀ u : ℂ, ‖u‖ = 1 → twoPointImageIntensity μ 2 (1 + Complex.I) u A B = 6 := by
  have hπ : phase (Real.pi / 2) = Complex.I := by
    simpa only [phase, Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  constructor
  · rw [twoPointImageIntensity_coherent μ _ _ _ _ hZ, one_mul, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  constructor
  · rw [twoPointImageIntensity_coherent μ _ _ _ _ hZ, hπ, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  intro u hu
  rw [twoPointImageIntensity_uncorrelated μ _ _ _ A B ha hb hab hu, ha₁, hb₁, mul_one, mul_one,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im]

end MathLibrary.OpticalCoherence
