import MathLibrary.OpticalCoherence.RectangularPupil

open MeasureTheory Set Filter
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

private def shiftedSlit (W center ξ : ℝ) : ℂ := rectangularPupil (W / 2) (ξ - center)

/-- The aperture formed by two identical slits centered at `a` and `-a`. -/
def doubleSlitPupil (W a ξ : ℝ) : ℂ := shiftedSlit W a ξ + shiftedSlit W (-a) ξ

/-- The overlap length for two width-`W` slits at displacement `ν`. -/
def slitOverlap (W ν : ℝ) : ℝ := max (W - |ν|) 0

private theorem shiftedSlit_eq_indicator (W center ξ : ℝ) :
    shiftedSlit W center ξ =
      (Icc (center - W / 2) (center + W / 2)).indicator (fun _ => (1 : ℂ)) ξ := by
  have hm : ξ - center ∈ Icc (-(W / 2)) (W / 2) ↔
      ξ ∈ Icc (center - W / 2) (center + W / 2) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hξ : ξ ∈ Icc (center - W / 2) (center + W / 2)
  · simp [shiftedSlit, rectangularPupil, hξ, hm.mpr hξ]
  · simp [shiftedSlit, rectangularPupil, hξ, mt hm.mp hξ]

/-- Math Workspace anchor: h-ded870af21439978. The pupil is the indicator of the two disjoint apertures. -/
theorem doubleSlitPupil_eq_indicator {W a : ℝ} (ha : W < a) (hW : 0 < W) (ξ : ℝ) :
    doubleSlitPupil W a ξ =
      (Icc (a - W / 2) (a + W / 2) ∪ Icc (-a - W / 2) (-a + W / 2)).indicator
        (fun _ => (1 : ℂ)) ξ := by
  rw [doubleSlitPupil, shiftedSlit_eq_indicator, shiftedSlit_eq_indicator]
  by_cases h₁ : ξ ∈ Icc (a - W / 2) (a + W / 2)
  · have h₂ : ξ ∉ Icc (-a - W / 2) (-a + W / 2) := by
      intro h
      have hl := h₁.1
      have hr := h.2
      linarith
    simp [h₁, h₂]
  · by_cases h₂ : ξ ∈ Icc (-a - W / 2) (-a + W / 2) <;> simp [h₁, h₂]

private theorem shiftedSlit_memLp (W c : ℝ) : MemLp (shiftedSlit W c) 2 :=
  (rectangularPupil_memLp (W / 2)).comp_measurePreserving
    (measurePreserving_add_right (volume : Measure ℝ) (-c))

private theorem shiftedSlit_integrable (W c : ℝ) : Integrable (shiftedSlit W c) :=
  (measurePreserving_add_right (volume : Measure ℝ) (-c)).integrable_comp_of_integrable
    (rectangularPupil_integrable (W / 2))

private theorem doubleSlitPupil_memLp (W a : ℝ) : MemLp (doubleSlitPupil W a) 2 :=
  (shiftedSlit_memLp W a).add (shiftedSlit_memLp W (-a))

private theorem doubleSlitPupil_integrable (W a : ℝ) : Integrable (doubleSlitPupil W a) :=
  (shiftedSlit_integrable W a).add (shiftedSlit_integrable W (-a))

private theorem shiftedSlit_pair_integrable (W u v ν : ℝ) :
    Integrable (fun ξ : ℝ => shiftedSlit W u (ξ + ν) * conj (shiftedSlit W v ξ)) := by
  have hμ : MemLp (fun ξ : ℝ => shiftedSlit W u (ξ + ν)) 2 :=
    (shiftedSlit_memLp W u).comp_measurePreserving (measurePreserving_add_right (volume : Measure ℝ) ν)
  simpa only [mul_comm] using cross_integrable (shiftedSlit_memLp W v) hμ

private theorem shiftedSlit_pair_integral (W u v ν : ℝ) :
    (∫ ξ : ℝ, shiftedSlit W u (ξ + ν) * conj (shiftedSlit W v ξ)) =
      (slitOverlap W (ν + v - u) : ℂ) := by
  let F : ℝ → ℂ := fun ξ => rectangularPupil (W / 2) (ξ + (ν + v - u)) *
    conj (rectangularPupil (W / 2) ξ)
  calc
    _ = ∫ ξ : ℝ, F (ξ + -v) := by
      congr with ξ
      simp only [shiftedSlit, F, ← sub_eq_add_neg, show ξ - v + (ν + v - u) = ξ + ν - u by ring]
    _ = ∫ ξ : ℝ, F ξ := integral_add_right_eq_self F (-v)
    _ = _ := by
      change pupilAutocorrelation (rectangularPupil (W / 2)) (ν + v - u) = _
      rw [rectangularPupil_autocorrelation]
      simp only [slitOverlap, show 2 * (W / 2) = W by ring]

private theorem doubleSlitPupil_autocorrelation (W a ν : ℝ) :
    pupilAutocorrelation (doubleSlitPupil W a) ν =
      ((2 * slitOverlap W ν + slitOverlap W (ν - 2 * a) + slitOverlap W (ν + 2 * a) : ℝ) : ℂ) := by
  let F : ℝ → ℝ → ℝ → ℂ := fun u v ξ => shiftedSlit W u (ξ + ν) * conj (shiftedSlit W v ξ)
  have hI (u v : ℝ) : Integrable (F u v) := shiftedSlit_pair_integrable W u v ν
  have hsplit (u v u' v' : ℝ) : (∫ ξ : ℝ, F u v ξ + F u' v' ξ) =
      (∫ ξ : ℝ, F u v ξ) + ∫ ξ : ℝ, F u' v' ξ := integral_add (hI u v) (hI u' v')
  unfold pupilAutocorrelation doubleSlitPupil
  simp only [map_add, add_mul, mul_add]
  change (∫ ξ : ℝ, F a a ξ + F (-a) a ξ + (F a (-a) ξ + F (-a) (-a) ξ)) = _
  calc
    _ = (∫ ξ : ℝ, F a a ξ + F (-a) a ξ) + (∫ ξ : ℝ, F a (-a) ξ + F (-a) (-a) ξ) :=
      integral_add ((hI a a).add (hI (-a) a)) ((hI a (-a)).add (hI (-a) (-a)))
    _ = _ := by
      rw [hsplit a a (-a) a, hsplit a (-a) (-a) (-a)]
      simp only [F, shiftedSlit_pair_integral, add_sub_cancel_right, show ν + -a - a = ν - 2 * a by ring,
        show ν + a - -a = ν + 2 * a by ring, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring

private theorem slitOverlap_zero_of_le_abs (W ν : ℝ) (h : W ≤ |ν|) : slitOverlap W ν = 0 :=
  max_eq_right (sub_nonpos.mpr h)

private theorem doubleSlitPupil_energy {W a : ℝ} (hW : 0 < W) (ha : W < a) :
    intensity volume (doubleSlitPupil W a) = 2 * W := by
  apply Complex.ofReal_injective
  have he : pupilAutocorrelation (doubleSlitPupil W a) 0 =
      (intensity volume (doubleSlitPupil W a) : ℂ) := by
    unfold pupilAutocorrelation
    rw [← cross_self]
    simp only [add_zero, cross, mul_comm]
  rw [← he, doubleSlitPupil_autocorrelation, zero_sub, zero_add, slitOverlap_zero_of_le_abs W
    (-(2 * a)) (by rw [abs_neg, abs_of_pos (by linarith : 0 < 2 * a)]; linarith),
    slitOverlap_zero_of_le_abs W (2 * a) (by rw [abs_of_pos (by linarith : 0 < 2 * a)]; linarith)]
  simp [slitOverlap, hW.le]

/-- Math Workspace anchor: h-ded870af21439978. The double aperture has three triangular overlap terms. -/
theorem doubleSlitPupil_opticalTransfer {W a : ℝ} (hW : 0 < W) (ha : W < a) (ν : ℝ) :
    incoherentOpticalTransfer (doubleSlitPupil W a) ν =
      (((2 * slitOverlap W ν + slitOverlap W (ν - 2 * a) + slitOverlap W (ν + 2 * a)) /
        (2 * W) : ℝ) : ℂ) := by
  rw [incoherentOpticalTransfer_eq_autocorrelation (doubleSlitPupil_integrable W a)
    (doubleSlitPupil_memLp W a), doubleSlitPupil_energy hW ha, doubleSlitPupil_autocorrelation,
    Complex.ofReal_div]

/-- The open interval between the central and positive outer lobes is a gap. -/
theorem doubleSlitPupil_opticalTransfer_gap {W a ν : ℝ} (hW : 0 < W) (ha : W < a)
    (h₁ : W < ν) (h₂ : ν < 2 * a - W) :
    incoherentOpticalTransfer (doubleSlitPupil W a) ν = 0 := by
  rw [doubleSlitPupil_opticalTransfer hW ha, slitOverlap_zero_of_le_abs W ν (by
      rw [abs_of_pos (by linarith : 0 < ν)]; linarith),
    slitOverlap_zero_of_le_abs W (ν - 2 * a) (by
      rw [abs_of_neg (by linarith : ν - 2 * a < 0)]; linarith),
    slitOverlap_zero_of_le_abs W (ν + 2 * a) (by
      rw [abs_of_pos (by linarith : 0 < ν + 2 * a)]; linarith)]
  simp

private theorem doubleSlitPupil_outer_lobe {W a ν : ℝ} (hW : 0 < W) (ha : W < a)
    (hν : |ν - 2 * a| ≤ W) :
    incoherentOpticalTransfer (doubleSlitPupil W a) ν = (slitOverlap W (ν - 2 * a) / (2 * W) : ℝ) := by
  have hmin := (abs_le.mp hν).1
  have h₁ : W ≤ |ν| := by rw [abs_of_pos (by linarith : 0 < ν)]; linarith
  have h₂ : W ≤ |ν + 2 * a| := by
    rw [abs_of_pos (by linarith : 0 < ν + 2 * a)]
    linarith
  rw [doubleSlitPupil_opticalTransfer hW ha, slitOverlap_zero_of_le_abs W ν h₁,
    slitOverlap_zero_of_le_abs W (ν + 2 * a) h₂]
  simp

/-- Math Workspace anchor: h-ded870af21439978. The positive outer lobe attains its maximum one half at 2a. -/
theorem doubleSlitPupil_opticalTransfer_outer_peak {W a : ℝ} (hW : 0 < W) (ha : W < a) :
    incoherentOpticalTransfer (doubleSlitPupil W a) (2 * a) = (1 / 2 : ℂ) ∧
      ∀ ν, |ν - 2 * a| ≤ W → ‖incoherentOpticalTransfer (doubleSlitPupil W a) ν‖ ≤ 1 / 2 := by
  have hpos : 0 < 2 * W := mul_pos two_pos hW
  constructor
  · rw [doubleSlitPupil_outer_lobe hW ha (by simpa using hW.le), sub_self]
    have h : W / (2 * W) = 1 / 2 := by field_simp
    simp only [slitOverlap, abs_zero, sub_zero, max_eq_left hW.le, h, Complex.ofReal_div, Complex.ofReal_one]
    norm_num
  · intro ν hν
    have hnn : 0 ≤ slitOverlap W (ν - 2 * a) := le_max_right _ _
    rw [doubleSlitPupil_outer_lobe hW ha hν, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hnn hpos.le), div_le_iff₀ hpos]
    have hle : slitOverlap W (ν - 2 * a) ≤ W :=
      max_le (by linarith [abs_nonneg (ν - 2 * a)]) hW.le
    convert hle using 1
    ring

end MathLibrary.OpticalCoherence
