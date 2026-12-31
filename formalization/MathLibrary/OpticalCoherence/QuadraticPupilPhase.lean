import MathLibrary.OpticalCoherence.RectangularPupil

open MeasureTheory Set Filter
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Rectangular pupil with the phase profile `π α ξ²`. -/
def quadraticPupilPhase (B α ξ : ℝ) : ℂ :=
  phase (Real.pi * α * ξ ^ 2) * rectangularPupil B ξ

theorem quadraticPupilPhase_norm (B α ξ : ℝ) :
    ‖quadraticPupilPhase B α ξ‖ = ‖rectangularPupil B ξ‖ := by
  simp [quadraticPupilPhase, norm_phase]

private theorem quadraticPupilPhase_aestronglyMeasurable (B α : ℝ) :
    AEStronglyMeasurable (quadraticPupilPhase B α) (volume : Measure ℝ) := by
  have hcont : Continuous (fun ξ : ℝ => phase (Real.pi * α * ξ ^ 2)) := by unfold phase; fun_prop
  exact hcont.aestronglyMeasurable.mul (rectangularPupil_integrable B).aestronglyMeasurable

private theorem quadraticPupilPhase_integrable (B α : ℝ) : Integrable (quadraticPupilPhase B α) :=
  (rectangularPupil_integrable B).norm.mono' (quadraticPupilPhase_aestronglyMeasurable B α)
    (Eventually.of_forall fun ξ => (quadraticPupilPhase_norm B α ξ).le)

private theorem quadraticPupilPhase_memLp (B α : ℝ) : MemLp (quadraticPupilPhase B α) 2 :=
  (rectangularPupil_memLp B).norm.mono' (quadraticPupilPhase_aestronglyMeasurable B α)
    (Eventually.of_forall fun ξ => (quadraticPupilPhase_norm B α ξ).le)

private theorem quadraticPupilPhase_energy {B : ℝ} (hB : 0 < B) (α : ℝ) :
    intensity volume (quadraticPupilPhase B α) = 2 * B := by
  simpa only [intensity, quadraticPupilPhase_norm] using rectangularPupil_energy hB

private theorem conjugate_optical_phase (a : ℝ) : conj (phase a) = phase (-a) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem quadratic_phase_difference (α ξ ν : ℝ) :
    phase (Real.pi * α * (ξ + ν) ^ 2) * conj (phase (Real.pi * α * ξ ^ 2)) =
      phase (2 * Real.pi * (ξ + ν / 2) * (α * ν)) := by
  rw [conjugate_optical_phase, phase, phase, ← Complex.exp_add]
  rw [show 2 * Real.pi * (ξ + ν / 2) * (α * ν) =
      Real.pi * α * (ξ + ν) ^ 2 + -(Real.pi * α * ξ ^ 2) by ring, phase]
  rw [Complex.ofReal_add, add_mul]

private theorem quadraticPupilPhase_centered_overlap (B ν ξ : ℝ) :
    ξ ∈ Icc (-B) B ∧ ξ + ν ∈ Icc (-B) B ↔
      ξ + ν / 2 ∈ Icc (-((2 * B - |ν|) / 2)) ((2 * B - |ν|) / 2) := by
  rcases le_total 0 ν with hν | hν
  · simp only [abs_of_nonneg hν, mem_Icc]
    constructor
    · rintro ⟨⟨h₁, _⟩, ⟨_, h₂⟩⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [abs_of_nonpos hν, mem_Icc]
    constructor
    · rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem quadraticPupilPhase_centered_integrand (B α ν ξ : ℝ) :
    quadraticPupilPhase B α (ξ + ν) * conj (quadraticPupilPhase B α ξ) =
      rectangularPupil ((2 * B - |ν|) / 2) (ξ + ν / 2) *
        phase (2 * Real.pi * (ξ + ν / 2) * (α * ν)) := by
  let L := 2 * B - |ν|
  have hm : ξ ∈ Icc (-B) B ∧ ξ + ν ∈ Icc (-B) B ↔ ξ + ν / 2 ∈ Icc (-(L / 2)) (L / 2) :=
    quadraticPupilPhase_centered_overlap B ν ξ
  change _ = rectangularPupil (L / 2) (ξ + ν / 2) * _
  by_cases hξ : ξ ∈ Icc (-B) B
  · by_cases hξν : ξ + ν ∈ Icc (-B) B
    · have hh := hm.mp ⟨hξ, hξν⟩
      simpa only [quadraticPupilPhase, rectangularPupil, indicator_of_mem hξ,
        indicator_of_mem hξν, indicator_of_mem hh, one_mul, mul_one] using
        quadratic_phase_difference α ξ ν
    · have hh : ξ + ν / 2 ∉ Icc (-(L / 2)) (L / 2) := fun hc => hξν (hm.mpr hc).2
      simp only [quadraticPupilPhase, rectangularPupil, indicator_of_notMem hξν,
        indicator_of_notMem hh, mul_zero, zero_mul]
  · have hh : ξ + ν / 2 ∉ Icc (-(L / 2)) (L / 2) := fun hc => hξ (hm.mpr hc).1
    simp only [quadraticPupilPhase, rectangularPupil, indicator_of_notMem hξ,
      indicator_of_notMem hh, mul_zero, map_zero, zero_mul]

private theorem quadraticPupilPhase_centered_autocorrelation (B α ν : ℝ) :
    pupilAutocorrelation (quadraticPupilPhase B α) ν =
      pupilImpulse (rectangularPupil ((2 * B - |ν|) / 2)) (α * ν) := by
  rw [pupilAutocorrelation, pupilImpulse_eq_integral]
  simp_rw [quadraticPupilPhase_centered_integrand]
  exact integral_add_right_eq_self
    (fun ξ : ℝ => rectangularPupil ((2 * B - |ν|) / 2) ξ * phase (2 * Real.pi * ξ * (α * ν))) (ν / 2)

/-- Math Workspace anchor: h-75c4c55672bc6f80. The quadratic pupil phase gives the centered overlap sinc. -/
theorem quadraticPupilPhase_opticalTransfer_inside {B ν : ℝ} (hB : 0 < B)
    (hν : |ν| < 2 * B) (α : ℝ) :
    let L := 2 * B - |ν|
    incoherentOpticalTransfer (quadraticPupilPhase B α) ν =
      ((L / (2 * B) * Real.sinc (Real.pi * (α * ν * L)) : ℝ) : ℂ) := by
  let L := 2 * B - |ν|
  have hL : 0 < L := sub_pos.mpr hν
  change incoherentOpticalTransfer (quadraticPupilPhase B α) ν = _
  rw [incoherentOpticalTransfer_eq_autocorrelation (quadraticPupilPhase_integrable B α)
    (quadraticPupilPhase_memLp B α), quadraticPupilPhase_energy hB,
    quadraticPupilPhase_centered_autocorrelation,
    rectangularPupil_impulse (show 0 < (2 * B - |ν|) / 2 from div_pos hL two_pos)]
  change (((2 * (L / 2) : ℝ) : ℂ) *
    (Real.sinc (Real.pi * (2 * (L / 2) * (α * ν))) : ℂ)) / ((2 * B : ℝ) : ℂ) = _
  rw [show 2 * (L / 2) = L by ring, mul_comm L (α * ν)]
  change _ = ((L / (2 * B) * Real.sinc (Real.pi * (α * ν * L)) : ℝ) : ℂ)
  push_cast
  ring

theorem quadraticPupilPhase_opticalTransfer_zeroPhase {B : ℝ} (hB : 0 < B) (ν : ℝ) :
    incoherentOpticalTransfer (quadraticPupilPhase B 0) ν = (max (1 - |ν| / (2 * B)) 0 : ℝ) := by
  have hp : quadraticPupilPhase B 0 = rectangularPupil B := by
    funext ξ
    simp [quadraticPupilPhase, phase]
  rw [hp, rectangularPupil_opticalTransfer hB]

theorem quadraticPupilPhase_opticalTransfer_zeroFreq {B : ℝ} (hB : 0 < B) (α : ℝ) :
    incoherentOpticalTransfer (quadraticPupilPhase B α) 0 = 1 := by
  rw [quadraticPupilPhase_opticalTransfer_inside hB (by simpa using mul_pos two_pos hB)]
  simp [hB.ne']

/-- Math Workspace anchor: h-75c4c55672bc6f80. The transfer vanishes at and beyond the cutoff. -/
theorem quadraticPupilPhase_opticalTransfer_outside {B ν : ℝ} (α : ℝ) (hν : 2 * B ≤ |ν|) :
    incoherentOpticalTransfer (quadraticPupilPhase B α) ν = 0 := by
  apply incoherentOpticalTransfer_eq_zero_of_band (quadraticPupilPhase_integrable B α)
    (quadraticPupilPhase_memLp B α) _ hν
  exact Eventually.of_forall fun ξ hξ => by simp [quadraticPupilPhase, rectangularPupil, hξ]

end MathLibrary.OpticalCoherence
