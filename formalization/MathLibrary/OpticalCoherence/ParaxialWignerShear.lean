import MathLibrary.OpticalCoherence.TemporalProbabilitySpectra
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open MeasureTheory Filter
open scoped FourierTransform ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The angular phase of the two Fourier components of a propagated kernel.
The cyclic frequencies `ξ, η` are the mean and difference frequencies. -/
def paraxialAngularPhase (τ x y ξ η : ℝ) : ℝ :=
  let k := 2 * Real.pi * (ξ + η / 2)
  let l := 2 * Real.pi * (ξ - η / 2)
  k * x - l * y - τ * (k ^ 2 - l ^ 2) / 2

/-- The inverse mixed Fourier representation of the actual propagated kernel. -/
def paraxialAngularKernel (G : ℝ → ℝ → ℂ) (τ x y : ℝ) : ℂ :=
  ∫ ξ, ∫ η, phase (paraxialAngularPhase τ x y ξ η) * G ξ η

/-- The partial transform of the propagated mutual-coherence kernel.
`p` is the angular frequency, and `T` is the trace used to normalize it. -/
def opticalKernelWigner (T : ℝ) (W : ℝ → ℝ → ℂ) (u p : ℝ) : ℂ :=
  ((2 * Real.pi * T : ℝ) : ℂ)⁻¹ * ∫ v, phase (-p * v) * W (u + v / 2) (u - v / 2)

/-- The position-frequency slice before transforming back to the separation variable. -/
def paraxialFourierSlice (G : ℝ → ℝ → ℂ) (τ u ξ : ℝ) : ℂ :=
  ∫ η, phase (2 * Real.pi * η * (u - τ * (2 * Real.pi * ξ))) * G ξ η

/-- The propagation factors are the exact quadratic Fourier multiplier and
the complex conjugate of that multiplier on the second kernel coordinate. -/
theorem paraxialAngularPhase_multipliers (τ x y ξ η : ℝ) :
    let k := 2 * Real.pi * (ξ + η / 2)
    let l := 2 * Real.pi * (ξ - η / 2)
    phase (paraxialAngularPhase τ x y ξ η) =
      phase (k * x - l * y) * (phase (-τ * k ^ 2 / 2) * conj (phase (-τ * l ^ 2 / 2))) := by
  dsimp only [paraxialAngularPhase]
  rw [temporal_phase_conj, ← temporal_phase_add, ← temporal_phase_add]
  congr 1
  ring

private theorem paraxialAngularKernel_midpoint (G : ℝ → ℝ → ℂ) (τ u : ℝ) :
    (fun v => paraxialAngularKernel G τ (u + v / 2) (u - v / 2)) = 𝓕⁻ (paraxialFourierSlice G τ u) := by
  funext v
  rw [Real.fourierInv_eq']
  unfold paraxialAngularKernel
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  change (∫ η, phase (paraxialAngularPhase τ (u + v / 2) (u - v / 2) ξ η) * G ξ η) =
      phase (2 * Real.pi * (v * ξ)) * paraxialFourierSlice G τ u ξ
  unfold paraxialFourierSlice
  calc
    _ = ∫ η : ℝ, phase (2 * Real.pi * (v * ξ)) *
        (phase (2 * Real.pi * η * (u - τ * (2 * Real.pi * ξ))) * G ξ η) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun η => ?_
      change phase (paraxialAngularPhase τ (u + v / 2) (u - v / 2) ξ η) * G ξ η =
        phase (2 * Real.pi * (v * ξ)) * (phase (2 * Real.pi * η * (u - τ * (2 * Real.pi * ξ))) * G ξ η)
      rw [← mul_assoc, ← temporal_phase_add]
      congr 2
      unfold paraxialAngularPhase
      ring
    _ = _ := integral_const_mul _ _

private theorem opticalKernelWigner_cyclic (T : ℝ) (W : ℝ → ℝ → ℂ) (u p : ℝ) :
    opticalKernelWigner T W u p = ((2 * Real.pi * T : ℝ) : ℂ)⁻¹ *
      (𝓕 (fun v => W (u + v / 2) (u - v / 2))) (p / (2 * Real.pi)) := by
  unfold opticalKernelWigner
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change phase (-p * v) * W (u + v / 2) (u - v / 2) =
    phase (-2 * Real.pi * v * (p / (2 * Real.pi))) * W (u + v / 2) (u - v / 2)
  congr 2
  field_simp [Real.pi_ne_zero]

private theorem opticalKernelWigner_slice (G : ℝ → ℝ → ℂ) (T τ u p : ℝ)
    (hCont : Continuous (paraxialFourierSlice G τ u)) (hInt : Integrable (paraxialFourierSlice G τ u))
    (hFourier : Integrable (𝓕 (paraxialFourierSlice G τ u))) :
    opticalKernelWigner T (paraxialAngularKernel G τ) u p =
      ((2 * Real.pi * T : ℝ) : ℂ)⁻¹ * paraxialFourierSlice G τ u (p / (2 * Real.pi)) := by
  rw [opticalKernelWigner_cyclic, paraxialAngularKernel_midpoint,
    hInt.fourier_fourierInv_eq hFourier hCont.continuousAt]

/-- Math Workspace anchor: h-50faa8ce3d90b85a.
The genuine separation Fourier integral shears under the quadratic propagation
phase, for spectra whose slices satisfy the usual Fourier inversion conditions. -/
theorem paraxialOpticalWigner_shear (G : ℝ → ℝ → ℂ) (T τ u p : ℝ)
    (hReg : ∀ t x, Continuous (paraxialFourierSlice G t x) ∧ Integrable (paraxialFourierSlice G t x) ∧
      Integrable (𝓕 (paraxialFourierSlice G t x))) :
    opticalKernelWigner T (paraxialAngularKernel G τ) u p =
      opticalKernelWigner T (paraxialAngularKernel G 0) (u - τ * p) p := by
  obtain ⟨hC, hI, hF⟩ := hReg τ u
  obtain ⟨hC₀, hI₀, hF₀⟩ := hReg 0 (u - τ * p)
  rw [opticalKernelWigner_slice G T τ u p hC hI hF,
    opticalKernelWigner_slice G T 0 (u - τ * p) p hC₀ hI₀ hF₀]
  have hScale : 2 * Real.pi * (p / (2 * Real.pi)) = p := by field_simp [Real.pi_ne_zero]
  simp only [paraxialFourierSlice, hScale, zero_mul, sub_zero]

private def opticalSchwartzAffineSlice (H : SchwartzMap (ℝ × ℝ) ℂ) (a b : ℝ × ℝ)
    (ha : a.1 = 1 ∨ a.2 = 1) : SchwartzMap ℝ ℂ := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  let g (x : ℝ) := L x + b
  have hG : g.HasTemperateGrowth := L.hasTemperateGrowth.add (by fun_prop)
  have hAnti : AntilipschitzWith 1 g := by
    intro x y
    rw [Prod.edist_eq]
    simp only [ENNReal.coe_one, one_mul]
    rcases ha with h | h
    · apply le_trans _ (le_max_left _ _)
      change edist x y ≤ edist (x * a.1 + b.1) (y * a.1 + b.1)
      simpa only [h, mul_one, edist_add_right] using (le_rfl : edist x y ≤ edist x y)
    · apply le_trans _ (le_max_right _ _)
      change edist x y ≤ edist (x * a.2 + b.2) (y * a.2 + b.2)
      simpa only [h, mul_one, edist_add_right] using (le_rfl : edist x y ≤ edist x y)
  exact SchwartzMap.compCLMOfAntilipschitz ℂ hG hAnti H

private theorem opticalSchwartzAffineSlice_apply (H : SchwartzMap (ℝ × ℝ) ℂ) (a b : ℝ × ℝ)
    (ha : a.1 = 1 ∨ a.2 = 1) (x : ℝ) : opticalSchwartzAffineSlice H a b ha x = H (x • a + b) := rfl

/-- The angular spectrum obtained from a rapidly decaying mixed profile by
transforming the position variable. -/
def opticalSchwartzAngularProfile (H : SchwartzMap (ℝ × ℝ) ℂ) (ξ : ℝ) : ℝ → ℂ :=
  𝓕 (fun u : ℝ => H (u, ξ))

private theorem opticalSchwartzAngularProfile_inversion (H : SchwartzMap (ℝ × ℝ) ℂ) (u ξ : ℝ) :
    paraxialFourierSlice (opticalSchwartzAngularProfile H) 0 u ξ = H (u, ξ) := by
  let g := opticalSchwartzAffineSlice H (1, 0) (0, ξ) (Or.inl rfl)
  have hG : (g : ℝ → ℂ) = fun u => H (u, ξ) := by
    funext x
    simp [g, opticalSchwartzAffineSlice_apply]
  have hF : Integrable (𝓕 (g : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  have hFInv := g.integrable.fourierInv_fourier_eq hF (g.continuous.continuousAt (x := u))
  rw [hG] at hFInv
  change 𝓕⁻ (𝓕 (fun v : ℝ => H (v, ξ))) u = H (u, ξ) at hFInv
  rw [← hFInv, Real.fourierInv_eq']
  unfold paraxialFourierSlice opticalSchwartzAngularProfile
  apply integral_congr_ae
  refine Eventually.of_forall fun η => ?_
  simp only [zero_mul, sub_zero]
  change phase (2 * Real.pi * η * u) * _ = phase (2 * Real.pi * (u * η)) * _
  rw [show 2 * Real.pi * η * u = 2 * Real.pi * (u * η) by ring]

/-- Math Workspace anchor: h-50faa8ce3d90b85a.
Schwartz mixed profiles supply the regularity assumptions for the actual
quadratic propagation and its Wigner shear. -/
theorem paraxialSchwartzWigner_shear (H : SchwartzMap (ℝ × ℝ) ℂ) (T τ u p : ℝ) :
    let G := opticalSchwartzAngularProfile H
    opticalKernelWigner T (paraxialAngularKernel G τ) u p =
      opticalKernelWigner T (paraxialAngularKernel G 0) (u - τ * p) p := by
  apply paraxialOpticalWigner_shear
  intro t x
  let g := opticalSchwartzAffineSlice H (-(t * (2 * Real.pi)), 1) (x, 0) (Or.inr rfl)
  have hG : paraxialFourierSlice (opticalSchwartzAngularProfile H) t x = (g : ℝ → ℂ) := by
    funext ξ
    have hPhase : paraxialFourierSlice (opticalSchwartzAngularProfile H) t x ξ =
        paraxialFourierSlice (opticalSchwartzAngularProfile H) 0 (x - t * (2 * Real.pi * ξ)) ξ := by
      simp only [paraxialFourierSlice, zero_mul, sub_zero]
    rw [hPhase, opticalSchwartzAngularProfile_inversion]
    simp only [g, opticalSchwartzAffineSlice_apply]
    congr 1
    apply Prod.ext
    · change x - t * (2 * Real.pi * ξ) = ξ * -(t * (2 * Real.pi)) + x
      ring
    · change ξ = ξ * 1 + 0
      simp
  rw [hG]
  exact ⟨g.continuous, g.integrable, by rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable⟩

end MathLibrary.OpticalCoherence
