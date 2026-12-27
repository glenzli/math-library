import MathLibrary.Analysis.GevreyFourier.GevreyFourierReconstruction
import MathLibrary.Analysis.GevreyFourier.GevreyBumpFourierDecay

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform

/-- Any larger angular decay exponent would force a strictly lower Gevrey order
on the actual bump, contradicting its sharpness at zero. -/
theorem gevreyBump_no_faster_fourier_decay {p β C c : ℝ} (hp : 0 < p)
    (hFaster : p / (p + 1) < β) (hC : 0 < C) (hc : 0 < c) :
    ¬ ∀ ξ : ℝ, ‖fourierUnscaled (fun x : ℝ => (gevreyBump p x : ℂ)) ξ‖ ≤
      C * Real.exp (-(c * |ξ| ^ β)) := by
  intro hAssume
  let f (t : ℝ) : ℂ := gevreyBump p t
  obtain ⟨σ, D, hσ, hCritical, hD, hDecay⟩ :=
    exists_subcritical_gevrey_decay_of_faster_fourier_exponent hp hFaster hC hc hAssume
  have hSmooth := (gevreyBump_global_bound hp).1
  have hSmoothC : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hSmooth
  have hCompactR : HasCompactSupport (gevreyBump p) := by
    change IsCompact (tsupport (gevreyBump p))
    rw [tsupport_gevreyBump]
    exact isCompact_Icc
  have hCompactC : HasCompactSupport f := hCompactR.mono fun t ht hz =>
    ht (by simp [f, hz])
  have hSupp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ t ∂volume, t ∉ K → f t = 0 :=
    ⟨tsupport f, hCompactC, Eventually.of_forall fun _ => image_eq_zero_of_notMem_tsupport⟩
  have hInt : Integrable f := hSmoothC.continuous.integrable_of_hasCompactSupport hCompactC
  obtain ⟨g, hRep, _, hSmoothG, B, A, hB, hA, hEst⟩ :=
    (fourier_decay_iff_ae_gevrey_representative hInt hSupp hσ).mp
      ⟨D, c, hD, hc, by simpa only [neg_mul] using hDecay⟩
  have hPoint : g = f := Measure.eq_of_ae_eq hRep hSmoothG.continuous hSmoothC.continuous
  subst g
  have hLower : GevreyOn σ (gevreyBump p) univ := by
    refine ⟨hSmooth.contDiffOn, ?_⟩
    intro l r _
    refine ⟨B, A, hB, hA, fun n t _ => ?_⟩
    have hNorm : ‖iteratedDeriv n f t‖ = |iteratedDeriv n (gevreyBump p) t| := by
      simpa only [f, Function.comp_def, Complex.ofRealLI_apply,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
          Complex.ofRealLI.norm_iteratedFDeriv_comp_left
            (hSmooth.contDiffAt (x := t)) (i := n) (WithTop.coe_le_coe.mpr le_top)
    rw [← hNorm]
    exact hEst n t
  exact gevreyBump_not_gevreyOn_zero hp hσ hCritical isOpen_univ (mem_univ 0) hLower

/-- The critical angular-frequency decay exponent of the actual bump is `p/(p+1)`.

Math Workspace anchor: h-d5e33d9b2afb7102
-/
theorem gevreyBump_exact_fourier_exponent {p : ℝ} (hp : 0 < p) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ξ : ℝ,
      ‖fourierUnscaled (fun t : ℝ => (gevreyBump p t : ℂ)) ξ‖ ≤
        C * Real.exp (-(c * |ξ| ^ (p / (p + 1))))) ∧
    ∀ β : ℝ, p / (p + 1) < β → ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ξ : ℝ,
      ‖fourierUnscaled (fun t : ℝ => (gevreyBump p t : ℂ)) ξ‖ ≤
        C * Real.exp (-(c * |ξ| ^ β)) := by
  constructor
  · obtain ⟨C, c, hC, hc, hBound⟩ := gevreyBump_fourier_decay hp
    exact ⟨C, c, hC, hc, fun ξ => by
      rw [fourierUnscaled, fourier_rescaled_eq_integral]
      exact hBound ξ⟩
  · intro β hβ h
    obtain ⟨C, c, hC, hc, hBound⟩ := h
    exact gevreyBump_no_faster_fourier_decay hp hβ hC hc hBound

/-- The bump with parameter two has a `2/3` Fourier decay bound and no uniform
`3/4` stretched-exponential bound.

Math Workspace anchor: h-ff606e5532b91592
-/
theorem gevreyBump_two_fourier_exponents :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ξ : ℝ,
      ‖fourierUnscaled (fun t : ℝ => (gevreyBump 2 t : ℂ)) ξ‖ ≤
        C * Real.exp (-(c * |ξ| ^ (2 / 3 : ℝ)))) ∧
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ξ : ℝ,
      ‖fourierUnscaled (fun t : ℝ => (gevreyBump 2 t : ℂ)) ξ‖ ≤
        C * Real.exp (-(c * |ξ| ^ (3 / 4 : ℝ))) := by
  have h := gevreyBump_exact_fourier_exponent (p := 2) two_pos
  rw [show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num] at h
  exact ⟨h.1, h.2 (3 / 4) (by norm_num)⟩

end MathLibrary.Analysis
