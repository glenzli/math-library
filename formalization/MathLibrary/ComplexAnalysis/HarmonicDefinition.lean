import Mathlib.Analysis.Complex.Harmonic.Analytic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

namespace MathLibrary.ComplexAnalysis
open InnerProductSpace Filter Set Complex
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-19e200bedf4d81a3 -/
theorem harmonicOnNhd_iff_complex_coordinate_laplacian {U : Set ℂ} (hU : IsOpen U)
    (u : ℂ → ℝ) :
    HarmonicOnNhd u U ↔
      ContDiffOn ℝ 2 u U ∧
        ∀ z ∈ U, iteratedFDeriv ℝ 2 u z ![1,1] +
          iteratedFDeriv ℝ 2 u z ![Complex.I,Complex.I] = 0 := by
  constructor
  · intro hu
    refine ⟨hu.contDiffOn,?_⟩
    intro z hz
    have h := (hu z hz).2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_complexPlane] at h
    exact h
  · rintro ⟨hd,hl⟩ z hz
    refine ⟨hd.contDiffAt (hU.mem_nhds hz),?_⟩
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    exact hl w hw

/-- Math Workspace anchor: h-19e200bedf4d81a3 -/
def IsHarmonicConjugateOn (u v : ℂ → ℝ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ (fun z => (u z:ℂ)+(v z:ℂ)*I) U

/-- Math Workspace anchor: h-19e200bedf4d81a3 -/
theorem harmonicConjugateOn_iff_analytic {U : Set ℂ} (hU : IsOpen U) (u v : ℂ→ℝ) :
    IsHarmonicConjugateOn u v U ↔
      AnalyticOnNhd ℂ (fun z => (u z:ℂ)+(v z:ℂ)*I) U :=
  (Complex.analyticOnNhd_iff_differentiableOn hU).symm

end
end MathLibrary.ComplexAnalysis
