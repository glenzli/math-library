import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected

namespace MathLibrary.ComplexAnalysis
open Complex Set Metric InnerProductSpace
noncomputable section

/-- Math Workspace anchor: h-9c19dc0c31129323 -/
theorem harmonicConjugate_unique_on_ball {a : ℂ} {R : ℝ} {u v₁ v₂ : ℂ → ℝ}
    (h₁ : DifferentiableOn ℂ (fun z => (u z:ℂ)+(v₁ z:ℂ)*I) (ball a R))
    (h₂ : DifferentiableOn ℂ (fun z => (u z:ℂ)+(v₂ z:ℂ)*I) (ball a R)) :
    ∃ c : ℝ, ∀ z ∈ ball a R, v₁ z-v₂ z=c := by
  by_cases hR : 0 < R
  · let F : ℂ → ℂ := fun z => (u z:ℂ)+(v₁ z:ℂ)*I
    let G : ℂ → ℂ := fun z => (u z:ℂ)+(v₂ z:ℂ)*I
    have hd : AnalyticOnNhd ℂ (F-G) (ball a R) :=
      (h₁.analyticOnNhd isOpen_ball).sub (h₂.analyticOnNhd isOpen_ball)
    have hr : ∀ z ∈ ball a R, ((F-G) z).re=0 := by
      intro z _
      change (F z-G z).re=0
      simp [F,G]
    obtain ⟨c,hc⟩ := hd.eq_re_add_const_mul_I_of_re_eq_const hr isOpen_ball (isConnected_ball hR)
    refine ⟨c,?_⟩
    intro z hz
    have he := congrArg Complex.im (hc z hz)
    simpa [F,G] using he
  · refine ⟨0,?_⟩
    simp [ball_eq_empty.mpr (le_of_not_gt hR)]

end
end MathLibrary.ComplexAnalysis
