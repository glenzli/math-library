import MathLibrary.OpticalCoherence.CovarianceSpectrum
import Mathlib.Analysis.Fourier.LpSpace

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

abbrev RealLineL2 := Lp ℂ 2 (volume : Measure ℝ)

-- Mathlib's Plancherel isometry uses cyclic Fourier frequency ξ. The source uses angular
-- frequency p=2πξ, so the multiplier is expressed at that exact argument.
def quadraticFourierAngle (τ ξ : ℝ) : ℝ := -τ*(2*Real.pi*ξ)^2/2

theorem quadratic_fourier_angle_measurable (τ : ℝ) : Measurable (quadraticFourierAngle τ) := by
  unfold quadraticFourierAngle
  fun_prop

def quadraticPhaseEquiv (τ : ℝ) : RealLineL2 ≃ₗᵢ[ℂ] RealLineL2 :=
  LinearIsometryEquiv.ofSurjective
    (phaseLpIsometry (ν:=volume) (quadraticFourierAngle τ) (quadratic_fourier_angle_measurable τ))
    (phaseLpIsometry_surjective (ν:=volume) (quadraticFourierAngle τ) (quadratic_fourier_angle_measurable τ))

/-- Math Workspace anchor: h-30287ed76513d2b5。实际 Plancherel 与模一乘子的复合酉同构。 -/
def quadraticFourierEquiv (τ : ℝ) : RealLineL2 ≃ₗᵢ[ℂ] RealLineL2 :=
  ((Lp.fourierTransformₗᵢ ℝ ℂ).trans (quadraticPhaseEquiv τ)).trans
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm

def quadraticFourierOperator (τ : ℝ) : RealLineL2 →L[ℂ] RealLineL2 :=
  (quadraticFourierEquiv τ).toContinuousLinearEquiv

/-- Math Workspace anchor: h-30287ed76513d2b5。真实 Fourier 侧角频率二次相位乘子。 -/
theorem quadratic_fourier_multiplier (τ : ℝ) (f : RealLineL2) :
    (fun ξ => (Lp.fourierTransformₗᵢ ℝ ℂ (quadraticFourierOperator τ f)) ξ) =ᵐ[(volume : Measure ℝ)]
      fun ξ => phase (quadraticFourierAngle τ ξ) * (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ := by
  have h : Lp.fourierTransformₗᵢ ℝ ℂ (quadraticFourierOperator τ f) =
      phaseLpIsometry (ν:=volume) (quadraticFourierAngle τ) (quadratic_fourier_angle_measurable τ)
        (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
    change Lp.fourierTransformₗᵢ ℝ ℂ
      ((Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (quadraticPhaseEquiv τ (Lp.fourierTransformₗᵢ ℝ ℂ f))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [h]
  exact phaseLpIsometry_ae _ _ _

/-- Math Workspace anchor: h-30287ed76513d2b5。酉性及两个伴随复合恒等式。 -/
theorem quadratic_fourier_unitary (τ : ℝ) :
    (∀ f, ‖quadraticFourierOperator τ f‖ = ‖f‖) ∧
    Function.Surjective (quadraticFourierOperator τ) ∧
    (quadraticFourierOperator τ).adjoint.comp (quadraticFourierOperator τ) = 1 ∧
    (quadraticFourierOperator τ).comp (quadraticFourierOperator τ).adjoint = 1 := by
  let U := quadraticFourierEquiv τ
  let T := quadraticFourierOperator τ
  have hn : ∀ f, ‖T f‖=‖f‖ := U.norm_map
  have hS : Function.Surjective T := U.surjective
  have hleft := T.norm_map_iff_adjoint_comp_self.mp hn
  have hAdj : T.adjoint = U.symm.toContinuousLinearEquiv := LinearIsometryEquiv.adjoint_eq_symm U
  refine ⟨hn,hS,hleft,?_⟩
  rw [hAdj]
  ext1 f
  exact U.apply_symm_apply f

/-- Math Workspace anchor: h-30287ed76513d2b5。真实协方差共轭及均方能量。 -/
theorem quadratic_fourier_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → RealLineL2} (hA : MemLp A 2 μ) (τ : ℝ) :
    covariance μ (fun t => quadraticFourierOperator τ (A t)) =
      (quadraticFourierOperator τ).comp ((covariance μ A).comp (quadraticFourierOperator τ).adjoint) ∧
    meanEnergy μ (fun t => quadraticFourierOperator τ (A t)) = meanEnergy μ A := by
  exact ⟨covariance_transport hA _,energy_transport_isometry A _ (quadratic_fourier_unitary τ).1⟩

/-- Math Workspace anchor: h-30287ed76513d2b5。单位本征向量及非零本征空间对应。 -/
theorem quadratic_fourier_eigenvector_source (τ : ℝ) (K : RealLineL2 →L[ℂ] RealLineL2)
    (lam : ℂ) (ψ : RealLineL2) (he : K ψ = lam • ψ) (hn : ‖ψ‖ = 1) :
    let U := quadraticFourierOperator τ
    let Kout := U.comp (K.comp U.adjoint)
    Kout (U ψ) = lam • U ψ ∧ ‖U ψ‖ = 1 ∧
    (∀ z : ℂ, z ≠ 0 →
      Nonempty (Module.End.eigenspace (K : RealLineL2 →ₗ[ℂ] RealLineL2) z ≃ₗ[ℂ]
        Module.End.eigenspace (Kout : RealLineL2 →ₗ[ℂ] RealLineL2) z) ∧
      Module.finrank ℂ (Module.End.eigenspace (K : RealLineL2 →ₗ[ℂ] RealLineL2) z) =
        Module.finrank ℂ (Module.End.eigenspace (Kout : RealLineL2 →ₗ[ℂ] RealLineL2) z)) := by
  dsimp only
  obtain ⟨hU,_,hleft,_⟩ := quadratic_fourier_unitary τ
  let U := quadraticFourierOperator τ
  have hleft' : U.adjoint (U ψ) = ψ := by
    exact congrFun (congrArg DFunLike.coe hleft) ψ
  refine ⟨?_,(hU ψ).trans hn,?_⟩
  · change U (K (U.adjoint (U ψ))) = lam • U ψ
    rw [hleft',he,map_smul]
  · intro z hz
    let E := eigenspaceTransportEquiv K U hU hz
    exact ⟨⟨E⟩,E.finrank_eq⟩

end MathLibrary.OpticalCoherence
