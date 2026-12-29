import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Symmetry of the normal derivative in real local hypersurface coordinates -/

open Filter
open scoped ContDiff InnerProductSpace Topology

namespace MathLibrary.GeometricMeasureTheory

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate normal–tangent orthogonality in two chart directions and
cancel the common mixed derivative of the actual parametrization. -/
theorem normal_chart_derivative_inner_symmetric
    {chart normal : P → E} {p : P} (hc : ContDiffAt ℝ 2 chart p)
    (hn : DifferentiableAt ℝ normal p)
    (horth : ∀ᶠ q in 𝓝 p, ∀ v, ⟪normal q, fderiv ℝ chart q v⟫_ℝ = 0)
    (a b : P) :
    ⟪fderiv ℝ normal p a, fderiv ℝ chart p b⟫_ℝ =
      ⟪fderiv ℝ normal p b, fderiv ℝ chart p a⟫_ℝ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ chart) p :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hiden (u v : P) :
      ⟪normal p, fderiv ℝ (fderiv ℝ chart) p u v⟫_ℝ +
        ⟪fderiv ℝ normal p u, fderiv ℝ chart p v⟫_ℝ = 0 := by
    have hv := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v p)
    have hd := hn.hasFDerivAt.inner (𝕜 := ℝ) hv
    have hzero : (fun _ : P => (0 : ℝ)) =ᶠ[𝓝 p]
        (fun q => ⟪normal q, fderiv ℝ chart q v⟫_ℝ) :=
      horth.mono fun q hq => (hq v).symm
    have hsame := (hd.congr_of_eventuallyEq hzero).unique
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p)
    have heval := congrArg (fun L : P →L[ℝ] ℝ => L u) hsame
    simpa only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] using heval
  have hab := hiden a b
  rw [hc.isSymmSndFDerivAt (by simp) a b] at hab
  linarith [hiden b a]

end MathLibrary.GeometricMeasureTheory
