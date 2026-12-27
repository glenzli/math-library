import MathLibrary.Analysis.ParametricSard.SardEmbeddedChart
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open Filter Set
open scoped ContDiff ENat Topology

namespace MathLibrary.Analysis.ParametricSard

private theorem iteratedFDeriv_two_comp_at_stationary
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : X → Y} {f : Y → Z} {x : X} (hτ : ContDiffAt ℝ 2 τ x)
    (hf : ContDiffAt ℝ 2 f (τ x)) (hZero : fderiv ℝ f (τ x) = 0) (v : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (f ∘ τ) x v =
      iteratedFDeriv ℝ 2 f (τ x) (fun i => fderiv ℝ τ x (v i)) := by
  have hEvent : fderiv ℝ (f ∘ τ) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ f (τ z)).comp (fderiv ℝ τ z) := by
    filter_upwards [hτ.eventually (by norm_num),
      hτ.continuousAt.preimage_mem_nhds (hf.eventually (by norm_num))] with z hz hz'
    have hzF : ContDiffAt ℝ 2 f (τ z) := hz'
    exact fderiv_comp z (hzF.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have hτAt := hτ.differentiableAt (by norm_num)
  have hτDeriv : DifferentiableAt ℝ (fderiv ℝ τ) x :=
    (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hfDeriv : DifferentiableAt ℝ (fderiv ℝ f) (τ x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hCompDeriv : DifferentiableAt ℝ (fun z => fderiv ℝ f (τ z)) x := hfDeriv.comp x hτAt
  have hChain : fderiv ℝ (fun z => fderiv ℝ f (τ z)) x =
      (fderiv ℝ (fderiv ℝ f) (τ x)).comp (fderiv ℝ τ x) := fderiv_comp x hfDeriv hτAt
  simp only [iteratedFDeriv_two_apply]
  rw [hEvent.fderiv_eq, fderiv_clm_comp hCompDeriv hτDeriv, hZero, hChain]
  simp [ContinuousLinearMap.comp_apply]

namespace SmoothEmbeddedChart

variable {E D B D' B' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [NormedAddCommGroup B'] [NormedSpace ℝ B']
  {M : Set E} (C : SmoothEmbeddedChart M D B) (C' : SmoothEmbeddedChart M D' B')

/-- At a stationary point the actual second derivatives in embedded charts
are congruent via the derivative of the overlap transition.

Math Workspace anchor: h-fab1646e064e2bad
-/
theorem iteratedFDeriv_two_parametrized_comp_of_overlap {x : E}
    (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source)
    {g : E → ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hCrit : fderiv ℝ (g ∘ C'.parametrization) (C'.parameters x) = 0) (v : Fin 2 → D) :
    iteratedFDeriv ℝ 2 (g ∘ C.parametrization) (C.parameters x) v =
      iteratedFDeriv ℝ 2 (g ∘ C'.parametrization) (C'.parameters x)
        (fun i => fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters x) (v i)) := by
  let τ := C'.parameters ∘ C.parametrization
  have hy := C.parameters_mem hx
  have hy' := C'.parameters_mem hx'
  have hTwoInf : (2 : WithTop ℕ∞) ≤ ∞ := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hC : ContDiffAt ℝ 2 C.parametrization (C.parameters x) :=
    (C.contDiffOn_parametrization.contDiffAt (C.parameterDomain_open.mem_nhds hy)).of_le hTwoInf
  have hC' : ContDiffAt ℝ 2 C'.parametrization (C'.parameters x) :=
    (C'.contDiffOn_parametrization.contDiffAt (C'.parameterDomain_open.mem_nhds hy')).of_le hTwoInf
  have hWhere : C.parametrization (C.parameters x) ∈ C'.coordinates.source := by
    rw [C.parametrization_parameters hx]
    exact hx'.2
  have hρ : ContDiffAt ℝ 2 C'.parameters (C.parametrization (C.parameters x)) :=
    (C'.contDiffOn_parameters.contDiffAt (C'.coordinates.open_source.mem_nhds hWhere)).of_le hTwoInf
  have hτ : ContDiffAt ℝ 2 τ (C.parameters x) := hρ.comp _ hC
  have hPoint : τ (C.parameters x) = C'.parameters x :=
    congrArg C'.parameters (C.parametrization_parameters hx)
  have hf : ContDiffAt ℝ 2 (g ∘ C'.parametrization) (τ (C.parameters x)) := by
    rw [hPoint]
    have hg' : ContDiffAt ℝ 2 g (C'.parametrization (C'.parameters x)) := by
      rwa [C'.parametrization_parameters hx']
    exact hg'.comp _ hC'
  have hSame : (g ∘ C'.parametrization) ∘ τ =ᶠ[𝓝 (C.parameters x)] g ∘ C.parametrization := by
    filter_upwards [C.parameterDomain_open.mem_nhds hy,
      hC.continuousAt.preimage_mem_nhds (C'.coordinates.open_source.mem_nhds hWhere)] with y hyV hyS
    exact congrArg g (C'.parametrization_parameters ⟨(C.parametrization_mem hyV).1, hyS⟩)
  rw [← ((hSame.iteratedFDeriv ℝ 2).eq_of_nhds)]
  simpa only [hPoint] using iteratedFDeriv_two_comp_at_stationary hτ hf (hPoint.symm ▸ hCrit) v

/-- Null directions of the actual curried Hessian are transported by the
bijective derivative of the chart transition. -/
theorem mem_hessian_ker_iff_of_overlap {x : E}
    (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source)
    {g : E → ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hCrit : fderiv ℝ (g ∘ C'.parametrization) (C'.parameters x) = 0) (v : D) :
    v ∈ (fderiv ℝ (fderiv ℝ (g ∘ C.parametrization)) (C.parameters x)).ker ↔
      fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters x) v ∈
        (fderiv ℝ (fderiv ℝ (g ∘ C'.parametrization)) (C'.parameters x)).ker := by
  let A := fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters x)
  let H := fderiv ℝ (fderiv ℝ (g ∘ C.parametrization)) (C.parameters x)
  let H' := fderiv ℝ (fderiv ℝ (g ∘ C'.parametrization)) (C'.parameters x)
  have hBilinear (w : D) : H v w = H' (A v) (A w) := by
    let args (i : Fin 2) : D := if i.val = 0 then v else w
    simpa [iteratedFDeriv_two_apply, args, A, H, H'] using
      C.iteratedFDeriv_two_parametrized_comp_of_overlap C' hx hx' hg hCrit args
  change H v = 0 ↔ H' (A v) = 0
  constructor
  · intro hv
    ext w'
    obtain ⟨w, rfl⟩ := (C.bijective_fderiv_transition C' hx hx').2 w'
    change H' (A v) (A w) = 0
    rw [← hBilinear w, hv, ContinuousLinearMap.zero_apply]
  · intro hv
    ext w
    simp only [hBilinear w, hv, ContinuousLinearMap.zero_apply]

end SmoothEmbeddedChart

end MathLibrary.Analysis.ParametricSard
