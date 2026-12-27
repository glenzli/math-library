import MathLibrary.Analysis.SmoothSard.SardProductInduction
import MathLibrary.Analysis.SmoothSard.SardScalarCoordinate

namespace MathLibrary.Analysis.SmoothSard

open Filter Set MeasureTheory
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- A nonzero pivot gives an open neighborhood with null critical image via
the lower-dimensional Sard conclusion in an actual smooth chart. -/
theorem exists_open_null_critical_image_of_pivot
    {U : Set (ℝ × E)} {f : ℝ × E → ℝ × F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x₀ : ℝ × E} (hx₀ : x₀ ∈ U)
    (hPivot : fderiv ℝ (fun x => (f x).1) x₀ (1, 0) ≠ 0)
    {μ : Measure ℝ} {ν : Measure F} [SFinite ν]
    (hLower : ∀ (V : Set E) (g : E → F), IsOpen V → ContDiffOn ℝ ∞ g V →
      ν (g '' {y ∈ V | ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    ∃ W : Set (ℝ × E), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      (μ.prod ν) (f '' {x ∈ W | ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨e, hx₀e, heU, -, -, heSmooth, heHeight⟩ :=
    exists_smooth_scalar_coordinate_chart hU hf.fst hx₀ hPivot
  let g : ℝ × E → F := fun y => (f (e.symm y)).2
  let G : ℝ × E → ℝ × F := fun y => (y.1, g y)
  have hMap : MapsTo e.symm e.target U := fun _ hy => heU (e.map_target hy)
  have hg : ContDiffOn ℝ ∞ g e.target := (hf.comp heSmooth hMap).snd
  have hEq : EqOn G (f ∘ e.symm) e.target := fun y hy =>
    Prod.ext (heHeight y hy).2.symm rfl
  refine ⟨e.source, e.open_source, hx₀e, heU, ?_⟩
  apply measure_mono_null _ (measure_heightGraph_critical_image_eq_zero e.open_target hg hLower)
  rintro _ ⟨x, hx, rfl⟩
  have hTarget := e.map_source hx.1
  have hInv := e.left_inv hx.1
  refine ⟨e x, ⟨hTarget, ?_⟩, (hEq hTarget).trans (congrArg f hInv)⟩
  have hEvent : G =ᶠ[𝓝 (e x)] f ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hTarget] with z hz
    exact hEq hz
  have hSymm := (heSmooth.contDiffAt (e.open_target.mem_nhds hTarget)).differentiableAt (by simp)
  have hDiff := (hf.contDiffAt (hU.mem_nhds (heU (e.map_target hTarget)))).differentiableAt (by simp)
  have hChain := (hDiff.hasFDerivAt.comp (e x) hSymm.hasFDerivAt).fderiv
  rw [hEvent.fderiv_eq, hChain, hInv]
  intro hs
  exact hx.2 (fun y => by
    obtain ⟨v, hv⟩ := hs y
    exact ⟨fderiv ℝ (e.symm : ℝ × E → ℝ × E) (e x) v, hv⟩)

end MathLibrary.Analysis.SmoothSard
