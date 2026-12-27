import MathLibrary.Analysis.SmoothSard.SardScalarCoordinate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.MeasureSpace

namespace MathLibrary.Analysis.SmoothSard

open Set MeasureTheory
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] [MeasurableSpace F]

/-- The scalar zero set is a hypersurface near a nonzero pivot, and points
with vanishing original derivative are critical in its lower-dimensional chart.

Math Workspace anchor: h-958066b95a208456
-/
theorem exists_open_null_flat_image_of_scalar_pivot
    {U : Set (ℝ × E)} {f : ℝ × E → F} {h : ℝ × E → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    {x₀ : ℝ × E} (hx₀ : x₀ ∈ U)
    (hPivot : fderiv ℝ h x₀ (1, 0) ≠ 0) {ν : Measure F}
    (hLower : ∀ (V : Set E) (g : E → F), IsOpen V → ContDiffOn ℝ ∞ g V →
      ν (g '' {y ∈ V | ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    ∃ W : Set (ℝ × E), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ν (f '' {x ∈ W | h x = 0 ∧ fderiv ℝ f x = 0}) = 0 := by
  obtain ⟨e, hx₀e, heU, he, -, heSmooth, -⟩ :=
    exists_smooth_scalar_coordinate_chart hU hh hx₀ hPivot
  let V : Set E := Prod.mk (0 : ℝ) ⁻¹' e.target
  let ψ : E → ℝ × E := fun y => e.symm (0, y)
  have hV : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hψ : ContDiffOn ℝ ∞ ψ V :=
    heSmooth.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn (fun _ hy => hy)
  have hMap : MapsTo ψ V U := fun _ hy => heU (e.map_target hy)
  have hFψ := hf.comp hψ hMap
  refine ⟨e.source, e.open_source, hx₀e, heU, ?_⟩
  apply measure_mono_null _ (hLower V (f ∘ ψ) hV hFψ)
  rintro _ ⟨x, hx, rfl⟩
  have hxChart : e x = (0, x.2) := by
    change (e : (ℝ × E) → ℝ × E) x = (0, x.2)
    rw [he]
    exact Prod.ext hx.2.1 rfl
  have hxV : x.2 ∈ V := by
    change (0, x.2) ∈ e.target
    rw [← hxChart]
    exact e.map_source hx.1
  have hxψ : ψ x.2 = x := by
    change e.symm (0, x.2) = x
    rw [← hxChart, e.left_inv hx.1]
  have hψDiff := (hψ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
  have hfDiff := (hf.contDiffAt (hU.mem_nhds (hMap hxV))).differentiableAt (by simp)
  have hChain := (hfDiff.hasFDerivAt.comp x.2 hψDiff.hasFDerivAt).fderiv
  refine ⟨x.2, ⟨hxV, ?_⟩, congrArg f hxψ⟩
  rw [hChain, hxψ, hx.2.2, ContinuousLinearMap.zero_comp]
  intro hSurj
  obtain ⟨z, hz⟩ := exists_ne (0 : F)
  obtain ⟨y, hy⟩ := hSurj z
  exact hz hy.symm

end MathLibrary.Analysis.SmoothSard
