import MathLibrary.Analysis.SmoothSard.SardTheorem
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace MathLibrary.Analysis.ParametricSard

open Set MeasureTheory
open scoped ContDiff Topology

/-- Sard's Euclidean conclusion applies in any finite-dimensional real normed
source after a genuine linear change of coordinates. -/
theorem volume_critical_image_of_finiteDimensional_source
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ} (hp : 0 < p) {V : Set X} {g : X → EuclideanSpace ℝ (Fin p)}
    (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) :
    volume (g '' {x ∈ V | ¬ Function.Surjective (fderiv ℝ g x)}) = 0 := by
  let i : EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) ≃L[ℝ] X :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let W := i ⁻¹' V
  let h := g ∘ i
  have hW : IsOpen W := hV.preimage i.continuous
  have hh : ContDiffOn ℝ ∞ h W := hg.comp i.contDiff.contDiffOn (fun _ hx => hx)
  apply measure_mono_null _ (SmoothSard.volume_image_sardCriticalSet_eq_zero hp hW hh)
  rintro _ ⟨x, hx, rfl⟩
  have hEq : i (i.symm x) = x := i.apply_symm_apply x
  have hxW : i.symm x ∈ W := by
    change i (i.symm x) ∈ V
    rw [hEq]
    exact hx.1
  refine ⟨i.symm x, ⟨hxW, ?_⟩, congrArg g hEq⟩
  have hPoint := (hg.contDiffAt (hV.mem_nhds (show i (i.symm x) ∈ V from hxW))).differentiableAt
    (by simp)
  have hChain := (hPoint.hasFDerivAt.comp (i.symm x) i.toContinuousLinearMap.hasFDerivAt).fderiv
  change ¬ Function.Surjective (fderiv ℝ (g ∘ i) (i.symm x))
  rw [hChain, hEq]
  intro hSurj
  exact hx.2 fun y => by
    obtain ⟨v, hv⟩ := hSurj y
    exact ⟨i v, hv⟩

end MathLibrary.Analysis.ParametricSard
