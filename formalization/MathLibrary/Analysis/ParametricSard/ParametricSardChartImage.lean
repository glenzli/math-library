import MathLibrary.Analysis.ParametricSard.SardFiniteDimensionalSource
import MathLibrary.Analysis.ParametricSard.ParametricKernelProjection

namespace MathLibrary.Analysis.ParametricSard

open Set MeasureTheory
open scoped ContDiff Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [FiniteDimensional ℝ T]

/-- In a smooth zero-fiber chart, the parameters with a nonsurjective first slice
derivative are part of the null set of critical projection values. -/
theorem volume_bad_parameter_image_of_zeroFiber_chart {p : ℕ} (hp : 0 < p)
    {F : X × Space[p] → Y} {V : Set T} {ψ : T → X × Space[p]}
    (hV : IsOpen V) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hRange : ∀ y ∈ V, (fderiv ℝ ψ y).range = (fderiv ℝ F (ψ y)).ker)
    (hTotal : ∀ y ∈ V, DifferentiableAt ℝ F (ψ y) ∧
      Function.Surjective (fderiv ℝ F (ψ y))) :
    volume ((Prod.snd ∘ ψ) '' {y ∈ V |
      ¬ Function.Surjective (fderiv ℝ (fun x => F (x, (ψ y).2)) (ψ y).1)}) = 0 := by
  let g : T → Space[p] := Prod.snd ∘ ψ
  have hg : ContDiffOn ℝ ∞ g V := hψ.snd
  apply measure_mono_null _ (volume_critical_image_of_finiteDimensional_source hp hV hg)
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, ⟨hy.1, ?_⟩, rfl⟩
  intro hSurj
  have hDiffψ := (hψ.contDiffAt (hV.mem_nhds hy.1)).differentiableAt (by simp)
  have hChain := (hasFDerivAt_snd.comp y hDiffψ.hasFDerivAt).fderiv
  have hD := fderiv_prod_eq_coprod_slices (hTotal y hy.1).1
  have hProjection : Function.Surjective
      ((ContinuousLinearMap.snd ℝ X Space[p]).comp (fderiv ℝ F (ψ y)).ker.subtypeL) := by
    intro w
    obtain ⟨v, hv⟩ := hSurj w
    have hvKer : fderiv ℝ ψ y v ∈ (fderiv ℝ F (ψ y)).ker := by
      rw [← hRange y hy.1]
      exact ⟨v, rfl⟩
    change fderiv ℝ (Prod.snd ∘ ψ) y v = w at hv
    rw [hChain] at hv
    exact ⟨⟨fderiv ℝ ψ y v, hvKer⟩, hv⟩
  have hTotalSurj := (hTotal y hy.1).2
  rw [hD] at hProjection hTotalSurj
  exact hy.2 ((surjective_snd_comp_ker_coprod_iff hTotalSurj).1 hProjection)

end MathLibrary.Analysis.ParametricSard
