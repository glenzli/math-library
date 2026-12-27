import MathLibrary.Analysis.SmoothSard.SardCoordinateSlice
import MathLibrary.Analysis.SmoothSard.SardHeightGraphMeasure
import MathLibrary.Analysis.SmoothSard.SardCompactCriticalSet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Lindelof

namespace MathLibrary.Analysis.SmoothSard

open Set MeasureTheory
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- The analytic induction step on a single compact piece of a height chart.

Math Workspace anchor: h-238d51524ce744d5
-/
theorem measure_heightGraph_critical_image_eq_zero_on_compact
    {U K : Set (ℝ × E)} {g : ℝ × E → F}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {μ : Measure ℝ} {ν : Measure F} [SFinite ν]
    (hLower : ∀ (V : Set E) (f : E → F), IsOpen V → ContDiffOn ℝ ∞ f V →
      ν (f '' {x ∈ V | ¬ Function.Surjective (fderiv ℝ f x)}) = 0) :
    (μ.prod ν) ((fun x : ℝ × E => (x.1, g x)) ''
      {x ∈ K | ¬ Function.Surjective (fderiv ℝ (fun z : ℝ × E => (z.1, g z)) x)}) = 0 := by
  let G : ℝ × E → ℝ × F := fun x => (x.1, g x)
  let S : Set (ℝ × E) := {x ∈ K | ¬ Function.Surjective (fderiv ℝ G x)}
  have hG : ContDiffOn ℝ ∞ G U := contDiff_fst.contDiffOn.prodMk hg
  have hS : IsCompact S := isCompact_nonsurjective_fderiv_on hU (hG.of_le (by simp)) hK hKU
  refine measure_heightGraph_image_eq_zero_of_compact hS
    (hg.continuousOn.mono (fun x hx => hKU hx.1)) ?_
  intro t
  let V : Set E := Prod.mk t ⁻¹' U
  let f : E → F := fun y => g (t, y)
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hf : ContDiffOn ℝ ∞ f V := hg.comp (contDiff_prodMk_right t).contDiffOn (fun _ hx => hx)
  apply measure_mono_null _ (hLower V f hV hf)
  rintro _ ⟨y, hy, rfl⟩
  have hyU : (t, y) ∈ U := hKU hy.1
  have hySmooth : DifferentiableAt ℝ g (t, y) :=
    (hg.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
  exact ⟨y, ⟨hyU, fun hs => hy.2
    ((surjective_fderiv_heightGraph_iff_surjective_slice hySmooth).2 hs)⟩, rfl⟩

/-- The positive rank induction step in height coordinates, obtained from the
compact Fubini argument through a countable cover of the open chart. -/
theorem measure_heightGraph_critical_image_eq_zero
    [FiniteDimensional ℝ E] {U : Set (ℝ × E)} {g : ℝ × E → F}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {μ : Measure ℝ} {ν : Measure F} [SFinite ν]
    (hLower : ∀ (V : Set E) (f : E → F), IsOpen V → ContDiffOn ℝ ∞ f V →
      ν (f '' {x ∈ V | ¬ Function.Surjective (fderiv ℝ f x)}) = 0) :
    (μ.prod ν) ((fun x : ℝ × E => (x.1, g x)) ''
      {x ∈ U | ¬ Function.Surjective (fderiv ℝ (fun z : ℝ × E => (z.1, g z)) x)}) = 0 := by
  classical
  let B := {b : (ℝ × E) × ℝ | Metric.closedBall b.1 b.2 ⊆ U}
  let O : B → Set (ℝ × E) := fun b => Metric.ball b.val.1 b.val.2
  have hCover : U ⊆ ⋃ b, O b := by
    intro x hx
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU x hx
    have hClosed := (Metric.closedBall_subset_ball (x := x) (show r / 2 < r by linarith)).trans hBall
    exact mem_iUnion.mpr ⟨⟨(x, r / 2), hClosed⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨c, hc, hSubcover⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    O (fun _ => Metric.isOpen_ball) hCover
  letI : Countable c := hc.to_subtype
  let G : ℝ × E → ℝ × F := fun x => (x.1, g x)
  let A : c → Set (ℝ × F) := fun b => G ''
    {x ∈ Metric.closedBall b.val.val.1 b.val.val.2 | ¬ Function.Surjective (fderiv ℝ G x)}
  have hUnion : (μ.prod ν) (⋃ b, A b) = 0 := by
    apply measure_iUnion_null
    intro b
    exact measure_heightGraph_critical_image_eq_zero_on_compact hU hg
      (isCompact_closedBall _ _) b.val.property hLower
  apply measure_mono_null _ hUnion
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hSubcover hx.1)
  obtain ⟨hbc, hxb⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨⟨b, hbc⟩, x, ⟨Metric.ball_subset_closedBall hxb, hx.2⟩, rfl⟩

end MathLibrary.Analysis.SmoothSard
