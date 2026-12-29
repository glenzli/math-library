import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Embedded hypersurface charts for normal coordinates -/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

/-- A regular embedded parametrization about the specified point. The chart
source is open in the full parameter space, and the chart target is open
relative to the hypersurface. The given normal is orthogonal along the chart. -/
structure ShortNormalEmbeddedChart (m : ℕ) (M : Set (E[m])) (ν : M → E[m]) (x : M) where
  coordinates : OpenPartialHomeomorph (P[m]) M
  center : P[m]
  center_mem : center ∈ coordinates.source
  center_eq : coordinates center = x
  smoothOn : ContDiffOn ℝ 2 (fun u => ((coordinates u : M) : E[m])) coordinates.source
  regularOn : ∀ u ∈ coordinates.source,
    Function.Injective (fderiv ℝ (fun a => ((coordinates a : M) : E[m])) u)
  orthogonalOn : ∀ u ∈ coordinates.source, ∀ v,
    inner ℝ (ν (coordinates u)) (fderiv ℝ (fun a => ((coordinates a : M) : E[m])) u v) = 0

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

/-- The chart as an actual map into the ambient Euclidean space. -/
def ShortNormalEmbeddedChart.position (c : ShortNormalEmbeddedChart m M ν x) : P[m] → E[m] :=
  fun u => (c.coordinates u : E[m])

/-- The original normal field expressed in the parameter of an embedded chart. -/
def ShortNormalEmbeddedChart.normal (c : ShortNormalEmbeddedChart m M ν x) : P[m] → E[m] :=
  ν ∘ c.coordinates

theorem ShortNormalEmbeddedChart.smooth (c : ShortNormalEmbeddedChart m M ν x) :
    ContDiffAt ℝ 2 c.position c.center :=
  c.smoothOn.contDiffAt (c.coordinates.open_source.mem_nhds c.center_mem)

theorem ShortNormalEmbeddedChart.regular (c : ShortNormalEmbeddedChart m M ν x) :
    Function.Injective (fderiv ℝ c.position c.center) :=
  c.regularOn c.center c.center_mem

theorem ShortNormalEmbeddedChart.orthogonal (c : ShortNormalEmbeddedChart m M ν x) :
    ∀ᶠ u in 𝓝 c.center, ∀ v, inner ℝ (c.normal u) (fderiv ℝ c.position u v) = 0 := by
  filter_upwards [c.coordinates.open_source.mem_nhds c.center_mem] with u hu
  exact c.orthogonalOn u hu

/-- Product chart on the hypersurface times the real normal parameter. -/
def ShortNormalEmbeddedChart.withNormalParameter (c : ShortNormalEmbeddedChart m M ν x) :
    OpenPartialHomeomorph (P[m] × ℝ) (M × ℝ) :=
  c.coordinates.prod (OpenPartialHomeomorph.refl ℝ)

theorem ShortNormalEmbeddedChart.normal_continuousAt
    (c : ShortNormalEmbeddedChart m M ν x) (hν : Continuous ν) :
    ContinuousAt c.normal c.center :=
  hν.continuousAt.comp (c.coordinates.continuousAt c.center_mem)

end MathLibrary.GeometricMeasureTheory
