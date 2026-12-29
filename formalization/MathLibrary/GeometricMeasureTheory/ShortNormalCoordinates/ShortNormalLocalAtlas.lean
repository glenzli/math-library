import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalRegularity
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalUniformInjectivity
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # The local C¹ atlas of the normal map along the zero section -/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

/-- An actual local diffeomorphism for the normal map in a true product chart
on the hypersurface and its displacement line. -/
structure ShortNormalLocalChart (c : ShortNormalEmbeddedChart m M ν x) where
  coordinates : OpenPartialHomeomorph (P[m] × ℝ) E[m]
  center_mem : (c.center, 0) ∈ coordinates.source
  forward_eq : (coordinates : P[m] × ℝ → E[m]) = shortNormalChartMap c.position c.normal
  forward_smooth : ∀ q ∈ coordinates.source, ContDiffAt ℝ 1 (coordinates : P[m] × ℝ → E[m]) q
  inverse_smooth : ∀ y ∈ coordinates.target, ContDiffAt ℝ 1 (coordinates.symm : E[m] → P[m] × ℝ) y

theorem ShortNormalEmbeddedChart.normal_contDiffAt
    (c : ShortNormalEmbeddedChart m M ν x) (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1) :
    ContDiffAt ℝ 1 c.normal c.center := by
  have hcUnit : ‖c.normal c.center‖ = 1 := hunit (c.coordinates c.center)
  have hcNonzero : c.normal c.center ≠ 0 := norm_ne_zero_iff.mp (hcUnit.trans_ne one_ne_zero)
  obtain ⟨e, he⟩ := exists_short_normal_chart_derivative_equiv (fderiv ℝ c.position c.center)
    (c.normal c.center) c.regular hcNonzero c.orthogonal.self_of_nhds
  exact contDiffAt_short_normal_from_augmentation c.smooth (c.normal_continuousAt hν)
    (fun q => hunit (c.coordinates q)) c.orthogonal ⟨e, he⟩

theorem ShortNormalEmbeddedChart.exists_local_normal_chart
    (c : ShortNormalEmbeddedChart m M ν x) (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1) :
    Nonempty (ShortNormalLocalChart c) := by
  obtain ⟨e, hcenter, hformula, hfor, hinv⟩ := exists_short_normal_chart_openPartialHomeomorph
    (c.smooth.of_le (by norm_num)) (c.normal_contDiffAt hν hunit) c.regular
    (hunit (c.coordinates c.center)) c.orthogonal.self_of_nhds
  exact ⟨⟨e, hcenter, hformula, hfor, hinv⟩⟩

variable {c : ShortNormalEmbeddedChart m M ν x}

/-- The same local chart transported to the actual hypersurface times ℝ. -/
def ShortNormalLocalChart.neighborhood (d : ShortNormalLocalChart c) :
    OpenPartialHomeomorph (M × ℝ) E[m] :=
  c.withNormalParameter.symm.trans d.coordinates

theorem ShortNormalLocalChart.eqOn_neighborhood (d : ShortNormalLocalChart c) :
    EqOn (shortNormalMap ν) d.neighborhood d.neighborhood.source := by
  intro z hz
  have hsrc : z ∈ c.withNormalParameter.target := by
    change z ∈ (c.withNormalParameter.symm.trans d.coordinates).source at hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact hz.1
  have hright : c.withNormalParameter (c.withNormalParameter.symm z) = z :=
    c.withNormalParameter.right_inv hsrc
  change shortNormalMap ν z = d.coordinates (c.withNormalParameter.symm z)
  rw [congr_fun d.forward_eq]
  exact (congrArg (shortNormalMap ν) hright).symm

theorem ShortNormalLocalChart.zero_mem_neighborhood (d : ShortNormalLocalChart c) :
    (x, 0) ∈ d.neighborhood.source := by
  have hp : (c.center, (0 : ℝ)) ∈ c.withNormalParameter.source := ⟨c.center_mem, mem_univ 0⟩
  have hzero : c.withNormalParameter (c.center, (0 : ℝ)) = (x, 0) := by
    change (c.coordinates c.center, (0 : ℝ)) = (x, 0)
    rw [c.center_eq]
  change (x, 0) ∈ (c.withNormalParameter.symm.trans d.coordinates).source
  rw [← hzero, OpenPartialHomeomorph.trans_source]
  refine ⟨c.withNormalParameter.mapsTo hp, ?_⟩
  rw [mem_preimage, c.withNormalParameter.left_inv hp]
  exact d.center_mem

/-- A single sufficiently thin band is covered by true C¹ normal
coordinate neighborhoods. -/
theorem exists_uniform_short_normal_local_atlas (hM : IsCompact M)
    (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : M × ℝ, |z.2| < ρ →
      ∃ (x : M) (c : ShortNormalEmbeddedChart m M ν x) (d : ShortNormalLocalChart c),
        z ∈ d.neighborhood.source := by
  let covered : Set (M × ℝ) := ⋃ (x : M) (c : ShortNormalEmbeddedChart m M ν x)
    (d : ShortNormalLocalChart c), d.neighborhood.source
  have hopen : IsOpen covered := isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun d => d.neighborhood.open_source
  have hzero : (univ : Set M) ×ˢ ({0} : Set ℝ) ⊆ covered := by
    intro z hz
    have ht : z.2 = 0 := hz.2
    obtain ⟨c⟩ := charts z.1
    obtain ⟨d⟩ := c.exists_local_normal_chart hν hunit
    simp only [covered, mem_iUnion]
    exact ⟨z.1, c, d, show (z.1, z.2) ∈ d.neighborhood.source from ht ▸ d.zero_mem_neighborhood⟩
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
  obtain ⟨U, V, -, hV, hUall, hVzero, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hzero
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hVzero rfl))
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have hzBall : z.2 ∈ ball (0 : ℝ) ρ := by simpa [mem_ball, Real.dist_eq] using hz
  have hzCovered : z ∈ covered := hUV ⟨hUall (mem_univ _), hball hzBall⟩
  simpa only [covered, mem_iUnion] using hzCovered

end MathLibrary.GeometricMeasureTheory
