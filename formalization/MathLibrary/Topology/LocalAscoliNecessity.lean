import MathLibrary.Topology.CompactOpenSeriesMetric
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Necessity in the local Arzelà–Ascoli theorem

A compact closure of continuous functions in the compact-open topology is
pointwise relatively compact and equicontinuous, provided the domain is
locally compact. Joint evaluation and the compact tube lemma replace the
finite-center estimate of the textbook without weakening its conclusion.
-/

open Set Filter Topology Metric

namespace MathLibrary.Topology.LocalAscoliNecessity

open CompactOpenSeriesMetric

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

/-- The source's explicit pointwise neighborhood condition, without any
uniform continuity requirement on the whole (possibly noncompact) domain. -/
theorem equicontinuous_iff_open_neighborhood (A : Set C(X,Y)) :
    Equicontinuous ((↑) : A → X → Y) ↔
      ∀ (x : X) (ε : ℝ), 0 < ε → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ f ∈ A, ∀ y ∈ U, dist (f y) (f x) < ε := by
  constructor
  · intro heq x ε hε
    have hev := (Metric.equicontinuousAt_iff_right.mp (heq x)) ε hε
    obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hev
    refine ⟨U, hUo, hxU, fun f hf y hy => ?_⟩
    have hdist : dist (f x) (f y) < ε := hUsub hy ⟨f,hf⟩
    rw [dist_comm]
    exact hdist
  · intro h x
    rw [Metric.equicontinuousAt_iff_right (F := ((↑) : A → X → Y)) (x₀ := x)]
    intro ε hε
    obtain ⟨U, hUo, hxU, hU⟩ := h x ε hε
    refine Filter.mem_of_superset (hUo.mem_nhds hxU) ?_
    intro y hy f
    rw [dist_comm]
    exact hU f f.2 y hy

/-- Math Workspace anchor: h-5a3a8242d4a970d8

 compact closure in the actual compact-open topology implies
equicontinuity and compact closure of each point evaluation image. -/
theorem compactClosure_necessary [LocallyCompactSpace X] (A : Set C(X,Y))
    (hA : IsCompact (closure A)) :
    Equicontinuous ((↑) : A → X → Y) ∧
      ∀ x : X, IsCompact (closure ((fun f : C(X,Y) => f x) '' A)) := by
  constructor
  · apply (equicontinuous_iff_open_neighborhood A).mpr
    intro x ε hε
    let D : Set (C(X,Y) × X) := {p | dist (p.1 p.2) (p.1 x) < ε}
    have hEval : Continuous (fun p : C(X,Y) × X => p.1 p.2) :=
      continuous_eval
    have hFix : Continuous (fun p : C(X,Y) × X => p.1 x) :=
      (continuous_eval_const x).comp continuous_fst
    have hDo : IsOpen D := isOpen_lt (hEval.dist hFix) continuous_const
    have hAD : closure A ×ˢ {x} ⊆ D := by
      rintro ⟨g,y⟩ ⟨hg,hy⟩
      have hyx : y = x := mem_singleton_iff.mp hy
      subst y
      simpa [D] using hε
    obtain ⟨V,U,hVo,hUo,hAV,hxU,hVU⟩ :=
      generalized_tube_lemma hA isCompact_singleton hDo hAD
    refine ⟨U, hUo, hxU (mem_singleton x), fun f hf y hy => ?_⟩
    have hpair : (f, y) ∈ D := hVU ⟨hAV (subset_closure hf), hy⟩
    exact hpair
  · intro x
    have hc : IsCompact ((fun f : C(X,Y) => f x) '' closure A) :=
      hA.image (continuous_eval_const x)
    exact hc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) hc.isClosed)

/-- Math Workspace anchor: h-5a3a8242d4a970d8

 the preceding prescribed series metric has this same
necessity statement, with the source's exact subfamily conditions. -/
theorem seriesMetric_compactClosure_necessary [LocallyCompactSpace X]
    (K : CompactExhaustion X) (A : Set C(X,Y))
    (hA : @IsCompact _ (seriesMetric (Y := Y) K).toUniformSpace.toTopologicalSpace
      (@closure _ (seriesMetric (Y := Y) K).toUniformSpace.toTopologicalSpace A)) :
    Equicontinuous ((↑) : A → X → Y) ∧
      ∀ x : X, IsCompact (closure ((fun f : C(X,Y) => f x) '' A)) :=
  compactClosure_necessary A hA

end MathLibrary.Topology.LocalAscoliNecessity
