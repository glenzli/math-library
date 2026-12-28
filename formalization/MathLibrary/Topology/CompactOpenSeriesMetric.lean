import MathLibrary.Topology.CompactOpenUniformNeighborhood
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The explicit dyadic compact-open series metric

The supplied compact exhaustion has the actual compactness, nesting in
interiors, and covering conditions. We use its original compact sup-distance
readouts and the exact series from the textbook, with zero-based indexing.
Dominated convergence of summable real series supplies one of the topology
comparisons, avoiding redoing infinite-sum analysis from scratch.
-/

open Set Filter Topology Metric
open scoped BigOperators

namespace MathLibrary.Topology.CompactOpenSeriesMetric

open CompactOpenUniformNeighborhood

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

noncomputable def seriesDist (K : CompactExhaustion X) (f g : C(X, Y)) : ℝ :=
  ∑' n : ℕ, (1/2 : ℝ)^(n+1) * min 1 (compactReadout (K n) f g)

private theorem summable_weight : Summable (fun n : ℕ => (1/2 : ℝ)^(n+1)) := by
  simpa [pow_succ] using summable_geometric_two.mul_right (1/2 : ℝ)

theorem summable_seriesDist (K : CompactExhaustion X) (f g : C(X,Y)) :
    Summable (fun n : ℕ => (1/2 : ℝ)^(n+1) * min 1 (compactReadout (K n) f g)) := by
  apply summable_weight.of_nonneg_of_le
  · intro n
    exact mul_nonneg (by positivity) (le_min zero_le_one (compactReadout_nonneg (K.isCompact n) f g))
  · intro n
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem term_le_seriesDist (K : CompactExhaustion X) (n : ℕ) (f g : C(X,Y)) :
    (1/2 : ℝ)^(n+1) * min 1 (compactReadout (K n) f g) ≤ seriesDist K f g :=
  (summable_seriesDist K f g).le_tsum n
    (fun k _ => mul_nonneg (by positivity)
      (le_min zero_le_one (compactReadout_nonneg (K.isCompact k) f g)))

theorem seriesDist_nonneg (K : CompactExhaustion X) (f g : C(X,Y)) :
    0 ≤ seriesDist K f g :=
  (mul_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^(0+1))
    (le_min zero_le_one (compactReadout_nonneg (K.isCompact 0) f g))).trans
      (term_le_seriesDist K 0 f g)

@[simp] theorem seriesDist_self (K : CompactExhaustion X) (f : C(X,Y)) :
    seriesDist K f f = 0 := by
  have h (n : ℕ) : compactReadout (K n) f f = 0 :=
    (compactReadout_eq_zero_iff (K.isCompact n) f f).mpr (fun _ _ => rfl)
  simp [seriesDist, h]

theorem seriesDist_symm (K : CompactExhaustion X) (f g : C(X,Y)) :
    seriesDist K f g = seriesDist K g f := by
  unfold seriesDist
  simp only [compactReadout_symm _ f g]

private theorem clip_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a+b) : min 1 c ≤ min 1 a + min 1 b := by
  by_cases h₁ : 1 ≤ a
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  · rw [min_eq_right (le_of_not_ge h₁)]
    by_cases h₂ : 1 ≤ b
    · rw [min_eq_left h₂]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left ha)
    · rw [min_eq_right (le_of_not_ge h₂)]
      exact (min_le_right _ _).trans hc

theorem seriesDist_triangle (K : CompactExhaustion X) (f g h : C(X,Y)) :
    seriesDist K f h ≤ seriesDist K f g + seriesDist K g h := by
  unfold seriesDist
  rw [← (summable_seriesDist K f g).tsum_add (summable_seriesDist K g h)]
  apply (summable_seriesDist K f h).tsum_le_tsum
  · intro n
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (clip_triangle (compactReadout_nonneg (K.isCompact n) f g)
        (compactReadout_nonneg (K.isCompact n) g h)
        (compactReadout_triangle (K.isCompact n) f g h)) (by positivity)
  · exact (summable_seriesDist K f g).add (summable_seriesDist K g h)

theorem seriesDist_eq_zero (K : CompactExhaustion X) (f g : C(X,Y)) :
    seriesDist K f g = 0 → f = g := by
  intro h
  ext x
  obtain ⟨n, hx⟩ := K.exists_mem x
  have ht := term_le_seriesDist K n f g
  rw [h] at ht
  have hm : min 1 (compactReadout (K n) f g) ≤ 0 :=
    nonpos_of_mul_nonpos_right ht (by positivity)
  have hd : compactReadout (K n) f g ≤ 0 :=
    (min_le_iff.mp hm).resolve_left (by norm_num)
  have he : compactReadout (K n) f g = 0 :=
    le_antisymm hd (compactReadout_nonneg (K.isCompact n) f g)
  exact (compactReadout_eq_zero_iff (K.isCompact n) f g).mp he hx

/-- Quantitative lower estimate: one series term controls every compact
subset contained in its exhaustion layer. -/
theorem compactReadout_lt_of_seriesDist_lt (K : CompactExhaustion X) (n : ℕ)
    {L : Set X} (hL : IsCompact L) (hLK : L ⊆ K n) (f g : C(X,Y))
    {ε : ℝ} (h : seriesDist K f g < (1/2 : ℝ)^(n+1) * min 1 ε) :
    compactReadout L f g < ε := by
  have ht := (term_le_seriesDist K n f g).trans_lt h
  have hm : min 1 (compactReadout (K n) f g) < min 1 ε :=
    lt_of_mul_lt_mul_left ht (by positivity)
  have hd : compactReadout (K n) f g < ε :=
    ((min_lt_iff.mp hm).resolve_left (not_lt_of_ge (min_le_left _ _))).trans_le (min_le_right _ _)
  exact (compactReadout_mono hL (K.isCompact n) hLK f g).trans_lt hd

theorem tendsto_iff_compactReadout {ι : Type*} {l : Filter ι} (F : ι → C(X,Y))
    (f : C(X,Y)) :
    Tendsto F l (𝓝 f) ↔ ∀ L : Set X, IsCompact L →
      Tendsto (fun i => compactReadout L f (F i)) l (𝓝 0) := by
  rw [(nhds_hasBasis_compactReadout f).tendsto_right_iff]
  constructor
  · intro hf L hL
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (compactReadout_nonneg hL f (F i))
    · intro a ha
      exact hf (L,a) ⟨hL,ha⟩
  · intro hf p hp
    exact (tendsto_order.mp (hf p.1 hp.1)).2 p.2 hp.2

private theorem seriesDist_tendsto_zero (K : CompactExhaustion X) {ι : Type*}
    {l : Filter ι} (F : ι → C(X,Y)) (f : C(X,Y))
    (h : ∀ L : Set X, IsCompact L →
      Tendsto (fun i => compactReadout L f (F i)) l (𝓝 0)) :
    Tendsto (fun i => seriesDist K f (F i)) l (𝓝 0) := by
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun (i : ι) (n : ℕ) => (1/2 : ℝ)^(n+1) * min 1 (compactReadout (K n) f (F i)))
    (g := fun _ : ℕ => (0 : ℝ)) summable_weight
    (fun n => by
      have hc := (tendsto_const_nhds (x := (1 : ℝ)) (f := l)).min (h (K n) (K.isCompact n))
      have hc' := hc.const_mul ((1/2 : ℝ)^(n+1))
      simpa using hc')
    (Eventually.of_forall fun i n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (le_min zero_le_one (compactReadout_nonneg (K.isCompact n) f (F i))))]
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  simpa [seriesDist] using hs

private theorem seriesDist_topology (K : CompactExhaustion X) (U : Set C(X,Y)) :
    IsOpen U ↔ ∀ f ∈ U, ∃ ε > 0, ∀ g, seriesDist K f g < ε → g ∈ U := by
  constructor
  · intro hU f hf
    obtain ⟨⟨L, ε⟩, hLε, hsub⟩ :=
      (nhds_hasBasis_compactReadout f).mem_iff.mp (hU.mem_nhds hf)
    obtain ⟨n, hLK⟩ := K.exists_superset_of_isCompact hLε.1
    refine ⟨(1/2 : ℝ)^(n+1) * min 1 ε, mul_pos (by positivity) (lt_min zero_lt_one hLε.2), fun g hg => hsub ?_⟩
    exact compactReadout_lt_of_seriesDist_lt K n hLε.1 hLK f g hg
  · intro hU
    rw [isOpen_iff_mem_nhds]
    intro f hf
    obtain ⟨ε, hε, hsub⟩ := hU f hf
    have ht := seriesDist_tendsto_zero K id f
      ((tendsto_iff_compactReadout id f).mp tendsto_id)
    exact mem_of_superset ((tendsto_order.mp ht).2 ε hε) (fun g hg => hsub g hg)

/-- The actual distance given by the textbook's explicit geometric series,
equipped with the pre-existing compact-open topology. -/
@[implicit_reducible]
noncomputable def seriesMetric (K : CompactExhaustion X) : MetricSpace C(X,Y) :=
  MetricSpace.ofDistTopology (seriesDist K) (seriesDist_self K) (seriesDist_symm K)
    (seriesDist_triangle K) (seriesDist_topology K) (seriesDist_eq_zero K)

/-- Math Workspace anchor: h-e53b459337be7466

 this prescribed series is the distance of a genuine metric
whose topology is precisely the original compact-open topology. -/
theorem seriesMetric_spec (K : CompactExhaustion X) :
    (seriesMetric (Y := Y) K).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace C(X,Y)) ∧
    ∀ f g, (seriesMetric (Y := Y) K).dist f g = seriesDist K f g :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Math Workspace anchor: h-e53b459337be7466

 convergence for the constructed metric is equivalent to
the compact sup-distance readouts tending to zero on every compact set. -/
theorem seriesMetric_tendsto_iff (K : CompactExhaustion X) {ι : Type*}
    {l : Filter ι} (F : ι → C(X,Y)) (f : C(X,Y)) :
    Tendsto F l (@nhds _ (seriesMetric (Y := Y) K).toUniformSpace.toTopologicalSpace f) ↔
      ∀ L : Set X, IsCompact L →
        Tendsto (fun i => compactReadout L (F i) f) l (𝓝 0) := by
  simpa only [compactReadout_symm _ f] using (tendsto_iff_compactReadout F f)

end MathLibrary.Topology.CompactOpenSeriesMetric
