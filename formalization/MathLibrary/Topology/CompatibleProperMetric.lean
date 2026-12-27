import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A compatible proper metric via a nonnegative continuous compact exhaustion
-/

open Set Filter Topology TopologicalSpace Metric Function
open scoped BigOperators

namespace MathLibrary.Topology.CompatibleProperMetric

/-- Math Workspace anchor: h-d4a48fa12be03a80
A locally compact sigma compact normal Hausdorff space has a nonnegative
continuous real function all of whose finite sublevels are compact.
The finite sums below come from a genuine compact exhaustion. -/
theorem exists_compact_sublevels (X : Type*) [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X] :
    ∃ F : C(X,ℝ), (∀ x, 0 ≤ F x) ∧ ∀ b : ℝ, IsCompact {x | F x ≤ b} := by
  classical
  let K := CompactExhaustion.choice X
  have hsep (n : ℕ) :
      ∃ f : C(X,ℝ), EqOn f 0 (K n) ∧ EqOn f 1 (interior (K (n+1)))ᶜ ∧
        ∀ x, f x ∈ Icc (0:ℝ) 1 :=
    exists_continuous_zero_one_of_isClosed (K.isCompact n).isClosed
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
  choose f hzero hone hbounds using hsep
  let F (x : X) : ℝ := ∑ᶠ n : ℕ, f n x
  have hsum (x : X) (n : ℕ) (hx : x ∈ K n) : F x = ∑ i ∈ Finset.range n, f i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    rw [Finset.mem_coe,Finset.mem_range]
    by_contra hn
    exact hi (hzero i (K.subset (le_of_not_gt hn) hx))
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨n,hx⟩ := K.exists_mem x
    have hV : interior (K (n+1)) ∈ 𝓝 x :=
      isOpen_interior.mem_nhds (K.subset_interior_succ n hx)
    have hc : Continuous (fun y => ∑ i ∈ Finset.range (n+1), f i y) :=
      continuous_finset_sum _ (fun i _ => (f i).continuous)
    apply hc.continuousAt.congr
    filter_upwards [hV] with y hy
    exact (hsum y (n+1) (interior_subset hy)).symm
  have hFn (x : X) : 0 ≤ F x := by
    obtain ⟨n,hx⟩ := K.exists_mem x
    rw [hsum x n hx]
    exact Finset.sum_nonneg (fun i _ => (hbounds i x).1)
  refine ⟨⟨F,hF⟩,hFn,fun b => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt b
  have hsub : {x : X | F x ≤ b} ⊆ K N := by
    intro x hx
    by_contra hn
    obtain ⟨n,hxn⟩ := K.exists_mem x
    let m := max n N
    have hxm : x ∈ K m := K.subset (le_max_left _ _) hxn
    have hsumN : (∑ i ∈ Finset.range N, f i x) = (N : ℝ) := by
      calc
        (∑ i ∈ Finset.range N, f i x) = ∑ i ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiN : i+1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
          exact hone i (fun h => hn (K.subset hiN (interior_subset h)))
        _ = (N : ℝ) := by simp
    have hle : (∑ i ∈ Finset.range N, f i x) ≤ ∑ i ∈ Finset.range m, f i x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_right _ _))
        (fun i _ _ => (hbounds i x).1)
    rw [hsumN,← hsum x m hxm] at hle
    exact (not_le_of_gt hN) (hle.trans hx)
  exact (K.isCompact N).of_isClosed_subset (isClosed_le hF continuous_const) hsub

section MetricConstruction

variable {X : Type*} [m₀ : MetricSpace X]

/-- The actual textbook distance formula, expressed using the original metric. -/
noncomputable def augmentedDistance (F : X → ℝ) (x y : X) : ℝ :=
  min 1 (dist x y) + |F x - F y|

private theorem clipped_triangle (x y z : X) :
    min 1 (dist x z) ≤ min 1 (dist x y) + min 1 (dist y z) := by
  by_cases hxy : 1 ≤ dist x y
  · rw [min_eq_left hxy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
  · rw [min_eq_right (le_of_not_ge hxy)]
    by_cases hyz : 1 ≤ dist y z
    · rw [min_eq_left hyz]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
    · rw [min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (dist_triangle _ _ _)

/-- The actual metric structure with exactly the original topology; its
distance is the truncated original distance plus the absolute difference
of the continuous function. -/
@[implicit_reducible]
noncomputable def augmentedMetric (F : X → ℝ) (hF : Continuous F) : MetricSpace X := by
  apply MetricSpace.ofDistTopology (augmentedDistance F)
  · intro x
    simp [augmentedDistance]
  · intro x y
    simp only [augmentedDistance]
    rw [dist_comm x y,abs_sub_comm (F x) (F y)]
  · intro x y z
    have h := clipped_triangle x y z
    have hh := abs_sub_le (F x) (F y) (F z)
    simp only [augmentedDistance]
    linarith
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨min 1 r,lt_min zero_lt_one hr,fun y hy => hrsub ?_⟩
      have hclip : min 1 (dist x y) < min 1 r :=
        lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hy
      have hdist : dist x y < r := by
        have hh : dist x y < min 1 r :=
          (min_lt_iff.mp hclip).resolve_left (not_lt_of_ge (min_le_left _ _))
        exact hh.trans_le (min_le_right _ _)
      exact mem_ball.mpr (dist_comm x y ▸ hdist)
    · intro hs
      refine Metric.isOpen_iff.mpr (fun x hx => ?_)
      obtain ⟨r,hr,hrsub⟩ := hs x hx
      obtain ⟨δ,hδ,hFc⟩ :=
        Metric.continuousAt_iff.mp (hF.continuousAt : ContinuousAt F x) (r/2) (half_pos hr)
      refine ⟨min δ (r/2),lt_min hδ (half_pos hr),?_⟩
      intro y hy
      have hxy : dist y x < min δ (r/2) := mem_ball.mp hy
      have hdist : dist x y < r/2 := by
        rw [dist_comm]
        exact hxy.trans_le (min_le_right _ _)
      have hdiff : |F x - F y| < r/2 := by
        rw [abs_sub_comm,← Real.dist_eq]
        exact hFc (hxy.trans_le (min_le_left _ _))
      apply hrsub y
      simp only [augmentedDistance]
      linarith [min_le_right (1:ℝ) (dist x y)]
  · intro x y h
    by_contra hne
    have hpos := lt_min zero_lt_one (dist_pos.mpr hne)
    simp only [augmentedDistance] at h
    linarith [abs_nonneg (F x - F y)]

/-- Math Workspace anchor: h-d4a48fa12be03a80
The constructed metric has precisely the original topology and the
prescribed distance formula. -/
theorem augmentedMetric_spec (F : X → ℝ) (hF : Continuous F) :
    (augmentedMetric F hF).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) ∧
    ∀ x y, (augmentedMetric F hF).dist x y = min 1 (dist x y) + |F x - F y| :=
  ⟨rfl,fun _ _ => rfl⟩

/-- Math Workspace anchor: h-d4a48fa12be03a80
Compact sublevel sets of the continuous function make every closed ball of
the explicitly augmented compatible metric compact. -/
theorem augmentedMetric_proper (F : X → ℝ) (hF : Continuous F)
    (hsub : ∀ b : ℝ, IsCompact {x | F x ≤ b}) :
    @ProperSpace X (augmentedMetric F hF).toPseudoMetricSpace := by
  let m : MetricSpace X := @augmentedMetric X m₀ F hF
  refine @ProperSpace.mk X m.toPseudoMetricSpace ?_
  intro x r
  have hc : @IsClosed X m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@Metric.closedBall X m.toPseudoMetricSpace x r) :=
    @Metric.isClosed_closedBall X m.toPseudoMetricSpace x r
  apply (hsub (F x + r)).of_isClosed_subset hc
  intro y hy
  change F y ≤ F x + r
  have hy' : m.dist y x ≤ r :=
    @Metric.mem_closedBall X m.toPseudoMetricSpace x y r |>.mp hy
  have hd : m.dist y x = min 1 (m₀.dist y x) + |F y - F x| :=
    (@augmentedMetric_spec X m₀ F hF).2 y x
  rw [hd] at hy'
  have hnonneg : 0 ≤ min 1 (m₀.dist y x) := le_min zero_le_one (@dist_nonneg X m₀.toPseudoMetricSpace y x)
  linarith [le_abs_self (F y - F x)]

end MetricConstruction

/-- Math Workspace anchor: h-d4a48fa12be03a80
For a metrizable space actual existence of a proper metric inducing its
given topology is equivalent to local compactness and sigma compactness. -/
theorem exists_compatible_proper_metric_iff (X : Type*) [t : TopologicalSpace X]
    [MetrizableSpace X] :
    (∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      @ProperSpace X m.toPseudoMetricSpace) ↔ LocallyCompactSpace X ∧ SigmaCompactSpace X := by
  constructor
  · rintro ⟨m,hm,hp⟩
    have h : @LocallyCompactSpace X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      letI : MetricSpace X := m
      letI : ProperSpace X := hp
      infer_instance
    have hs : @SigmaCompactSpace X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      letI : MetricSpace X := m
      letI : ProperSpace X := hp
      infer_instance
    rw [hm] at h hs
    exact ⟨h,hs⟩
  · rintro ⟨hL,hS⟩
    letI : LocallyCompactSpace X := hL
    letI : SigmaCompactSpace X := hS
    obtain ⟨F,_,hF⟩ := exists_compact_sublevels X
    let d0 : MetricSpace X := metrizableSpaceMetric X
    let m := @augmentedMetric X d0 F F.continuous
    exact ⟨m,rfl,@augmentedMetric_proper X d0 F F.continuous hF⟩

end MathLibrary.Topology.CompatibleProperMetric
