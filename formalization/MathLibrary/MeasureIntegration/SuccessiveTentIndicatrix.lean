import MathLibrary.MeasureIntegration.TentIndicatrix
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The indicatrix of consecutive triangular tents accumulating at one -/

open Filter Function MathLibrary.Analysis MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- Consecutive intervals have endpoints tending to one and dyadic lengths. -/
def successive_tent_node (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

private theorem strictMono_successive_tent_node : StrictMono successive_tent_node := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold successive_tent_node
  rw [pow_succ]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

private theorem successive_tent_node_mem (n : ℕ) : successive_tent_node n ∈ Icc (0 : ℝ) 1 := by
  have hLower := strictMono_successive_tent_node.monotone (Nat.zero_le n)
  have h0 : successive_tent_node 0 = 0 := by simp [successive_tent_node]
  rw [h0] at hLower
  exact ⟨hLower, sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)⟩

/-- Math Workspace anchor: h-987c96335b6f0aa2
The endpoints of the touching tents approach the right endpoint. -/
theorem successive_tent_node_tendsto : Tendsto successive_tent_node atTop (𝓝 1) := by
  have hPow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hConst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [successive_tent_node, sub_zero] using hConst.sub hPow

/-- The interior of the nth consecutive support interval. -/
def successive_tent_window (n : ℕ) : Set ℝ :=
  Ioo (successive_tent_node n) (successive_tent_node (n + 1))

private def tent_width (n : ℕ) : ℝ := successive_tent_node (n + 1) - successive_tent_node n

theorem successive_tent_width (n : ℕ) :
    successive_tent_node (n + 1) - successive_tent_node n = (1 / 2 : ℝ) ^ (n + 1) := by
  unfold successive_tent_node
  rw [pow_succ]
  ring

private theorem tent_width_pos (n : ℕ) : 0 < tent_width n :=
  sub_pos.mpr (strictMono_successive_tent_node (Nat.lt_succ_self n))

private theorem tent_window_disjoint {n m : ℕ} (h : n ≠ m) :
    Disjoint (successive_tent_window n) (successive_tent_window m) := by
  refine Set.disjoint_left.mpr ?_
  intro t hn hm
  rcases lt_or_gt_of_ne h with hnm | hmn
  · have hn' := strictMono_successive_tent_node.monotone (Nat.succ_le_of_lt hnm)
    exact (not_lt_of_ge (hn'.trans hm.1.le)) hn.2
  · have hm' := strictMono_successive_tent_node.monotone (Nat.succ_le_of_lt hmn)
    exact (not_lt_of_ge (hm'.trans hn.1.le)) hm.2

private def tent_parameter (n : ℕ) (t : ℝ) : ℝ :=
  (t - successive_tent_node n) / tent_width n

private def tent_place (n : ℕ) (u : ℝ) : ℝ :=
  successive_tent_node n + tent_width n * u

private theorem tent_parameter_place (n : ℕ) (u : ℝ) :
    tent_parameter n (tent_place n u) = u := by
  apply (div_eq_iff (tent_width_pos n).ne').mpr
  unfold tent_place
  ring

private theorem tent_place_parameter (n : ℕ) (t : ℝ) :
    tent_place n (tent_parameter n t) = t := by
  unfold tent_place tent_parameter
  rw [mul_comm (tent_width n), div_mul_cancel₀ _ (tent_width_pos n).ne']
  ring

private theorem tent_place_injective (n : ℕ) : Injective (tent_place n) := by
  intro u v h
  simpa only [tent_parameter_place] using congrArg (tent_parameter n) h

private theorem tent_parameter_mem_iff (n : ℕ) (t : ℝ) :
    tent_parameter n t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ successive_tent_window n := by
  change (0 < (t - successive_tent_node n) / tent_width n ∧
    (t - successive_tent_node n) / tent_width n < 1) ↔
      (successive_tent_node n < t ∧ t < successive_tent_node (n + 1))
  rw [lt_div_iff₀ (tent_width_pos n), div_lt_iff₀ (tent_width_pos n), zero_mul, one_mul]
  exact and_congr sub_pos (sub_lt_sub_iff_right _)

private theorem midpoint_tent_zero_off_unit {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    unit_interval_tent (1 / 2) u = 0 := by
  unfold unit_interval_tent
  apply max_eq_left
  by_cases h : u ≤ 0
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg h (by norm_num))
  · have hu1 : 1 ≤ u := le_of_not_gt (fun hl ↦ hu ⟨lt_of_not_ge h, hl⟩)
    exact (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu1) (by norm_num))

/-- The nth tent is the existing midpoint tent rescaled to the nth interval and height. -/
def successive_tent_term (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a n * unit_interval_tent (1 / 2) (tent_parameter n t)

private theorem successive_tent_term_zero (a : ℕ → ℝ) {n : ℕ} {t : ℝ}
    (ht : t ∉ successive_tent_window n) : successive_tent_term a n t = 0 := by
  have hp : tent_parameter n t ∉ Ioo (0 : ℝ) 1 :=
    fun h ↦ ht ((tent_parameter_mem_iff n t).mp h)
  rw [successive_tent_term, midpoint_tent_zero_off_unit hp, mul_zero]

private theorem successive_tent_term_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) (t : ℝ) :
    0 ≤ successive_tent_term a n t :=
  mul_nonneg (ha n) (le_max_left _ _)

private theorem successive_tent_term_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) (t : ℝ) :
    successive_tent_term a n t ≤ a n := by
  calc
    _ ≤ a n * 1 := mul_le_mul_of_nonneg_left
      (unit_interval_tent_le_one (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (tent_parameter n t)) (ha n)
    _ = a n := mul_one _

/-- The tent train is pointwise a sum with at most one nonzero term. -/
def successive_tent_train (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n, successive_tent_term a n t

theorem successive_tent_train_on_window (a : ℕ → ℝ) {n : ℕ} {t : ℝ}
    (ht : t ∈ successive_tent_window n) : successive_tent_train a t = successive_tent_term a n t := by
  unfold successive_tent_train
  refine tsum_eq_single n ?_
  intro m hm
  exact successive_tent_term_zero a (Set.disjoint_left.mp (tent_window_disjoint hm.symm) ht)

private theorem successive_tent_train_off_windows (a : ℕ → ℝ) {t : ℝ}
    (ht : ∀ n, t ∉ successive_tent_window n) : successive_tent_train a t = 0 := by
  have hZero (n : ℕ) : successive_tent_term a n t = 0 := successive_tent_term_zero a (ht n)
  simp [successive_tent_train, hZero]

private theorem successive_tent_train_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    0 ≤ successive_tent_train a t := by
  by_cases ht : ∃ n, t ∈ successive_tent_window n
  · obtain ⟨n, hn⟩ := ht
    rw [successive_tent_train_on_window a hn]
    exact successive_tent_term_nonneg a ha n t
  · exact (successive_tent_train_off_windows a (not_exists.mp ht)).ge

private theorem continuous_successive_tent_term (a : ℕ → ℝ) (n : ℕ) :
    Continuous (successive_tent_term a n) := by
  have h : Continuous (tent_parameter n) :=
    (continuous_id.sub continuous_const).div_const (tent_width n)
  exact continuous_const.mul ((unit_interval_tent_continuous (1 / 2)).comp h)

/-- Math Workspace anchor: h-987c96335b6f0aa2
Disjoint supports give uniform convergence when the heights tend to zero, including
the case when the height series diverges. -/
theorem successive_tent_train_continuous (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hLimit : Tendsto a atTop (𝓝 0)) : Continuous (successive_tent_train a) := by
  have hUniform : TendstoUniformly
      (fun n t ↦ ∑ j ∈ Finset.range n, successive_tent_term a j t) (successive_tent_train a) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hSmall : ∀ᶠ j in atTop, a j < ε := by
      filter_upwards [(Metric.tendsto_nhds.mp hLimit ε hε)] with j hj
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ha j)] using hj
    obtain ⟨N, hN⟩ := eventually_atTop.mp hSmall
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t
    by_cases ht : ∃ k, t ∈ successive_tent_window k
    · obtain ⟨k, hk⟩ := ht
      rw [successive_tent_train_on_window a hk]
      have hOff (j : ℕ) (hj : j ≠ k) : successive_tent_term a j t = 0 :=
        successive_tent_term_zero a (Set.disjoint_left.mp (tent_window_disjoint hj.symm) hk)
      by_cases hkn : k < n
      · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hkn) (fun j _ hne ↦ hOff j hne),
          dist_self]
        exact hε
      · have hZero : (∑ j ∈ Finset.range n, successive_tent_term a j t) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hOff j (fun e ↦ hkn (e ▸ Finset.mem_range.mp hj))
        rw [hZero, Real.dist_eq, sub_zero, abs_of_nonneg (successive_tent_term_nonneg a ha k t)]
        exact (successive_tent_term_le a ha k t).trans_lt (hN k (hn.trans (le_of_not_gt hkn)))
    · rw [successive_tent_train_off_windows a (not_exists.mp ht),
        Finset.sum_eq_zero (fun j _ ↦ successive_tent_term_zero a (not_exists.mp ht j)), dist_self]
      exact hε
  exact hUniform.continuous (Frequently.of_forall fun n ↦
    continuous_finset_sum _ fun j _ ↦ continuous_successive_tent_term a j)

/-- The local fiber is confined to the open parameter interval of a single tent. -/
private def tent_slice (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : Set ℝ :=
  {t ∈ successive_tent_window n | successive_tent_term a n t = y}

private theorem tent_slice_eq_empty (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {n : ℕ} {y : ℝ}
    (hy : a n < y) : tent_slice a n y = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro t ⟨_, heq⟩
  exact (not_le_of_gt hy) (heq ▸ successive_tent_term_le a ha n t)

private theorem tent_slice_eq_image (a : ℕ → ℝ) {n : ℕ} {y : ℝ}
    (hy : 0 < y) (hya : y ≤ a n) :
    tent_slice a n y =
      tent_place n '' ({(1 / 2 : ℝ) * (y / a n), 1 - (1 - 1 / 2) * (y / a n)} : Set ℝ) := by
  have ha : 0 < a n := hy.trans_le hya
  let u := y / a n
  have hu0 : 0 < u := div_pos hy ha
  have hu1 : u ≤ 1 := (div_le_one₀ ha).mpr hya
  have hFiber := unit_interval_tent_fiber (p := (1 / 2 : ℝ)) (y := u)
    (by norm_num) (by norm_num) ⟨hu0.le, hu1⟩
  ext t
  constructor
  · rintro ⟨ht, hValue⟩
    have hp := (tent_parameter_mem_iff n t).mpr ht
    have hEq : unit_interval_tent (1 / 2) (tent_parameter n t) = u := by
      apply (eq_div_iff ha.ne').mpr
      rw [mul_comm]
      exact hValue
    have hHit : tent_parameter n t ∈ {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 2) x = u} :=
      ⟨⟨hp.1.le, hp.2.le⟩, hEq⟩
    rw [hFiber] at hHit
    exact ⟨tent_parameter n t, hHit, tent_place_parameter n t⟩
  · rintro ⟨z, hz, rfl⟩
    have hzOpen : z ∈ Ioo (0 : ℝ) 1 := by
      change z = (1 / 2 : ℝ) * u ∨ z = 1 - (1 - 1 / 2) * u at hz
      rcases hz with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hzFiber : z ∈ {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 2) x = u} := by
      rw [hFiber]
      exact hz
    refine ⟨(tent_parameter_mem_iff n _).mp ?_, ?_⟩
    · simpa only [tent_parameter_place] using hzOpen
    · rw [successive_tent_term, tent_parameter_place, hzFiber.2]
      change a n * (y / a n) = y
      rw [mul_comm, div_mul_cancel₀ _ ha.ne']

private theorem tent_slice_finite (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {y : ℝ}
    (hy : 0 < y) (n : ℕ) : (tent_slice a n y).Finite := by
  by_cases h : y ≤ a n
  · rw [tent_slice_eq_image a hy h]
    exact ((Set.finite_singleton _).insert _).image _
  · rw [tent_slice_eq_empty a ha (lt_of_not_ge h)]
    exact Set.finite_empty

private theorem tent_slice_encard_two (a : ℕ → ℝ) {n : ℕ} {y : ℝ}
    (hy : 0 < y) (hya : y < a n) : (tent_slice a n y).encard = 2 := by
  rw [tent_slice_eq_image a hy hya.le, (tent_place_injective n).injOn.encard_image]
  have hRatio : y / a n < 1 := (div_lt_one₀ (hy.trans hya)).mpr hya
  exact Set.encard_pair (ne_of_lt (by linarith))

/-- The actual level fiber of the train on the closed unit interval. -/
def successive_tent_fiber (a : ℕ → ℝ) (y : ℝ) : Set ℝ :=
  {t ∈ Icc (0 : ℝ) 1 | successive_tent_train a t = y}

private theorem successive_tent_fiber_eq_iUnion (a : ℕ → ℝ) {y : ℝ} (hy : 0 < y) :
    successive_tent_fiber a y = ⋃ n : ℕ, tent_slice a n y := by
  ext t
  constructor
  · rintro ⟨_, hValue⟩
    by_cases h : ∃ n, t ∈ successive_tent_window n
    · obtain ⟨n, hn⟩ := h
      rw [successive_tent_train_on_window a hn] at hValue
      exact mem_iUnion.mpr ⟨n, hn, hValue⟩
    · rw [successive_tent_train_off_windows a (not_exists.mp h)] at hValue
      exact False.elim (hy.ne' hValue.symm)
  · intro ht
    obtain ⟨n, hn, hEq⟩ := mem_iUnion.mp ht
    exact ⟨⟨(successive_tent_node_mem n).1.trans hn.1.le,
      hn.2.le.trans (successive_tent_node_mem (n + 1)).2⟩,
      (successive_tent_train_on_window a hn).trans hEq⟩

/-- Math Workspace anchor: h-987c96335b6f0aa2
At each positive height only a finite initial set of tents contributes, with finite fibers. -/
theorem successive_tent_fiber_finite (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hLimit : Tendsto a atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    (successive_tent_fiber a y).Finite := by
  have hSmall : ∀ᶠ n in atTop, a n < y := by
    filter_upwards [(Metric.tendsto_nhds.mp hLimit y hy)] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hSmall
  have hFinite : (⋃ n ∈ Iio N, tent_slice a n y).Finite :=
    (Set.finite_Iio N).biUnion (fun n _ ↦ tent_slice_finite a ha hy n)
  apply hFinite.subset
  intro t ht
  rw [successive_tent_fiber_eq_iUnion a hy] at ht
  obtain ⟨n, hnt⟩ := mem_iUnion.mp ht
  have hn : n < N := by
    apply lt_of_not_ge
    intro hn
    have hEq : tent_slice a n y = ∅ := tent_slice_eq_empty a ha (hN n hn)
    rw [hEq] at hnt
    exact hnt
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨mem_Iio.mpr hn, hnt⟩⟩

/-- Math Workspace anchor: h-987c96335b6f0aa2
Every common endpoint lies in the zero fiber, which has infinite cardinality. -/
theorem successive_tent_zero_fiber_infinite (a : ℕ → ℝ) :
    (successive_tent_fiber a 0).Infinite := by
  apply (Set.infinite_range_of_injective strictMono_successive_tent_node.injective).mono
  rintro t ⟨n, rfl⟩
  refine ⟨successive_tent_node_mem n, successive_tent_train_off_windows a ?_⟩
  intro m hm
  by_cases h : m < n
  · exact (not_lt_of_ge (strictMono_successive_tent_node.monotone (Nat.succ_le_of_lt h))) hm.2
  · exact (not_lt_of_ge (strictMono_successive_tent_node.monotone (le_of_not_gt h))) hm.1

/-- The extended multiplicity is the actual fiber cardinality in the target of lintegral. -/
def successive_tent_multiplicity (a : ℕ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  (successive_tent_fiber a y).encard.toENNReal

/-- The two preimages contributed by an open height band of one tent. -/
def successive_tent_height_indicator (a : ℕ → ℝ) (n : ℕ) : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) (a n)).indicator (fun _ ↦ 2)

private theorem count_tent_slice (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 0 < y)
    (n : ℕ) (hne : y ≠ a n) :
    (Measure.count : Measure ℝ) (tent_slice a n y) = successive_tent_height_indicator a n y := by
  by_cases h : y < a n
  · rw [Measure.count_apply (tent_slice_finite a ha hy n).measurableSet,
      tent_slice_encard_two a hy h, ENat.toENNReal_ofNat 2, successive_tent_height_indicator,
      indicator_of_mem (show y ∈ Ioo (0 : ℝ) (a n) from ⟨hy, h⟩)]
  · have hgt : a n < y := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    rw [tent_slice_eq_empty a ha hgt, measure_empty, successive_tent_height_indicator,
      indicator_of_notMem (fun ht : y ∈ Ioo (0 : ℝ) (a n) ↦ h ht.2)]

/-- Math Workspace anchor: h-987c96335b6f0aa2
Apart from zero and the countable peak heights, the real multiplicity is the sum
of the two-per-tent indicators. -/
theorem successive_tent_multiplicity_ae (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    successive_tent_multiplicity a =ᵐ[volume] (fun y ↦ ∑' n, successive_tent_height_indicator a n y) := by
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume,
    (Set.countable_range a).ae_notMem volume] with y h0 hPeak
  have hy : y ≠ 0 := fun h ↦ h0 (mem_singleton_iff.mpr h)
  rcases lt_or_gt_of_ne hy with hyNeg | hyPos
  · have hEmpty : successive_tent_fiber a y = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro t ⟨_, heq⟩
      exact (not_le_of_gt hyNeg) (heq ▸ successive_tent_train_nonneg a ha t)
    have hZero (n : ℕ) : successive_tent_height_indicator a n y = 0 := by
      rw [successive_tent_height_indicator, indicator_of_notMem
        (fun h : y ∈ Ioo (0 : ℝ) (a n) ↦ lt_asymm hyNeg h.1)]
    simp [successive_tent_multiplicity, hEmpty, hZero]
  · have hMeas (n : ℕ) : MeasurableSet (tent_slice a n y) :=
      (tent_slice_finite a ha hyPos n).measurableSet
    have hDis : Pairwise (Disjoint on (fun n ↦ tent_slice a n y)) :=
      fun _ _ h ↦ (tent_window_disjoint h).mono (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1)
    calc
      successive_tent_multiplicity a y = (Measure.count : Measure ℝ) (⋃ n, tent_slice a n y) := by
        rw [successive_tent_multiplicity, successive_tent_fiber_eq_iUnion a hyPos,
          Measure.count_apply (MeasurableSet.iUnion hMeas)]
      _ = ∑' n, (Measure.count : Measure ℝ) (tent_slice a n y) := measure_iUnion hDis hMeas
      _ = ∑' n, successive_tent_height_indicator a n y := tsum_congr fun n ↦
        count_tent_slice a ha hyPos n (fun h ↦ hPeak ⟨n, h.symm⟩)

theorem successive_tent_multiplicity_ae_two_times (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    successive_tent_multiplicity a =ᵐ[volume]
      fun y ↦ 2 * ∑' n, (Ioo (0 : ℝ) (a n)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  filter_upwards [successive_tent_multiplicity_ae a ha] with y hy
  calc
    _ = ∑' n, successive_tent_height_indicator a n y := hy
    _ = ∑' n, 2 * (Ioo (0 : ℝ) (a n)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro n
      by_cases h : y ∈ Ioo (0 : ℝ) (a n)
      · simp [successive_tent_height_indicator, h]
      · simp [successive_tent_height_indicator, h]
    _ = _ := ENNReal.tsum_mul_left

/-- Math Workspace anchor: h-987c96335b6f0aa2
Monotone convergence of the nonnegative multiplicity contributions gives twice the height series. -/
theorem successive_tent_level_integral (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∫⁻ y : ℝ, successive_tent_multiplicity a y ∂volume) = 2 * ∑' n, ENNReal.ofReal (a n) := by
  have hMeas (n : ℕ) : AEMeasurable (successive_tent_height_indicator a n) (volume : Measure ℝ) :=
    (measurable_const.indicator measurableSet_Ioo).aemeasurable
  have hArea (n : ℕ) :
      (∫⁻ y : ℝ, successive_tent_height_indicator a n y ∂volume) = 2 * ENNReal.ofReal (a n) := by
    rw [successive_tent_height_indicator, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]
  rw [lintegral_congr_ae (successive_tent_multiplicity_ae a ha), lintegral_tsum hMeas]
  simp_rw [hArea]
  exact ENNReal.tsum_mul_left

/-- Math Workspace anchor: h-987c96335b6f0aa2
Banach's formula identifies the actual total variation with twice the height series. -/
theorem successive_tent_variation (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hLimit : Tendsto a atTop (𝓝 0)) :
    eVariationOn (successive_tent_train a) (Icc (0 : ℝ) 1) =
      2 * ∑' n, ENNReal.ofReal (a n) := by
  calc
    _ = ∫⁻ y : ℝ, successive_tent_multiplicity a y ∂volume :=
      (banach_indicatrix zero_le_one (successive_tent_train_continuous a ha hLimit).continuousOn).2
    _ = _ := successive_tent_level_integral a ha

/-- The first height is one, with the index convention j = n + 1. -/
def harmonic_tent_height (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)

/-- The second train uses reciprocal squares with the same index convention. -/
def square_tent_height (n : ℕ) : ℝ := 1 / (((n + 1 : ℕ) : ℝ) ^ 2)

theorem harmonic_tent_height_nonneg (n : ℕ) : 0 ≤ harmonic_tent_height n :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem square_tent_height_nonneg (n : ℕ) : 0 ≤ square_tent_height n :=
  div_nonneg zero_le_one (sq_nonneg _)

theorem harmonic_tent_height_tendsto : Tendsto harmonic_tent_height atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hCast

theorem square_tent_height_tendsto : Tendsto square_tent_height atTop (𝓝 0) := by
  simpa only [harmonic_tent_height, square_tent_height, one_div_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    using harmonic_tent_height_tendsto.pow 2

/-- Math Workspace anchor: h-987c96335b6f0aa2
The harmonic-height train has infinite variation despite finite fibers at every positive height. -/
theorem harmonic_tent_train_infinite_variation :
    eVariationOn (successive_tent_train harmonic_tent_height) (Icc (0 : ℝ) 1) = ∞ := by
  rw [successive_tent_variation harmonic_tent_height harmonic_tent_height_nonneg harmonic_tent_height_tendsto]
  have hDiverges : ¬ Summable harmonic_tent_height := fun h ↦
    Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp h)
  let heightNN : ℕ → NNReal := fun n ↦ ⟨harmonic_tent_height n, harmonic_tent_height_nonneg n⟩
  have hNN : ¬ Summable (fun n ↦ (heightNN n : ℝ)) := hDiverges
  have hTop : (∑' n, (heightNN n : ℝ≥0∞)) = ∞ :=
    (ENNReal.tsum_coe_eq_top_iff_not_summable_coe (f := heightNN)).mpr hNN
  have hHeight (n : ℕ) : (heightNN n : ℝ≥0∞) = ENNReal.ofReal (harmonic_tent_height n) :=
    ENNReal.coe_nnreal_eq (heightNN n)
  have hOfReal : (∑' n, ENNReal.ofReal (harmonic_tent_height n)) = ∞ :=
    (tsum_congr hHeight).symm.trans hTop
  exact ENNReal.mul_eq_top.mpr (Or.inl ⟨by norm_num, hOfReal⟩)

/-- Math Workspace anchor: h-987c96335b6f0aa2
The reciprocal-square-height train has finite variation. -/
theorem square_tent_train_finite_variation :
    BoundedVariationOn (successive_tent_train square_tent_height) (Icc (0 : ℝ) 1) := by
  change eVariationOn (successive_tent_train square_tent_height) (Icc (0 : ℝ) 1) ≠ ∞
  rw [successive_tent_variation square_tent_height square_tent_height_nonneg square_tent_height_tendsto]
  have hSummable : Summable square_tent_height :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  exact (ENNReal.mul_lt_top (by norm_num) hSummable.tsum_ofReal_lt_top).ne

end

end MathLibrary.MeasureIntegration
