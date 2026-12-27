import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite order segments of an affine path of grading functions

Between consecutive crossing times there is a single weak order valid on the whole
closed segment. An order sampled in the interior may break ties by any injective
tie order compatible with the required face precedences.
-/

namespace MathLibrary.Topology.PersistenceStability

open Finset Set
open scoped BigOperators

variable {ι : Type*} (f g : ι → ℝ)

noncomputable section

/-- Interpolate the endpoint grades on the real parameter interval. -/
def affine_grade (t : ℝ) (i : ι) : ℝ := (1 - t) * f i + t * g i

@[simp] theorem affine_grade_zero (i : ι) : affine_grade f g 0 i = f i := by
  simp [affine_grade]

@[simp] theorem affine_grade_one (i : ι) : affine_grade f g 1 i = g i := by
  simp [affine_grade]

/-- Any weak grade inequality holding at both endpoints holds throughout the path.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem affine_grade_le_of_endpoints {i j : ι} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : f i ≤ f j) (hg : g i ≤ g j) : affine_grade f g t i ≤ affine_grade f g t j :=
  add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hg ht.1)

/-- The affine slope of the grade of one label. -/
def affine_slope (i : ι) : ℝ := g i - f i

theorem affine_grade_difference (t : ℝ) (i j : ι) :
    affine_grade f g t i - affine_grade f g t j =
      (f i - f j) + t * (affine_slope f g i - affine_slope f g j) := by
  unfold affine_grade affine_slope
  ring

/-- The crossing time of two labels with distinct slopes. -/
def crossing_time (i j : ι) : ℝ :=
  (f j - f i) / (affine_slope f g i - affine_slope f g j)

theorem affine_grade_difference_at_crossing {i j : ι}
    (hs : affine_slope f g i ≠ affine_slope f g j) (t : ℝ) :
    affine_grade f g t i - affine_grade f g t j =
      (affine_slope f g i - affine_slope f g j) * (t - crossing_time f g i j) := by
  have hcross : (affine_slope f g i - affine_slope f g j) * crossing_time f g i j =
      f j - f i := by
    rw [mul_comm, crossing_time, div_mul_cancel₀ _ (sub_ne_zero.mpr hs)]
  rw [affine_grade_difference,
    mul_sub (affine_slope f g i - affine_slope f g j) t (crossing_time f g i j), hcross]
  ring

theorem affine_grade_eq_iff_crossing {i j : ι} (hs : affine_slope f g i ≠ affine_slope f g j)
    (t : ℝ) : affine_grade f g t i = affine_grade f g t j ↔ t = crossing_time f g i j := by
  rw [← sub_eq_zero, affine_grade_difference_at_crossing f g hs]
  simp [sub_ne_zero.mpr hs, sub_eq_zero]

theorem affine_grade_eq_iff_same_intercept {i j : ι}
    (hs : affine_slope f g i = affine_slope f g j) (t : ℝ) :
    affine_grade f g t i = affine_grade f g t j ↔ f i = f j := by
  rw [← sub_eq_zero, affine_grade_difference, hs, sub_self, mul_zero, add_zero, sub_eq_zero]

/-- The weak order of grades at the sample, refined by the given tie key. -/
def sample_order_key {β : Type*} (tie : ι → β) (u : ℝ) (i : ι) : ℝ ×ₗ β :=
  toLex (affine_grade f g u i, tie i)

theorem sample_order_key_injective {β : Type*} {tie : ι → β} (htie : Function.Injective tie)
    (u : ℝ) : Function.Injective (sample_order_key f g tie u) :=
  fun _ _ h => htie (congrArg (fun p => (ofLex p).2) h)

/-- A required precedence is strict in the sample order when its grade inequality holds
at both endpoints and the fixed tie order respects the precedence. -/
theorem sample_order_key_lt_of_endpoints {β : Type*} [LinearOrder β] {tie : ι → β} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {i j : ι} (hf : f i ≤ f j) (hg : g i ≤ g j)
    (htie : tie i < tie j) : sample_order_key f g tie u i < sample_order_key f g tie u j := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le (affine_grade_le_of_endpoints f g hu hf hg) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, htie⟩

variable [Fintype ι]

/-- Only crossings of distinct slopes in the parameter interval need to be inserted. -/
def crossing_pairs : Finset (ι × ι) :=
  Finset.univ.filter (fun p =>
    affine_slope f g p.1 ≠ affine_slope f g p.2 ∧
      crossing_time f g p.1 p.2 ∈ Icc (0 : ℝ) 1)

/-- The endpoints and all actual crossings, with coincident crossing times identified. -/
def breakpoints : Finset ℝ :=
  insert 0 (insert 1 ((crossing_pairs f g).image (fun p => crossing_time f g p.1 p.2)))

theorem zero_mem_breakpoints : 0 ∈ breakpoints f g :=
  Finset.mem_insert_self _ _

theorem one_mem_breakpoints : 1 ∈ breakpoints f g :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem crossing_time_mem_breakpoints {i j : ι} (hs : affine_slope f g i ≠ affine_slope f g j)
    (ht : crossing_time f g i j ∈ Icc (0 : ℝ) 1) :
    crossing_time f g i j ∈ breakpoints f g :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
    (fun p : ι × ι => crossing_time f g p.1 p.2)
    (show (i, j) ∈ crossing_pairs f g from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩)))

theorem breakpoint_mem_unit_interval {t : ℝ} (ht : t ∈ breakpoints f g) :
    t ∈ Icc (0 : ℝ) 1 := by
  rcases Finset.mem_insert.mp ht with rfl | h
  · exact ⟨le_rfl, zero_le_one⟩
  rcases Finset.mem_insert.mp h with rfl | h
  · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_filter.mp hp).2.2

private theorem two_le_breakpoint_card : 2 ≤ (breakpoints f g).card := by
  have hs : ({0, 1} : Finset ℝ) ⊆ breakpoints f g := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact zero_mem_breakpoints f g
    · rw [Finset.mem_singleton.mp h]
      exact one_mem_breakpoints f g
  have hcard : ({0, 1} : Finset ℝ).card = 2 := by simp
  exact hcard ▸ Finset.card_le_card hs

/-- The number of consecutive intervals between the ordered breakpoints. -/
def segment_count : ℕ := (breakpoints f g).card - 1

theorem segment_count_pos : 0 < segment_count f g := by
  have h := two_le_breakpoint_card f g
  unfold segment_count
  omega

private theorem breakpoint_card_eq : (breakpoints f g).card = segment_count f g + 1 := by
  have h := two_le_breakpoint_card f g
  unfold segment_count
  omega

/-- The strictly increasing enumeration of the finite breakpoint set.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
def ordered_breakpoint : Fin (segment_count f g + 1) ↪o ℝ :=
  (breakpoints f g).orderEmbOfFin (breakpoint_card_eq f g)

theorem ordered_breakpoint_mem (i : Fin (segment_count f g + 1)) :
    ordered_breakpoint f g i ∈ breakpoints f g :=
  Finset.orderEmbOfFin_mem _ _ _

theorem range_ordered_breakpoint :
    Set.range (ordered_breakpoint f g) = (↑(breakpoints f g) : Set ℝ) :=
  Finset.range_orderEmbOfFin _ _

theorem ordered_breakpoint_zero : ordered_breakpoint f g 0 = 0 := by
  have hmem : (0 : ℝ) ∈ Set.range (ordered_breakpoint f g) := by
    rw [range_ordered_breakpoint]
    exact zero_mem_breakpoints f g
  obtain ⟨i, hi⟩ := hmem
  apply le_antisymm _ (breakpoint_mem_unit_interval f g (ordered_breakpoint_mem f g 0)).1
  rw [← hi]
  exact (ordered_breakpoint f g).monotone (Fin.zero_le i)

theorem ordered_breakpoint_last :
    ordered_breakpoint f g (Fin.last (segment_count f g)) = 1 := by
  have hmem : (1 : ℝ) ∈ Set.range (ordered_breakpoint f g) := by
    rw [range_ordered_breakpoint]
    exact one_mem_breakpoints f g
  obtain ⟨i, hi⟩ := hmem
  apply le_antisymm (breakpoint_mem_unit_interval f g (ordered_breakpoint_mem f g _)).2
  rw [← hi]
  exact (ordered_breakpoint f g).monotone (Fin.le_last i)

/-- The left endpoint of one segment. -/
def segment_left (i : Fin (segment_count f g)) : ℝ :=
  ordered_breakpoint f g i.castSucc

/-- The right endpoint of one segment. -/
def segment_right (i : Fin (segment_count f g)) : ℝ :=
  ordered_breakpoint f g i.succ

theorem segment_bounds (i : Fin (segment_count f g)) :
    0 ≤ segment_left f g i ∧ segment_left f g i < segment_right f g i ∧ segment_right f g i ≤ 1 :=
  ⟨(breakpoint_mem_unit_interval f g (ordered_breakpoint_mem f g _)).1,
    (ordered_breakpoint f g).strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val),
    (breakpoint_mem_unit_interval f g (ordered_breakpoint_mem f g _)).2⟩

theorem adjoining_segments_meet {i j : Fin (segment_count f g)} (h : i.val + 1 = j.val) :
    segment_right f g i = segment_left f g j :=
  congrArg (ordered_breakpoint f g) (Fin.ext h)

theorem no_breakpoint_between (i : Fin (segment_count f g)) {t : ℝ} (ht : t ∈ breakpoints f g) :
    t ≤ segment_left f g i ∨ segment_right f g i ≤ t := by
  have hmem : t ∈ Set.range (ordered_breakpoint f g) := by
    rw [range_ordered_breakpoint]
    exact ht
  obtain ⟨j, rfl⟩ := hmem
  by_cases h : j ≤ i.castSucc
  · exact Or.inl ((ordered_breakpoint f g).monotone h)
  · have h' : i.succ ≤ j := by
      change i.val + 1 ≤ j.val
      change ¬j.val ≤ i.val at h
      omega
    exact Or.inr ((ordered_breakpoint f g).monotone h')

/-- Every point of the parameter interval lies in a consecutive closed segment. -/
theorem unit_interval_mem_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (segment_count f g), t ∈ Icc (segment_left f g i) (segment_right f g i) := by
  let before := (Finset.univ : Finset (Fin (segment_count f g + 1))).filter
    (fun j => ordered_breakpoint f g j ≤ t)
  have hzero : 0 ∈ before := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [ordered_breakpoint_zero] using ht.1⟩
  let k := before.max' ⟨0, hzero⟩
  have hk := (Finset.mem_filter.mp (Finset.max'_mem before ⟨0, hzero⟩)).2
  by_cases h : k.val < segment_count f g
  · let i : Fin (segment_count f g) := ⟨k.val, h⟩
    refine ⟨i, hk, ?_⟩
    by_contra! hright
    have hsucc : i.succ ∈ before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright.le⟩
    have hmax : i.succ ≤ k := Finset.le_max' before i.succ hsucc
    exact (Nat.not_succ_le_self k.val) hmax
  · have hlast : k = Fin.last (segment_count f g) := by
      apply Fin.ext
      have hkbound := k.isLt
      change k.val = segment_count f g
      omega
    change ordered_breakpoint f g k ≤ t at hk
    rw [hlast, ordered_breakpoint_last] at hk
    have he : t = 1 := le_antisymm ht.2 hk
    let i : Fin (segment_count f g) :=
      ⟨segment_count f g - 1, Nat.sub_lt (segment_count_pos f g) zero_lt_one⟩
    have hi : i.succ = Fin.last (segment_count f g) :=
      Fin.ext (Nat.sub_add_cancel (segment_count_pos f g))
    refine ⟨i, ?_, ?_⟩
    · rw [he]
      exact (segment_bounds f g i).2.1.le.trans (segment_bounds f g i).2.2
    · rw [he, segment_right, hi, ordered_breakpoint_last]

/-- The real length of a consecutive segment. -/
def segment_length (i : Fin (segment_count f g)) : ℝ :=
  segment_right f g i - segment_left f g i

theorem segment_length_pos (i : Fin (segment_count f g)) : 0 < segment_length f g i :=
  sub_pos.mpr (segment_bounds f g i).2.1

theorem sum_segment_lengths : ∑ i : Fin (segment_count f g), segment_length f g i = 1 := by
  let m := segment_count f g
  let e (k : ℕ) : ℝ := if h : k < m + 1 then ordered_breakpoint f g ⟨k, h⟩ else 0
  have hsum : (∑ i : Fin m, segment_length f g i) = ∑ k ∈ Finset.range m, (e (k + 1) - e k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have ha : i.val < m + 1 := i.isLt.trans (Nat.lt_succ_self m)
    have hb : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    simp only [segment_length, segment_right, segment_left, e, dif_pos ha, dif_pos hb]
    rfl
  change (∑ i : Fin m, segment_length f g i) = 1
  rw [hsum, Finset.sum_range_sub]
  have hlast : e m = 1 := by
    simp only [e, dif_pos (Nat.lt_succ_self m)]
    exact ordered_breakpoint_last f g
  have hzero : e 0 = 0 := by
    simp only [e, dif_pos (Nat.succ_pos m)]
    exact ordered_breakpoint_zero f g
  rw [hlast, hzero, sub_zero]

private theorem crossing_outside_segment (k : Fin (segment_count f g)) {i j : ι}
    (hs : affine_slope f g i ≠ affine_slope f g j) :
    crossing_time f g i j ≤ segment_left f g k ∨ segment_right f g k ≤ crossing_time f g i j := by
  by_contra! h
  have bounds := segment_bounds f g k
  have hm := crossing_time_mem_breakpoints f g hs
    ⟨bounds.1.trans h.1.le, h.2.le.trans bounds.2.2⟩
  exact (no_breakpoint_between f g k hm).elim h.1.not_ge h.2.not_ge

/-- A comparison sampled in the open segment is valid throughout the closed segment. -/
theorem sampled_grade_le_on_segment (k : Fin (segment_count f g)) {u t : ℝ}
    (hu : u ∈ Ioo (segment_left f g k) (segment_right f g k))
    (ht : t ∈ Icc (segment_left f g k) (segment_right f g k)) {i j : ι}
    (h : affine_grade f g u i ≤ affine_grade f g u j) :
    affine_grade f g t i ≤ affine_grade f g t j := by
  by_cases hs : affine_slope f g i = affine_slope f g j
  · apply sub_nonpos.mp
    rw [affine_grade_difference, hs, sub_self, mul_zero, add_zero]
    have hu' := sub_nonpos.mpr h
    rwa [affine_grade_difference, hs, sub_self, mul_zero, add_zero] at hu'
  · have hh := sub_nonpos.mpr h
    rw [affine_grade_difference_at_crossing f g hs] at hh
    apply sub_nonpos.mp
    rw [affine_grade_difference_at_crossing f g hs]
    rcases crossing_outside_segment f g k hs with hc | hc
    · have hu' : 0 < u - crossing_time f g i j := sub_pos.mpr (hc.trans_lt hu.1)
      have slope_nonpos : affine_slope f g i - affine_slope f g j ≤ 0 :=
        le_of_not_gt fun hpos => hh.not_gt (mul_pos hpos hu')
      exact mul_nonpos_of_nonpos_of_nonneg slope_nonpos (sub_nonneg.mpr (hc.trans ht.1))
    · have hu' : u - crossing_time f g i j < 0 := sub_neg.mpr (hu.2.trans_le hc)
      have slope_nonneg : 0 ≤ affine_slope f g i - affine_slope f g j :=
        le_of_not_gt fun hneg => hh.not_gt (mul_pos_of_neg_of_neg hneg hu')
      exact mul_nonpos_of_nonneg_of_nonpos slope_nonneg (sub_nonpos.mpr (ht.2.trans hc))

/-- The sampled weak comparisons agree at any two interior points of the same segment. -/
theorem open_segment_grade_le_iff (k : Fin (segment_count f g)) {u v : ℝ}
    (hu : u ∈ Ioo (segment_left f g k) (segment_right f g k))
    (hv : v ∈ Ioo (segment_left f g k) (segment_right f g k)) (i j : ι) :
    affine_grade f g u i ≤ affine_grade f g u j ↔ affine_grade f g v i ≤ affine_grade f g v j :=
  ⟨sampled_grade_le_on_segment f g k hu ⟨hv.1.le, hv.2.le⟩,
    sampled_grade_le_on_segment f g k hv ⟨hu.1.le, hu.2.le⟩⟩

/-- With the same tie key, any interior sample yields the same ordering relation. -/
theorem open_segment_sample_order_key_le_iff {β : Type*} [LinearOrder β] (tie : ι → β)
    (k : Fin (segment_count f g)) {u v : ℝ}
    (hu : u ∈ Ioo (segment_left f g k) (segment_right f g k))
    (hv : v ∈ Ioo (segment_left f g k) (segment_right f g k)) (i j : ι) :
    sample_order_key f g tie u i ≤ sample_order_key f g tie u j ↔
      sample_order_key f g tie v i ≤ sample_order_key f g tie v j := by
  have hij := open_segment_grade_le_iff f g k hu hv i j
  have hji := open_segment_grade_le_iff f g k hu hv j i
  have grade_lt : affine_grade f g u i < affine_grade f g u j ↔
      affine_grade f g v i < affine_grade f g v j := by
    simp only [lt_iff_le_not_ge, hij, hji]
  have grade_eq : affine_grade f g u i = affine_grade f g u j ↔
      affine_grade f g v i = affine_grade f g v j := by
    simp only [le_antisymm_iff, hij, hji]
  simp only [sample_order_key, Prod.Lex.toLex_le_toLex, grade_lt, grade_eq]

/-- The total order induced by an injective sample key respects the weak grades at both
endpoints, as well as all grades in the interior.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem sample_order_key_le_on_segment {β : Type*} [LinearOrder β] (tie : ι → β)
    (k : Fin (segment_count f g)) {u t : ℝ}
    (hu : u ∈ Ioo (segment_left f g k) (segment_right f g k))
    (ht : t ∈ Icc (segment_left f g k) (segment_right f g k)) {i j : ι}
    (h : sample_order_key f g tie u i ≤ sample_order_key f g tie u j) :
    affine_grade f g t i ≤ affine_grade f g t j := by
  apply sampled_grade_le_on_segment f g k hu ht
  rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- A concrete interior sample available for every segment. -/
theorem midpoint_mem_open_segment (k : Fin (segment_count f g)) :
    (segment_left f g k + segment_right f g k) / 2 ∈
      Ioo (segment_left f g k) (segment_right f g k) := by
  have h := (segment_bounds f g k).2.1
  exact ⟨by linarith, by linarith⟩

/-- On a segment the absolute grade change is its length times the absolute endpoint change. -/
theorem affine_grade_segment_change (k : Fin (segment_count f g)) (i : ι) :
    |affine_grade f g (segment_right f g k) i - affine_grade f g (segment_left f g k) i| =
      segment_length f g k * |g i - f i| := by
  have equation :
      affine_grade f g (segment_right f g k) i - affine_grade f g (segment_left f g k) i =
        segment_length f g k * (g i - f i) := by
    unfold affine_grade segment_length
    ring
  rw [equation, abs_mul, abs_of_nonneg (segment_length_pos f g k).le]

/-- Endpoint grade differences bounded by a common constant give the same bound
scaled by the length of each segment.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem affine_grade_segment_change_le (k : Fin (segment_count f g)) (i : ι) {bound : ℝ}
    (hbound : |g i - f i| ≤ bound) :
    |affine_grade f g (segment_right f g k) i - affine_grade f g (segment_left f g k) i| ≤
      segment_length f g k * bound := by
  rw [affine_grade_segment_change]
  exact mul_le_mul_of_nonneg_left hbound (segment_length_pos f g k).le

/-- Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem sum_scaled_segment_lengths (bound : ℝ) :
    (∑ k : Fin (segment_count f g), segment_length f g k * bound) = bound := by
  rw [← Finset.sum_mul, sum_segment_lengths, one_mul]

end

end MathLibrary.Topology.PersistenceStability
