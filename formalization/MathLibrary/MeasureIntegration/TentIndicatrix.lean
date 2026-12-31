import MathLibrary.Analysis.Banach.BanachIndicatrix
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Level counts of triangular tents and a peak missed by dyadic grids -/

open Filter MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- Unit-height tent on `[0,1]` with a prescribed interior peak and zero extension. -/
def unit_interval_tent (p x : ℝ) : ℝ :=
  max 0 (min (x / p) ((1 - x) / (1 - p)))

theorem unit_interval_tent_continuous (p : ℝ) : Continuous (unit_interval_tent p) := by
  have hLeft : Continuous (fun x : ℝ => x / p) := continuous_id.div_const p
  have hRight : Continuous (fun x : ℝ => (1 - x) / (1 - p)) :=
    (continuous_const.sub continuous_id).div_const (1 - p)
  exact continuous_const.max (hLeft.min hRight)

theorem unit_interval_tent_left {p x : ℝ} (hp : 0 < p) (hq : p < 1)
    (hx : 0 ≤ x) (hxp : x ≤ p) : unit_interval_tent p x = x / p := by
  have hFraction : x / p ≤ (1 - x) / (1 - p) :=
    (div_le_div_iff₀ hp (sub_pos.mpr hq)).2 (by nlinarith)
  rw [unit_interval_tent, min_eq_left hFraction]
  exact max_eq_right (div_nonneg hx hp.le)

theorem unit_interval_tent_right {p x : ℝ} (hp : 0 < p) (hq : p < 1)
    (hpx : p ≤ x) (hx : x ≤ 1) : unit_interval_tent p x = (1 - x) / (1 - p) := by
  have hFraction : (1 - x) / (1 - p) ≤ x / p :=
    (div_le_div_iff₀ (sub_pos.mpr hq) hp).2 (by nlinarith)
  rw [unit_interval_tent, min_eq_right hFraction]
  exact max_eq_right (div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hq).le)

theorem unit_interval_tent_le_one {p : ℝ} (hp : 0 < p) (hq : p < 1) (x : ℝ) :
    unit_interval_tent p x ≤ 1 := by
  unfold unit_interval_tent
  refine max_le zero_le_one ?_
  by_cases hx : x ≤ p
  · exact (min_le_left _ _).trans ((div_le_one₀ hp).2 hx)
  · have hpx : p ≤ x := (lt_of_not_ge hx).le
    exact (min_le_right _ _).trans ((div_le_one₀ (sub_pos.mpr hq)).2 (sub_le_sub_left hpx 1))

theorem unit_interval_tent_bounds {p x : ℝ} (hp : 0 < p) (hq : p < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : unit_interval_tent p x ∈ Icc (0 : ℝ) 1 := by
  have hNonnegative := le_min (div_nonneg hx.1 hp.le)
    (div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hq).le)
  exact ⟨hNonnegative.trans (le_max_right _ _), unit_interval_tent_le_one hp hq x⟩

theorem unit_interval_tent_peak {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    unit_interval_tent p p = 1 := by
  rw [unit_interval_tent_left hp hq hp.le le_rfl, div_self hp.ne']

/-- The two affine branches give these actual fibers, including the coincident
preimages at the peak and the distinct endpoints at height zero. -/
theorem unit_interval_tent_fiber {p y : ℝ} (hp : 0 < p) (hq : p < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent p x = y} =
      ({p * y, 1 - (1 - p) * y} : Set ℝ) := by
  ext x
  change (x ∈ Icc (0 : ℝ) 1 ∧ unit_interval_tent p x = y) ↔
    x = p * y ∨ x = 1 - (1 - p) * y
  constructor
  · rintro ⟨hx, hyx⟩
    by_cases hxp : x ≤ p
    · left
      rw [unit_interval_tent_left hp hq hx.1 hxp] at hyx
      exact ((div_eq_iff hp.ne').1 hyx).trans (mul_comm y p)
    · right
      rw [unit_interval_tent_right hp hq (lt_of_not_ge hxp).le hx.2] at hyx
      have hMul := (div_eq_iff (sub_pos.mpr hq).ne').1 hyx
      nlinarith [hMul]
  · rintro (rfl | rfl)
    · have hStart := mul_nonneg hp.le hy.1
      have hPeak : p * y ≤ p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hp.le
      refine ⟨⟨hStart, hPeak.trans hq.le⟩, ?_⟩
      rw [unit_interval_tent_left hp hq hStart hPeak]
      exact (div_eq_iff hp.ne').2 (mul_comm p y)
    · have hWidth : (1 - p) * y ≤ 1 - p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 (sub_pos.mpr hq).le
      have hPeak : p ≤ 1 - (1 - p) * y := by linarith
      have hEnd : 1 - (1 - p) * y ≤ 1 := sub_le_self _ (mul_nonneg (sub_pos.mpr hq).le hy.1)
      refine ⟨⟨hp.le.trans hPeak, hEnd⟩, ?_⟩
      rw [unit_interval_tent_right hp hq hPeak hEnd]
      apply (div_eq_iff (sub_pos.mpr hq).ne').2
      ring

theorem unit_interval_tent_eq_one_iff {p x : ℝ} (hp : 0 < p) (hq : p < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : unit_interval_tent p x = 1 ↔ x = p := by
  have hFiber : {z ∈ Icc (0 : ℝ) 1 | unit_interval_tent p z = 1} = ({p} : Set ℝ) := by
    rw [unit_interval_tent_fiber hp hq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)]
    calc
      _ = ({p, p} : Set ℝ) := by
        rw [mul_one p, show (1 : ℝ) - (1 - p) * 1 = p by ring]
      _ = _ := Set.insert_eq_of_mem (Set.mem_singleton p)
  constructor
  · intro hyx
    have hx' : x ∈ {z ∈ Icc (0 : ℝ) 1 | unit_interval_tent p z = 1} := ⟨hx, hyx⟩
    rw [hFiber] at hx'
    exact Set.mem_singleton_iff.mp hx'
  · rintro rfl
    exact unit_interval_tent_peak hp hq

/-- The midpoint tent is affine increasing on the left half. -/
theorem unit_interval_tent_half_left_affine {x : ℝ} (hx : x ∈ Icc 0 (1 / 2)) :
    unit_interval_tent (1 / 2) x = 2 * x := by
  rw [unit_interval_tent_left (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hx.1 hx.2]
  ring

/-- The midpoint tent is affine decreasing on the right half. -/
theorem unit_interval_tent_half_right_affine {x : ℝ} (hx : x ∈ Icc (1 / 2) 1) :
    unit_interval_tent (1 / 2) x = 2 * (1 - x) := by
  rw [unit_interval_tent_right (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hx.1 hx.2]
  ring

/-- The level set at zero contains precisely the two endpoints. -/
theorem unit_interval_tent_half_fiber_zero :
    {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 2) x = 0} = ({0, 1} : Set ℝ) := by
  simpa only [mul_zero, sub_zero] using
    unit_interval_tent_fiber (p := (1 / 2 : ℝ)) (y := 0) (by norm_num) (by norm_num)
      (left_mem_Icc.mpr zero_le_one)

/-- The level set at one is exactly the midpoint. -/
theorem unit_interval_tent_half_fiber_one :
    {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 2) x = 1} = ({1 / 2} : Set ℝ) := by
  rw [unit_interval_tent_fiber (p := (1 / 2 : ℝ)) (y := 1) (by norm_num) (by norm_num)
        (right_mem_Icc.mpr zero_le_one),
    show (1 : ℝ) - (1 - 1 / 2) * 1 = 1 / 2 by norm_num, mul_one]
  exact Set.insert_eq_of_mem (Set.mem_singleton _)

/-- Number of points at a given level on the closed parameter interval of the midpoint tent. -/
def unit_interval_tent_half_level_count (y : ℝ) :=
  ({x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 2) x = y}).encard

/-- Math Workspace anchor: h-059c8184efbface7
The zero level has the two endpoint preimages. -/
theorem unit_interval_tent_half_level_count_zero : unit_interval_tent_half_level_count 0 = 2 := by
  rw [unit_interval_tent_half_level_count, unit_interval_tent_half_fiber_zero,
    Set.encard_pair (by norm_num : (0 : ℝ) ≠ 1)]

/-- Math Workspace anchor: h-059c8184efbface7
The peak level has one preimage. -/
theorem unit_interval_tent_half_level_count_one : unit_interval_tent_half_level_count 1 = 1 := by
  rw [unit_interval_tent_half_level_count, unit_interval_tent_half_fiber_one, Set.encard_singleton]

/-- Math Workspace anchor: h-059c8184efbface7
Each interior level has two distinct preimages. -/
theorem unit_interval_tent_half_level_count_interior {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    unit_interval_tent_half_level_count y = 2 := by
  rw [unit_interval_tent_half_level_count,
    unit_interval_tent_fiber (p := (1 / 2 : ℝ)) (y := y) (by norm_num) (by norm_num)
      ⟨hy.1.le, hy.2.le⟩]
  have hleft : (1 / 2 : ℝ) * y < 1 / 2 := by linarith [hy.2]
  have hright : (1 / 2 : ℝ) < 1 - (1 - 1 / 2) * y := by linarith [hy.2]
  exact Set.encard_pair (hleft.trans hright).ne

/-- Math Workspace anchor: h-059c8184efbface7
Levels outside the range have no preimages. -/
theorem unit_interval_tent_half_level_count_outside {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) :
    unit_interval_tent_half_level_count y = 0 := by
  have hempty : {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 2) x = y} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    intro x hx
    obtain ⟨hx, heq⟩ := hx
    have hvalue := unit_interval_tent_bounds (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hx
    exact hy (heq ▸ hvalue)
  rw [unit_interval_tent_half_level_count, hempty, Set.encard_empty]

/-- Math Workspace anchor: h-059c8184efbface7
The only two exceptional heights are null for Lebesgue measure, so the integral is two. -/
theorem unit_interval_tent_half_level_integral :
    (∫⁻ y : ℝ, (unit_interval_tent_half_level_count y).toENNReal ∂volume) = 2 := by
  have hcount : (fun y : ℝ ↦ (unit_interval_tent_half_level_count y).toENNReal) =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (2 : ℝ≥0∞)) := by
    have hAvoid (z : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ z := by
      rw [ae_iff]
      simp
    filter_upwards [hAvoid 0, hAvoid 1] with y hy0 hy1
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [unit_interval_tent_half_level_count_interior hy, ENat.toENNReal_ofNat 2, indicator_of_mem hy]
    · have hY : y ∉ Icc (0 : ℝ) 1 := fun h ↦
        hy ⟨lt_of_le_of_ne h.1 hy0.symm, lt_of_le_of_ne h.2 hy1⟩
      rw [unit_interval_tent_half_level_count_outside hY, ENat.toENNReal_zero, indicator_of_notMem hy]
  rw [lintegral_congr_ae hcount, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  norm_num

/-- Math Workspace anchor: h-059c8184efbface7
Banach's indicatrix formula gives the total variation of the midpoint tent. -/
theorem unit_interval_tent_half_total_variation :
    eVariationOn (unit_interval_tent (1 / 2)) (Icc (0 : ℝ) 1) = 2 := by
  calc
    _ = ∫⁻ y : ℝ, (unit_interval_tent_half_level_count y).toENNReal ∂volume :=
      (MathLibrary.Analysis.banach_indicatrix (f := unit_interval_tent (1 / 2))
        (a := 0) (b := 1) zero_le_one (unit_interval_tent_continuous (1 / 2)).continuousOn).2
    _ = 2 := unit_interval_tent_half_level_integral

private theorem tent_monotone_variation_eq_edist {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    eVariationOn f (Icc a b) = edist (f b) (f a) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hUpper := hf.eVariationOn_le ha hb
  have hEndpoint : edist (f b) (f a) = ENNReal.ofReal (f b - f a) := by
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf ha hb hab))]
  rw [inter_self, ← hEndpoint] at hUpper
  exact le_antisymm hUpper (eVariationOn.edist_le f hb ha)

/-- Math Workspace anchor: h-059c8184efbface7
Directly, the affine rising half and affine falling half each have variation one. -/
theorem unit_interval_tent_half_variations :
    eVariationOn (unit_interval_tent (1 / 2)) (Icc (0 : ℝ) (1 / 2)) = 1 ∧
    eVariationOn (unit_interval_tent (1 / 2)) (Icc (1 / 2 : ℝ) 1) = 1 := by
  let f : ℝ → ℝ := unit_interval_tent (1 / 2)
  have h0 : f 0 = 0 := by
    change unit_interval_tent (1 / 2) 0 = 0
    norm_num [unit_interval_tent_half_left_affine (x := 0) (by norm_num [mem_Icc])]
  have hm : f (1 / 2) = 1 := by
    change unit_interval_tent (1 / 2) (1 / 2) = 1
    norm_num [unit_interval_tent_half_left_affine (x := 1 / 2) (by norm_num [mem_Icc])]
  have h1 : f 1 = 0 := by
    change unit_interval_tent (1 / 2) 1 = 0
    norm_num [unit_interval_tent_half_right_affine (x := 1) (by norm_num [mem_Icc])]
  have hLeft : MonotoneOn f (Icc (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    change unit_interval_tent (1 / 2) x ≤ unit_interval_tent (1 / 2) y
    rw [unit_interval_tent_half_left_affine hx, unit_interval_tent_half_left_affine hy]
    linarith
  have hRight : MonotoneOn (-f) (Icc (1 / 2 : ℝ) 1) := by
    intro x hx y hy hxy
    change -(unit_interval_tent (1 / 2) x) ≤ -(unit_interval_tent (1 / 2) y)
    rw [unit_interval_tent_half_right_affine hx, unit_interval_tent_half_right_affine hy]
    linarith
  have hLeftV := tent_monotone_variation_eq_edist hLeft (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hRightV := tent_monotone_variation_eq_edist hRight (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hneg : eVariationOn (-f) (Icc (1 / 2 : ℝ) 1) = eVariationOn f (Icc (1 / 2 : ℝ) 1) := by
    simp only [eVariationOn, Pi.neg_apply, edist_neg_neg]
  simp only [hneg, Pi.neg_apply, edist_neg_neg] at hRightV
  change eVariationOn f (Icc 0 (1 / 2)) = 1 ∧ eVariationOn f (Icc (1 / 2) 1) = 1
  constructor
  · norm_num [hLeftV, hm, h0, edist_dist, Real.dist_eq]
  · norm_num [hRightV, h1, hm, edist_dist, Real.dist_eq]

private theorem one_third_ne_nat_dyadic (n i : ℕ) :
    (i : ℝ) / ↑((2 : ℕ) ^ n) ≠ (1 : ℝ) / 3 := by
  intro h
  have h_denominator : 0 < (↑((2 : ℕ) ^ n) : ℝ) := by
    exact_mod_cast (pow_pos (by decide : (0 : ℕ) < 2) n)
  have h_real : (i : ℝ) * 3 = (↑((2 : ℕ) ^ n) : ℝ) := by
    simpa only [one_mul] using
      (div_eq_div_iff h_denominator.ne' (by norm_num : (3 : ℝ) ≠ 0)).mp h
  have h_nat : i * 3 = (2 : ℕ) ^ n := by exact_mod_cast h_real
  have h_dvd : 3 ∣ (2 : ℕ) ^ n := ⟨i, h_nat.symm.trans (Nat.mul_comm i 3)⟩
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h_dvd)

/-- Math Workspace anchor: h-5d9fed8437dd008f
Height one has exactly one preimage in the tent with peak at one third. -/
theorem unit_interval_tent_third_peak_multiplicity :
    ({x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 3) x = 1} : Set ℝ).encard = 1 := by
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hq : (1 : ℝ) / 3 < 1 := by norm_num
  have h_fiber :
      {x ∈ Icc (0 : ℝ) 1 | unit_interval_tent (1 / 3) x = 1} = {(1 : ℝ) / 3} := by
    ext x
    constructor
    · rintro ⟨hx, h_value⟩
      exact mem_singleton_iff.mpr ((unit_interval_tent_eq_one_iff hp hq hx).mp h_value)
    · intro h_x
      have hx : x = (1 : ℝ) / 3 := mem_singleton_iff.mp h_x
      subst x
      exact ⟨⟨hp.le, hq.le⟩, unit_interval_tent_peak hp hq⟩
  rw [h_fiber, encard_singleton]

/-- Math Workspace anchor: h-5d9fed8437dd008f
No node of any dyadic grid on the unit interval attains the peak height. -/
theorem unit_interval_tent_third_dyadic_node_lt_one (n : ℕ) :
    let G := MetricCurveGrid.dyadic (zero_lt_one : (0 : ℝ) < 1) n
    ∀ i ≤ G.segmentCount, unit_interval_tent (1 / 3) (G.node i) < 1 := by
  intro G i hi
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hq : (1 : ℝ) / 3 < 1 := by norm_num
  have h_mem := G.mem_interval i (mem_Iic.mpr hi)
  refine lt_of_le_of_ne (unit_interval_tent_le_one hp hq (G.node i)) ?_
  intro h_value
  have h_node := (unit_interval_tent_eq_one_iff hp hq h_mem).mp h_value
  change (0 : ℝ) + (1 - 0) * (i : ℝ) / ↑((2 : ℕ) ^ n) = 1 / 3 at h_node
  exact one_third_ne_nat_dyadic n i (by
    simpa only [sub_zero, one_mul, zero_add] using h_node)

/-- Math Workspace anchor: h-5d9fed8437dd008f
The strict crossing count at the peak height vanishes at every dyadic stage. -/
theorem unit_interval_tent_third_dyadic_peak_crossing_count (n : ℕ) :
    let f := unit_interval_tent (1 / 3)
    let G := MetricCurveGrid.dyadic (zero_lt_one : (0 : ℝ) < 1) n
    strict_crossing_count (f ∘ G.node) G.segmentCount 1 = 0 := by
  intro f G
  have h_empty :
      {i : ℕ | i < G.segmentCount ∧
        (1 : ℝ) ∈ uIoo ((f ∘ G.node) i) ((f ∘ G.node) (i + 1))} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro i ⟨hi, h_between⟩
    have h_left : f (G.node i) < 1 :=
      unit_interval_tent_third_dyadic_node_lt_one n i hi.le
    have h_right : f (G.node (i + 1)) < 1 :=
      unit_interval_tent_third_dyadic_node_lt_one n (i + 1) (Nat.succ_le_of_lt hi)
    have h_upper : f (G.node i) ⊔ f (G.node (i + 1)) < 1 :=
      sup_lt_iff.mpr ⟨h_left, h_right⟩
    exact (lt_asymm h_upper) h_between.2
  rw [strict_crossing_count, h_empty, encard_empty]

/-- Math Workspace anchor: h-5d9fed8437dd008f
The peak height belongs to the interior-local-extremum component of the
dyadic exceptional set in the Banach indicatrix proof. -/
theorem unit_interval_tent_third_peak_mem_interior_extremal_values :
    let f := unit_interval_tent (1 / 3)
    (1 : ℝ) ∈ f '' {x ∈ Ioo (0 : ℝ) 1 | IsLocalExtrOn f (Icc 0 1) x} := by
  intro f
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hq : (1 : ℝ) / 3 < 1 := by norm_num
  have h_value : f ((1 : ℝ) / 3) = 1 := unit_interval_tent_peak hp hq
  have h_max : IsLocalMaxOn f (Icc 0 1) ((1 : ℝ) / 3) :=
    Filter.Eventually.of_forall fun x => (unit_interval_tent_le_one hp hq x).trans h_value.ge
  exact ⟨(1 : ℝ) / 3, ⟨⟨hp, hq⟩, Or.inr h_max⟩, h_value⟩

/-- Math Workspace anchor: h-5d9fed8437dd008f
Correcting the supremum of the dyadic crossing integrands to one at the
peak height preserves its Lebesgue integral. -/
theorem unit_interval_tent_third_peak_lintegral_unchanged :
    let f := unit_interval_tent (1 / 3)
    let N := fun y : ℝ => ⨆ n : ℕ,
      let G := MetricCurveGrid.dyadic (zero_lt_one : (0 : ℝ) < 1) n
      (strict_crossing_count (f ∘ G.node) G.segmentCount y).toENNReal
    (∫⁻ y : ℝ, (if y = 1 then (1 : ℝ≥0∞) else N y) ∂volume) =
      ∫⁻ y : ℝ, N y ∂volume := by
  intro f N
  have h_null : volume ({1} : Set ℝ) = 0 := by simp
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h_null] with y hy
  exact if_neg (fun h => hy (mem_singleton_iff.mpr h))

end

end MathLibrary.MeasureIntegration
