import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open Filter Metric MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

private theorem exists_diameter_cover_lt {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} (hd : 0 < d) (K : Set X)
    {r B : ℝ≥0∞} (hr : 0 < r) (hB : μH[(d : ℝ)] K < B) :
    ∃ Q : ℕ → Set X, K ⊆ ⋃ j, Q j ∧ (∀ j, Q j ⊆ K) ∧
      (∀ j, ediam (Q j) ≤ r) ∧ (∑' j, ediam (Q j) ^ d) < B := by
  classical
  rw [hausdorffMeasure_apply] at hB
  let cost (δ : ℝ≥0∞) : ℝ≥0∞ := ⨅ (T : ℕ → Set X) (_ : K ⊆ ⋃ j, T j)
    (_ : ∀ j, ediam (T j) ≤ δ), ∑' j, ⨆ _ : (T j).Nonempty, ediam (T j) ^ (d : ℝ)
  change (⨆ δ > 0, cost δ) < B at hB
  have hInf : cost r < B := lt_of_le_of_lt (le_iSup₂ (f := fun δ _ => cost δ) r hr) hB
  dsimp only [cost] at hInf
  simp only [iInf_lt_iff] at hInf
  obtain ⟨T, hTC, hTD, hTS⟩ := hInf
  let Q : ℕ → Set X := fun j => T j ∩ K
  have hQ (j : ℕ) : ediam (Q j) ≤ ediam (T j) := ediam_mono inter_subset_left
  refine ⟨Q, ?_, fun _ => inter_subset_right, fun j => (hQ j).trans (hTD j), ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hTC hx)
    exact mem_iUnion.2 ⟨j, hj, hx⟩
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) hTS
    by_cases h : (T j).Nonempty
    · simpa only [ciSup_pos h, ENNReal.rpow_natCast] using pow_le_pow_left' (hQ j) d
    · have hempty := not_nonempty_iff_eq_empty.1 h
      have : Q j = ∅ := by simp [Q, hempty]
      simp [this, hd.ne']

private theorem centered_interval_lintegral (c ε : ℝ) (hε : 0 ≤ ε)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) (m : ℕ) :
    (∫⁻ t, (Icc (c - ε * a.toReal) (c + ε * a.toReal)).indicator
      (fun _ : ℝ => a ^ m) t) =
      ENNReal.ofReal (2 * ε) * a ^ (m + 1) := by
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  rw [show c + ε * a.toReal - (c - ε * a.toReal) = (2 * ε) * a.toReal by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal ha, pow_succ]
  ac_rfl

/-- At a scale where a real-valued function has pairwise slope at most
`ε` on a set, one simultaneous family of section covers has a measurable
diameter-cost majorant. Its Lebesgue integral is bounded by the cost of an
ambient one-dimension-higher Hausdorff cover, times `2ε`. No measurability
of the section sizes is required.

Math Workspace anchor: h-430484666b24fa51
-/
theorem exists_scalarFiberCover_majorant {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (K : Set X) {m : ℕ} (hm : 0 < m)
    {r B : ℝ≥0∞} (hr : 0 < r) (hrt : r ≠ ⊤) (hB : μH[((m + 1 : ℕ) : ℝ)] K < B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hSlope : ∀ x ∈ K, ∀ y ∈ K, edist x y ≤ r → dist (f x) (f y) ≤ ε * dist x y) :
    ∃ Q : ℝ → ℕ → Set X, ∃ M : ℝ → ℝ≥0∞, Measurable M ∧
      (∀ t, K ∩ f ⁻¹' {t} ⊆ ⋃ j, Q t j) ∧
      (∀ t j, ediam (Q t j) ≤ r) ∧
      (∀ t, (∑' j, ediam (Q t j) ^ (m : ℝ)) ≤ M t) ∧
      (∫⁻ t, M t) ≤ ENNReal.ofReal (2 * ε) * B := by
  classical
  obtain ⟨P, hPC, hPK, hPD, hPS⟩ := exists_diameter_cover_lt (Nat.succ_pos m) K hr hB
  let e (j : ℕ) := ediam (P j)
  let x (j : ℕ) : X := if h : (P j).Nonempty then h.some else Classical.choice ‹Nonempty X›
  let c (j : ℕ) := f (x j)
  let I (j : ℕ) : Set ℝ := Icc (c j - ε * (e j).toReal) (c j + ε * (e j).toReal)
  let Q (t : ℝ) (j : ℕ) := if t ∈ I j then P j else ∅
  let g (j : ℕ) : ℝ → ℝ≥0∞ := (I j).indicator (fun _ => e j ^ m)
  let M (t : ℝ) := ∑' j, g j t
  have hEt (j : ℕ) : e j ≠ ⊤ := ne_top_of_le_ne_top hrt (hPD j)
  have hG (j : ℕ) : Measurable (g j) := measurable_const.indicator measurableSet_Icc
  refine ⟨Q, M, Measurable.ennreal_tsum hG, ?_, ?_, ?_, ?_⟩
  · intro t y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hPC hy.1)
    have hne : (P j).Nonempty := ⟨y, hj⟩
    have hX : x j ∈ P j := by simpa only [x, dif_pos hne] using hne.some_mem
    have hEdist : edist y (x j) ≤ e j := edist_le_ediam_of_mem hj hX
    have hDist : dist y (x j) ≤ (e j).toReal := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        ENNReal.toReal_mono (hEt j) hEdist
    have hValue := (hSlope y hy.1 (x j) (hPK j hX) (hEdist.trans (hPD j))).trans
      (mul_le_mul_of_nonneg_left hDist hε)
    have hyValue : f y = t := hy.2
    rw [hyValue, Real.dist_eq, abs_le] at hValue
    have hI : t ∈ I j := ⟨by dsimp [c] at *; linarith [hValue.1],
      by dsimp [c] at *; linarith [hValue.2]⟩
    exact mem_iUnion.2 ⟨j, by simpa only [Q, if_pos hI] using hj⟩
  · intro t j
    by_cases h : t ∈ I j <;> simp [Q, h, hPD j]
  · intro t
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h : t ∈ I j
    · simp [Q, g, h, e, ENNReal.rpow_natCast]
    · simp [Q, g, h, ENNReal.rpow_natCast, hm.ne']
  · change (∫⁻ t, ∑' j, g j t) ≤ _
    rw [lintegral_tsum fun j => (hG j).aemeasurable]
    have hWeight (j : ℕ) :
        (∫⁻ t, g j t) = ENNReal.ofReal (2 * ε) * e j ^ (m + 1) :=
      centered_interval_lintegral (c j) ε hε (hEt j) m
    simp_rw [hWeight]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hPS.le _

end MathLibrary.GeometricMeasureTheory
