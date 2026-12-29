import MathLibrary.GeometricMeasureTheory.CurveVariation.ParametricVariation
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.ProjIcc

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem biUnion_adjacent_Icc {t : ℕ → ℝ} (ht : Monotone t) {n : ℕ} (hn : 0 < n) :
    (⋃ i ∈ Finset.range n, Icc (t i) (t (i + 1))) = Icc (t 0) (t n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Finset.mem_range]
    rw [biUnion_lt_succ]
    by_cases h : n = 0
    · simp [h]
    · have hprev := ih (Nat.pos_of_ne_zero h)
      simp only [Finset.mem_range] at hprev
      rw [hprev, Icc_union_Icc_eq_Icc (ht (Nat.zero_le n)) (ht n.le_succ)]

/-- For a continuous curve on a real closed interval, its image has Hausdorff
one-dimensional outer measure at most the curve's actual extended variation.

Math Workspace anchor: h-3b73b3e7358ef895
-/
theorem hausdorffOuterMeasure_image_Icc_le_eVariationOn {X : Type*} [EMetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (OuterMeasure.mkMetric id : OuterMeasure X) (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  change (OuterMeasure.mkMetric' ediam) (f '' Icc a b) ≤ eVariationOn f (Icc a b)
  simp only [OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  refine iSup_le fun r => iSup_le fun hr => ?_
  have hUniform := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hNear⟩ := EMetric.uniformContinuousOn_iff.mp hUniform r hr
  obtain ⟨e, he, heδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have heReal : 0 < (e : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp he)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (e : ℝ))
  have hnReal : 0 < (n : ℝ) := (div_nonneg (sub_nonneg.mpr hab) heReal.le).trans_lt hn
  have hnNat : 0 < n := by exact_mod_cast hnReal
  let step := (b - a) / (n : ℝ)
  have hStep₀ : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hnReal.le
  have hStep : step < (e : ℝ) := (div_lt_iff₀ hnReal).2
    (by simpa only [mul_comm] using (div_lt_iff₀ heReal).1 hn)
  let t (i : ℕ) := a + (i : ℝ) * step
  have ht : Monotone t := by
    intro i j hij
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hStep₀) a
  have ht₀ : t 0 = a := by simp [t]
  have htn : t n = b := by
    dsimp only [t, step]
    field_simp [hnReal.ne']
    ring
  let B (i : ℕ) := f '' Icc (t i) (t (i + 1))
  have hCover : f '' Icc a b = ⋃ i ∈ Finset.range n, B i := by
    have hUnion : (⋃ i ∈ Finset.range n, Icc (t i) (t (i + 1))) = Icc a b := by
      rw [biUnion_adjacent_Icc ht hnNat, ht₀, htn]
    rw [← hUnion]
    simp only [B, image_iUnion]
  have hdiam (i : ℕ) (hi : i ∈ Finset.range n) : ediam (B i) ≤ r := by
    have hseg : Icc (t i) (t (i + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (ht₀ ▸ ht (Nat.zero_le i)) (htn ▸ ht (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    have hwidth : t (i + 1) - t i = step := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    refine Metric.ediam_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : dist x y ≤ step := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [hx.1, hy.2, hwidth], by linarith only [hx.2, hy.1, hwidth]⟩
    have hclose : edist x y < δ := by
      rw [edist_dist]
      refine lt_of_le_of_lt ?_ heδ
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hxy.trans hStep.le)
    exact (hNear (hseg hx) (hseg hy) hclose).le
  have hvar (i : ℕ) : ediam (B i) ≤ eVariationOn f (Icc (t i) (t (i + 1))) := by
    refine Metric.ediam_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact eVariationOn.edist_le f hx hy
  let μ : OuterMeasure X := OuterMeasure.mkMetric'.pre ediam r
  calc
    μ (f '' Icc a b) = μ (⋃ i ∈ Finset.range n, B i) := congrArg μ hCover
    _ ≤ ∑ i ∈ Finset.range n, μ (B i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range n, ediam (B i) :=
      Finset.sum_le_sum fun i hi => OuterMeasure.mkMetric'.pre_le (hdiam i hi)
    _ ≤ ∑ i ∈ Finset.range n, eVariationOn f (Icc (t i) (t (i + 1))) :=
      Finset.sum_le_sum fun i _ => hvar i
    _ = eVariationOn f (Icc a b) := by rw [eVariationOn.sum' f ht, ht₀, htn]

/-- The same bound for a curve whose domain is the closed interval itself.

Math Workspace anchor: h-3b73b3e7358ef895
-/
theorem hausdorffOuterMeasure_range_le_eVariationOn_Icc {X : Type*} [EMetricSpace X]
    {a b : ℝ} (hab : a ≤ b) {γ : Icc a b → X} (hγ : Continuous γ) :
    (OuterMeasure.mkMetric id : OuterMeasure X) (range γ) ≤ eVariationOn γ univ := by
  let q := projIcc a b hab
  have hq : q '' Icc a b = univ := by
    refine eq_univ_of_forall fun x => ?_
    exact ⟨x.1, x.2, projIcc_of_mem hab x.2⟩
  have himage : (γ ∘ q) '' Icc a b = range γ := by
    calc
      _ = γ '' (q '' Icc a b) := (image_image γ q _).symm
      _ = _ := by rw [hq, image_univ]
  have h := hausdorffOuterMeasure_image_Icc_le_eVariationOn (γ ∘ q) hab
    (hγ.comp (show Continuous q from continuous_projIcc)).continuousOn
  have hmono : MonotoneOn q (Icc a b) := (monotone_projIcc hab).monotoneOn _
  rw [himage, eVariationOn.comp_eq_of_monotoneOn γ q hmono, hq] at h
  exact h

end MathLibrary.GeometricMeasureTheory
