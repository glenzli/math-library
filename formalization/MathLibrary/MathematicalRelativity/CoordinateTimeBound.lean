import MathLibrary.MathematicalRelativity.ProperTime
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Order.DenselyOrdered

/-! # Coordinate time bounds proper time, with a spatial constancy criterion -/

namespace MathLibrary.MathematicalRelativity

open Set MeasureTheory
open scoped BigOperators Interval

noncomputable section

private theorem density_le_time {v : MinkowskiPlane} (hv : |v.2| ≤ v.1) :
    properTimeDensity v ≤ v.1 ∧ (properTimeDensity v = v.1 ↔ v.2 = 0) := by
  have ht : 0 ≤ v.1 := (abs_nonneg _).trans hv
  have hq : 0 ≤ quadraticForm v := by
    rw [quadraticForm_apply, sub_nonneg, sq_le_sq, abs_of_nonneg ht]
    exact hv
  refine ⟨Real.sqrt_le_iff.2 ⟨ht, ?_⟩, ?_⟩
  · rw [quadraticForm_apply]
    exact sub_le_self _ (sq_nonneg _)
  constructor
  · intro h
    have he := congrArg (fun x : ℝ => x ^ 2) h
    change Real.sqrt (quadraticForm v) ^ 2 = v.1 ^ 2 at he
    rw [Real.sq_sqrt hq, quadraticForm_apply] at he
    exact sq_eq_zero_iff.1 (by linarith)
  · intro h
    rw [properTimeDensity, quadraticForm_apply, h]
    simp [Real.sqrt_sq ht]

private theorem continuousOn_tangent {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
  hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl

private theorem piece_weak_future {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hv : ∀ s ∈ Ioo a b, IsFutureTimelike (derivWithin γ (Icc a b) s)) :
    ∀ s ∈ Icc a b, |(derivWithin γ (Icc a b) s).2| ≤ (derivWithin γ (Icc a b) s).1 := by
  let g (s : ℝ) := (derivWithin γ (Icc a b) s).1 - |(derivWithin γ (Icc a b) s).2|
  have hd := continuousOn_tangent hab hγ
  have hg : ContinuousOn g (Icc a b) := hd.fst.sub hd.snd.abs
  have hclosed : IsClosed (Icc a b ∩ g ⁻¹' Ici 0) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsubset : Ioo a b ⊆ Icc a b ∩ g ⁻¹' Ici 0 := fun s hs =>
    ⟨Ioo_subset_Icc_self hs, sub_nonneg.mpr (show |(derivWithin γ (Icc a b) s).2| <
      (derivWithin γ (Icc a b) s).1 from hv s hs).le⟩
  have hclosure := closure_minimal hsubset hclosed
  rw [closure_Ioo hab.ne] at hclosure
  exact fun s hs => sub_nonneg.mp (hclosure hs).2

private def timeGap (γ : ℝ → MinkowskiPlane) (a b s : ℝ) : ℝ :=
  (derivWithin γ (Icc a b) s).1 - properTimeDensity (derivWithin γ (Icc a b) s)

private theorem continuousOn_pieceDensity {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    ContinuousOn (fun s => properTimeDensity (derivWithin γ (Icc a b) s)) (Icc a b) := by
  have hd := continuousOn_tangent hab hγ
  simp only [properTimeDensity, quadraticForm_apply]
  exact ((hd.fst.pow 2).sub (hd.snd.pow 2)).sqrt

private theorem integral_timeGap {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    (∫ s in a..b, timeGap γ a b s) = (γ b).1 - (γ a).1 - properTimeOnPiece γ a b := by
  have hd := continuousOn_tangent hab hγ
  have hdi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le hd
  have hti := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le hd.fst
  have hpi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le (continuousOn_pieceDensity hab hγ)
  have htime : (∫ s in a..b, (derivWithin γ (Icc a b) s).1) = (γ b).1 - (γ a).1 := by
    calc
      _ = (∫ s in a..b, derivWithin γ (Icc a b) s).1 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hdi
      _ = _ := by rw [intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hγ hab.le]; rfl
  unfold timeGap
  rw [intervalIntegral.integral_sub hti hpi, htime]
  rfl

private theorem space_derivWithin {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    derivWithin (fun t => (γ t).2) (Icc a b) s = (derivWithin γ (Icc a b) s).2 := by
  have h := (hγ.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h).derivWithin
    (uniqueDiffOn_Icc hab s hs)

private theorem piece_timeGap_nonneg_and_eq_zero {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hv : ∀ s ∈ Ioo a b, IsFutureTimelike (derivWithin γ (Icc a b) s)) :
    0 ≤ (∫ s in a..b, timeGap γ a b s) ∧
    ((∫ s in a..b, timeGap γ a b s) = 0 ↔ ∀ s ∈ Icc a b, (γ s).2 = (γ a).2) := by
  have hw := piece_weak_future hab hγ hv
  have hC : ContinuousOn (timeGap γ a b) (Icc a b) :=
    (continuousOn_tangent hab hγ).fst.sub (continuousOn_pieceDensity hab hγ)
  have hnonneg : ∀ s ∈ Icc a b, 0 ≤ timeGap γ a b s :=
    fun s hs => sub_nonneg.mpr (density_le_time (hw s hs)).1
  refine ⟨intervalIntegral.integral_nonneg hab.le hnonneg, ?_⟩
  constructor
  · intro he
    have hzero (s : ℝ) (hs : s ∈ Icc a b) : timeGap γ a b s = 0 := by
      by_contra hn
      have hpos := lt_of_le_of_ne (hnonneg s hs) (Ne.symm hn)
      have hInt := intervalIntegral.integral_pos hab hC
        (fun x hx => hnonneg x (Ioc_subset_Icc_self hx)) ⟨s, hs, hpos⟩
      rw [he] at hInt
      exact (lt_irrefl _) hInt
    apply constant_of_derivWithin_zero (hγ.snd.differentiableOn one_ne_zero)
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    rw [space_derivWithin hab hγ hs']
    exact (density_le_time (hw s hs')).2.1 (sub_eq_zero.mp (hzero s hs')).symm
  · intro hconst
    have hz (s : ℝ) (hs : s ∈ Icc a b) : (derivWithin γ (Icc a b) s).2 = 0 := by
      rw [← space_derivWithin hab hγ hs, derivWithin_congr hconst (hconst s hs)]
      change derivWithin (Function.const ℝ (γ a).2) (Icc a b) s = 0
      rw [derivWithin_const]
      rfl
    calc
      _ = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hab.le] at hs
        exact sub_eq_zero.mpr ((density_le_time (hw s hs)).2.2 (hz s hs)).symm
      _ = _ := by simp

private theorem partition_point_le {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (p : TimelikePartition γ a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.size) :
    p.point i ≤ p.point j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (Nat.le_of_succ_le hj)).trans (p.ordered k hj).le

/-- Proper time is at most elapsed coordinate time. Equality holds precisely when
the spatial coordinate is constant on the complete parameter interval.
Math Workspace anchor: h-d7975e971a28b052 -/
theorem properTime_le_coordinateTime {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) :
    properTime γ a b ≤ (γ b).1 - (γ a).1 ∧
    (properTime γ a b = (γ b).1 - (γ a).1 ↔ ∀ s ∈ Icc a b, (γ s).2 = (γ a).2) := by
  obtain ⟨_, _, ⟨p⟩⟩ := hγ
  let gap (i : ℕ) := ∫ s in p.point i..p.point (i + 1), timeGap γ (p.point i) (p.point (i + 1)) s
  have hpiece (i : ℕ) (hi : i < p.size) :
      0 ≤ gap i ∧ (gap i = 0 ↔
        ∀ s ∈ Icc (p.point i) (p.point (i + 1)), (γ s).2 = (γ (p.point i)).2) :=
    piece_timeGap_nonneg_and_eq_zero (p.ordered i hi) (p.smooth i hi) (p.future i hi)
  have hsum : ∑ i ∈ Finset.range p.size, gap i =
      (γ b).1 - (γ a).1 - properTime γ a b := by
    calc
      _ = ∑ i ∈ Finset.range p.size,
          ((γ (p.point (i + 1))).1 - (γ (p.point i)).1 -
            properTimeOnPiece γ (p.point i) (p.point (i + 1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact integral_timeGap (p.ordered i (Finset.mem_range.mp hi)) (p.smooth i (Finset.mem_range.mp hi))
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (γ (p.point i)).1),
          ← properTime_eq_partition_sum p, p.first, p.last]
  have hnonneg : ∀ i ∈ Finset.range p.size, 0 ≤ gap i :=
    fun i hi => (hpiece i (Finset.mem_range.mp hi)).1
  refine ⟨sub_nonneg.mp (hsum ▸ Finset.sum_nonneg hnonneg), ?_⟩
  constructor
  · intro he
    have hz : ∑ i ∈ Finset.range p.size, gap i = 0 := by rw [hsum, he, sub_self]
    have hconst (i : ℕ) (hi : i < p.size) :
        ∀ s ∈ Icc (p.point i) (p.point (i + 1)), (γ s).2 = (γ (p.point i)).2 :=
      (hpiece i hi).2.1 ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hz i (Finset.mem_range.2 hi))
    have hall (j : ℕ) (hj : j ≤ p.size) :
        ∀ s ∈ Icc a (p.point j), (γ s).2 = (γ a).2 := by
      induction j with
      | zero =>
        intro s hs
        rw [p.first] at hs
        rw [le_antisymm hs.2 hs.1]
      | succ i ih =>
        intro s hs
        have hi : i < p.size := hj
        by_cases hle : s ≤ p.point i
        · exact ih hi.le s ⟨hs.1, hle⟩
        · have ha : a ≤ p.point i := by
            simpa only [p.first] using partition_point_le p (Nat.zero_le i) hi.le
          exact (hconst i hi s ⟨(le_of_not_ge hle), hs.2⟩).trans
            (ih hi.le (p.point i) ⟨ha, le_rfl⟩)
    intro s hs
    exact hall p.size le_rfl s (by rwa [p.last])
  · intro hconst
    have hzero : ∀ i ∈ Finset.range p.size, gap i = 0 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hlo : a ≤ p.point i := by
        simpa only [p.first] using partition_point_le p (Nat.zero_le i) hi'.le
      have hup : p.point (i + 1) ≤ b := by
        simpa only [p.last] using partition_point_le p hi' le_rfl
      apply (hpiece i hi').2.2
      intro s hs
      exact (hconst s ⟨hlo.trans hs.1, hs.2.trans hup⟩).trans
        (hconst (p.point i) ⟨hlo, (p.ordered i hi').le.trans hup⟩).symm
    have hz : ∑ i ∈ Finset.range p.size, gap i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).2 hzero
    exact (sub_eq_zero.mp (hsum.symm.trans hz)).symm

end

end MathLibrary.MathematicalRelativity
