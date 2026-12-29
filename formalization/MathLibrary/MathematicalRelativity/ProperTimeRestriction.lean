import MathLibrary.MathematicalRelativity.ProperTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered

/-! # Restriction of finite timelike partitions and strict increase of null coordinates -/

namespace MathLibrary.MathematicalRelativity

open Set MeasureTheory
open scoped BigOperators Interval Topology

noncomputable section

private theorem subpiece_conditions {γ : ℝ → MinkowskiPlane} {a b c d : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hv : ∀ s ∈ Ioo a b, IsFutureTimelike (derivWithin γ (Icc a b) s))
    (hlo : a ≤ c) (hhi : d ≤ b) :
    ContDiffOn ℝ 1 γ (Icc c d) ∧
    ∀ s ∈ Ioo c d, IsFutureTimelike (derivWithin γ (Icc c d) s) := by
  refine ⟨hγ.mono (Icc_subset_Icc hlo hhi), ?_⟩
  intro s hs
  have hs' : s ∈ Ioo a b := ⟨hlo.trans_lt hs.1, hs.2.trans_le hhi⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hs'.1 hs'.2)]
  exact hv s hs'

private theorem segment_ending_at {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (p : TimelikePartition γ a b) (hs : s ∈ Ioo a b) :
    ∃ i < p.size, p.point i < s ∧ s ≤ p.point (i + 1) := by
  classical
  have hex : ∃ j, j ≤ p.size ∧ s ≤ p.point j :=
    ⟨p.size, le_rfl, by rw [p.last]; exact hs.2.le⟩
  let j := Nat.find hex
  have hj : j ≤ p.size ∧ s ≤ p.point j := Nat.find_spec hex
  have hzero : j ≠ 0 := by
    intro he
    have hlast := hj.2
    rw [he, p.first] at hlast
    exact (not_le_of_gt hs.1) hlast
  obtain ⟨i, he⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  rw [he] at hj
  refine ⟨i, hj.1, lt_of_not_ge ?_, hj.2⟩
  intro hle
  have hm : j ≤ i := Nat.find_min' hex ⟨by omega, hle⟩
  omega

private theorem segment_starting_at {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (p : TimelikePartition γ a b) (hs : s ∈ Ioo a b) :
    ∃ i < p.size, p.point i ≤ s ∧ s < p.point (i + 1) := by
  classical
  have hex : ∃ j, j ≤ p.size ∧ s < p.point j :=
    ⟨p.size, le_rfl, by rw [p.last]; exact hs.2⟩
  let j := Nat.find hex
  have hj : j ≤ p.size ∧ s < p.point j := Nat.find_spec hex
  have hzero : j ≠ 0 := by
    intro he
    have hlast := hj.2
    rw [he, p.first] at hlast
    exact (not_lt_of_ge hs.1.le) hlast
  obtain ⟨i, he⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  rw [he] at hj
  refine ⟨i, hj.1, le_of_not_gt ?_, hj.2⟩
  intro hlt
  have hm : j ≤ i := Nat.find_min' hex ⟨by omega, hlt⟩
  omega

private theorem prefix_partition {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (p : TimelikePartition γ a b) (hs : s ∈ Ioo a b) :
    Nonempty (TimelikePartition γ a s) := by
  obtain ⟨i, hi, hlo, hhi⟩ := segment_ending_at p hs
  let q (k : ℕ) := if k ≤ i then p.point k else s
  have hdata (k : ℕ) (hk : k < i + 1) :
      ContDiffOn ℝ 1 γ (Icc (q k) (q (k + 1))) ∧
        ∀ t ∈ Ioo (q k) (q (k + 1)),
          IsFutureTimelike (derivWithin γ (Icc (q k) (q (k + 1))) t) := by
    have hk' : k ≤ i := Nat.lt_succ_iff.mp hk
    apply subpiece_conditions (p.smooth k (hk'.trans_lt hi)) (p.future k (hk'.trans_lt hi))
    · simp [q, hk']
    · by_cases h : k + 1 ≤ i
      · simp [q, h]
      · have he : k = i := by omega
        subst k
        simpa [q] using hhi
  refine ⟨{
    size := i + 1
    point := q
    first := by simp [q, p.first]
    last := by simp [q]
    ordered := ?_
    smooth := fun k hk => (hdata k hk).1
    future := fun k hk => (hdata k hk).2
  }⟩
  intro k hk
  by_cases h : k < i
  · simpa [q, h.le, Nat.succ_le_of_lt h] using p.ordered k (h.trans hi)
  · have he : k = i := by omega
    subst k
    simpa [q] using hlo

private theorem suffix_partition {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (p : TimelikePartition γ a b) (hs : s ∈ Ioo a b) :
    Nonempty (TimelikePartition γ s b) := by
  obtain ⟨i, hi, hlo, hhi⟩ := segment_starting_at p hs
  let q (k : ℕ) := if k = 0 then s else p.point (i + k)
  have hdata (k : ℕ) (hk : k < p.size - i) :
      ContDiffOn ℝ 1 γ (Icc (q k) (q (k + 1))) ∧
        ∀ t ∈ Ioo (q k) (q (k + 1)),
          IsFutureTimelike (derivWithin γ (Icc (q k) (q (k + 1))) t) := by
    have hk' : i + k < p.size := by omega
    apply subpiece_conditions (p.smooth (i + k) hk') (p.future (i + k) hk')
    · by_cases he : k = 0
      · subst k
        simpa [q] using hlo
      · simp [q, he]
    · simp [q, Nat.add_assoc]
  refine ⟨{
    size := p.size - i
    point := q
    first := rfl
    last := ?_
    ordered := ?_
    smooth := fun k hk => (hdata k hk).1
    future := fun k hk => (hdata k hk).2
  }⟩
  · have hn : p.size - i ≠ 0 := by omega
    have he : i + (p.size - i) = p.size := by omega
    simpa [q, hn, he] using p.last
  · intro k hk
    by_cases he : k = 0
    · subst k
      simpa [q] using hhi
    · have hk' : i + k < p.size := by omega
      simpa [q, he, Nat.add_assoc] using p.ordered (i + k) hk'

/-- Splitting at any interior parameter gives two admissible curves and adds their proper times.
Math Workspace anchor: h-f2f8b44535258879 -/
theorem properTime_split {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (hs : s ∈ Ioo a b) :
    IsPiecewiseFutureTimelike γ a s ∧ IsPiecewiseFutureTimelike γ s b ∧
    properTime γ a b = properTime γ a s + properTime γ s b := by
  obtain ⟨_, hc, ⟨p⟩⟩ := hγ
  obtain ⟨lp⟩ := prefix_partition p hs
  obtain ⟨rp⟩ := suffix_partition p hs
  refine ⟨⟨hs.1, hc.mono (Icc_subset_Icc le_rfl hs.2.le), ⟨lp⟩⟩,
    ⟨hs.2, hc.mono (Icc_subset_Icc hs.1.le le_rfl), ⟨rp⟩⟩, ?_⟩
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_properTimeDensity lp) (intervalIntegrable_properTimeDensity rp)).symm

/-- Any nontrivial subinterval has an admissible restricted curve.
Math Workspace anchor: h-f2f8b44535258879 -/
theorem IsPiecewiseFutureTimelike.restrict {γ : ℝ → MinkowskiPlane} {a b s t : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
    IsPiecewiseFutureTimelike γ s t := by
  have htail : IsPiecewiseFutureTimelike γ s b := by
    rcases hs.eq_or_lt with he | hlt
    · simpa only [← he] using hγ
    · exact (properTime_split hγ ⟨hlt, hst.trans_le ht⟩).2.1
  rcases ht.eq_or_lt with he | hlt
  · simpa only [he] using htail
  · exact (properTime_split htail ⟨hst, hlt⟩).1

private theorem linear_coordinate_strictMono {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (L : MinkowskiPlane →L[ℝ] ℝ)
    (hpos : ∀ v, IsFutureTimelike v → 0 < L v) :
    StrictMonoOn (fun s => L (γ s)) (Icc a b) := by
  intro s hs t ht hst
  obtain ⟨_, _, ⟨p⟩⟩ := hγ.restrict hs.1 hst ht.2
  have hsize : p.size ≠ 0 := by
    intro he
    have h := p.last
    rw [he, p.first] at h
    exact hst.ne h
  have hstep (i : ℕ) (hi : i < p.size) : L (γ (p.point i)) < L (γ (p.point (i + 1))) := by
    have hlt := p.ordered i hi
    have hm : StrictMonoOn (fun x => L (γ x)) (Icc (p.point i) (p.point (i + 1))) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (L.continuous.comp_continuousOn (p.smooth i hi).continuousOn)
      intro x hx
      rw [interior_Icc] at hx
      have hn := Icc_mem_nhds hx.1 hx.2
      have hd := DifferentiableWithinAt.differentiableAt
        ((p.smooth i hi).differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)) hn
      have hderiv : HasDerivAt (fun r => L (γ r))
          (L (derivWithin γ (Icc (p.point i) (p.point (i + 1))) x)) x := by
        rw [derivWithin_of_mem_nhds hn]
        exact L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
      change 0 < deriv (fun r => L (γ r)) x
      rw [hderiv.deriv]
      exact hpos _ (p.future i hi x hx)
    exact hm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have hsum : 0 < ∑ i ∈ Finset.range p.size, (L (γ (p.point (i + 1))) - L (γ (p.point i))) :=
    Finset.sum_pos (fun i hi => sub_pos.2 (hstep i (Finset.mem_range.mp hi)))
      (Finset.nonempty_range_iff.2 hsize)
  rw [Finset.sum_range_sub (fun i => L (γ (p.point i))), p.first, p.last, sub_pos] at hsum
  exact hsum

/-- Every strictly ordered parameter pair gives a future timelike endpoint displacement.
Math Workspace anchor: h-f0c959413ef7485d -/
theorem futureTimelike_displacement {γ : ℝ → MinkowskiPlane} {a b s t : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s < t) : IsFutureTimelike (γ t - γ s) := by
  let first := ContinuousLinearMap.fst ℝ ℝ ℝ
  let second := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hplus := linear_coordinate_strictMono hγ (first + second) (fun v hv =>
    show 0 < v.1 + v.2 from by linarith [(abs_lt.mp hv).1]) hs ht hst
  have hminus := linear_coordinate_strictMono hγ (first - second) (fun v hv =>
    show 0 < v.1 - v.2 from by linarith [(abs_lt.mp hv).2]) hs ht hst
  change (γ s).1 + (γ s).2 < (γ t).1 + (γ t).2 at hplus
  change (γ s).1 - (γ s).2 < (γ t).1 - (γ t).2 at hminus
  change |(γ t).2 - (γ s).2| < (γ t).1 - (γ s).1
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Coordinate time is strictly increasing on the entire parameter interval.
Math Workspace anchor: h-f0c959413ef7485d -/
theorem coordinateTime_strictMonoOn {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) : StrictMonoOn (fun s => (γ s).1) (Icc a b) := by
  intro s hs t ht hst
  have h := futureTimelike_displacement hγ hs ht hst
  exact sub_pos.1 ((abs_nonneg _).trans_lt h)

end

end MathLibrary.MathematicalRelativity
