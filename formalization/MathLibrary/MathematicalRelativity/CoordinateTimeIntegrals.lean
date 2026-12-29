import MathLibrary.MathematicalRelativity.ProperTimeRestriction
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Set.Image
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-! # The spatial graph and integral formulas in coordinate time -/

namespace MathLibrary.MathematicalRelativity

open MeasureTheory Set
open scoped BigOperators Interval Topology

noncomputable section

private theorem continuous_inverse_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc (f a) (f b)) ∧
      MapsTo σ (Icc (f a) (f b)) (Icc a b) ∧
      LeftInvOn σ f (Icc a b) ∧ RightInvOn σ f (Icc (f a) (f b)) := by
  classical
  have hb : BijOn f (Icc a b) (Icc (f a) (f b)) :=
    ⟨hm.monotoneOn.mapsTo_Icc, hm.injOn, intermediate_value_Icc hab hc⟩
  let e := hb.equiv f
  have hce : Continuous e := by
    change Continuous (fun s : Icc a b => (⟨f s, hb.mapsTo s.2⟩ : Icc (f a) (f b)))
    exact (continuousOn_iff_continuous_restrict.mp hc).subtype_mk _
  haveI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let σ : ℝ → ℝ := fun θ =>
    if hθ : θ ∈ Icc (f a) (f b) then (e.symm ⟨θ, hθ⟩).1 else a
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    have hσ : (Icc (f a) (f b)).restrict σ =
        fun θ : Icc (f a) (f b) => (e.symm θ).1 := by
      funext θ
      simp only [Set.restrict, σ, dif_pos θ.2]
    rw [hσ]
    exact continuous_subtype_val.comp hce.homeoOfEquivCompactToT2.symm.continuous
  · intro θ hθ
    simpa only [σ, dif_pos hθ] using (e.symm ⟨θ, hθ⟩).2
  · intro s hs
    have hs' := hb.mapsTo hs
    change σ (f s) = s
    simp only [σ, dif_pos hs']
    exact congrArg Subtype.val (e.symm_apply_apply ⟨s, hs⟩)
  · intro θ hθ
    simp only [σ, dif_pos hθ]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨θ, hθ⟩)

private theorem partition_points_mono {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (p : TimelikePartition γ a b) : StrictMonoOn p.point (Iic p.size) := by
  apply strictMonoOn_Iic_of_lt_succ
  exact p.ordered

private theorem partition_point_mem {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (p : TimelikePartition γ a b) {i : ℕ} (hi : i ≤ p.size) : p.point i ∈ Icc a b := by
  have hm := (partition_points_mono p).monotoneOn
  refine ⟨?_, ?_⟩
  · have h : p.point 0 ≤ p.point i := hm (Nat.zero_le p.size) hi (Nat.zero_le i)
    simpa only [p.first] using h
  · have h : p.point i ≤ p.point p.size := hm hi (mem_Iic.mpr (le_refl p.size)) hi
    simpa only [p.last] using h

private theorem coordinate_substitution_piece {f f' g z : ℝ → ℝ} {l u : ℝ} (hlu : l < u)
    (hf : ContinuousOn f (Icc l u)) (hz : ContinuousOn z (Icc l u))
    (hd : ∀ s ∈ Ioo l u, HasDerivAt f (f' s) s ∧ 0 ≤ f' s)
    (he : EqOn (fun s => g (f s) * f' s) z (Ioo l u)) :
    IntervalIntegrable g volume (f l) (f u) ∧
      (∫ θ in (f l)..(f u), g θ) = ∫ s in l..u, z s := by
  have hf' : ContinuousOn f (uIcc l u) := by
    rwa [uIcc_of_le hlu.le]
  have hd' : ∀ s ∈ Ioo (min l u) (max l u), HasDerivAt f (f' s) s ∧ 0 ≤ f' s := by
    rwa [min_eq_left hlu.le, max_eq_right hlu.le]
  have hae : (fun s => g (f s) * f' s) =ᵐ[volume.restrict (uIoc l u)] z := by
    rw [uIoc_of_le hlu.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact he hs
  have hInt : IntervalIntegrable (fun s => g (f s) * f' s) volume l u :=
    (hz.intervalIntegrable_of_Icc hlu.le).congr_ae hae.symm
  refine ⟨(intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf'
    (fun s hs => (hd' s hs).1) (fun s hs => (hd' s hs).2)).mp hInt, ?_⟩
  calc
    (∫ θ in (f l)..(f u), g θ) = ∫ s in l..u, g (f s) * f' s :=
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hf'
        (fun s hs => (hd' s hs).1) (fun s hs => (hd' s hs).2)).symm
    _ = _ := intervalIntegral.integral_congr_ae_restrict hae

private theorem time_deriv_factor {dt dx : ℝ} (ht : 0 < dt) :
    Real.sqrt (1 - (dx / dt) ^ 2) * dt = Real.sqrt (dt ^ 2 - dx ^ 2) := by
  have hfactor : dt ^ 2 - dx ^ 2 = dt ^ 2 * (1 - (dx / dt) ^ 2) := by
    field_simp [ht.ne']
  rw [hfactor, Real.sqrt_mul (sq_nonneg dt), Real.sqrt_sq ht.le, mul_comm]

/-- A piecewise future-timelike curve is a continuous spatial graph in coordinate time.
On every open piece its coordinate velocity is the quotient of the original derivatives.
Assigning zero to the velocity at partition nodes gives both coordinate-time integral formulas.
Math Workspace anchor: h-2aaca55366633853 -/
theorem coordinateTime_integrals {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (p : TimelikePartition γ a b) :
    let t := fun s => (γ s).1
    ∃ σ X v : ℝ → ℝ,
      (ContinuousOn σ (Icc (t a) (t b)) ∧ MapsTo σ (Icc (t a) (t b)) (Icc a b) ∧
        LeftInvOn σ t (Icc a b) ∧ RightInvOn σ t (Icc (t a) (t b))) ∧
      ContinuousOn X (Icc (t a) (t b)) ∧
      (∀ s ∈ Icc a b, γ s = (t s, X (t s))) ∧
      (∀ i < p.size, ∀ s ∈ Ioo (p.point i) (p.point (i + 1)),
        HasDerivAt X (v (t s)) (t s) ∧
        v (t s) = (deriv γ s).2 / (deriv γ s).1 ∧ |v (t s)| < 1) ∧
      (∀ i < p.size, ContinuousOn v (Ioo (t (p.point i)) (t (p.point (i + 1))))) ∧
      (∀ i ≤ p.size, v (t (p.point i)) = 0) ∧
      IntervalIntegrable (fun θ => Real.sqrt (1 - (v θ) ^ 2)) volume (t a) (t b) ∧
      IntervalIntegrable v volume (t a) (t b) ∧
      properTime γ a b = (∫ θ in (t a)..(t b), Real.sqrt (1 - (v θ) ^ 2)) ∧
      (γ b).2 - (γ a).2 = ∫ θ in (t a)..(t b), v θ := by
  classical
  intro t
  let x := fun s => (γ s).2
  have htC : ContinuousOn t (Icc a b) := continuous_fst.comp_continuousOn hγ.2.1
  have hxC : ContinuousOn x (Icc a b) := continuous_snd.comp_continuousOn hγ.2.1
  have hmono : StrictMonoOn t (Icc a b) := coordinateTime_strictMonoOn hγ
  obtain ⟨σ, hσC, hσmaps, hσleft, hσright⟩ := continuous_inverse_Icc hγ.1.le htC hmono
  let X := fun θ => x (σ θ)
  let nodes := (fun i => t (p.point i)) '' Iic p.size
  let v := fun θ => if θ ∈ nodes then 0 else deriv X θ
  have hinc (i : ℕ) (hi : i < p.size) :
      Icc (p.point i) (p.point (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (partition_point_mem p hi.le).1 (partition_point_mem p (by omega)).2
  have hadm (i : ℕ) (hi : i < p.size) {s : ℝ} (hs : s ∈ Ioo (p.point i) (p.point (i + 1))) :
      HasDerivAt γ (derivWithin γ (Icc (p.point i) (p.point (i + 1))) s) s ∧
      IsFutureTimelike (derivWithin γ (Icc (p.point i) (p.point (i + 1))) s) := by
    have hdiff := (p.smooth i hi).differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)
    exact ⟨hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2), p.future i hi s hs⟩
  have hvelocity (i : ℕ) (hi : i < p.size) (s : ℝ)
      (hs : s ∈ Ioo (p.point i) (p.point (i + 1))) :
      HasDerivAt X (v (t s)) (t s) ∧
      v (t s) = (deriv γ s).2 / (deriv γ s).1 ∧ |v (t s)| < 1 := by
    have hsAB := hinc i hi (Ioo_subset_Icc_self hs)
    have hpL := partition_point_mem p hi.le
    have hpU : p.point (i + 1) ∈ Icc a b := partition_point_mem p (by omega)
    have hslt : a < s := hpL.1.trans_lt hs.1
    have hstb : s < b := hs.2.trans_le hpU.2
    have hθ := hmono.mapsTo_Ioo (show s ∈ Ioo a b from ⟨hslt, hstb⟩)
    let w := derivWithin γ (Icc (p.point i) (p.point (i + 1))) s
    obtain ⟨hw, hwpos⟩ := hadm i hi hs
    change HasDerivAt γ w s at hw
    change |w.2| < w.1 at hwpos
    have hwt : 0 < w.1 := (abs_nonneg _).trans_lt hwpos
    have ht' : HasDerivAt t w.1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw
    have hx' : HasDerivAt x w.2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw
    have hσat : ContinuousAt σ (t s) :=
      (hσC (t s) (Ioo_subset_Icc_self hθ)).continuousAt (Icc_mem_nhds hθ.1 hθ.2)
    have htσ : HasDerivAt t w.1 (σ (t s)) := by rwa [hσleft hsAB]
    have hσ' : HasDerivAt σ w.1⁻¹ (t s) := by
      apply HasDerivAt.of_local_left_inverse hσat htσ hwt.ne'
      filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with θ hθ'
      exact hσright hθ'
    have hX' : HasDerivAt X (w.2 / w.1) (t s) := by
      have hx'': HasDerivAt x w.2 (σ (t s)) := by rwa [hσleft hsAB]
      simpa only [X, div_eq_mul_inv, Function.comp_def] using hx''.comp (t s) hσ'
    have hnot : t s ∉ nodes := by
      rintro ⟨j, hj, he⟩
      have hjs : p.point j = s := hmono.injOn (partition_point_mem p hj) hsAB he
      have hm := (partition_points_mono p).monotoneOn
      by_cases hji : j ≤ i
      · exact (not_le_of_gt hs.1) (hjs ▸ hm hj hi.le hji)
      · have hij : i + 1 ≤ j := by omega
        exact (not_le_of_gt hs.2) (hjs ▸ hm (show i + 1 ∈ Iic p.size by exact hij.trans hj) hj hij)
    have hv : v (t s) = w.2 / w.1 := by
      simp only [v, if_neg hnot, hX'.deriv]
    refine ⟨by rwa [hv], ?_, ?_⟩
    · rw [hv, hw.deriv]
    · rw [hv, abs_div, abs_of_pos hwt, div_lt_iff₀ hwt, one_mul]
      exact hwpos
  have hvContinuous (i : ℕ) (hi : i < p.size) :
      ContinuousOn v (Ioo (t (p.point i)) (t (p.point (i + 1)))) := by
    let l := p.point i
    let u := p.point (i + 1)
    have hleft : l ∈ Icc a b := partition_point_mem p hi.le
    have hright : u ∈ Icc a b := partition_point_mem p (Nat.succ_le_of_lt hi)
    have hInterval : Ioo (t l) (t u) ⊆ Icc (t a) (t b) := by
      have hleft' := hmono.monotoneOn (left_mem_Icc.mpr hγ.1.le) hleft hleft.1
      have hright' := hmono.monotoneOn hright (right_mem_Icc.mpr hγ.1.le) hright.2
      exact Ioo_subset_Icc_self.trans (Icc_subset_Icc hleft' hright')
    have hσpiece : MapsTo σ (Ioo (t l) (t u)) (Ioo l u) := by
      intro θ hθ
      have hs := hσmaps (hInterval hθ)
      have hclock := hσright (hInterval hθ)
      refine ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩
      · intro hle
        have h := hmono.monotoneOn hs hleft hle
        rw [hclock] at h
        exact (not_le_of_gt hθ.1) h
      · intro hle
        have h := hmono.monotoneOn hright hs hle
        rw [hclock] at h
        exact (not_le_of_gt hθ.2) h
    let w := fun s => derivWithin γ (Icc l u) s
    have hw : ContinuousOn w (Ioo l u) :=
      ((p.smooth i hi).continuousOn_derivWithin (uniqueDiffOn_Icc (p.ordered i hi))
        le_rfl).mono Ioo_subset_Icc_self
    have hquot : ContinuousOn (fun s => (w s).2 / (w s).1) (Ioo l u) :=
      (continuous_snd.comp_continuousOn hw).div (continuous_fst.comp_continuousOn hw)
        (fun s hs => ((abs_nonneg _).trans_lt (p.future i hi s hs)).ne')
    apply (hquot.comp (hσC.mono hInterval) hσpiece).congr
    intro θ hθ
    have h := (hvelocity i hi (σ θ) (hσpiece hθ)).2.1
    rw [hσright (hInterval hθ), (hadm i hi (hσpiece hθ)).1.deriv] at h
    exact h
  let f := fun θ => Real.sqrt (1 - (v θ) ^ 2)
  have hstep (i : ℕ) (hi : i < p.size) :
      IntervalIntegrable f volume (t (p.point i)) (t (p.point (i + 1))) ∧
      IntervalIntegrable v volume (t (p.point i)) (t (p.point (i + 1))) ∧
      properTimeOnPiece γ (p.point i) (p.point (i + 1)) =
        (∫ θ in (t (p.point i))..(t (p.point (i + 1))), f θ) ∧
      x (p.point (i + 1)) - x (p.point i) =
        ∫ θ in (t (p.point i))..(t (p.point (i + 1))), v θ := by
    let l := p.point i
    let u := p.point (i + 1)
    have hlu : l < u := p.ordered i hi
    let w := fun s => derivWithin γ (Icc l u) s
    let dt := fun s => (w s).1
    let dx := fun s => (w s).2
    have hCw : ContinuousOn w (Icc l u) :=
      (p.smooth i hi).continuousOn_derivWithin (uniqueDiffOn_Icc hlu) le_rfl
    have hCdx : ContinuousOn dx (Icc l u) := continuous_snd.comp_continuousOn hCw
    have hCdensity : ContinuousOn (fun s => properTimeDensity (w s)) (Icc l u) := by
      simp only [properTimeDensity, quadraticForm_apply]
      exact Real.continuous_sqrt.comp_continuousOn
        (((continuous_fst.comp_continuousOn hCw).pow 2).sub (hCdx.pow 2))
    have hdt (s : ℝ) (hs : s ∈ Ioo l u) : 0 < dt s :=
      (abs_nonneg _).trans_lt (hadm i hi hs).2
    have ht' (s : ℝ) (hs : s ∈ Ioo l u) : HasDerivAt t (dt s) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hadm i hi hs).1
    have hd (s : ℝ) (hs : s ∈ Ioo l u) : v (t s) = dx s / dt s := by
      have h := (hvelocity i hi s hs).2.1
      rwa [(hadm i hi hs).1.deriv] at h
    obtain ⟨hfInt, hfEq⟩ := coordinate_substitution_piece hlu (htC.mono (hinc i hi)) hCdensity
      (fun s hs => ⟨ht' s hs, (hdt s hs).le⟩)
      (g := f) (by
        intro s hs
        change Real.sqrt (1 - (v (t s)) ^ 2) * dt s = properTimeDensity (w s)
        rw [hd s hs, properTimeDensity, quadraticForm_apply]
        exact time_deriv_factor (hdt s hs))
    obtain ⟨hvInt, hvEq⟩ := coordinate_substitution_piece hlu (htC.mono (hinc i hi)) hCdx
      (fun s hs => ⟨ht' s hs, (hdt s hs).le⟩)
      (g := v) (by
        intro s hs
        change v (t s) * dt s = dx s
        rw [hd s hs, div_mul_cancel₀ _ (hdt s hs).ne'])
    refine ⟨hfInt, hvInt, hfEq.symm, ?_⟩
    have hxDiff : ContDiffOn ℝ 1 x (Icc l u) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn (p.smooth i hi)
    have hxWithin {s : ℝ} (hs : s ∈ Icc l u) : derivWithin x (Icc l u) s = dx s := by
      have h := ((p.smooth i hi).differentiableOn one_ne_zero s hs).hasDerivWithinAt
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h).derivWithin
        (uniqueDiffOn_Icc hlu s hs)
    calc
      x u - x l = ∫ s in l..u, derivWithin x (Icc l u) s :=
        (intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hxDiff hlu.le).symm
      _ = ∫ s in l..u, dx s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hlu.le] at hs
        exact hxWithin hs
      _ = ∫ θ in (t l)..(t u), v θ := hvEq.symm
  have hfInt : IntervalIntegrable f volume (t a) (t b) := by
    have h := IntervalIntegrable.trans_iterate (a := fun i => t (p.point i))
      (fun i hi => (hstep i hi).1)
    simpa only [p.first, p.last] using h
  have hvInt : IntervalIntegrable v volume (t a) (t b) := by
    have h := IntervalIntegrable.trans_iterate (a := fun i => t (p.point i))
      (fun i hi => (hstep i hi).2.1)
    simpa only [p.first, p.last] using h
  refine ⟨σ, X, v, ⟨hσC, hσmaps, hσleft, hσright⟩, hxC.comp hσC hσmaps,
    ?_, hvelocity, hvContinuous, ?_, hfInt, hvInt, ?_, ?_⟩
  · intro s hs
    exact Prod.ext rfl (congrArg x (hσleft hs).symm)
  · intro i hi
    have hin : t (p.point i) ∈ nodes := ⟨i, hi, rfl⟩
    simp only [v, if_pos hin]
  · calc
      properTime γ a b =
          ∑ i ∈ Finset.range p.size, properTimeOnPiece γ (p.point i) (p.point (i + 1)) :=
        properTime_eq_partition_sum p
      _ = ∑ i ∈ Finset.range p.size, ∫ θ in (t (p.point i))..(t (p.point (i + 1))), f θ :=
        Finset.sum_congr rfl fun i hi => (hstep i (Finset.mem_range.mp hi)).2.2.1
      _ = ∫ θ in (t a)..(t b), f θ := by
        have h := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun i => t (p.point i)) fun i hi => (hstep i hi).1
        simpa only [p.first, p.last] using h
  · calc
      (γ b).2 - (γ a).2 =
          ∑ i ∈ Finset.range p.size, (x (p.point (i + 1)) - x (p.point i)) := by
        simpa only [x, p.first, p.last] using
          (Finset.sum_range_sub (fun i => x (p.point i)) p.size).symm
      _ = ∑ i ∈ Finset.range p.size, ∫ θ in (t (p.point i))..(t (p.point (i + 1))), v θ :=
        Finset.sum_congr rfl fun i hi => (hstep i (Finset.mem_range.mp hi)).2.2.2
      _ = ∫ θ in (t a)..(t b), v θ := by
        have h := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun i => t (p.point i)) fun i hi => (hstep i hi).2.1
        simpa only [p.first, p.last] using h

end

end MathLibrary.MathematicalRelativity
