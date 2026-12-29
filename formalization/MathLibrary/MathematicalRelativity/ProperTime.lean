import MathLibrary.MathematicalRelativity.MinkowskiPlane
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Proper time of piecewise continuously differentiable timelike curves -/

namespace MathLibrary.MathematicalRelativity

open MeasureTheory Set
open scoped BigOperators Interval Topology

noncomputable section

/-- The future timelike cone uses the strict inequality only at the given vector.
Math Workspace anchor: h-af0b8c8af4c2d244 -/
def IsFutureTimelike (v : MinkowskiPlane) : Prop :=
  |v.2| < v.1

/-- The finite partition and its one-sided derivatives on the closed pieces.
Only the first `size + 1` entries of `point` are used.
Math Workspace anchor: h-af0b8c8af4c2d244 -/
structure TimelikePartition (γ : ℝ → MinkowskiPlane) (a b : ℝ) where
  size : ℕ
  point : ℕ → ℝ
  first : point 0 = a
  last : point size = b
  ordered : ∀ i < size, point i < point (i + 1)
  smooth : ∀ i < size, ContDiffOn ℝ 1 γ (Icc (point i) (point (i + 1)))
  future : ∀ i < size, ∀ s ∈ Ioo (point i) (point (i + 1)),
    IsFutureTimelike (derivWithin γ (Icc (point i) (point (i + 1))) s)

/-- Continuity through the partition points and a strict timelike tangent on each open piece.
Math Workspace anchor: h-af0b8c8af4c2d244 -/
def IsPiecewiseFutureTimelike (γ : ℝ → MinkowskiPlane) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ Nonempty (TimelikePartition γ a b)

/-- The proper-time density is the nonnegative square root of the quadratic form.
Math Workspace anchor: h-3c843a6667ac9f83 -/
def properTimeDensity (v : MinkowskiPlane) : ℝ :=
  Real.sqrt (quadraticForm v)

private theorem continuous_properTimeDensity : Continuous properTimeDensity := by
  unfold properTimeDensity
  simp only [quadraticForm_apply]
  exact Real.continuous_sqrt.comp
    ((continuous_fst.pow 2).sub (continuous_snd.pow 2))

private theorem IsFutureTimelike.quadraticForm_pos {v : MinkowskiPlane}
    (h : IsFutureTimelike v) : 0 < quadraticForm v := by
  have htime : 0 < v.1 := (abs_nonneg _).trans_lt h
  rw [quadraticForm_apply, sub_pos, sq_lt_sq, abs_of_pos htime]
  exact h

/-- Integrating the continuous one-sided density on a single closed piece.
Math Workspace anchor: h-3c843a6667ac9f83 -/
def properTimeOnPiece (γ : ℝ → MinkowskiPlane) (a b : ℝ) : ℝ :=
  ∫ s in a..b, properTimeDensity (derivWithin γ (Icc a b) s)

/-- On valid piecewise curves the piecewise sum is the interval integral of this density.
Math Workspace anchor: h-3c843a6667ac9f83 -/
def properTime (γ : ℝ → MinkowskiPlane) (a b : ℝ) : ℝ :=
  ∫ s in a..b, properTimeDensity (deriv γ s)

private theorem continuousOn_pieceDensity {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    ContinuousOn (fun s => properTimeDensity (derivWithin γ (Icc a b) s)) (Icc a b) :=
  continuous_properTimeDensity.comp_continuousOn
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)

private theorem pieceDensity_ae_eq {γ : ℝ → MinkowskiPlane} {a b : ℝ} (hab : a < b) :
    (fun s => properTimeDensity (derivWithin γ (Icc a b) s)) =ᵐ[volume.restrict (uIoc a b)]
      (fun s => properTimeDensity (deriv γ s)) := by
  rw [uIoc_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hnhds : Icc a b ∈ 𝓝 s := Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self
  rw [derivWithin_of_mem_nhds hnhds]

private theorem intervalIntegrable_segmentDensity {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    IntervalIntegrable (fun s => properTimeDensity (deriv γ s)) volume a b :=
  (ContinuousOn.intervalIntegrable_of_Icc hab.le (continuousOn_pieceDensity hab hγ)).congr_ae
    (pieceDensity_ae_eq hab)

/-- The globally expressed density is integrable over all pieces taken together.
Math Workspace anchor: h-3c843a6667ac9f83 -/
theorem intervalIntegrable_properTimeDensity {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (p : TimelikePartition γ a b) :
    IntervalIntegrable (fun s => properTimeDensity (deriv γ s)) volume a b := by
  have h := IntervalIntegrable.trans_iterate
    (a := p.point) (f := fun s => properTimeDensity (deriv γ s)) (μ := volume)
    (fun i hi => intervalIntegrable_segmentDensity (p.ordered i hi) (p.smooth i hi))
  simpa only [p.first, p.last] using h

/-- Every valid partition gives the same sum of the genuine one-sided integrals.
Math Workspace anchor: h-3c843a6667ac9f83 -/
theorem properTime_eq_partition_sum {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (p : TimelikePartition γ a b) :
    properTime γ a b =
      ∑ i ∈ Finset.range p.size, properTimeOnPiece γ (p.point i) (p.point (i + 1)) := by
  calc
    properTime γ a b =
        ∫ s in p.point 0..p.point p.size, properTimeDensity (deriv γ s) := by
      simp only [properTime, p.first, p.last]
    _ = ∑ i ∈ Finset.range p.size,
        ∫ s in p.point i..p.point (i + 1), properTimeDensity (deriv γ s) := by
      symm
      apply intervalIntegral.sum_integral_adjacent_intervals
      intro i hi
      exact intervalIntegrable_segmentDensity (p.ordered i hi) (p.smooth i hi)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (intervalIntegral.integral_congr_ae_restrict
        (pieceDensity_ae_eq (p.ordered i (Finset.mem_range.mp hi)))).symm

/-- Every future-directed piecewise timelike curve on a nontrivial interval has positive proper time.
Math Workspace anchor: h-3c843a6667ac9f83 -/
theorem properTime_pos {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) : 0 < properTime γ a b := by
  obtain ⟨hab, _, ⟨p⟩⟩ := hγ
  have hsize : p.size ≠ 0 := by
    intro he
    have hp := p.last
    rw [he, p.first] at hp
    exact hab.ne hp
  rw [properTime_eq_partition_sum p]
  apply Finset.sum_pos
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hlt := p.ordered i hi'
    apply intervalIntegral.integral_pos hlt (continuousOn_pieceDensity hlt (p.smooth i hi'))
    · intro s _
      exact Real.sqrt_nonneg _
    · obtain ⟨s, hs₁, hs₂⟩ := exists_between hlt
      exact ⟨s, ⟨hs₁.le, hs₂.le⟩,
        Real.sqrt_pos.2 (p.future i hi' s ⟨hs₁, hs₂⟩).quadraticForm_pos⟩
  · exact Finset.nonempty_range_iff.2 hsize

private theorem affine_derivWithin (L : MinkowskiPlane →ₗ[ℝ] MinkowskiPlane)
    (D : MinkowskiPlane) {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hs : s ∈ Icc a b) :
    derivWithin (fun t => L (γ t) + D) (Icc a b) s = L (derivWithin γ (Icc a b) s) := by
  have hderiv := (hγ.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t => L (γ t) + D)
      (L (derivWithin γ (Icc a b) s)) (Icc a b) s :=
    (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hderiv).add_const D
  exact hcomp.derivWithin (uniqueDiffOn_Icc hab s hs)

/-- A future-preserving quadratic-form isometry followed by a translation preserves
the class of curves and their proper time.
Math Workspace anchor: h-beb1c2ee9fe7ea6d -/
theorem properTime_affine_preservation {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (L : MinkowskiPlane →ₗ[ℝ] MinkowskiPlane)
    (D : MinkowskiPlane) (hq : ∀ v, quadraticForm (L v) = quadraticForm v)
    (hfuture : ∀ v, IsFutureTimelike v → IsFutureTimelike (L v)) :
    IsPiecewiseFutureTimelike (fun s => L (γ s) + D) a b ∧
    properTime (fun s => L (γ s) + D) a b = properTime γ a b := by
  obtain ⟨hab, hc, ⟨p⟩⟩ := hγ
  let mapped : TimelikePartition (fun s => L (γ s) + D) a b := {
    size := p.size
    point := p.point
    first := p.first
    last := p.last
    ordered := p.ordered
    smooth := fun i hi =>
      (L.toContinuousLinearMap.contDiff.comp_contDiffOn (p.smooth i hi)).add contDiffOn_const
    future := by
      intro i hi s hs
      rw [affine_derivWithin L D (p.ordered i hi) (p.smooth i hi) (Ioo_subset_Icc_self hs)]
      exact hfuture _ (p.future i hi s hs)
  }
  refine ⟨⟨hab, (L.toContinuousLinearMap.continuous.comp_continuousOn hc).add continuousOn_const,
    ⟨mapped⟩⟩, ?_⟩
  rw [properTime_eq_partition_sum mapped, properTime_eq_partition_sum p]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < p.size := Finset.mem_range.mp hi
  unfold properTimeOnPiece
  apply intervalIntegral.integral_congr
  intro s hs
  change s ∈ uIcc (p.point i) (p.point (i + 1)) at hs
  rw [uIcc_of_le (p.ordered i hi').le] at hs
  change properTimeDensity (derivWithin (fun t => L (γ t) + D)
    (Icc (p.point i) (p.point (i + 1))) s) = _
  rw [affine_derivWithin L D (p.ordered i hi') (p.smooth i hi') hs]
  exact congrArg Real.sqrt (hq _)

end

end MathLibrary.MathematicalRelativity
