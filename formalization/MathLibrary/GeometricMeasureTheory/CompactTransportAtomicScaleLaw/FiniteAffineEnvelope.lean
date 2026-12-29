import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-! # Local affine pieces of a finite lower envelope -/

open Finset Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I : Type*} [Fintype I]

/-- The finite set of possible breakpoints of the input family, including
intersections that do not occur on its lower envelope. Parallel or identical
lines contribute no pairwise breakpoint. -/
def finiteAffineEnvelopeBreakpoints (c d : I → ℝ) : Finset ℝ := by
  classical
  exact ((univ : Finset (I × I)).filter (fun k => d k.1 ≠ d k.2)).image
    (fun k => (c k.2 - c k.1) / (d k.1 - d k.2))

theorem mem_finite_affine_envelope_breakpoints_iff (c d : I → ℝ) (x : ℝ) :
    x ∈ finiteAffineEnvelopeBreakpoints c d ↔
      ∃ i j, d i ≠ d j ∧ c i + d i * x = c j + d j * x := by
  classical
  rw [finiteAffineEnvelopeBreakpoints, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, hx⟩
    have hSlope : d i ≠ d j := (Finset.mem_filter.mp hij).2
    change (c j - c i) / (d i - d j) = x at hx
    have hEq := (div_eq_iff (sub_ne_zero.mpr hSlope)).mp hx
    exact ⟨i, j, hSlope, by nlinarith only [hEq]⟩
  · rintro ⟨i, j, hSlope, hEq⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨mem_univ _, hSlope⟩, ?_⟩
    change (c j - c i) / (d i - d j) = x
    apply (div_eq_iff (sub_ne_zero.mpr hSlope)).mpr
    nlinarith only [hEq]

/-- At a positive scale outside the finite crossing set, one of the actual
input lines realizes the lower envelope on an open interval around that
scale. Equal-slope competitors preserve their ordering everywhere. -/
theorem exists_affine_eqOn_near_finite_affine_envelope {c d : I → ℝ} {f : ℝ → ℝ}
    (hEnvelope : ∀ x > 0, ∃ i, f x = c i + d i * x ∧ ∀ j, f x ≤ c j + d j * x)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hNo : x₀ ∉ finiteAffineEnvelopeBreakpoints c d) :
    ∃ (i : I) (a b : ℝ), 0 < a ∧ a < x₀ ∧ x₀ < b ∧
      EqOn f (fun x => c i + d i * x) (Ioo a b) := by
  obtain ⟨i, hAt, hMin⟩ := hEnvelope x₀ hx₀
  let U : Set ℝ :=
    Ioi 0 ∩ ⋂ j : {j : I // d i ≠ d j}, {x | c i + d i * x < c j + d j * x}
  have hOpen : IsOpen U := isOpen_Ioi.inter <| isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_const.add (continuous_const.mul continuous_id))
      (continuous_const.add (continuous_const.mul continuous_id))
  have hMem : x₀ ∈ U := by
    refine ⟨hx₀, mem_iInter.mpr fun j => ?_⟩
    have hLe := hMin j
    rw [hAt] at hLe
    exact lt_of_le_of_ne hLe fun hEq =>
      hNo ((mem_finite_affine_envelope_breakpoints_iff c d x₀).mpr ⟨i, j, j.property, hEq⟩)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hMem)
  let r := min ε (x₀ / 2)
  have hr : 0 < r := lt_min hε (by positivity)
  have hLeft : 0 < x₀ - r := by
    have hHalf : r ≤ x₀ / 2 := min_le_right _ _
    linarith
  refine ⟨i, x₀ - r, x₀ + r, hLeft, sub_lt_self _ hr, lt_add_of_pos_right _ hr, ?_⟩
  intro x hx
  have hxBall : x ∈ ball x₀ ε := by
    have hRadius : r ≤ ε := min_le_left _ _
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxU : x ∈ U := hBall hxBall
  obtain ⟨k, hValue, hMinimum⟩ := hEnvelope x hxU.1
  refine (hMinimum i).antisymm (le_trans ?_ hValue.symm.le)
  by_cases hEqual : d i = d k
  · have hOrder := hMin k
    rw [hAt, hEqual] at hOrder
    rw [hEqual]
    linarith
  · have hStrict : c i + d i * x < c k + d k * x :=
      mem_iInter.mp hxU.2 ⟨k, hEqual⟩
    exact hStrict.le

/-- The finite minimum is continuous on the positive scale axis, including
at crossings of its input lines. -/
theorem continuousOn_finite_affine_lower_envelope [Nonempty I] {c d : I → ℝ} {f : ℝ → ℝ}
    (hEnvelope : ∀ x > 0, ∃ i, f x = c i + d i * x ∧ ∀ j, f x ≤ c j + d j * x) :
    ContinuousOn f (Ioi 0) := by
  let m (x : ℝ) := (univ : Finset I).inf' univ_nonempty (fun i => c i + d i * x)
  have hm : Continuous m := Continuous.finset_inf'_apply univ_nonempty fun _ _ =>
    continuous_const.add (continuous_const.mul continuous_id)
  apply hm.continuousOn.congr
  intro x hx
  obtain ⟨i, hAt, hMin⟩ := hEnvelope x hx
  refine (le_inf' _ _ fun j _ => hMin j).antisymm ?_
  rw [hAt]
  exact inf'_le _ (mem_univ i)

end MathLibrary.GeometricMeasureTheory
