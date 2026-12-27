import Mathlib.Analysis.ConstantSpeed

namespace MathLibrary.Analysis.PositivePartArclength

open Set
open scoped ENNReal NNReal

noncomputable section

/-- The positive-part curve with its first unit of time spent at zero. -/
def curve (t : ℝ) : ℝ := max (t - 1) 0

private theorem curve_monotone : Monotone curve := by
  intro s t hst
  exact max_le_max (sub_le_sub_right hst 1) le_rfl

private theorem curve_nonneg (t : ℝ) : 0 ≤ curve t := le_max_right _ _

private theorem zero_in_domain : (0 : ℝ) ∈ Icc 0 2 := by norm_num

private theorem locallyBoundedVariation : LocallyBoundedVariationOn curve (Icc 0 2) :=
  (curve_monotone.monotoneOn (Icc 0 2)).locallyBoundedVariationOn

/-- The length of each prefix is the increment of this monotone curve from zero. -/
theorem prefix_length_eq {t : ℝ} (ht : 0 ≤ t) :
    eVariationOn curve (Icc 0 t) = ENNReal.ofReal (curve t) := by
  have hzero : curve 0 = 0 := by norm_num [curve]
  refine le_antisymm ?_ ?_
  · simpa only [univ_inter, hzero, sub_zero] using
      (curve_monotone.monotoneOn (s := univ)).eVariationOn_le (mem_univ (0 : ℝ)) (mem_univ t)
  · have hChord := eVariationOn.edist_le curve (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)
    rwa [edist_dist, Real.dist_eq, hzero, sub_zero, abs_of_nonneg (curve_nonneg t)] at hChord

/-- The accumulated arclength on the original interval is exactly the positive part.

Math Workspace anchor: h-edece4caf8d9b876 Arc length and exact factor of the positive-part curve.
-/
theorem accumulated_length_eq {t : ℝ} (ht : t ∈ Icc 0 2) :
    variationOnFromTo curve (Icc 0 2) 0 t = curve t := by
  rw [variationOnFromTo.eq_of_le curve (Icc 0 2) ht.1,
    inter_eq_right.mpr (Icc_subset_Icc_right ht.2), prefix_length_eq ht.1,
    ENNReal.toReal_ofReal (curve_nonneg t)]

/-- The total length on the original interval is one. -/
theorem length_eq_one : eVariationOn curve (Icc 0 2) = 1 := by
  rw [prefix_length_eq (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num [curve, max_eq_left]

/-- The accumulated parameter is zero throughout the initial plateau. -/
theorem parameter_on_plateau : EqOn (variationOnFromTo curve (Icc 0 2) 0) (fun _ => 0) (Icc 0 1) := by
  intro t ht
  have ht₂ : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [accumulated_length_eq ht₂, curve, max_eq_right (sub_nonpos.mpr ht.2)]

/-- After the plateau, the accumulated parameter increases as `t - 1`. -/
theorem parameter_after_plateau :
    EqOn (variationOnFromTo curve (Icc 0 2) 0) (fun t => t - 1) (Icc 1 2) := by
  intro t ht
  have ht₂ : t ∈ Icc (0 : ℝ) 2 := ⟨zero_le_one.trans ht.1, ht.2⟩
  rw [accumulated_length_eq ht₂, curve, max_eq_left (sub_nonneg.mpr ht.1)]

/-- The length parameter takes every value in the new interval `[0, 1]`. -/
theorem parameter_image : variationOnFromTo curve (Icc 0 2) 0 '' Icc 0 2 = Icc 0 1 := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [accumulated_length_eq ht]
    exact ⟨curve_nonneg t, max_le (by linarith [ht.2]) zero_le_one⟩
  · intro hv
    have ht : v + 1 ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    refine ⟨v + 1, ⟨zero_le_one.trans ht.1, ht.2⟩, ?_⟩
    simpa only [add_sub_cancel_right] using parameter_after_plateau ht

/-- The two different original times zero and one give the same length parameter.

Math Workspace anchor: h-edece4caf8d9b876 Arc length and exact factor of the positive-part curve.
-/
theorem parameter_not_injOn : ¬ InjOn (variationOnFromTo curve (Icc 0 2) 0) (Icc 0 2) := by
  intro h
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hSame : variationOnFromTo curve (Icc 0 2) 0 0 = variationOnFromTo curve (Icc 0 2) 0 1 :=
    (parameter_on_plateau hzero).trans (parameter_on_plateau hone).symm
  exact zero_ne_one (h zero_in_domain (by norm_num) hSame)

/-- The curve is constant between any two times with equal accumulated length. -/
theorem constant_between_equal_parameters {s t : ℝ} (hs : s ∈ Icc 0 2) (ht : t ∈ Icc 0 2)
    (h : variationOnFromTo curve (Icc 0 2) 0 s = variationOnFromTo curve (Icc 0 2) 0 t) :
    EqOn curve (fun _ => curve s) (Icc s t) := by
  have hEndpoints := (accumulated_length_eq hs).symm.trans (h.trans (accumulated_length_eq ht))
  intro v hv
  exact le_antisymm ((curve_monotone hv.2).trans_eq hEndpoints.symm) (curve_monotone hv.1)

/-- Composing the natural parameterization with the accumulated length recovers the curve. -/
theorem factorization :
    EqOn (naturalParameterization curve (Icc 0 2) 0 ∘ variationOnFromTo curve (Icc 0 2) 0)
      curve (Icc 0 2) := by
  intro t ht
  exact edist_eq_zero.mp
    (edist_naturalParameterization_eq_zero locallyBoundedVariation zero_in_domain ht)

/-- Any curve that factors the original curve through length equals the identity on `[0, 1]`.

Math Workspace anchor: h-edece4caf8d9b876 Arc length and exact factor of the positive-part curve.
-/
theorem unique_factor {f : ℝ → ℝ}
    (h : EqOn (f ∘ variationOnFromTo curve (Icc 0 2) 0) curve (Icc 0 2)) :
    EqOn f id (Icc 0 1) := by
  intro v hv
  rw [← parameter_image] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  exact (h ht).trans (accumulated_length_eq ht).symm

/-- On the new interval the natural parameterization is the identity. -/
theorem natural_parameterization_eq_id :
    EqOn (naturalParameterization curve (Icc 0 2) 0) id (Icc 0 1) :=
  unique_factor factorization

/-- The arc-length parameterization is 1-Lipschitz on its interval. -/
theorem natural_parameterization_lipschitz :
    LipschitzOnWith 1 (naturalParameterization curve (Icc 0 2) 0) (Icc 0 1) := by
  intro x hx y hy
  rw [natural_parameterization_eq_id hx, natural_parameterization_eq_id hy]
  simp

/-- Each subinterval in the new parameter has length equal to its duration. -/
theorem natural_parameterization_unit_speed :
    HasUnitSpeedOn (naturalParameterization curve (Icc 0 2) 0) (Icc 0 1) := by
  have hUnit := has_unit_speed_naturalParameterization curve locallyBoundedVariation zero_in_domain
  rwa [parameter_image] at hUnit


end
end MathLibrary.Analysis.PositivePartArclength
