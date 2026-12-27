import MathLibrary.Analysis.MonotoneInverse.IntervalInverseDerivative
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Homeomorph.Defs

namespace MathLibrary.Analysis

open Function Set

/-- A continuous strictly increasing map on a closed interval is a bijection to its
endpoint interval. Any left inverse on the source is its continuous strictly increasing
two-sided inverse on the entire endpoint interval.

Math Workspace anchor: h-5315c250ce8037e4
-/
theorem interval_inverse_data_of_leftInvOn {f g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hf : StrictMonoOn f (Icc a b)) (hCont : ContinuousOn f (Icc a b))
    (ha : f a = c) (hb : f b = d) (hLeft : LeftInvOn g f (Icc a b)) :
    BijOn f (Icc a b) (Icc c d) ∧ MapsTo g (Icc c d) (Icc a b) ∧
      InvOn g f (Icc a b) (Icc c d) ∧ StrictMonoOn g (Icc c d) ∧
      ContinuousOn g (Icc c d) ∧ g c = a ∧ g d = b := by
  have hImage : f '' Icc a b = Icc c d := by
    rw [hCont.image_Icc_of_monotoneOn hab hf.monotoneOn, ha, hb]
  have hBij : BijOn f (Icc a b) (Icc c d) :=
    ⟨fun x hx ↦ hImage ▸ mem_image_of_mem f hx, hf.injOn, fun y hy ↦ hImage.symm ▸ hy⟩
  have hInverse (y : ℝ) (hy : y ∈ Icc c d) : g y ∈ Icc a b ∧ f (g y) = y := by
    obtain ⟨x, hx, rfl⟩ := hBij.surjOn hy
    rw [hLeft hx]
    exact ⟨hx, rfl⟩
  have hGMap : MapsTo g (Icc c d) (Icc a b) := fun y hy ↦ (hInverse y hy).1
  have hRight : RightInvOn g f (Icc c d) := fun y hy ↦ (hInverse y hy).2
  have hStrict : StrictMonoOn g (Icc c d) := by
    intro y hy z hz hyz
    by_contra! hzy
    have hOrder := hf.monotoneOn (hGMap hz) (hGMap hy) hzy
    rw [hRight hz, hRight hy] at hOrder
    exact (not_le_of_gt hyz) hOrder
  letI : CompactSpace (Icc a b : Set ℝ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : (Icc a b : Set ℝ) ≃ (Icc c d : Set ℝ) :=
    Equiv.ofBijective (hBij.mapsTo.restrict f _ _) hBij.bijective
  have he : Continuous e := hCont.mapsToRestrict hBij.mapsTo
  let H := e.toHomeomorphOfContinuousClosed he he.isClosedMap
  have hGCont : ContinuousOn g (Icc c d) := by
    rw [continuousOn_iff_continuous_restrict]
    have hValue (y : Icc c d) : g y = (H.symm y).val := by
      have hF : f (H.symm y).val = y.val := congrArg Subtype.val (H.apply_symm_apply y)
      rw [← hF, hLeft (H.symm y).property]
    change Continuous (fun y : Icc c d ↦ g y)
    simp_rw [hValue]
    exact continuous_subtype_val.comp H.symm.continuous
  refine ⟨hBij, hGMap, ⟨hLeft, hRight⟩, hStrict, hGCont, ?_, ?_⟩
  · rw [← ha]
    exact hLeft (left_mem_Icc.2 hab)
  · rw [← hb]
    exact hLeft (right_mem_Icc.2 hab)

/-- The inverse carries the interior positive-derivative points of its domain exactly
onto the interior positive-derivative points of the forward map's domain.

Math Workspace anchor: h-5315c250ce8037e4
-/
theorem image_positive_deriv_interval_inverse_eq {f g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hf : StrictMonoOn f (Icc a b)) (hCont : ContinuousOn f (Icc a b))
    (ha : f a = c) (hb : f b = d) (hLeft : LeftInvOn g f (Icc a b)) :
    g '' {y ∈ Ioo c d | 0 < deriv g y} = {x ∈ Ioo a b | 0 < deriv f x} := by
  obtain ⟨_, _, hInv, hg, hGCont, hc, hd⟩ :=
    interval_inverse_data_of_leftInvOn hab hf hCont ha hb hLeft
  have hFInterior : MapsTo f (Ioo a b) (Ioo c d) := by
    simpa only [ha, hb] using hf.mapsTo_Ioo
  have hGInterior : MapsTo g (Ioo c d) (Ioo a b) := by
    simpa only [hc, hd] using hg.mapsTo_Ioo
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hg' := (differentiableAt_of_deriv_ne_zero hy.2.ne').hasDerivAt
    have hf' := hasDerivAt_interval_inverse_of_pos_derivative hg hc hd hCont hInv.symm hy.1 hg' hy.2
    refine ⟨hGInterior hy.1, ?_⟩
    rw [hf'.deriv]
    exact inv_pos.2 hy.2
  · intro hx
    have hf' := (differentiableAt_of_deriv_ne_zero hx.2.ne').hasDerivAt
    have hg' := hasDerivAt_interval_inverse_of_pos_derivative hf ha hb hGCont hInv hx.1 hf' hx.2
    refine ⟨f x, ⟨hFInterior hx.1, ?_⟩, hLeft (Ioo_subset_Icc_self hx.1)⟩
    rw [hg'.deriv]
    exact inv_pos.2 hx.2

end MathLibrary.Analysis
