import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.PositivePartCoarea

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

/-- Ambient dimension is `m + 1`, including dimension one when `m = 0`. -/
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

abbrev SliceModel (m : ℕ) := EuclideanSpace ℝ (Fin m)

def coordinateBox (m : ℕ) (I : Set ℝ) : Set (Ambient m) :=
  {x | x 0 ∈ I ∧ ∀ i : Fin m, x i.succ ∈ Ioo 0 1}

def domain (m : ℕ) : Set (Ambient m) := coordinateBox m (Ioo (-1) 1)

def unitTail (m : ℕ) : Set (SliceModel m) := {y | ∀ i, y i ∈ Ioo 0 1}

def positivePart (m : ℕ) (x : Ambient m) : ℝ := max (x 0) 0

def slice (m : ℕ) (t : ℝ) : Set (Ambient m) := {x ∈ domain m | positivePart m x = t}

def sliceArea (m : ℕ) (t : ℝ) : ℝ≥0∞ := μHE[m] (slice m t)

def insertHeight (m : ℕ) (t : ℝ) (y : SliceModel m) : Ambient m :=
  WithLp.toLp 2 (Fin.cons t y)

private def coordinates {m : ℕ} (I : Set ℝ) : Fin (m + 1) → Set ℝ :=
  Fin.cons I (fun _ => Ioo 0 1)

private theorem coordinateBox_eq_preimage (m : ℕ) (I : Set ℝ) :
    coordinateBox m I =
      (WithLp.ofLp : Ambient m → Fin (m + 1) → ℝ) ⁻¹' pi univ (coordinates I) := by
  ext x
  simp only [coordinateBox, mem_setOf_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_succ,
    coordinates, Fin.cons_zero, Fin.cons_succ]

private theorem measurableSet_coordinates {m : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (pi univ (coordinates (m := m) I)) := by
  apply MeasurableSet.univ_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [coordinates, Fin.cons_zero] using hI
  · simpa only [coordinates, Fin.cons_succ] using (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))

theorem measurableSet_coordinateBox (m : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (coordinateBox m I) := by
  rw [coordinateBox_eq_preimage]
  exact (measurableSet_coordinates hI).preimage (PiLp.volume_preserving_ofLp (Fin (m + 1))).measurable

theorem volume_coordinateBox (m : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    volume (coordinateBox m I) = volume I := by
  rw [coordinateBox_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
      (measurableSet_coordinates hI).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_succ]
  have hUnit : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  simp [coordinates, hUnit]

theorem volume_unitTail (m : ℕ) : volume (unitTail m) = 1 := by
  have hEq : unitTail m = (WithLp.ofLp : SliceModel m → Fin m → ℝ) ⁻¹'
      pi univ (fun _ : Fin m => Ioo (0 : ℝ) 1) := by
    ext x
    simp [unitTail]
  rw [hEq, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi (fun _ : Fin m => measurableSet_Ioo)).nullMeasurableSet, volume_pi_pi]
  have hUnit : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  simp [hUnit]

theorem isometry_insertHeight (m : ℕ) (t : ℝ) : Isometry (insertHeight m t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  simp [insertHeight]

theorem slice_eq_insertHeight {m : ℕ} {t : ℝ} (hPos : 0 < t) (hLt : t < 1) :
    slice m t = insertHeight m t '' unitTail m := by
  ext x
  constructor
  · rintro ⟨⟨_, hTail⟩, hLevel⟩
    have hLevel' : max (x 0) 0 = t := hLevel
    have hX : 0 < x 0 := by
      by_contra! h
      rw [max_eq_right h] at hLevel'
      linarith
    have hHead : x 0 = t := (max_eq_left hX.le).symm.trans hLevel'
    let tail : SliceModel m := WithLp.toLp 2 (fun i : Fin m => x i.succ)
    refine ⟨tail, hTail, ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [insertHeight] using hHead.symm
    · simp [insertHeight, tail]
  · rintro ⟨y, hy, rfl⟩
    change (t ∈ Ioo (-1 : ℝ) 1 ∧ ∀ i : Fin m, y i ∈ Ioo 0 1) ∧ max t 0 = t
    exact ⟨⟨⟨by linarith, hLt⟩, hy⟩, max_eq_left hPos.le⟩

theorem slice_zero_eq_plateau (m : ℕ) :
    slice m 0 = coordinateBox m (Ioc (-1) 0) := by
  ext x
  change ((x 0 ∈ Ioo (-1 : ℝ) 1 ∧ ∀ i : Fin m, x i.succ ∈ Ioo 0 1) ∧ max (x 0) 0 = 0) ↔
    (x 0 ∈ Ioc (-1 : ℝ) 0 ∧ ∀ i : Fin m, x i.succ ∈ Ioo 0 1)
  constructor
  · rintro ⟨⟨hHead, hTail⟩, hZero⟩
    exact ⟨⟨hHead.1, hZero ▸ le_max_left (x 0) 0⟩, hTail⟩
  · rintro ⟨⟨hLo, hHi⟩, hTail⟩
    exact ⟨⟨⟨hLo, by linarith⟩, hTail⟩, max_eq_right hHi⟩

theorem slice_outside {m : ℕ} {t : ℝ} (hOut : t < 0 ∨ 1 ≤ t) : slice m t = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨⟨hHead, _⟩, hLevel⟩
  have hLevel' : max (x 0) 0 = t := hLevel
  rcases hOut with hLow | hHigh
  · exact (not_lt.mpr (le_max_right (x 0) 0)) (hLevel'.symm ▸ hLow)
  · exact (not_lt.mpr hHigh) (hLevel' ▸ max_lt_iff.mpr ⟨hHead.2, zero_lt_one⟩)

/-- Math Workspace anchor: h-45d7c76dc6684836
-/
theorem sliceArea_positive {m : ℕ} {t : ℝ} (hPos : 0 < t) (hLt : t < 1) :
    sliceArea m t = 1 := by
  rw [sliceArea, slice_eq_insertHeight hPos hLt,
    (isometry_insertHeight m t).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, volume_unitTail]

theorem plateau_volume (m : ℕ) : volume (slice m 0) = 1 := by
  rw [slice_zero_eq_plateau, volume_coordinateBox m measurableSet_Ioc, Real.volume_Ioc]
  norm_num

/-- Math Workspace anchor: h-45d7c76dc6684836
-/
theorem sliceArea_zero (m : ℕ) : sliceArea m 0 = ⊤ := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (Nat.lt_succ_self m) (slice m 0) with
    hNull | hInfinite
  · rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, plateau_volume] at hNull
    exact (one_ne_zero hNull).elim
  · exact hInfinite

/-- Math Workspace anchor: h-45d7c76dc6684836
-/
theorem sliceArea_outside {m : ℕ} {t : ℝ} (hOut : t < 0 ∨ 1 ≤ t) : sliceArea m t = 0 := by
  rw [sliceArea, slice_outside hOut, measure_empty]

private def firstProjection (m : ℕ) : Ambient m →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (m + 1) => ℝ) 0

theorem measurable_positivePart (m : ℕ) : Measurable (positivePart m) :=
  ((firstProjection m).continuous.max continuous_const).measurable

theorem hasFDerivAt_positive {m : ℕ} {x : Ambient m} (hx : 0 < x 0) :
    HasFDerivAt (positivePart m) (firstProjection m) x := by
  apply (firstProjection m).hasFDerivAt.congr_of_eventuallyEq
  have hOpen : IsOpen {y : Ambient m | 0 < y 0} :=
    isOpen_lt continuous_const (firstProjection m).continuous
  filter_upwards [hOpen.mem_nhds hx] with y hy
  exact max_eq_left (show 0 < y 0 from hy).le

theorem hasFDerivAt_negative {m : ℕ} {x : Ambient m} (hx : x 0 < 0) :
    HasFDerivAt (positivePart m) (0 : Ambient m →L[ℝ] ℝ) x := by
  apply (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
  have hOpen : IsOpen {y : Ambient m | y 0 < 0} :=
    isOpen_lt (firstProjection m).continuous continuous_const
  filter_upwards [hOpen.mem_nhds hx] with y hy
  exact max_eq_right (show y 0 < 0 from hy).le

theorem not_differentiableAt_zero_coordinate {m : ℕ} {x : Ambient m} (hx : x 0 = 0) :
    ¬ DifferentiableAt ℝ (positivePart m) x := by
  intro h
  let tail : SliceModel m := WithLp.toLp 2 (fun i : Fin m => x i.succ)
  have hPoint : insertHeight m 0 tail = x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [insertHeight] using hx.symm
    · simp [insertHeight, tail]
  have hAt : DifferentiableAt ℝ (positivePart m) (insertHeight m 0 tail) := hPoint ▸ h
  have hLine : DifferentiableAt ℝ (fun t : ℝ => insertHeight m t tail) 0 := by
    apply (differentiableAt_piLp 2).mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact differentiableAt_id
    · exact differentiableAt_const _
  have hScalar : DifferentiableAt ℝ (fun t : ℝ => max t 0) 0 := by
    simpa [Function.comp_apply, positivePart, insertHeight] using (hAt.comp (0 : ℝ) hLine)
  have hAbs : DifferentiableAt ℝ (fun t : ℝ => 2 * max t 0 - t) 0 :=
    (hScalar.const_mul 2).sub differentiableAt_id
  have hIdentity : (fun t : ℝ => 2 * max t 0 - t) = abs := by
    funext t
    rcases le_total t 0 with hNeg | hPos
    · rw [max_eq_right hNeg, abs_of_nonpos hNeg]
      ring
    · rw [max_eq_left hPos, abs_of_nonneg hPos]
      ring
  rw [hIdentity] at hAbs
  exact not_differentiableAt_abs_zero hAbs

theorem hasGradientAt_positive {m : ℕ} {x : Ambient m} (hx : 0 < x 0) :
    HasGradientAt (positivePart m) (EuclideanSpace.single 0 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hDual : (InnerProductSpace.toDual ℝ (Ambient m)) (EuclideanSpace.single 0 1) =
      firstProjection m := by
    apply ContinuousLinearMap.ext
    intro y
    change (InnerProductSpace.toDual ℝ (Ambient m) (EuclideanSpace.single 0 1)) y = y 0
    rw [InnerProductSpace.toDual_apply_apply]
    exact (EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin (m + 1)) (1 : ℝ) y).trans
      (by simp)
  rw [hDual]
  exact hasFDerivAt_positive hx

theorem hasGradientAt_negative {m : ℕ} {x : Ambient m} (hx : x 0 < 0) :
    HasGradientAt (positivePart m) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_negative hx

theorem gradient_norm_eq_if {m : ℕ} (x : Ambient m) :
    ‖gradient (positivePart m) x‖ = if 0 < x 0 then 1 else 0 := by
  rcases lt_trichotomy (x 0) 0 with hNeg | hZero | hPos
  · rw [(hasGradientAt_negative hNeg).gradient, norm_zero, if_neg (not_lt.mpr hNeg.le)]
  · rw [gradient_eq_zero_of_not_differentiableAt (not_differentiableAt_zero_coordinate hZero),
      norm_zero, hZero, if_neg (lt_irrefl 0)]
  · rw [(hasGradientAt_positive hPos).gradient, if_pos hPos]
    simp [PiLp.norm_single]

theorem fderiv_norm_eq_gradient_norm {m : ℕ} (x : Ambient m) :
    ‖fderiv ℝ (positivePart m) x‖ = ‖gradient (positivePart m) x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem ae_differentiableAt_on_domain (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (domain m), DifferentiableAt ℝ (positivePart m) x := by
  have hNull : volume (coordinateBox m ({0} : Set ℝ)) = 0 := by
    rw [volume_coordinateBox m (measurableSet_singleton 0), measure_singleton]
  have hOff : ∀ᵐ x : Ambient m ∂volume, x ∉ coordinateBox m ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hNull
  filter_upwards [ae_restrict_of_ae hOff,
    ae_restrict_mem (μ := (volume : Measure (Ambient m))) (measurableSet_coordinateBox m measurableSet_Ioo)]
    with x hAxis hx
  have hNe : x 0 ≠ 0 := fun h => hAxis ⟨h, hx.2⟩
  rcases lt_or_gt_of_ne hNe with hNeg | hPos
  · exact (hasFDerivAt_negative hNeg).differentiableAt
  · exact (hasFDerivAt_positive hPos).differentiableAt

theorem sliceArea_eq_indicators (m : ℕ) (t : ℝ) :
    sliceArea m t =
      (Ioo (0 : ℝ) 1).indicator (fun _ => 1) t + ({0} : Set ℝ).indicator (fun _ => ⊤) t := by
  by_cases hZero : t = 0
  · subst t
    have hOut : (0 : ℝ) ∉ Ioo 0 1 := by simp
    rw [sliceArea_zero, indicator_of_notMem hOut, indicator_of_mem (mem_singleton (0 : ℝ)), zero_add]
  · have hOff : t ∉ ({0} : Set ℝ) := hZero
    by_cases hIn : t ∈ Ioo 0 1
    · rw [sliceArea_positive hIn.1 hIn.2, indicator_of_mem hIn, indicator_of_notMem hOff, add_zero]
    · have hOut : t < 0 ∨ 1 ≤ t := by
        by_contra! h
        exact hIn ⟨lt_of_le_of_ne h.1 (Ne.symm hZero), h.2⟩
      rw [sliceArea_outside hOut, indicator_of_notMem hIn, indicator_of_notMem hOff, add_zero]

theorem measurable_sliceArea (m : ℕ) : Measurable (sliceArea m) := by
  rw [funext (sliceArea_eq_indicators m)]
  exact (measurable_const.indicator measurableSet_Ioo).add
    (measurable_const.indicator (measurableSet_singleton 0))

theorem lintegral_sliceArea_eq_one (m : ℕ) : (∫⁻ t : ℝ, sliceArea m t) = 1 := by
  have hOff : ∀ᵐ t : ℝ ∂volume, t ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  have hAE : sliceArea m =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hOff] with t ht
    rw [sliceArea_eq_indicators, indicator_of_notMem ht, add_zero]
  rw [lintegral_congr_ae hAE, lintegral_indicator measurableSet_Ioo, setLIntegral_one,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private theorem positiveBox_subset_domain (m : ℕ) : coordinateBox m (Ioo 0 1) ⊆ domain m := by
  rintro x ⟨⟨hPos, hLt⟩, hTail⟩
  exact ⟨⟨by linarith, hLt⟩, hTail⟩

private theorem gradient_norm_eq_indicator_on_domain {m : ℕ} {x : Ambient m} (hx : x ∈ domain m) :
    ‖gradient (positivePart m) x‖ =
      (coordinateBox m (Ioo 0 1)).indicator (fun _ => (1 : ℝ)) x := by
  rw [gradient_norm_eq_if]
  by_cases hPos : 0 < x 0
  · have hIn : x ∈ coordinateBox m (Ioo 0 1) := ⟨⟨hPos, hx.1.2⟩, hx.2⟩
    rw [if_pos hPos, indicator_of_mem hIn]
  · have hOut : x ∉ coordinateBox m (Ioo 0 1) := fun h => hPos h.1.1
    rw [if_neg hPos, indicator_of_notMem hOut]

theorem integral_gradient_norm_eq_one (m : ℕ) :
    (∫ x in domain m, ‖gradient (positivePart m) x‖) = 1 := by
  have hPositive : MeasurableSet (coordinateBox m (Ioo 0 1)) :=
    measurableSet_coordinateBox m measurableSet_Ioo
  have hAE : (fun x => ‖gradient (positivePart m) x‖) =ᵐ[volume.restrict (domain m)]
      (coordinateBox m (Ioo 0 1)).indicator (fun _ => (1 : ℝ)) :=
    (ae_restrict_mem (measurableSet_coordinateBox m measurableSet_Ioo)).mono
      (fun _ hx => gradient_norm_eq_indicator_on_domain hx)
  rw [integral_congr_ae hAE, integral_indicator hPositive, setIntegral_const, measureReal_def,
    Measure.restrict_apply hPositive, inter_eq_left.mpr (positiveBox_subset_domain m),
    volume_coordinateBox m measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul]

/-- The gradient norm as a nonnegative density. -/
def gradientDensity (m : ℕ) (x : Ambient m) : ℝ≥0∞ :=
  ENNReal.ofReal ‖gradient (positivePart m) x‖

theorem lintegral_gradientDensity_eq_one (m : ℕ) :
    (∫⁻ x in domain m, gradientDensity m x) = 1 := by
  have hPositive : MeasurableSet (coordinateBox m (Ioo 0 1)) :=
    measurableSet_coordinateBox m measurableSet_Ioo
  have hAE : gradientDensity m =ᵐ[volume.restrict (domain m)]
      (coordinateBox m (Ioo 0 1)).indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Ambient m)))
      (measurableSet_coordinateBox m measurableSet_Ioo)] with x hx
    have hEq := gradient_norm_eq_indicator_on_domain hx
    rw [gradientDensity, hEq]
    by_cases hIn : x ∈ coordinateBox m (Ioo 0 1)
    · rw [indicator_of_mem hIn, indicator_of_mem hIn, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hIn, indicator_of_notMem hIn, ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hAE, lintegral_indicator hPositive, setLIntegral_one,
    Measure.restrict_apply hPositive, inter_eq_left.mpr (positiveBox_subset_domain m),
    volume_coordinateBox m measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- The direct coarea identity with constant weight one for this positive-part map.

Math Workspace anchor: h-45d7c76dc6684836
-/
theorem coarea_weight_one (m : ℕ) :
    ENNReal.ofReal (∫ x in domain m, ‖gradient (positivePart m) x‖) =
      ∫⁻ t : ℝ, ∫⁻ _ in slice m t, (1 : ℝ≥0∞) ∂μHE[m] := by
  simp_rw [setLIntegral_one]
  exact (congrArg ENNReal.ofReal (integral_gradient_norm_eq_one m)).trans
    (ENNReal.ofReal_one.trans (lintegral_sliceArea_eq_one m).symm)

private theorem preimage_zero_eq_nonpositive (m : ℕ) :
    positivePart m ⁻¹' ({0} : Set ℝ) = {x : Ambient m | x 0 ≤ 0} := by
  ext x
  change max (x 0) 0 = 0 ↔ x 0 ≤ 0
  exact ⟨fun h => h ▸ le_max_left (x 0) 0, max_eq_right⟩

/-- Unweighted pushforward sends the plateau volume to an atom of mass one.

Math Workspace anchor: h-45d7c76dc6684836
-/
theorem unweighted_pushforward_zero (m : ℕ) :
    Measure.map (positivePart m) (volume.restrict (domain m)) {0} = 1 := by
  have hMeasurable : MeasurableSet (positivePart m ⁻¹' ({0} : Set ℝ)) :=
    (measurableSet_singleton 0).preimage (measurable_positivePart m)
  have hPlateau : positivePart m ⁻¹' ({0} : Set ℝ) ∩ domain m = slice m 0 := by
    ext x
    change (positivePart m x = 0 ∧ x ∈ domain m) ↔ (x ∈ domain m ∧ positivePart m x = 0)
    exact and_comm
  rw [Measure.map_apply (measurable_positivePart m) (measurableSet_singleton 0),
    Measure.restrict_apply hMeasurable, hPlateau, plateau_volume]

/-- Weighting by the gradient norm removes the atom at height zero.

Math Workspace anchor: h-45d7c76dc6684836
-/
theorem gradient_weighted_pushforward_zero (m : ℕ) :
    Measure.map (positivePart m) ((volume.restrict (domain m)).withDensity (gradientDensity m)) {0} =
      0 := by
  have hMeasurable : MeasurableSet (positivePart m ⁻¹' ({0} : Set ℝ)) :=
    (measurableSet_singleton 0).preimage (measurable_positivePart m)
  rw [Measure.map_apply (measurable_positivePart m) (measurableSet_singleton 0),
    withDensity_apply (gradientDensity m) hMeasurable]
  have hAE : gradientDensity m =ᵐ[(volume.restrict (domain m)).restrict
      (positivePart m ⁻¹' ({0} : Set ℝ))] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (μ := volume.restrict (domain m)) hMeasurable] with x hx
    rw [preimage_zero_eq_nonpositive] at hx
    rw [gradientDensity, gradient_norm_eq_if, if_neg (not_lt.mpr (show x 0 ≤ 0 from hx)),
      ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hAE, lintegral_zero]

end
end MathLibrary.Analysis.PositivePartCoarea
