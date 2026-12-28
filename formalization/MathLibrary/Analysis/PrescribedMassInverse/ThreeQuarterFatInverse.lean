import MathLibrary.Analysis.MonotoneInverseMeasure.MonotoneIntervalNullImages
import MathLibrary.Analysis.MonotoneInverse.IntervalInversePositiveImages
import MathLibrary.Analysis.MonotoneInverse.IntervalInverseDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

private noncomputable def fatComplement (E : Set ℝ) : Set ℝ := Icc 0 1 \ E

/-- The normalized complement primitive for the prescribed mass three quarters. -/
noncomputable def threeQuarterFatForward (E : Set ℝ) (x : ℝ) : ℝ :=
  4 * ∫ t in (0 : ℝ)..x, (fatComplement E).indicator (fun _ => (1 : ℝ)) t

private theorem measurableSet_fatComplement {E : Set ℝ} (hClosed : IsClosed E) :
    MeasurableSet (fatComplement E) := measurableSet_Icc.diff hClosed.measurableSet

private theorem integrable_fatComplementIndicator {E : Set ℝ} (hClosed : IsClosed E) :
    Integrable ((fatComplement E).indicator (fun _ => (1 : ℝ))) := by
  refine (integrable_indicator_iff (measurableSet_fatComplement hClosed)).mpr ?_
  exact integrableOn_const (ne_top_of_le_ne_top measure_Icc_lt_top.ne
    (measure_mono (show fatComplement E ⊆ Icc 0 1 from diff_subset)))

private theorem volume_fatComplement {E : Set ℝ} (hClosed : IsClosed E) (hSub : E ⊆ Icc 0 1)
    (hMeasure : volume E = ENNReal.ofReal (3 / 4 : ℝ)) :
    volume (fatComplement E) = ENNReal.ofReal (1 / 4 : ℝ) := by
  have hFinite : volume E ≠ ∞ := hMeasure.trans_ne ENNReal.ofReal_ne_top
  rw [fatComplement, measure_diff hSub hClosed.measurableSet.nullMeasurableSet hFinite,
    Real.volume_Icc, hMeasure, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

private theorem threeQuarterFatForward_sub {E : Set ℝ} (hClosed : IsClosed E)
    {x y : ℝ} (hxy : x ≤ y) :
    threeQuarterFatForward E y - threeQuarterFatForward E x =
      4 * (volume (fatComplement E ∩ Ioc x y)).toReal := by
  have hInt := integrable_fatComplementIndicator hClosed
  rw [threeQuarterFatForward, threeQuarterFatForward, ← mul_sub,
    intervalIntegral.integral_interval_sub_left hInt.intervalIntegrable hInt.intervalIntegrable,
    intervalIntegral.integral_of_le hxy, integral_indicator_const 1 (measurableSet_fatComplement hClosed),
    smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply (measurableSet_fatComplement hClosed)]

private theorem threeQuarterFatForward_zero (E : Set ℝ) : threeQuarterFatForward E 0 = 0 := by
  simp [threeQuarterFatForward]

private theorem threeQuarterFatForward_one {E : Set ℝ} (hClosed : IsClosed E) (hSub : E ⊆ Icc 0 1)
    (hMeasure : volume E = ENNReal.ofReal (3 / 4 : ℝ)) : threeQuarterFatForward E 1 = 1 := by
  have hTrim : volume (fatComplement E ∩ Ioc 0 1) = volume (fatComplement E) := by
    rw [measure_congr ((EventuallyEq.rfl : fatComplement E =ᵐ[volume] fatComplement E).inter Ioc_ae_eq_Icc)]
    rw [inter_eq_left.mpr (show fatComplement E ⊆ Icc 0 1 from diff_subset)]
  have h := threeQuarterFatForward_sub hClosed (x := 0) (y := 1) zero_le_one
  rw [threeQuarterFatForward_zero, sub_zero, hTrim, volume_fatComplement hClosed hSub hMeasure,
    ENNReal.toReal_ofReal (by norm_num)] at h
  linarith

private theorem absolutelyContinuousOnInterval_threeQuarterFatForward {E : Set ℝ} (hClosed : IsClosed E) :
    AbsolutelyContinuousOnInterval (threeQuarterFatForward E) 0 1 := by
  have hInt := (integrable_fatComplementIndicator hClosed).intervalIntegrable (a := 0) (b := 1)
  exact (hInt.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 4

private theorem strictMonoOn_threeQuarterFatForward {E : Set ℝ} (hClosed : IsClosed E)
    (hInterior : interior E = ∅) : StrictMonoOn (threeQuarterFatForward E) (Icc 0 1) := by
  intro x hx y hy hxy
  have hOpen : IsOpen (Ioo x y \ E) := isOpen_Ioo.sdiff hClosed
  have hNonempty : (Ioo x y \ E).Nonempty := by
    by_contra hEmpty
    have hSub : Ioo x y ⊆ interior E :=
      interior_maximal (diff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hEmpty)) isOpen_Ioo
    rw [hInterior] at hSub
    exact hSub (show (x + y) / 2 ∈ Ioo x y from ⟨by linarith, by linarith⟩)
  have hSub : Ioo x y \ E ⊆ fatComplement E ∩ Ioc x y := by
    intro z hz
    exact ⟨⟨⟨hx.1.trans hz.1.1.le, hz.1.2.le.trans hy.2⟩, hz.2⟩, hz.1.1, hz.1.2.le⟩
  have hPos := (hOpen.measure_pos volume hNonempty).trans_le (measure_mono hSub)
  have hFinite : volume (fatComplement E ∩ Ioc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  apply sub_pos.mp
  rw [threeQuarterFatForward_sub hClosed hxy.le]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos hPos.ne' hFinite)

private theorem ae_hasDerivAt_threeQuarterFatForward {E : Set ℝ} (hClosed : IsClosed E) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      (x ∈ E → HasDerivAt (threeQuarterFatForward E) 0 x) ∧
      (x ∉ E → HasDerivAt (threeQuarterFatForward E) 4 x) := by
  classical
  have hD : ∀ᵐ x, HasDerivAt (threeQuarterFatForward E)
      (4 * (fatComplement E).indicator (fun _ => (1 : ℝ)) x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
      (integrable_fatComplementIndicator hClosed).locallyIntegrable] with x hx
    exact (hx 0).const_mul 4
  filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
    with x hx hxI
  constructor
  · intro hxE
    simpa [hxE, fatComplement] using hx
  · intro hxE
    simpa [hxE, hxI, fatComplement] using hx

private theorem hasDerivAt_threeQuarterFatForward_of_complement {E : Set ℝ} (hClosed : IsClosed E)
    {x : ℝ} (hx : x ∈ Ioo 0 1 \ E) : HasDerivAt (threeQuarterFatForward E) 4 x := by
  have hxA : x ∈ fatComplement E := ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  have hOpen : IsOpen (Ioo 0 1 \ E) := isOpen_Ioo.sdiff hClosed
  have hNear : (fatComplement E).indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] (fun _ => 1) :=
    mem_of_superset (hOpen.mem_nhds hx) fun y hy =>
      indicator_of_mem (show y ∈ fatComplement E from ⟨Ioo_subset_Icc_self hy.1, hy.2⟩) _
  have hInt := integrable_fatComplementIndicator hClosed
  have h := intervalIntegral.integral_hasDerivAt_right (hInt.intervalIntegrable (a := 0) (b := x))
    hInt.aestronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_const.congr_of_eventuallyEq hNear)
  simpa only [indicator_of_mem hxA, mul_one] using h.const_mul (4 : ℝ)

/-- The source primitive and its actual inverse for a closed set of length three quarters.
The forward image of the closed set is Lebesgue null and carries the inverse singular mass.

Math Workspace anchor: h-6f8e4de24f50008c
-/
theorem threeQuarterFatInverse_example {E : Set ℝ} (hClosed : IsClosed E)
    (hSub : E ⊆ Icc 0 1) (hInterior : interior E = ∅)
    (hMeasure : volume E = ENNReal.ofReal (3 / 4 : ℝ)) :
    ∃ (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1)),
      InvOn g (threeQuarterFatForward E) (Icc 0 1) (Icc 0 1) ∧
      (∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
        (x ∈ E → HasDerivAt (threeQuarterFatForward E) 0 x) ∧
        (x ∉ E → HasDerivAt (threeQuarterFatForward E) 4 x)) ∧
      (∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc 0 1), HasDerivAt g (1 / 4 : ℝ) y) ∧
      volume (threeQuarterFatForward E '' E) = 0 ∧
      monotoneIntervalMeasure zero_le_one hg hgm (threeQuarterFatForward E '' E) = ENNReal.ofReal (3 / 4 : ℝ) ∧
      ((monotoneIntervalMeasure zero_le_one hg hgm).singularPart (volume.restrict (Icc 0 1)))
        (threeQuarterFatForward E '' E) = ENNReal.ofReal (3 / 4 : ℝ) ∧
      ((monotoneIntervalMeasure zero_le_one hg hgm).singularPart (volume.restrict (Icc 0 1)))
        univ = ENNReal.ofReal (3 / 4 : ℝ) := by
  let f := threeQuarterFatForward E
  have hAC : AbsolutelyContinuousOnInterval f 0 1 := absolutelyContinuousOnInterval_threeQuarterFatForward hClosed
  have hFC : ContinuousOn f (Icc 0 1) := by simpa only [uIcc_of_le zero_le_one] using hAC.continuousOn
  have hFM : StrictMonoOn f (Icc 0 1) := strictMonoOn_threeQuarterFatForward hClosed hInterior
  have h₀ : f 0 = 0 := threeQuarterFatForward_zero E
  have h₁ : f 1 = 1 := threeQuarterFatForward_one hClosed hSub hMeasure
  obtain ⟨g, -, hLeft, -⟩ := exists_continuous_inverse_pushforward zero_le_one hFC hFM
  obtain ⟨hBij, hGMap, hInv, hgm, hg, hg₀, hg₁⟩ :=
    interval_inverse_data_of_leftInvOn zero_le_one hFM hFC h₀ h₁ hLeft
  let T := f '' E
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let ν := monotoneIntervalMeasure zero_le_one hg hgm
  let σ := ν.singularPart μ
  have hTsub : T ⊆ Icc 0 1 := (hBij.mapsTo.mono hSub Subset.rfl).image_subset
  have hTmeas : MeasurableSet T := measurableSet_monotoneInterval_image zero_le_one hFC hFM hSub hClosed.measurableSet
  have hFD := ae_hasDerivAt_threeQuarterFatForward hClosed
  have hFZeroD : deriv f =ᵐ[(volume : Measure ℝ).restrict E] (fun _ => (0 : ℝ)) := by
    have hFD' := hFD.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))
    filter_upwards [hFD', ae_restrict_mem hClosed.measurableSet] with x hx hxE
    exact (hx.1 hxE).deriv
  have hFIntegral : ∫ x in E, deriv f x = 0 := by rw [integral_congr_ae hFZeroD, integral_zero]
  have hFSingular := (monotoneInterval_absolutelyContinuous_iff_singularPart_eq_zero zero_le_one hFC hFM).1 hAC
  have hTNull : volume T = 0 := by
    have h := monotoneIntervalMeasure_apply_eq_integral_add_singularPart zero_le_one hFC hFM hSub hClosed.measurableSet
    change monotoneIntervalMeasure zero_le_one hFC hFM E = _ at h
    rw [monotoneIntervalMeasure_apply zero_le_one hFC hFM hSub, hFIntegral, hFSingular,
      ENNReal.ofReal_zero] at h
    simpa using h
  have hGN : ∀ᵐ y ∂μ, HasDerivAt g (1 / 4 : ℝ) y := by
    apply ae_restrict_iff' measurableSet_Icc |>.2
    have hOff : ∀ᵐ y, y ∉ T := ae_iff.mpr (by simpa only [not_not] using hTNull)
    filter_upwards [hOff, Ioo_ae_eq_Icc] with y hyT hyI hyU
    have hyO : y ∈ Ioo 0 1 := hyI.mpr hyU
    have hxU := hGMap hyU
    have heq := hInv.2 hyU
    have hxO : g y ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne hxU.1 ?_, lt_of_le_of_ne hxU.2 ?_⟩
      · intro he
        rw [← he, h₀] at heq
        exact hyO.1.ne heq
      · intro he
        rw [he, h₁] at heq
        exact hyO.2.ne heq.symm
    have hxE : g y ∉ E := fun h => hyT ⟨g y, h, heq⟩
    have hD := hasDerivAt_interval_inverse_of_pos_derivative hFM h₀ h₁ hg hInv hxO
      (hasDerivAt_threeQuarterFatForward_of_complement hClosed ⟨hxO, hxE⟩) (by norm_num)
    simpa only [heq, one_div] using hD
  have hGRange : g '' T = E := by
    change g '' (f '' E) = E
    rw [image_image]
    ext x
    constructor
    · rintro ⟨y, hyE, rfl⟩
      simpa only [Function.comp_def, hInv.1 (hSub hyE)] using hyE
    · intro hxE
      exact ⟨x, hxE, hInv.1 (hSub hxE)⟩
  have hνT : ν T = ENNReal.ofReal (3 / 4 : ℝ) := by
    change monotoneIntervalMeasure zero_le_one hg hgm T = _
    rw [monotoneIntervalMeasure_apply zero_le_one hg hgm hTsub, hGRange, hMeasure]
  have hσT : σ T = ENNReal.ofReal (3 / 4 : ℝ) := by
    have h := monotoneIntervalMeasure_apply_eq_integral_add_singularPart zero_le_one hg hgm hTsub hTmeas
    change ν T = ENNReal.ofReal (∫ x in T, deriv g x) + σ T at h
    have hZero : ∫ x in T, deriv g x = 0 := by rw [Measure.restrict_eq_zero.mpr hTNull, integral_zero_measure]
    rw [hZero, ENNReal.ofReal_zero, zero_add] at h
    exact h.symm.trans hνT
  have hGIntegral : ∫ y in (0 : ℝ)..1, deriv g y = 1 / 4 := by
    have hDeriv : deriv g =ᵐ[μ] (fun _ => (1 / 4 : ℝ)) := hGN.mono fun _ h => h.deriv
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_congr_ae hDeriv,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]
    norm_num
  have hσMass := monotoneIntervalMeasure_singularPart_total zero_le_one hg hgm
  change (σ univ).toReal = g 1 - g 0 - (∫ x in (0 : ℝ)..1, deriv g x) at hσMass
  rw [hg₀, hg₁, hGIntegral] at hσMass
  have hσFin : σ univ ≠ ⊤ := by
    apply ne_top_of_le_ne_top ?_ (Measure.le_iff'.mp (Measure.singularPart_le ν μ) univ)
    change monotoneIntervalMeasure zero_le_one hg hgm univ ≠ ⊤
    rw [monotoneIntervalMeasure_univ]
    exact ENNReal.ofReal_ne_top
  have hσTotal : σ univ = ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_toReal hσFin, hσMass]
    norm_num
  exact ⟨g, hg, hgm, hInv, hFD, hGN, hTNull, hνT, hσT, hσTotal⟩

end MathLibrary.Analysis
