import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The image of the actual Borel parameter set of a bi-Lipschitz real
parameterization is Borel in the ambient Euclidean space.

Math Workspace anchor: h-eefd5bbe09f54753
-/
theorem measurableSet_range_rectifiable_piece {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A)
    {f : A → 𝔼[n]} {M K : ℝ≥0} (hM : LipschitzWith M f) (hK : AntilipschitzWith K f) :
    MeasurableSet (range f) := by
  letI := hA.standardBorel
  exact (hM.continuous.measurable.measurableEmbedding hK.injective).measurableSet_range

/-- The part of a bi-Lipschitz image in any given set has Hausdorff length
at most the product of the two Lipschitz constants times that set's diameter.
The estimate holds for arbitrary intersection sets, before establishing any
measurability of the intersection.

Math Workspace anchor: h-eefd5bbe09f54753
-/
theorem hausdorffMeasure_one_inter_rectifiable_piece_le_ediam {n : ℕ} {A : Set ℝ}
    {f : A → 𝔼[n]} {M K : ℝ≥0} (hM : LipschitzWith M f) (hK : AntilipschitzWith K f)
    (S : Set 𝔼[n]) :
    (Measure.hausdorffMeasure 1 : Measure 𝔼[n]) (S ∩ range f) ≤
      (M : ℝ≥0∞) * ((K : ℝ≥0∞) * ediam S) := by
  let P := f ⁻¹' S
  have hDiam : ediam (Subtype.val '' P : Set ℝ) ≤ (K : ℝ≥0∞) * ediam S := by
    refine Metric.ediam_image_le_iff.mpr fun x hx y hy => ?_
    change edist x y ≤ (K : ℝ≥0∞) * ediam S
    have hxS : f x ∈ S := hx
    have hyS : f y ∈ S := hy
    exact (hK x y).trans (mul_le_mul_right (Metric.edist_le_ediam_of_mem hxS hyS) _)
  calc
    _ = (Measure.hausdorffMeasure 1 : Measure 𝔼[n]) (f '' P) := by
      rw [show f '' P = S ∩ range f from image_preimage_eq_inter_range]
    _ ≤ (M : ℝ≥0∞) * (Measure.hausdorffMeasure 1 : Measure A) P := by
      simpa only [ENNReal.rpow_one] using hM.hausdorffMeasure_image_le (d := 1) zero_le_one P
    _ = (M : ℝ≥0∞) * (volume : Measure ℝ) (Subtype.val '' P) := by
      rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) P,
        hausdorffMeasure_real]
    _ ≤ _ := mul_le_mul_right ((Real.volume_le_diam _).trans hDiam) _

private theorem hausdorffMeasure_one_range_rectifiable_piece_lt_top {n : ℕ} {A : Set ℝ}
    (hBounded : Bornology.IsBounded A) {f : A → 𝔼[n]} {M : ℝ≥0} (hM : LipschitzWith M f) :
    (Measure.hausdorffMeasure 1 : Measure 𝔼[n]) (range f) < ∞ := by
  calc
    _ = (Measure.hausdorffMeasure 1 : Measure 𝔼[n]) (f '' univ) := by rw [image_univ]
    _ ≤ (M : ℝ≥0∞) * (Measure.hausdorffMeasure 1 : Measure A) univ := by
      simpa only [ENNReal.rpow_one] using hM.hausdorffMeasure_image_le (d := 1) zero_le_one univ
    _ = (M : ℝ≥0∞) * (volume : Measure ℝ) A := by
      rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) univ,
        hausdorffMeasure_real, image_univ, Subtype.range_coe]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hBounded.measure_lt_top

/-- For the genuine bounded bi-Lipschitz image, a locally finite Borel
measure assigning it mass zero has vanishing mass divided by radius along
open balls at almost every point of the image, for the original Hausdorff
length measure.

Math Workspace anchor: h-eefd5bbe09f54753
-/
theorem ae_tendsto_off_rectifiable_piece_ball_div {n : ℕ} {A : Set ℝ}
    (hA : MeasurableSet A) (hBounded : Bornology.IsBounded A)
    {f : A → 𝔼[n]} {M K : ℝ≥0} (hM : LipschitzWith M f) (hK : AntilipschitzWith K f)
    (ν : Measure 𝔼[n]) [IsLocallyFiniteMeasure ν] (hν : ν (range f) = 0) :
    ∀ᵐ x ∂((Measure.hausdorffMeasure 1 : Measure 𝔼[n]).restrict (range f)),
      Tendsto (fun r : ℝ => ν (ball x r) / ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
  let G := range f
  let μ := (Measure.hausdorffMeasure 1 : Measure 𝔼[n]).restrict G
  have hG : MeasurableSet G := measurableSet_range_rectifiable_piece hA hM hK
  letI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hausdorffMeasure_one_range_rectifiable_piece_lt_top hBounded hM⟩
  have hSing : ν ⟂ₘ μ := by
    refine ⟨G, hG, hν, ?_⟩
    rw [Measure.restrict_apply' hG, compl_inter_self, measure_empty]
  let D : ℝ≥0∞ := 2 * (M : ℝ≥0∞) * (K : ℝ≥0∞)
  let C := 1 + D
  have hDfin : D ≠ ∞ := by
    dsimp only [D]
    finiteness
  have hCfin : C ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hDfin⟩
  have hC0 : C ≠ 0 := by simp [C]
  have hDC : D ≤ C := le_add_of_nonneg_left (zero_le_one : 0 ≤ (1 : ℝ≥0∞))
  have hμBound (x : 𝔼[n]) {r : ℝ} (hr : 0 ≤ r) : μ (closedBall x r) ≤ C * ENNReal.ofReal r := by
    have hd : ediam (closedBall x r) ≤ 2 * ENNReal.ofReal r := by
      rw [← Metric.closedEBall_ofReal hr]
      exact Metric.ediam_closedEBall_le
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    calc
      _ ≤ (M : ℝ≥0∞) * ((K : ℝ≥0∞) * ediam (closedBall x r)) :=
        hausdorffMeasure_one_inter_rectifiable_piece_le_ediam hM hK _
      _ ≤ (M : ℝ≥0∞) * ((K : ℝ≥0∞) * (2 * ENNReal.ofReal r)) :=
        mul_le_mul_right (mul_le_mul_right hd _) _
      _ = D * ENNReal.ofReal r := by
        dsimp only [D]
        ac_rfl
      _ ≤ _ := mul_le_mul_left hDC _
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, hSing.rnDeriv_ae_eq_zero] with x hx hZero
  change ν.rnDeriv μ x = 0 at hZero
  rw [hZero] at hx
  have hUpper := ENNReal.Tendsto.const_mul (a := C) hx (Or.inr hCfin)
  simp only [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  calc
    ν (ball x r) / ENNReal.ofReal r ≤ ν (closedBall x r) / ENNReal.ofReal r :=
      ENNReal.div_le_div_right (measure_mono ball_subset_closedBall) _
    _ = C * (ν (closedBall x r) / (C * ENNReal.ofReal r)) := by
      rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hC0 hCfin]
    _ ≤ C * (ν (closedBall x r) / μ (closedBall x r)) :=
      mul_le_mul_right (ENNReal.div_le_div_left (hμBound x (le_of_lt hr)) _) _

/-- The real-valued form of the same normalized open-ball mass limit.

Math Workspace anchor: h-eefd5bbe09f54753
-/
theorem ae_tendsto_off_rectifiable_piece_ball_real_div {n : ℕ} {A : Set ℝ}
    (hA : MeasurableSet A) (hBounded : Bornology.IsBounded A)
    {f : A → 𝔼[n]} {M K : ℝ≥0} (hM : LipschitzWith M f) (hK : AntilipschitzWith K f)
    (ν : Measure 𝔼[n]) [IsLocallyFiniteMeasure ν] (hν : ν (range f) = 0) :
    ∀ᵐ x ∂((Measure.hausdorffMeasure 1 : Measure 𝔼[n]).restrict (range f)),
      Tendsto (fun r : ℝ => ν.real (ball x r) / r) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_off_rectifiable_piece_ball_div hA hBounded hM hK ν hν] with x hx
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  change (ν (ball x r) / ENNReal.ofReal r).toReal = ν.real (ball x r) / r
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (le_of_lt hr)]
  rfl

/-- The upper-density exceptional set has zero Hausdorff length, without a
separate measurability requirement for the exceptional set.

Math Workspace anchor: h-eefd5bbe09f54753
-/
theorem hausdorffMeasure_off_rectifiable_piece_bad_limsup {n : ℕ} {A : Set ℝ}
    (hA : MeasurableSet A) (hBounded : Bornology.IsBounded A)
    {f : A → 𝔼[n]} {M K : ℝ≥0} (hM : LipschitzWith M f) (hK : AntilipschitzWith K f)
    (ν : Measure 𝔼[n]) [IsLocallyFiniteMeasure ν] (hν : ν (range f) = 0) (η : ℝ) :
    (Measure.hausdorffMeasure 1 : Measure 𝔼[n])
      {x ∈ range f | ENNReal.ofReal η < limsup (fun r : ℝ => ν (ball x r) / ENNReal.ofReal r) (𝓝[>] 0)} = 0 := by
  let G := range f
  let H : Measure 𝔼[n] := Measure.hausdorffMeasure 1
  let S := {x ∈ G | ENNReal.ofReal η < limsup (fun r : ℝ => ν (ball x r) / ENNReal.ofReal r) (𝓝[>] 0)}
  have hG : MeasurableSet G := measurableSet_range_rectifiable_piece hA hM hK
  have hNull : (H.restrict G) S = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [ae_tendsto_off_rectifiable_piece_ball_div hA hBounded hM hK ν hν] with x hx hxS
    exact (not_lt_of_ge (zero_le _)) (hx.limsup_eq ▸ hxS.2)
  rw [Measure.restrict_apply' hG, inter_eq_left.mpr (show S ⊆ G from fun _ hx => hx.1)] at hNull
  exact hNull

end MathLibrary.GeometricMeasureTheory
