import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.Jacobian

namespace MathLibrary.Analysis

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

private def slicing_scale (k : ℕ) : ℝ≥0∞ := ((↑(k + 1) : ℝ≥0∞))⁻¹

private theorem slicing_scale_pos (k : ℕ) : 0 < slicing_scale k :=
  ENNReal.inv_pos.mpr (by simp)

private theorem slicing_scale_tendsto_zero : Tendsto slicing_scale atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem exists_small_hausdorff_cover (d : ℕ) (s : Set X)
    {r C : ℝ≥0∞} (hr : 0 < r) (hC : μH[((d + 1 : ℕ) : ℝ)] s < C) :
    ∃ t : ℕ → Set X, s ⊆ (⋃ i, t i) ∧ (∀ i, ediam (t i) ≤ r) ∧
      (∑' i, ediam (t i) ^ (d + 1)) < C := by
  have hBound :
      (⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ i, t i) (_ : ∀ i, ediam (t i) ≤ r),
        ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ ((d + 1 : ℕ) : ℝ)) ≤
      μH[((d + 1 : ℕ) : ℝ)] s := by
    rw [hausdorffMeasure_apply]
    exact le_iSup₂_of_le r hr le_rfl
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp (hBound.trans_lt hC)
  obtain ⟨hCover, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨hDiam, hCost⟩ := iInf_lt_iff.mp ht
  have hTerm (v : Set X) :
      (⨆ _ : v.Nonempty, ediam v ^ ((d + 1 : ℕ) : ℝ)) = ediam v ^ (d + 1) := by
    by_cases h : v.Nonempty
    · rw [ciSup_pos h, ENNReal.rpow_natCast]
    · rw [ciSup_neg h, Set.not_nonempty_iff_eq_empty.mp h, ediam_empty,
        zero_pow (Nat.succ_ne_zero d)]
      simp
  exact ⟨t, hCover, hDiam, by simpa only [hTerm] using hCost⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_slicing_height_ball
    {s : Set X} {u : X → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u s) (v : Set X) :
    ∃ c : ℝ, ∀ x ∈ s ∩ v, u x ∈ closedEBall c ((K : ℝ≥0∞) * ediam v) := by
  rcases (s ∩ v).eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => (by simpa only [hEmpty] using hx : False).elim⟩
  · refine ⟨u x₀, fun x hx => ?_⟩
    exact (hu hx.1 hx₀.1).trans (by gcongr; exact edist_le_ediam_of_mem hx.2 hx₀.2)

/-- A scalar Lipschitz map admits a measurable majorant for the Hausdorff
sizes of all its fibers on a set of finite Hausdorff measure, with an integrated
bound in the next dimension. Active covers are indexed only by the sets whose
height intervals contain the given height, including in dimension zero. -/
theorem exists_scalar_slice_majorant
    (d : ℕ) {s : Set X} {u : X → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u s)
    (hFinite : μH[((d + 1 : ℕ) : ℝ)] s ≠ ⊤) :
    ∃ a : ℝ → ℝ≥0∞, Measurable a ∧
      (∀ y, μH[(d : ℝ)] {x ∈ s | u x = y} ≤ a y) ∧
      (∫⁻ y, a y) ≤ (2 * (K : ℝ≥0∞)) * μH[((d + 1 : ℕ) : ℝ)] s := by
  classical
  let mass : ℝ≥0∞ := μH[((d + 1 : ℕ) : ℝ)] s
  have hC (k : ℕ) := exists_small_hausdorff_cover d s (slicing_scale_pos k)
    (ENNReal.lt_add_right hFinite (slicing_scale_pos k).ne')
  choose T hCover hDiam hCost using hC
  choose c hc using fun k i => exists_slicing_height_ball hu (T k i)
  let I (k i : ℕ) : Set ℝ := closedEBall (c k i) ((K : ℝ≥0∞) * ediam (T k i))
  let weight (k i : ℕ) : ℝ → ℝ≥0∞ := (I k i).indicator (fun _ => ediam (T k i) ^ d)
  let a (k : ℕ) (y : ℝ) : ℝ≥0∞ := ∑' i, weight k i y
  have hI (k i : ℕ) : MeasurableSet (I k i) := isClosed_closedEBall.measurableSet
  have hWeight (k i : ℕ) : Measurable (weight k i) := measurable_const.indicator (hI k i)
  have hA (k : ℕ) : Measurable (a k) := Measurable.ennreal_tsum (hWeight k)
  have hMajorizes (y : ℝ) : μH[(d : ℝ)] {x ∈ s | u x = y} ≤ liminf (fun k => a k y) atTop := by
    let active (k : ℕ) : Set ℕ := {i | y ∈ I k i}
    let V (k : ℕ) (i : active k) : Set X := T k i
    have hVCover (k : ℕ) : {x ∈ s | u x = y} ⊆ ⋃ i : active k, V k i := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover k hx.1)
      have hActive : i ∈ active k := by
        change y ∈ I k i
        rw [← hx.2]
        exact hc k i x ⟨hx.1, hi⟩
      exact mem_iUnion.mpr ⟨⟨i, hActive⟩, hi⟩
    have hActual := hausdorffMeasure_le_liminf_tsum (d : ℝ) {x ∈ s | u x = y}
      slicing_scale slicing_scale_tendsto_zero V
      (Eventually.of_forall fun k i => hDiam k i) (Eventually.of_forall hVCover)
    have hSum (k : ℕ) : (∑' i : active k, ediam (V k i) ^ (d : ℝ)) = a k y := by
      simp only [V, ENNReal.rpow_natCast]
      change _ = ∑' i, weight k i y
      refine (tsum_subtype (active k) (fun i => ediam (T k i) ^ d)).trans ?_
      apply tsum_congr
      intro i
      by_cases hi : y ∈ I k i <;> simp [active, weight, hi]
    simp_rw [hSum] at hActual
    exact hActual
  have hInt (k : ℕ) : (∫⁻ y, a k y) ≤ (2 * (K : ℝ≥0∞)) * (mass + slicing_scale k) := by
    calc
      (∫⁻ y, a k y) = ∑' i, ediam (T k i) ^ d * (2 * ((K : ℝ≥0∞) * ediam (T k i))) := by
        rw [lintegral_tsum (fun i => (hWeight k i).aemeasurable)]
        congr 1
        funext i
        rw [show weight k i = (I k i).indicator (fun _ => ediam (T k i) ^ d) from rfl,
          lintegral_indicator_const (hI k i)]
        rw [show I k i = closedEBall (c k i) ((K : ℝ≥0∞) * ediam (T k i)) from rfl,
          Real.volume_closedEBall]
      _ = ∑' i, (2 * (K : ℝ≥0∞)) * ediam (T k i) ^ (d + 1) := by
        congr 1
        funext i
        rw [pow_succ]
        ac_rfl
      _ = (2 * (K : ℝ≥0∞)) * ∑' i, ediam (T k i) ^ (d + 1) := ENNReal.tsum_mul_left
      _ ≤ (2 * (K : ℝ≥0∞)) * (mass + slicing_scale k) := by
        gcongr
        exact (hCost k).le
  have hLimit : Tendsto (fun k => (2 * (K : ℝ≥0∞)) * (mass + slicing_scale k))
      atTop (𝓝 ((2 * (K : ℝ≥0∞)) * mass)) := by
    have hAdd : Tendsto (fun k => mass + slicing_scale k) atTop (𝓝 mass) := by
      simpa only [add_zero] using tendsto_const_nhds.add slicing_scale_tendsto_zero
    exact ENNReal.Tendsto.const_mul hAdd
      (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top))
  refine ⟨fun y => liminf (fun k => a k y) atTop, Measurable.liminf hA, hMajorizes, ?_⟩
  calc
    (∫⁻ y, liminf (fun k => a k y) atTop) ≤ liminf (fun k => ∫⁻ y, a k y) atTop :=
      lintegral_liminf_le hA
    _ ≤ liminf (fun k => (2 * (K : ℝ≥0∞)) * (mass + slicing_scale k)) atTop :=
      liminf_le_liminf (Eventually.of_forall hInt)
    _ = (2 * (K : ℝ≥0∞)) * mass := hLimit.liminf_eq

private theorem ae_normalized_scalar_slice_eq_zero_of_majorant
    (d : ℕ) {s : Set X} {u : X → ℝ} {a : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hMajor : ∀ y, μH[(d : ℝ)] {x ∈ s | u x = y} ≤ a y)
    (hZero : (∫⁻ y, a y) = 0) :
    ∀ᵐ y : ℝ ∂volume, μHE[d] {x ∈ s | u x = y} = 0 := by
  filter_upwards [(lintegral_eq_zero_iff ha).mp hZero] with y hy
  have hNull : μH[(d : ℝ)] {x ∈ s | u x = y} = 0 :=
    le_antisymm ((hMajor y).trans_eq (show a y = 0 from hy)) (zero_le _)
  rw [euclideanHausdorffMeasure_def, smul_apply, hNull, smul_zero]

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The slices of a Lebesgue-null subset of a Lipschitz scalar domain have
zero normalized codimension-one Hausdorff measure at almost every height.

Math Workspace anchor: h-ddfbf26a88494963
-/
theorem ae_scalar_slice_eq_zero_of_volume_eq_zero
    (d : ℕ) {s U : Set Space[d + 1]} {u : Space[d + 1] → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u U) (hs : s ⊆ U) (hNull : volume s = 0) :
    ∀ᵐ y : ℝ ∂volume, μHE[d] {x ∈ s | u x = y} = 0 := by
  have hRaw : μH[((d + 1 : ℕ) : ℝ)] s = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d + 1),
      euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul] at hNull
    exact (mul_eq_zero.mp hNull).resolve_left
      (ENNReal.coe_ne_zero.mpr (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (d + 1)))
  obtain ⟨a, ha, hMajor, hInt⟩ :=
    exists_scalar_slice_majorant d (hu.mono hs) (by rw [hRaw]; exact ENNReal.zero_ne_top)
  apply ae_normalized_scalar_slice_eq_zero_of_majorant d ha hMajor
  rw [hRaw, mul_zero] at hInt
  exact le_antisymm hInt (zero_le _)

private theorem exists_critical_slice_majorant
    (d : ℕ) {s B : Set Space[d + 1]} {u : Space[d + 1] → ℝ}
    (hB : MeasurableSet B) (hFinite : μH[((d + 1 : ℕ) : ℝ)] B ≠ ⊤)
    (hs : s ⊆ B) (hDeriv : ∀ x ∈ s, HasFDerivWithinAt u (0 : Space[d + 1] →L[ℝ] ℝ) s x)
    {K : ℝ≥0} (hK : 0 < K) :
    ∃ a : ℝ → ℝ≥0∞, Measurable a ∧
      (∀ y, μH[(d : ℝ)] {x ∈ s | u x = y} ≤ a y) ∧
      (∫⁻ y, a y) ≤ (2 * (K : ℝ≥0∞)) * μH[((d + 1 : ℕ) : ℝ)] B := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hNonempty
  · refine ⟨fun _ => 0, measurable_const, fun y => ?_, by simp⟩
    simp
  let μ : Measure Space[d + 1] := μH[((d + 1 : ℕ) : ℝ)]
  obtain ⟨t, L, hDisj, hMeas, hCover, hApprox, hActual⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
      u s (fun _ => 0) hDeriv (fun _ => K) (fun _ => hK.ne')
  have hLip (i : ℕ) : LipschitzOnWith K u (s ∩ t i) := by
    obtain ⟨_, _, hZero⟩ := hActual hNonempty i
    have hNear := hApprox i
    rw [hZero] at hNear
    have hFun : (u - ⇑(0 : Space[d + 1] →L[ℝ] ℝ)) = u := by
      funext x
      simp
    simpa only [hFun] using hNear.lipschitzOnWith
  have hFin (i : ℕ) : μ (s ∩ t i) ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite (measure_mono (inter_subset_left.trans hs))
  choose a hA hMajor hInt using fun i => exists_scalar_slice_majorant d (hLip i) (hFin i)
  have hSlices (y : ℝ) : {x ∈ s | u x = y} = ⋃ i, {x ∈ s ∩ t i | u x = y} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hx.1)
      exact mem_iUnion.mpr ⟨i, ⟨⟨hx.1, hi⟩, hx.2⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hi.1.1, hi.2⟩
  refine ⟨fun y => ∑' i, a i y, Measurable.ennreal_tsum hA, fun y => ?_, ?_⟩
  · rw [hSlices y]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => hMajor i y)
  · calc
      (∫⁻ y, ∑' i, a i y) = ∑' i, ∫⁻ y, a i y :=
        lintegral_tsum fun i => (hA i).aemeasurable
      _ ≤ ∑' i, (2 * (K : ℝ≥0∞)) * μ (s ∩ t i) := ENNReal.tsum_le_tsum hInt
      _ ≤ (2 * (K : ℝ≥0∞)) * ∑' i, μ (B ∩ t i) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
      _ = (2 * (K : ℝ≥0∞)) * μ (⋃ i, B ∩ t i) := by
        rw [measure_iUnion]
        · exact pairwise_disjoint_mono hDisj (fun _ => inter_subset_right)
        · exact fun i => hB.inter (hMeas i)
      _ ≤ (2 * (K : ℝ≥0∞)) * μ B := by
        grw [← inter_iUnion, inter_subset_left]

private theorem ae_scalar_slice_eq_zero_critical_of_subset
    (d : ℕ) {s B : Set Space[d + 1]} {u : Space[d + 1] → ℝ}
    (hB : MeasurableSet B) (hFinite : μH[((d + 1 : ℕ) : ℝ)] B ≠ ⊤)
    (hs : s ⊆ B) (hDeriv : ∀ x ∈ s, HasFDerivWithinAt u (0 : Space[d + 1] →L[ℝ] ℝ) s x) :
    ∀ᵐ y : ℝ ∂volume, μHE[d] {x ∈ s | u x = y} = 0 := by
  let K (k : ℕ) := (slicing_scale k).toNNReal
  have hKFinite (k : ℕ) : slicing_scale k ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp)
  have hK (k : ℕ) : 0 < K k := ENNReal.toNNReal_pos (slicing_scale_pos k).ne' (hKFinite k)
  have hK_eq (k : ℕ) : (K k : ℝ≥0∞) = slicing_scale k := ENNReal.coe_toNNReal (hKFinite k)
  choose a hA hMajor hInt using
    fun k => exists_critical_slice_majorant d hB hFinite hs hDeriv (hK k)
  let aInf : ℝ → ℝ≥0∞ := fun y => ⨅ k, a k y
  apply ae_normalized_scalar_slice_eq_zero_of_majorant d (Measurable.iInf hA)
    (fun y => le_iInf (fun k => hMajor k y))
  have hIntInf (k : ℕ) :
      (∫⁻ y, aInf y) ≤ (2 * slicing_scale k) * μH[((d + 1 : ℕ) : ℝ)] B := by
    have hBound := (lintegral_mono (fun y => iInf_le (fun k => a k y) k)).trans (hInt k)
    simpa only [aInf, hK_eq] using hBound
  have hLimit : Tendsto
      (fun k => (2 * slicing_scale k) * μH[((d + 1 : ℕ) : ℝ)] B) atTop (𝓝 0) := by
    have hLeft := ENNReal.Tendsto.const_mul slicing_scale_tendsto_zero
      (a := (2 : ℝ≥0∞)) (Or.inr (by simp))
    simpa only [mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const hLeft (Or.inr hFinite)
  exact le_antisymm (ge_of_tendsto' hLimit hIntInf) (zero_le _)

/-- The fibers on a set of zero derivatives have zero normalized
codimension-one Hausdorff measure almost everywhere. The hypothesis is a
zero derivative within the source set, so it also allows restriction of an
ordinary zero derivative to that set. The case `d = 0` is included. -/
theorem ae_scalar_slice_eq_zero_of_hasFDerivWithinAt_zero
    (d : ℕ) {s : Set Space[d + 1]} {u : Space[d + 1] → ℝ}
    (hDeriv : ∀ x ∈ s, HasFDerivWithinAt u (0 : Space[d + 1] →L[ℝ] ℝ) s x) :
    ∀ᵐ y : ℝ ∂volume, μHE[d] {x ∈ s | u x = y} = 0 := by
  let B (k : ℕ) := closedBall (0 : Space[d + 1]) (k : ℝ)
  let μ : Measure Space[d + 1] := μH[Module.finrank ℝ Space[d + 1]]
  have hFin (k : ℕ) : μH[((d + 1 : ℕ) : ℝ)] (B k) ≠ ⊤ := by
    have h : μ (B k) ≠ ⊤ := measure_closedBall_lt_top.ne
    simpa only [μ, finrank_euclideanSpace_fin] using h
  have hAE (k : ℕ) : ∀ᵐ y : ℝ ∂volume, μHE[d] {x ∈ s ∩ B k | u x = y} = 0 :=
    ae_scalar_slice_eq_zero_critical_of_subset d measurableSet_closedBall (hFin k)
      inter_subset_right (fun x hx => (hDeriv x hx.1).mono inter_subset_left)
  filter_upwards [ae_all_iff.mpr hAE] with y hy
  have hCover : (⋃ k, s ∩ B k) = s := iUnion_inter_closedBall_nat _ _
  have hSlices : {x ∈ s | u x = y} = ⋃ k, {x ∈ s ∩ B k | u x = y} := by
    ext x
    constructor
    · intro hx
      have hXin : x ∈ ⋃ k, s ∩ B k := hCover.symm ▸ hx.1
      obtain ⟨k, hk⟩ := mem_iUnion.mp hXin
      exact mem_iUnion.mpr ⟨k, hk, hx.2⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨hk.1.1, hk.2⟩
  apply le_antisymm _ (zero_le _)
  rw [hSlices]
  exact (measure_iUnion_le _).trans (by simp only [hy, tsum_zero, le_rfl])

/-- The slices of a set of differentiable points with zero gradient are
normalized Hausdorff null at almost every height.

Math Workspace anchor: h-ddfbf26a88494963
-/
theorem ae_scalar_slice_eq_zero_of_gradient_zero
    (d : ℕ) {s : Set Space[d + 1]} {u : Space[d + 1] → ℝ}
    (hCritical : ∀ x ∈ s, DifferentiableAt ℝ u x ∧ gradient u x = 0) :
    ∀ᵐ y : ℝ ∂volume, μHE[d] {x ∈ s | u x = y} = 0 := by
  apply ae_scalar_slice_eq_zero_of_hasFDerivWithinAt_zero d
  intro x hx
  obtain ⟨hDiff, hGradZero⟩ := hCritical x hx
  have hGrad : HasGradientAt u 0 x := hGradZero ▸ hDiff.hasGradientAt
  simpa only [map_zero] using hGrad.hasFDerivAt.hasFDerivWithinAt (s := s)

end

end MathLibrary.Analysis
