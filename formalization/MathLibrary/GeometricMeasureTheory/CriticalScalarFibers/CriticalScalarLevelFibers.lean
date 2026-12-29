import MathLibrary.GeometricMeasureTheory.CriticalScalarFibers.ScalarFiberCoverMajorants
import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

namespace MathLibrary.GeometricMeasureTheory

open Filter Metric MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Gradient Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The critical points of the real-valued function in its open
Euclidean domain.

Math Workspace anchor: h-430484666b24fa51
-/
def scalarCriticalPoints {d : ℕ} (f : 𝔼[d] → ℝ) (U : Set 𝔼[d]) : Set 𝔼[d] :=
  {x ∈ U | ∇ f x = 0}

/-- For a scalar map the Riesz representation of the derivative is
exactly zero when the continuous linear derivative is zero.

Math Workspace anchor: h-430484666b24fa51
-/
theorem scalarCriticalPoints_eq_fderiv_zero {d : ℕ} (f : 𝔼[d] → ℝ) (U : Set 𝔼[d]) :
    scalarCriticalPoints f U = U ∩ (fderiv ℝ f) ⁻¹' {0} := by
  ext x
  simp [scalarCriticalPoints, gradient]

private theorem scalarCriticalPoints_isSigmaCompact {d : ℕ} {f : 𝔼[d] → ℝ} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) :
    IsSigmaCompact (scalarCriticalPoints f U) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let D : Set U := (fun x : U => fderiv ℝ f x) ⁻¹' {0}
  have hD : IsClosed D := isClosed_singleton.preimage
    (continuousOn_iff_continuous_restrict.1 (hF.continuousOn_fderiv_of_isOpen hU le_rfl))
  have hCompact : IsSigmaCompact D := isSigmaCompact_univ.of_isClosed_subset hD (subset_univ D)
  have hImage : Subtype.val '' D = scalarCriticalPoints f U := by
    rw [scalarCriticalPoints_eq_fderiv_zero]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  exact hImage ▸ hCompact.image continuous_subtype_val

private theorem criticalCompact_uniformSmallSlope {d : ℕ} {f : 𝔼[d] → ℝ} {U K : Set 𝔼[d]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) (hK : IsCompact K)
    (hKC : K ⊆ scalarCriticalPoints f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < ρ → dist (f x) (f y) ≤ ε * dist x y := by
  rw [scalarCriticalPoints_eq_fderiv_zero] at hKC
  let W := U ∩ (fun x => ‖fderiv ℝ f x‖) ⁻¹' (Iio ε)
  have hW : IsOpen W :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).norm.isOpen_inter_preimage hU isOpen_Iio
  have hKW : K ⊆ W := by
    intro x hx
    have hz : fderiv ℝ f x = 0 := (hKC hx).2
    exact ⟨(hKC hx).1, by simpa [hz] using hε⟩
  obtain ⟨ρ, hρ, hThick⟩ := hK.exists_thickening_subset_open hW hKW
  refine ⟨ρ, hρ, ?_⟩
  intro x hx y _ hxy
  have hBall : Metric.ball x ρ ⊆ W := (Metric.ball_subset_thickening hx ρ).trans hThick
  have hxb : x ∈ Metric.ball x ρ := Metric.mem_ball_self hρ
  have hyb : y ∈ Metric.ball x ρ := by
    simpa only [Metric.mem_ball, dist_comm y x] using hxy
  have hMean := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hF.differentiableOn (by simp : (1 : WithTop ℕ∞) ≠ 0)) z (hBall hz).1
      |>.differentiableAt (hU.mem_nhds (hBall hz).1))
    (fun z hz => (show ‖fderiv ℝ f z‖ < ε from (hBall hz).2).le)
    (convex_ball x ρ) hxb hyb
  simpa only [dist_eq_norm, norm_sub_rev] using hMean

/-- On a compact subset of the critical points, the actual
codimension-one Hausdorff sizes of the level sections vanish for almost
every real height. Fatou's lemma applies to measurable cover costs.

Math Workspace anchor: h-430484666b24fa51
-/
theorem compactCriticalScalarFiber_hausdorff_ae_zero {d : ℕ} (hd : 2 ≤ d)
    {f : 𝔼[d] → ℝ} {U K : Set 𝔼[d]} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U)
    (hK : IsCompact K) (hKC : K ⊆ scalarCriticalPoints f U) :
    ∀ᵐ t ∂(volume : Measure ℝ), μH[((d - 1 : ℕ) : ℝ)] (K ∩ f ⁻¹' {t}) = 0 := by
  classical
  let m := d - 1
  have hm : 0 < m := by omega
  have hDim : m + 1 = d := by omega
  letI : IsAddHaarMeasure (μH[(d : ℝ)] : Measure 𝔼[d]) := by
    simpa only [finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := 𝔼[d]))
  let B := μH[(d : ℝ)] K + 1
  have hKFinite : μH[(d : ℝ)] K ≠ ⊤ := hK.measure_ne_top
  have hB : μH[((m + 1 : ℕ) : ℝ)] K < B := by
    rw [hDim]
    exact ENNReal.lt_add_right hKFinite one_ne_zero
  have hBFinite : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hKFinite, ENNReal.one_ne_top⟩
  let ε (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose ρ hρ hSlope using fun n => criticalCompact_uniformSmallSlope hU hF hK hKC (hε n)
  let radius (n : ℕ) : ℝ≥0∞ := min (ENNReal.ofReal (ρ n / 2)) (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
  have hRadius (n : ℕ) : 0 < radius n := by
    apply lt_min (ENNReal.ofReal_pos.2 (half_pos (hρ n)))
    simp
  have hRadiusFinite (n : ℕ) : radius n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hRadiusLimit : Tendsto radius atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ => zero_le _) (fun _ => min_le_right _ _)
  have hSlope' (n : ℕ) (x : 𝔼[d]) (hx : x ∈ K) (y : 𝔼[d]) (hy : y ∈ K)
      (hxy : edist x y ≤ radius n) : dist (f x) (f y) ≤ ε n * dist x y := by
    have hSmall : edist x y ≤ ENNReal.ofReal (ρ n / 2) := hxy.trans (min_le_left _ _)
    rw [edist_dist] at hSmall
    exact hSlope n x hx y hy (((ENNReal.ofReal_le_ofReal_iff (half_pos (hρ n)).le).1 hSmall).trans_lt
      (half_lt_self (hρ n)))
  choose Q M hMeas hCovers hDiam hMajor hIntegral using fun n =>
    exists_scalarFiberCover_majorant f K hm (hRadius n) (hRadiusFinite n) hB (hε n).le (hSlope' n)
  have hEpsLimit : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hCoeffLimit : Tendsto (fun n => ENNReal.ofReal (2 * ε n)) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hEpsLimit.const_mul 2
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hScale
  have hBoundLimit : Tendsto (fun n => ENNReal.ofReal (2 * ε n) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hCoeffLimit (Or.inr hBFinite)
  have hIntZero : (∫⁻ t, liminf (fun n => M n t) atTop) = 0 := by
    apply nonpos_iff_eq_zero.1
    calc
      _ ≤ liminf (fun n => ∫⁻ t, M n t) atTop := lintegral_liminf_le hMeas
      _ ≤ liminf (fun n => ENNReal.ofReal (2 * ε n) * B) atTop :=
        liminf_le_liminf (Eventually.of_forall hIntegral)
      _ = 0 := hBoundLimit.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hMeas)).1 hIntZero] with t ht
  apply nonpos_iff_eq_zero.1
  calc
    _ ≤ liminf (fun n => ∑' j, ediam (Q n t j) ^ (m : ℝ)) atTop :=
      hausdorffMeasure_le_liminf_tsum (m : ℝ) (K ∩ f ⁻¹' {t}) radius hRadiusLimit
        (fun n => Q n t) (Eventually.of_forall fun n => hDiam n t)
        (Eventually.of_forall fun n => hCovers n t)
    _ ≤ liminf (fun n => M n t) atTop := liminf_le_liminf (Eventually.of_forall fun n => hMajor n t)
    _ = 0 := ht

/-- For a `C¹` real-valued function on an open subset of `ℝᵈ`, `d ≥ 2`,
Lebesgue-almost every level has zero normalized `(d - 1)`-dimensional
Hausdorff measure on its critical part.

Math Workspace anchor: h-430484666b24fa51
-/
theorem criticalScalarLevelFiber_area_ae_zero {d : ℕ} (hd : 2 ≤ d)
    {f : 𝔼[d] → ℝ} {U : Set 𝔼[d]} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      normalizedHausdorffMeasure (d - 1) (scalarCriticalPoints f U ∩ f ⁻¹' {t}) = 0 := by
  obtain ⟨K, hCompact, hUnion⟩ := scalarCriticalPoints_isSigmaCompact hU hF
  have hK (n : ℕ) : K n ⊆ scalarCriticalPoints f U := hUnion ▸ subset_iUnion K n
  have hAE := ae_all_iff.2 (fun n =>
    compactCriticalScalarFiber_hausdorff_ae_zero hd hU hF (hCompact n) (hK n))
  filter_upwards [hAE] with t ht
  rw [normalizedHausdorffMeasure, smul_apply, ← hUnion, iUnion_inter]
  rw [measure_iUnion_null_iff.2 ht, smul_zero]

end MathLibrary.GeometricMeasureTheory
