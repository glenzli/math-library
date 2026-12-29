import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The product parameter measure, with each unoriented normal counted once. -/
noncomputable def crofton_joint_parameter_measure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ico 0 Real.pi)).prod volume

/-- The actual pairs for which the line meets the specified planar set. -/
def crofton_swept_parameters (Z : Set Plane) : Set (ℝ × ℝ) :=
  {p | (crofton_line_fiber Z (crofton_normal p.1) p.2).Nonempty}

/-- One offset band over the actual normal-angle parametrization. -/
def crofton_sweep_band (x : Plane) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2 - crofton_projection (crofton_normal p.1) x| ≤ r}

private theorem crofton_sweep_band_measurable (x : Plane) (r : ℝ) :
    MeasurableSet (crofton_sweep_band x r) := by
  have hNormal : Continuous (fun p : ℝ × ℝ => crofton_normal p.1) :=
    continuous_crofton_normal.comp continuous_fst
  have hProjection : Continuous (fun p : ℝ × ℝ => crofton_projection (crofton_normal p.1) x) := by
    unfold crofton_projection
    exact hNormal.inner (show Continuous (fun _ : ℝ × ℝ => x) from continuous_const)
  have hClosed : IsClosed (crofton_sweep_band x r) :=
    isClosed_le (continuous_snd.sub hProjection).abs continuous_const
  exact hClosed.measurableSet

/-- Each band has the product of the actual half-circle measure and its
offset length. -/
theorem crofton_sweep_band_measure (x : Plane) (r : ℝ) :
    crofton_joint_parameter_measure (crofton_sweep_band x r) =
      ENNReal.ofReal (2 * r) * ENNReal.ofReal Real.pi := by
  have hSection (θ : ℝ) :
      Prod.mk θ ⁻¹' crofton_sweep_band x r =
        Icc (crofton_projection (crofton_normal θ) x - r)
          (crofton_projection (crofton_normal θ) x + r) := by
    ext t
    change |t - crofton_projection (crofton_normal θ) x| ≤ r ↔ _
    rw [abs_le, mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  unfold crofton_joint_parameter_measure
  rw [Measure.prod_apply (crofton_sweep_band_measurable x r)]
  simp_rw [hSection, Real.volume_Icc,
    show ∀ c : ℝ, c + r - (c - r) = 2 * r from fun c => by ring]
  rw [lintegral_const, restrict_apply_univ, Real.volume_Ico, sub_zero]

private theorem crofton_null_diameter_cover (Z : Set Plane) (hZ : μH[1] Z = 0)
    {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ T : ℕ → Set Plane, Z ⊆ ⋃ j, T j ∧
      (∀ j, ediam (T j) ≤ 1) ∧ (∑' j, ediam (T j)) < b := by
  classical
  rw [hausdorffMeasure_apply] at hZ
  let cost (δ : ℝ≥0∞) : ℝ≥0∞ :=
    ⨅ (T : ℕ → Set Plane) (_ : Z ⊆ ⋃ j, T j) (_ : ∀ j, ediam (T j) ≤ δ),
      ∑' j, ⨆ _ : (T j).Nonempty, ediam (T j) ^ (1 : ℝ)
  change (⨆ δ > 0, cost δ) = 0 at hZ
  have hInfLe : cost 1 ≤ ⨆ δ > 0, cost δ :=
    le_iSup₂ (f := fun δ _ => cost δ) 1 zero_lt_one
  have hInf : cost 1 < b := by rw [hZ] at hInfLe; exact hInfLe.trans_lt hb
  dsimp only [cost] at hInf
  simp only [iInf_lt_iff] at hInf
  obtain ⟨T, hCover, hDiam, hCost⟩ := hInf
  refine ⟨T, hCover, hDiam, ?_⟩
  have hTerm (j : ℕ) : (⨆ _ : (T j).Nonempty, ediam (T j) ^ (1 : ℝ)) = ediam (T j) := by
    by_cases h : (T j).Nonempty
    · simp only [ciSup_pos h, ENNReal.rpow_one]
    · simp [not_nonempty_iff_eq_empty.mp h]
  simpa only [hTerm] using hCost

/-- The line-hit relation of a planar Hausdorff-null set lies in a Borel null
set of angle-offset parameters. Its countably many swept bands are measured
in the actual half-open-angle product measure. -/
theorem crofton_null_sweep_borel_superset {Z : Set Plane} (hZ : μH[1] Z = 0) :
    ∃ N : Set (ℝ × ℝ), MeasurableSet N ∧ crofton_swept_parameters Z ⊆ N ∧
      crofton_joint_parameter_measure N = 0 := by
  classical
  let δ (n : ℕ) : ℝ≥0∞ := (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
  have hPos (n : ℕ) : 0 < δ n := by simp [δ]
  choose T hCover hDiam hCost using fun n => crofton_null_diameter_cover Z hZ (hPos n)
  let center (n i : ℕ) : Plane := if h : (T n i).Nonempty then h.some else 0
  let radius (n i : ℕ) : ℝ := (ediam (T n i)).toReal
  let bands (n i : ℕ) := crofton_sweep_band (center n i) (radius n i)
  let N := ⋂ n, ⋃ i, bands n i
  have hFinite (n i : ℕ) : ediam (T n i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hDiam n i)
  refine ⟨N, MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    crofton_sweep_band_measurable _ _, ?_, ?_⟩
  · rintro p ⟨z, hz, hSlice⟩
    apply mem_iInter.2
    intro n
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCover n hz)
    have hNonempty : (T n i).Nonempty := ⟨z, hi⟩
    have hCenter : center n i ∈ T n i := by simpa only [center, dif_pos hNonempty] using hNonempty.some_mem
    have hRadial : dist z (center n i) ≤ radius n i := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        ENNReal.toReal_mono (hFinite n i) (edist_le_ediam_of_mem hi hCenter)
    have hSlope := (lipschitzWith_crofton_projection_normal p.1).dist_le_mul z (center n i)
    have hLine : crofton_projection (crofton_normal p.1) z = p.2 := hSlice
    rw [hLine, Real.dist_eq, NNReal.coe_one, one_mul] at hSlope
    exact mem_iUnion.2 ⟨i, hSlope.trans hRadial⟩
  · let C := ENNReal.ofReal 2 * ENNReal.ofReal Real.pi
    have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hVol (n : ℕ) : crofton_joint_parameter_measure N ≤ C * δ n := by
      have hTerm (i : ℕ) : crofton_joint_parameter_measure (bands n i) = C * ediam (T n i) := by
        change crofton_joint_parameter_measure
          (crofton_sweep_band (center n i) (ediam (T n i)).toReal) = _
        rw [crofton_sweep_band_measure, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_toReal (hFinite n i)]
        dsimp [C]
        ac_rfl
      calc
        _ ≤ crofton_joint_parameter_measure (⋃ i, bands n i) := measure_mono (iInter_subset _ n)
        _ ≤ ∑' i, crofton_joint_parameter_measure (bands n i) := measure_iUnion_le _
        _ = C * ∑' i, ediam (T n i) := by simp_rw [hTerm]; rw [ENNReal.tsum_mul_left]
        _ ≤ _ := mul_le_mul_right (hCost n).le _
    have hLimit : Tendsto δ atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hScaled : Tendsto (fun n => C * δ n) atTop (𝓝 0) := by
      simpa only [mul_comm C, zero_mul] using ENNReal.Tendsto.mul_const hLimit (Or.inr hC)
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto hScaled (Eventually.of_forall hVol))

theorem crofton_null_sweep {Z : Set Plane} (hZ : μH[1] Z = 0) :
    crofton_joint_parameter_measure (crofton_swept_parameters Z) = 0 := by
  obtain ⟨N, _, hSub, hNull⟩ := crofton_null_sweep_borel_superset hZ
  exact measure_mono_null hSub hNull

end MathLibrary.GeometricMeasureTheory
