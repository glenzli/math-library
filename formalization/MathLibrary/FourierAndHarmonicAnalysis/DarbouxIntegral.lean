import MathLibrary.Analysis.Darboux
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-!
# Darboux and Bochner integration on a real interval

The upper and lower sums of the project's Darboux integral are the Bochner
integrals of finite measurable step functions. Countably many such bounds
recover the integrand almost everywhere and give the same integral value.
-/

open Finset MeasureTheory Set
open scoped BigOperators Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

open MathLibrary.Analysis
open Filter

noncomputable section

private def halfOpenCell (J : Darboux.Cell) : Set ℝ := Ioc (J.lower 0) (J.upper 0)

private theorem mem_halfOpenCell_iff (J : Darboux.Cell) (x : ℝ) :
    x ∈ halfOpenCell J ↔ (fun _ : Fin 1 => x) ∈ J := by
  refine ⟨fun hx i => ?_, fun hx => hx 0⟩
  simpa only [Fin.eq_zero i] using hx

private theorem exists_halfOpenCell {a b x : ℝ} (P : Darboux.Partition a b)
    (hx : x ∈ Ioc a b) : ∃ J ∈ P.cells, x ∈ halfOpenCell J := by
  cases P with
  | singleton hab => exact (hx.1.not_ge (hx.2.trans hab.ge)).elim
  | ofBoxes hab π hπ =>
    obtain ⟨J, hJ, hxJ⟩ := hπ _ ((mem_halfOpenCell_iff (Darboux.intervalBox hab) x).mp hx)
    exact ⟨J, hJ, (mem_halfOpenCell_iff J x).mpr hxJ⟩

private theorem cell_eq_of_mem {a b x : ℝ} {P : Darboux.Partition a b}
    {J K : Darboux.Cell} (hJ : J ∈ P.cells) (hK : K ∈ P.cells)
    (hxJ : x ∈ halfOpenCell J) (hxK : x ∈ halfOpenCell K) : J = K := by
  cases P with
  | singleton _ => exact (Finset.notMem_empty J hJ).elim
  | ofBoxes _ π _ =>
    exact π.eq_of_mem_of_mem hJ hK ((mem_halfOpenCell_iff J x).mp hxJ)
      ((mem_halfOpenCell_iff K x).mp hxK)

private def partitionStep {a b : ℝ} (P : Darboux.Partition a b)
    (c : Darboux.Cell → ℝ) (x : ℝ) : ℝ :=
  ∑ J ∈ P.cells, (halfOpenCell J).indicator (fun _ => c J) x

private theorem partitionStep_on_cell {a b x : ℝ} {P : Darboux.Partition a b}
    (c : Darboux.Cell → ℝ) {J : Darboux.Cell} (hJ : J ∈ P.cells)
    (hx : x ∈ halfOpenCell J) : partitionStep P c x = c J := by
  classical
  unfold partitionStep
  rw [sum_eq_single J, indicator_of_mem hx]
  · intro K hK hne
    exact indicator_of_notMem (fun hxK => hne (cell_eq_of_mem hK hJ hxK hx)) _
  · exact fun h => (h hJ).elim

private theorem measurable_partitionStep {a b : ℝ} (P : Darboux.Partition a b)
    (c : Darboux.Cell → ℝ) : Measurable (partitionStep P c) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

private theorem integrable_partitionStep {a b : ℝ} (P : Darboux.Partition a b)
    (c : Darboux.Cell → ℝ) : Integrable (partitionStep P c) (volume.restrict (Ioc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact integrable_finset_sum _ fun J _ => (integrable_const (c J)).indicator measurableSet_Ioc

private theorem integral_partitionStep {a b : ℝ} (P : Darboux.Partition a b)
    (c : Darboux.Cell → ℝ) :
    (∫ x, partitionStep P c x ∂volume.restrict (Ioc a b)) =
      ∑ J ∈ P.cells, c J * Darboux.width J := by
  letI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  unfold partitionStep
  rw [integral_finset_sum]
  · refine sum_congr rfl fun J hJ => ?_
    have hsub : halfOpenCell J ⊆ Ioc a b := by
      have h := P.closedCell_subset hJ
      exact Set.Ioc_subset_Ioc (h ⟨le_rfl, J.lower_le_upper 0⟩).1
        (h ⟨J.lower_le_upper 0, le_rfl⟩).2
    have hm : MeasurableSet (halfOpenCell J) := measurableSet_Ioc
    rw [integral_indicator hm, setIntegral_const, Measure.real, Measure.restrict_apply hm,
      Set.inter_eq_left.2 hsub]
    change (volume (Ioc (J.lower 0) (J.upper 0))).toReal • c J = _
    rw [Real.volume_Ioc]
    change (ENNReal.ofReal (Darboux.width J)).toReal • c J = _
    rw [ENNReal.toReal_ofReal (Darboux.width_nonneg J), smul_eq_mul, mul_comm]
  · intro J _
    exact (integrable_const (c J)).indicator measurableSet_Ioc

private theorem norm_of_bounds {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ‖x‖ ≤ ‖a‖ + ‖b‖ := by
  simp only [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

private theorem integrate_of_brackets (μ : Measure ℝ) (f : ℝ → ℝ) (l u : ℕ → ℝ → ℝ) (v : ℝ)
    (hlm : ∀ n, Measurable (l n)) (hum : ∀ n, Measurable (u n))
    (hli : ∀ n, Integrable (l n) μ) (hui : ∀ n, Integrable (u n) μ)
    (hb : ∀ᵐ x ∂μ, ∀ n, l n x ≤ f x ∧ f x ≤ u n x)
    (hlo : ∀ n, (∫ x, l n x ∂μ) ≤ v) (hhi : ∀ n, v ≤ ∫ x, u n x ∂μ)
    (hgap : ∀ n, (∫ x, u n x ∂μ) - (∫ x, l n x ∂μ) ≤ 1 / ((n : ℝ) + 1)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = v := by
  let L (x : ℝ) : ℝ := ⨆ n, l n x
  let U (x : ℝ) : ℝ := ⨅ n, u n x
  have hchain : ∀ᵐ x ∂μ, l 0 x ≤ L x ∧ L x ≤ f x ∧ f x ≤ U x ∧ U x ≤ u 0 x ∧
      ∀ n, l n x ≤ L x ∧ U x ≤ u n x := by
    filter_upwards [hb] with x hx
    have hlx (n : ℕ) : l n x ≤ L x :=
      le_ciSup ⟨f x, by rintro _ ⟨j, rfl⟩; exact (hx j).1⟩ n
    have hux (n : ℕ) : U x ≤ u n x :=
      ciInf_le ⟨f x, by rintro _ ⟨j, rfl⟩; exact (hx j).2⟩ n
    exact ⟨hlx 0, ciSup_le fun n => (hx n).1, le_ciInf fun n => (hx n).2,
      hux 0, fun n => ⟨hlx n, hux n⟩⟩
  have hDom := (hli 0).norm.add (hui 0).norm
  have hL : Integrable L μ := by
    apply hDom.mono' (Measurable.iSup hlm).aestronglyMeasurable
    filter_upwards [hchain] with x hx using
      norm_of_bounds hx.1 (hx.2.1.trans (hx.2.2.1.trans hx.2.2.2.1))
  have hU : Integrable U μ := by
    apply hDom.mono' (Measurable.iInf hum).aestronglyMeasurable
    filter_upwards [hchain] with x hx using
      norm_of_bounds (hx.1.trans (hx.2.1.trans hx.2.2.1)) hx.2.2.2.1
  have hnonneg : 0 ≤ᵐ[μ] (fun x => U x - L x) := by
    filter_upwards [hchain] with x hx using sub_nonneg.mpr (hx.2.1.trans hx.2.2.1)
  have hvanish := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) at hvanish
    simpa only [Nat.cast_add, Nat.cast_one] using hvanish
  have hzero : (∫ x, U x - L x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnonneg)
    apply ge_of_tendsto hε
    refine Filter.Eventually.of_forall fun n => ?_
    calc
      _ ≤ ∫ x, u n x - l n x ∂μ := by
        apply integral_mono_ae (hU.sub hL) ((hui n).sub (hli n))
        filter_upwards [hchain] with x hx using sub_le_sub (hx.2.2.2.2 n).2 (hx.2.2.2.2 n).1
      _ ≤ _ := by rw [integral_sub (hui n) (hli n)]; exact hgap n
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hU.sub hL)).mp hzero
  have hL_eq_f : L =ᵐ[μ] f := by
    filter_upwards [hchain, hz] with x hx hzero_x
    exact le_antisymm hx.2.1 ((hx.2.2.1).trans_eq (sub_eq_zero.mp hzero_x))
  have hf : Integrable f μ := hL.congr hL_eq_f
  have hint (n : ℕ) : (∫ x, l n x ∂μ) ≤ (∫ x, f x ∂μ) ∧
      (∫ x, f x ∂μ) ≤ ∫ x, u n x ∂μ := by
    constructor
    · exact integral_mono_ae (hli n) hf (hb.mono fun _ hx => (hx n).1)
    · exact integral_mono_ae hf (hui n) (hb.mono fun _ hx => (hx n).2)
  refine ⟨hf, le_antisymm (sub_nonpos.mp ?_) (sub_nonpos.mp ?_)⟩
  · exact ge_of_tendsto hε <| Filter.Eventually.of_forall fun n =>
      (sub_le_sub (hint n).2 (hlo n)).trans (hgap n)
  · exact ge_of_tendsto hε <| Filter.Eventually.of_forall fun n =>
      (sub_le_sub (hhi n) (hint n).1).trans (hgap n)

/-- A real Darboux-integrable function on a closed interval is Bochner
interval-integrable, and the two integrals agree. -/
theorem intervalIntegrable_and_integral_eq_of_darboux
    {f : ℝ → ℝ} {a b : ℝ} (h : Darboux.IntegrableOn f a b) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = Darboux.lowerIntegral f a b := by
  obtain ⟨hab, hlo, hhi, heq⟩ := h
  let μ := volume.restrict (Ioc a b)
  have hw (n : ℕ) := (Darboux.integrableOn_iff_exists_partition hab hlo hhi).mp
    ⟨hab, hlo, hhi, heq⟩ (1 / ((n : ℝ) + 1)) (by positivity)
  choose P hgap using hw
  let l n := partitionStep (P n) (Darboux.cellInf f)
  let u n := partitionStep (P n) (Darboux.cellSup f)
  have hb : ∀ᵐ x ∂μ, ∀ n, l n x ≤ f x ∧ f x ≤ u n x := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Ioc a b from ae_restrict_mem measurableSet_Ioc] with x hx n
    obtain ⟨J, hJ, hxJ⟩ := exists_halfOpenCell (P n) hx
    have hsub := Set.image_mono (f := f) ((P n).closedCell_subset hJ)
    have hxClosed : x ∈ Darboux.closedCell J := ⟨hxJ.1.le, hxJ.2⟩
    change partitionStep (P n) (Darboux.cellInf f) x ≤ f x ∧
      f x ≤ partitionStep (P n) (Darboux.cellSup f) x
    rw [partitionStep_on_cell _ hJ hxJ, partitionStep_on_cell _ hJ hxJ]
    exact ⟨Darboux.cellInf_le (hlo.mono hsub) hxClosed, Darboux.le_cellSup (hhi.mono hsub) hxClosed⟩
  have hL (n : ℕ) : (∫ x, l n x ∂μ) = Darboux.lowerSum f (P n) :=
    integral_partitionStep _ _
  have hU (n : ℕ) : (∫ x, u n x ∂μ) = Darboux.upperSum f (P n) :=
    integral_partitionStep _ _
  have hint := integrate_of_brackets μ f l u (Darboux.lowerIntegral f a b)
    (fun n => measurable_partitionStep (P n) _) (fun n => measurable_partitionStep (P n) _)
    (fun n => integrable_partitionStep (P n) _) (fun n => integrable_partitionStep (P n) _) hb
    (fun n => by rw [hL]; exact (Darboux.integrals_between_sums (P n) hlo hhi).1)
    (fun n => by rw [hU, heq]; exact (Darboux.integrals_between_sums (P n) hlo hhi).2.2)
    (fun n => by rw [hU, hL]; exact (hgap n).le)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint.1,
    (intervalIntegral.integral_of_le hab).trans hint.2⟩

/-- A complex function that is Darboux-integrable componentwise is Bochner
interval-integrable, with the Darboux integrals as its real and imaginary parts. -/
theorem complex_intervalIntegrable_and_integral_eq_of_darboux
    {f : ℝ → ℂ} {a b : ℝ}
    (hre : Darboux.IntegrableOn (fun x => (f x).re) a b)
    (him : Darboux.IntegrableOn (fun x => (f x).im) a b) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) =
      ⟨Darboux.lowerIntegral (fun x => (f x).re) a b,
       Darboux.lowerIntegral (fun x => (f x).im) a b⟩ := by
  have hab := hre.1
  obtain ⟨hre_int, hre_eq⟩ := intervalIntegrable_and_integral_eq_of_darboux hre
  obtain ⟨him_int, him_eq⟩ := intervalIntegrable_and_integral_eq_of_darboux him
  have hre' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hre_int
  have him' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp him_int
  have hf : IntegrableOn f (Ioc a b) volume := by
    have h := (hre'.ofReal (𝕜 := ℂ)).add ((him'.ofReal (𝕜 := ℂ)).mul_const Complex.I)
    exact h.congr (Eventually.of_forall fun x => Complex.re_add_im (f x))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf, ?_⟩
  rw [intervalIntegral.integral_of_le hab] at hre_eq him_eq ⊢
  apply Complex.ext
  · exact (integral_re hf).symm.trans hre_eq
  · exact (integral_im hf).symm.trans him_eq

end
end MathLibrary.FourierAndHarmonicAnalysis
