import MathLibrary.Analysis.Banach.BanachCrossingSaturation
import MathLibrary.Analysis.CrossingCountIntegrals
import MathLibrary.Analysis.Banach.CrossingMultiplicityMeasurable
import MathLibrary.Analysis.Banach.MetricCurveDyadicGrid
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.MonotoneConvergence

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

variable {a b : ℝ}

private def dyadic_exceptional_values (f : ℝ → ℝ) (hab : a < b) : Set ℝ :=
  ((({f a} : Set ℝ) ∪ {f b}) ∪ (f '' {t ∈ Ioo a b | IsLocalExtrOn f (Icc a b) t})) ∪
    ⋃ n : ℕ, (f ∘ (MetricCurveGrid.dyadic hab n).node) ''
      Iic (MetricCurveGrid.dyadic hab n).segmentCount

private theorem countable_dyadic_exceptional_values (f : ℝ → ℝ) (hab : a < b) :
    (dyadic_exceptional_values f hab).Countable := by
  refine (((countable_singleton (f a)).union (countable_singleton (f b))).union
    (countable_interior_local_extremal_values f a b)).union ?_
  exact countable_iUnion fun n =>
    (Set.to_countable (Iic (MetricCurveGrid.dyadic hab n).segmentCount)).image _

private theorem avoids_dyadic_nodes {f : ℝ → ℝ} {hab : a < b} {y : ℝ}
    (hy : y ∉ dyadic_exceptional_values f hab) (n : ℕ) :
    ∀ i ∈ Iic (MetricCurveGrid.dyadic hab n).segmentCount,
      f ((MetricCurveGrid.dyadic hab n).node i) ≠ y := by
  intro i hi hValue
  exact hy (Or.inr (mem_iUnion.mpr ⟨n, i, hi, hValue⟩))

private def dyadic_crossing_integrand (f : ℝ → ℝ) (hab : a < b) (n : ℕ) (y : ℝ) : ℝ≥0∞ :=
  (strict_crossing_count (f ∘ (MetricCurveGrid.dyadic hab n).node)
    (MetricCurveGrid.dyadic hab n).segmentCount y).toENNReal

private theorem dyadic_crossing_integrand_eq_sum (f : ℝ → ℝ) (hab : a < b) (n : ℕ) :
    dyadic_crossing_integrand f hab n = fun y : ℝ =>
      ∑ i ∈ Finset.range (MetricCurveGrid.dyadic hab n).segmentCount,
        (uIoo (f ((MetricCurveGrid.dyadic hab n).node i))
          (f ((MetricCurveGrid.dyadic hab n).node (i + 1)))).indicator (1 : ℝ → ℝ≥0∞) y := by
  funext y
  exact toENNReal_strict_crossing_count
    (f ∘ (MetricCurveGrid.dyadic hab n).node) (MetricCurveGrid.dyadic hab n).segmentCount y

private theorem measurable_dyadic_crossing_integrand (f : ℝ → ℝ) (hab : a < b) (n : ℕ) :
    Measurable (dyadic_crossing_integrand f hab n) := by
  rw [dyadic_crossing_integrand_eq_sum]
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioo

private theorem dyadic_crossing_integrand_le_succ {f : ℝ → ℝ} {hab : a < b} {y : ℝ}
    (hy : y ∉ dyadic_exceptional_values f hab) (n : ℕ) :
    dyadic_crossing_integrand f hab n y ≤ dyadic_crossing_integrand f hab (n + 1) y := by
  let embed (i : ℕ) := 2 * i
  have orderedEmbed : StrictMonoOn embed (Iic (MetricCurveGrid.dyadic hab n).segmentCount) :=
    fun _ _ _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have indexBound (i : ℕ) (hi : i ∈ Iic (MetricCurveGrid.dyadic hab n).segmentCount) :
      embed i ≤ (MetricCurveGrid.dyadic hab (n + 1)).segmentCount := by
    change i ≤ 2 ^ n at hi
    change 2 * i ≤ 2 ^ (n + 1)
    rw [pow_succ, Nat.mul_comm (2 ^ n) 2]
    exact Nat.mul_le_mul_left 2 hi
  have refinement := strict_crossing_count_le_ordered_refinement
    (v := f ∘ (MetricCurveGrid.dyadic hab (n + 1)).node)
    (j := embed) orderedEmbed indexBound (avoids_dyadic_nodes hy (n + 1))
  have agrees : (f ∘ (MetricCurveGrid.dyadic hab (n + 1)).node) ∘ embed =
      f ∘ (MetricCurveGrid.dyadic hab n).node := by
    funext i
    exact congrArg f (MetricCurveGrid.dyadic_refinement_node hab n i)
  rw [agrees] at refinement
  exact ENat.toENNReal_mono refinement

private theorem iSup_dyadic_crossing_integrand {f : ℝ → ℝ} {hab : a < b}
    (hf : ContinuousOn f (Icc a b)) {y : ℝ} (hy : y ∉ dyadic_exceptional_values f hab) :
    (⨆ n : ℕ, dyadic_crossing_integrand f hab n y) =
      (({t ∈ Icc a b | f t = y}).encard).toENNReal := by
  let fiberCard := ({t ∈ Icc a b | f t = y}).encard
  apply le_antisymm
  · refine iSup_le fun n => ENat.toENNReal_mono ?_
    exact strict_crossing_count_le_fiber_encard hf (MetricCurveGrid.dyadic hab n).ordered
      (MetricCurveGrid.dyadic hab n).mem_interval y
  · have notLeft : f a ≠ y := fun h =>
      hy (Or.inl (Or.inl (Or.inl (mem_singleton_iff.mpr h.symm))))
    have notRight : f b ≠ y := fun h =>
      hy (Or.inl (Or.inl (Or.inr (mem_singleton_iff.mpr h.symm))))
    have notExtremal : y ∉ f '' {t ∈ Ioo a b | IsLocalExtrOn f (Icc a b) t} :=
      fun h => hy (Or.inl (Or.inr h))
    have finiteLower (k : ℕ) (hk : (k : ℕ∞) ≤ fiberCard) :
        (k : ℝ≥0∞) ≤ ⨆ n : ℕ, dyadic_crossing_integrand f hab n y := by
      obtain ⟨δ, hδ, enough⟩ :=
        strict_crossing_count_ge_on_sufficiently_dense_grids hf notLeft notRight notExtremal k hk
      obtain ⟨n, hn⟩ := ((tendsto_order.mp (MetricCurveGrid.dyadic_mesh_tendsto_zero hab)).2 δ hδ).exists
      have proximity (x : ℝ) (hx : x ∈ Icc a b) :
          ∃ i ≤ (MetricCurveGrid.dyadic hab n).segmentCount,
            dist ((MetricCurveGrid.dyadic hab n).node i) x < δ := by
        obtain ⟨i, hi, hd⟩ := MetricCurveGrid.exists_dyadic_node_dist_le_mesh hab n hx
        exact ⟨i, hi, hd.trans_lt hn⟩
      have atStage : (k : ℝ≥0∞) ≤ dyadic_crossing_integrand f hab n y := by
        simpa only [ENat.toENNReal_coe] using
          ENat.toENNReal_mono (enough (MetricCurveGrid.dyadic hab n) proximity (avoids_dyadic_nodes hy n))
      exact atStage.trans (le_iSup (fun j : ℕ => dyadic_crossing_integrand f hab j y) n)
    change fiberCard.toENNReal ≤ _
    by_cases hInfinite : fiberCard = ⊤
    · rw [hInfinite, ENat.toENNReal_top, ← ENNReal.iSup_natCast]
      exact iSup_le fun k => finiteLower k (by simp [hInfinite])
    · have hFinite : (fiberCard.toNat : ℕ∞) = fiberCard := ENat.coe_toNat_eq_self.mpr hInfinite
      calc
        fiberCard.toENNReal = (fiberCard.toNat : ℝ≥0∞) := by
          rw [← ENat.toENNReal_coe, hFinite]
        _ ≤ _ := finiteLower fiberCard.toNat hFinite.le

private theorem lintegral_singleton_level_multiplicity_eq_zero (f : ℝ → ℝ) (a : ℝ) :
    (∫⁻ y : ℝ, (({t ∈ Icc a a | f t = y}).encard).toENNReal) = 0 := by
  have nullHeight : volume ({f a} : Set ℝ) = 0 := by simp
  have zeroAE :
      (fun y : ℝ => (({t ∈ Icc a a | f t = y}).encard).toENNReal) =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp nullHeight] with y hy
    have noFiber : {t ∈ Icc a a | f t = y} = ∅ := by
      ext t
      simp only [Icc_self, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hValue⟩
      exact hy hValue.symm
    change (({t ∈ Icc a a | f t = y}).encard).toENNReal = 0
    rw [noFiber, encard_empty, ENat.toENNReal_zero]
  rw [lintegral_congr_ae zeroAE]
  change (∫⁻ _ : ℝ, (0 : ℝ≥0∞)) = 0
  exact lintegral_zero

/-- Banach's indicatrix identity for a continuous real function on a closed
interval, including infinite variation and a singleton parameter interval.

Math Workspace anchor: h-34d29645737852e3 The Banach indicatrix formula and its absolutely continuous case.
-/
theorem banach_indicatrix {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Measurable (fun y : ℝ => (({t ∈ Icc a b | f t = y}).encard).toENNReal) ∧
    eVariationOn f (Icc a b) =
      ∫⁻ y : ℝ, (({t ∈ Icc a b | f t = y}).encard).toENNReal := by
  refine ⟨measurable_level_multiplicity hf, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hStrict
  · rw [lintegral_singleton_level_multiplicity_eq_zero, Icc_self]
    exact eVariationOn.subsingleton f subsingleton_singleton
  · have outsideAE : ∀ᵐ y : ℝ ∂volume, y ∉ dyadic_exceptional_values f hStrict :=
      measure_eq_zero_iff_ae_notMem.mp
        ((countable_dyadic_exceptional_values f hStrict).measure_zero volume)
    have pointwiseAE :
        (fun y : ℝ => ⨆ n : ℕ, dyadic_crossing_integrand f hStrict n y) =ᵐ[volume]
          (fun y : ℝ => (({t ∈ Icc a b | f t = y}).encard).toENNReal) :=
      outsideAE.mono fun _ hy => iSup_dyadic_crossing_integrand hf hy
    have monotoneStepAE (n : ℕ) : ∀ᵐ y : ℝ ∂volume,
        dyadic_crossing_integrand f hStrict n y ≤ dyadic_crossing_integrand f hStrict (n + 1) y :=
      outsideAE.mono fun _ hy => dyadic_crossing_integrand_le_succ hy n
    have integralMonotone :
        Monotone (fun n : ℕ => ∫⁻ y : ℝ, dyadic_crossing_integrand f hStrict n y) :=
      monotone_nat_of_le_succ fun n => lintegral_mono_ae (monotoneStepAE n)
    have integralAtStage (n : ℕ) :
        (∫⁻ y : ℝ, dyadic_crossing_integrand f hStrict n y) =
          ENNReal.ofReal ((MetricCurveGrid.dyadic hStrict n).polygonalLength f) := by
      rw [dyadic_crossing_integrand_eq_sum]
      simpa only [MetricCurveGrid.polygonalLength, Real.dist_eq] using
        lintegral_strict_crossings_eq_sum_abs f (MetricCurveGrid.dyadic hStrict n).node
          (MetricCurveGrid.dyadic hStrict n).segmentCount
    have variationLimit :
        Tendsto (fun n : ℕ => ∫⁻ y : ℝ, dyadic_crossing_integrand f hStrict n y)
          atTop (𝓝 (eVariationOn f (Icc a b))) := by
      rw [funext integralAtStage]
      exact MetricCurveGrid.tendsto_polygonalLength_of_mesh_tendsto_zero hf
        (MetricCurveGrid.dyadic hStrict) (MetricCurveGrid.dyadic_mesh_tendsto_zero hStrict)
    calc
      eVariationOn f (Icc a b) =
          ⨆ n : ℕ, ∫⁻ y : ℝ, dyadic_crossing_integrand f hStrict n y :=
        tendsto_nhds_unique variationLimit (tendsto_atTop_iSup integralMonotone)
      _ = ∫⁻ y : ℝ, ⨆ n : ℕ, dyadic_crossing_integrand f hStrict n y :=
        (lintegral_iSup_ae (measurable_dyadic_crossing_integrand f hStrict) monotoneStepAE).symm
      _ = ∫⁻ y : ℝ, (({t ∈ Icc a b | f t = y}).encard).toENNReal :=
        lintegral_congr_ae pointwiseAE


end
end MathLibrary.Analysis
