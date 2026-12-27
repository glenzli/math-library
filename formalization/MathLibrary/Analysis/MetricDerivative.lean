import MathLibrary.Analysis.MetricCurveDistanceReadouts
import MathLibrary.Analysis.MetricDerivativeFromReadouts
import MathLibrary.Analysis.MetricSpeedLength

namespace MathLibrary.Analysis

open Filter Set MeasureTheory MetricCurveDistanceReadouts
open scoped ENNReal Topology

/-- A curve with integrable interval control has an a.e. metric derivative. Its
measurable representative is the least integrable interval control, and its
integral on each closed subinterval is the extended length of that subcurve.

Math Workspace anchor: h-d9fdfb3c73d29b36 Metric derivative, minimal integrable control, and the length integral.
-/
theorem exists_measurable_metric_speed {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (h : HasIntervalIntegralControlOn γ a b g) :
    ∃ m : ℝ → ℝ, Measurable m ∧ HasIntervalIntegralControlOn γ a b m ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Tendsto (fun r : ℝ => dist (γ (t + r)) (γ t) / |r|)
          (𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0) (𝓝 (m t))) ∧
      (∀ c : ℝ → ℝ, HasIntervalIntegralControlOn γ a b c → m ≤ᵐ[volume.restrict (Ioo a b)] c) ∧
      (∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        eVariationOn γ (Icc s t) = ENNReal.ofReal (∫ r in s..t, m r)) := by
  obtain ⟨q, hq⟩ := exists_dense_image_sequence h hab
  let point (i : ℕ) : X := (q i : X)
  let m := readoutSpeed γ a b point
  have hControl : HasIntervalIntegralControlOn γ a b m := readoutSpeed_intervalControl h hab hq
  have hSpeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun r : ℝ => dist (γ (t + r)) (γ t) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0) (𝓝 (m t)) := by
    have hReadout := ae_readoutSpeed_spec h point
    rw [ae_restrict_iff' measurableSet_Ioo] at hReadout ⊢
    filter_upwards [hReadout, hControl.integrable.ae_hasDerivAt_integral] with t hs hp
    intro ht
    have htUnordered : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨ht.1.le, ht.2.le⟩
    have derivativePrimitive : HasDerivAt (fun s => ∫ r in a..s, m r) (m t) t :=
      hp htUnordered a left_mem_uIcc
    let u (i : ℕ) (s : ℝ) := dist (γ s) (point i)
    obtain ⟨hDeriv, hSup, _⟩ := hs ht
    have hBdd : BddAbove (range fun i : ℕ => |deriv (u i) t|) :=
      ⟨m t, by rintro _ ⟨i, rfl⟩; exact (hDeriv i).2⟩
    have hLUB : IsLUB (range fun i : ℕ => |deriv (u i) t|) (m t) := by
      change IsLUB (range fun i : ℕ => |deriv (u i) t|) (readoutSpeed γ a b point t)
      rw [hSup]
      exact isLUB_ciSup hBdd
    exact metric_distance_quotient_tendsto_from_readouts ht hControl derivativePrimitive
      u (fun i => deriv (u i) t) (fun i s _ => abs_dist_sub_le _ _ _) (fun i => (hDeriv i).1) hLUB
  exact ⟨m, measurable_readoutSpeed γ a b point, hControl, hSpeed,
    fun c hc => hc.ae_metric_speed_le hSpeed,
    fun {_ _} hs ht hst => hControl.eVariationOn_eq_integral_of_ae_metric_speed hSpeed hs ht hst⟩

/-- If the length of every subinterval is its parameter length, the metric
speed of a curve with interval-integral control is one almost everywhere. -/
theorem ae_metric_speed_one_of_unit_length {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (h : HasIntervalIntegralControlOn γ a b g)
    (hLength : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun r : ℝ => dist (γ (t + r)) (γ t) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0) (𝓝 1) := by
  obtain ⟨m, _, hControl, hSpeed, _, hIntegral⟩ := exists_measurable_metric_speed hab h
  let F (s : ℝ) := ∫ z in a..s, m z
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hPrimitiveValue (s : ℝ) (hs : s ∈ Icc a b) : F s = s - a := by
    have hNonneg : 0 ≤ F s := dist_nonneg.trans (hControl.dist_le ha hs hs.1)
    have hEq : ENNReal.ofReal (F s) = ENNReal.ofReal (s - a) :=
      (hIntegral ha hs hs.1).symm.trans (hLength ha hs hs.1)
    exact (ENNReal.ofReal_eq_ofReal_iff hNonneg (sub_nonneg.mpr hs.1)).mp hEq
  rw [ae_restrict_iff' measurableSet_Ioo] at hSpeed ⊢
  filter_upwards [hSpeed, hControl.integrable.ae_hasDerivAt_integral] with t hLimit hDeriv
  intro ht
  have htUnordered : t ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨ht.1.le, ht.2.le⟩
  have hDerivF : HasDerivAt F (m t) t := hDeriv htUnordered a left_mem_uIcc
  have hLocal : F =ᶠ[𝓝 t] fun s => s - a := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hPrimitiveValue s (Ioo_subset_Icc_self hs)
  have hOneF : HasDerivAt F 1 t :=
    ((hasDerivAt_id t).sub_const a).congr_of_eventuallyEq hLocal
  simpa only [hDerivF.unique hOneF] using hLimit ht

end MathLibrary.Analysis
