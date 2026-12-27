import MathLibrary.Analysis.MetricCurveLength
import MathLibrary.Analysis.MetricDerivative
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.Analysis.MetricArcLengthParameterization

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ} {g : ℝ → ℝ}

local notation "clock" => variationOnFromTo γ (Icc a b) a
local notation "arcLength" => ENNReal.toReal (eVariationOn γ (Icc a b))
local notation "naturalCurve" => naturalParameterization γ (Icc a b) a

private theorem locallyBoundedVariationOfControl (h : HasIntervalIntegralControlOn γ a b g) :
    LocallyBoundedVariationOn γ (Icc a b) := by
  intro s t hs ht
  exact ne_of_lt <| ((eVariationOn.mono γ inter_subset_right).trans (h.eVariationOn_le hs ht)).trans_lt
    ENNReal.ofReal_lt_top

/-- On the original parameter interval, the variation clock is the length of the prefix. -/
theorem clock_eq_prefix_length {t : ℝ} (ht : t ∈ Icc a b) :
    clock t = (eVariationOn γ (Icc a t)).toReal := by
  rw [variationOnFromTo.eq_of_le γ (Icc a b) ht.1,
    inter_eq_right.mpr (Icc_subset_Icc_right ht.2)]

/-- The curve's integrable control also bounds increments of its length clock. -/
theorem clock_intervalControl (h : HasIntervalIntegralControlOn γ a b g) :
    HasIntervalIntegralControlOn clock a b g := by
  refine ⟨h.integrable, h.nonneg, ?_⟩
  intro s t hs ht hst
  have hLocal := locallyBoundedVariationOfControl h
  have ha := left_mem_Icc.mpr (hs.1.trans hs.2)
  have hMono := variationOnFromTo.monotoneOn hLocal ha hs ht hst
  have hAdd := variationOnFromTo.add hLocal ha hs ht
  have hIncrement : clock t - clock s = variationOnFromTo γ (Icc a b) s t := by
    linarith only [hAdd]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hMono), neg_sub, hIncrement,
    variationOnFromTo.eq_of_le γ (Icc a b) hst, inter_eq_right.mpr (Icc_subset_Icc hs.1 ht.2)]
  exact h.length_toReal_le hs ht hst

/-- The accumulated length is continuous on the original closed interval. -/
theorem clock_continuousOn (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    ContinuousOn clock (Icc a b) := by
  simpa only [uIcc_of_le hab] using ((clock_intervalControl h).absolutelyContinuousOnInterval hab).continuousOn

/-- Each original time has a length parameter in the closed interval from zero to total length. -/
theorem clock_mem_Icc (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) {t : ℝ}
    (ht : t ∈ Icc a b) : clock t ∈ Icc 0 arcLength := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hMono := variationOnFromTo.monotoneOn (locallyBoundedVariationOfControl h) ha
  exact ⟨(variationOnFromTo.self γ (Icc a b) a) ▸ hMono ha ht ht.1,
    (clock_eq_prefix_length (γ := γ) hb) ▸ hMono ht hb ht.2⟩

/-- The continuous length clock attains every value between zero and the total length. -/
theorem clock_image (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    clock '' Icc a b = Icc 0 arcLength := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact clock_mem_Icc h hab ht
  · have hValues := intermediate_value_Icc hab (clock_continuousOn h hab)
    rwa [variationOnFromTo.self γ (Icc a b) a,
      clock_eq_prefix_length (γ := γ) (right_mem_Icc.mpr hab)] at hValues

private theorem lipschitzOnWith_of_unit_length {f : ℝ → X} {S : Set ℝ} (h : HasUnitSpeedOn f S) :
    LipschitzOnWith 1 f S := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t with H
  · rw [dist_comm (f s) (f t), dist_comm s t]
    exact H t ht s hs (le_of_not_ge hst)
  have hVariation := h hs ht
  have hDist := eVariationOn.edist_le f
    (show s ∈ S ∩ Icc s t from ⟨hs, left_mem_Icc.mpr hst⟩)
    (show t ∈ S ∩ Icc s t from ⟨ht, right_mem_Icc.mpr hst⟩)
  rw [hVariation, NNReal.coe_one, one_mul, edist_dist] at hDist
  have hReal := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst)).mp hDist
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hReal

/-- Mathlib's natural parameterization on the length interval recovers the original curve.
It is 1-Lipschitz, and its variation is the length of each parameter subinterval. -/
theorem natural_factor_properties (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    LipschitzOnWith 1 naturalCurve (Icc 0 arcLength) ∧
      EqOn (naturalCurve ∘ clock) γ (Icc a b) ∧
      HasUnitSpeedOn naturalCurve (Icc 0 arcLength) := by
  have hLocal := locallyBoundedVariationOfControl h
  have ha := left_mem_Icc.mpr hab
  have hUnit := has_unit_speed_naturalParameterization γ hLocal ha
  rw [clock_image h hab] at hUnit
  exact ⟨lipschitzOnWith_of_unit_length hUnit,
    fun _ ht => edist_eq_zero.mp (edist_naturalParameterization_eq_zero hLocal ha ht), hUnit⟩

/-- The length of a subinterval in the new parameterization equals the time elapsed. -/
theorem natural_factor_subinterval_length (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b)
    {v₁ v₂ : ℝ} (h₁ : v₁ ∈ Icc 0 arcLength) (h₂ : v₂ ∈ Icc 0 arcLength) :
    eVariationOn naturalCurve (Icc v₁ v₂) = ENNReal.ofReal (v₂ - v₁) := by
  have hLength := (natural_factor_properties h hab).2.2 h₁ h₂
  simpa only [NNReal.coe_one, one_mul, inter_eq_right.mpr (Icc_subset_Icc h₁.1 h₂.2)] using hLength

private theorem subtypeFactor_eq_natural (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b)
    {η : Icc (0 : ℝ) arcLength → X}
    (hFactor : ∀ t : Icc a b, η ⟨clock t, clock_mem_Icc h hab t.property⟩ = γ t) :
    η = fun v : Icc (0 : ℝ) arcLength => naturalCurve (v : ℝ) := by
  funext v
  have hv : (v : ℝ) ∈ clock '' Icc a b :=
    (congrArg (fun S : Set ℝ => (v : ℝ) ∈ S) (clock_image h hab)).mpr v.property
  obtain ⟨t, ht, hEq⟩ := hv
  have hTyped : (⟨clock t, clock_mem_Icc h hab ht⟩ : Icc (0 : ℝ) arcLength) = v := Subtype.ext hEq
  calc
    η v = η ⟨clock t, clock_mem_Icc h hab ht⟩ := congrArg η hTyped.symm
    _ = γ t := hFactor ⟨t, ht⟩
    _ = naturalCurve (clock t) := ((natural_factor_properties h hab).2.1 ht).symm
    _ = naturalCurve v := congrArg naturalCurve hEq

/-- Exactly one 1-Lipschitz curve with domain the arclength interval factors the original curve. -/
theorem existsUnique_lipschitz_factor (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    ∃! η : Icc (0 : ℝ) arcLength → X, LipschitzWith 1 η ∧
      ∀ t : Icc a b, η ⟨clock t, clock_mem_Icc h hab t.property⟩ = γ t := by
  have hNat := natural_factor_properties h hab
  exact ⟨fun v : Icc (0 : ℝ) arcLength => naturalCurve (v : ℝ),
    ⟨fun u v => hNat.1 u.property v.property, fun t => hNat.2.1 t.property⟩,
    fun _ hη => subtypeFactor_eq_natural h hab hη.2⟩

/-- Every factor on the length subtype has the prescribed length on each subtype subinterval. -/
theorem subtype_factor_subinterval_length (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b)
    {η : Icc (0 : ℝ) arcLength → X}
    (hFactor : ∀ t : Icc a b, η ⟨clock t, clock_mem_Icc h hab t.property⟩ = γ t)
    (v₁ v₂ : Icc (0 : ℝ) arcLength) :
    eVariationOn η (Icc v₁ v₂) = ENNReal.ofReal ((v₂ : ℝ) - (v₁ : ℝ)) := by
  rw [subtypeFactor_eq_natural h hab hFactor]
  let project : Icc (0 : ℝ) arcLength → ℝ := Subtype.val
  have hMonotone : Monotone project := fun _ _ hOrder => hOrder
  have hImage : project '' Icc v₁ v₂ = Icc (v₁ : ℝ) (v₂ : ℝ) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hy
      exact ⟨⟨y, ⟨v₁.property.1.trans hy.1, hy.2.trans v₂.property.2⟩⟩, hy, rfl⟩
  change eVariationOn (naturalCurve ∘ project) (Icc v₁ v₂) = _
  rw [eVariationOn.comp_eq_of_monotoneOn naturalCurve project (hMonotone.monotoneOn (Icc v₁ v₂)), hImage]
  exact natural_factor_subinterval_length h hab v₁.property v₂.property

/-- When total length is zero, the length interval is a singleton and the original curve is constant. -/
theorem zero_length_degeneracy (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b)
    (hZero : arcLength = 0) : Icc (0 : ℝ) arcLength = {0} ∧ EqOn γ (fun _ => γ a) (Icc a b) := by
  refine ⟨by rw [hZero, Icc_self], ?_⟩
  intro t ht
  have hClock := clock_mem_Icc h hab ht
  rw [hZero] at hClock
  have htZero : clock t = 0 := le_antisymm hClock.2 hClock.1
  exact (edist_eq_zero.mp (variationOnFromTo.edist_zero_of_eq_zero (locallyBoundedVariationOfControl h)
    (left_mem_Icc.mpr hab) ht htZero)).symm

/-- The natural factor has metric difference quotient converging to one almost everywhere. -/
theorem natural_factor_ae_metric_speed_one (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    ∀ᵐ v ∂volume.restrict (Ioo 0 arcLength),
      Tendsto (fun r : ℝ => dist (naturalCurve (v + r)) (naturalCurve v) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ v + r ∈ Icc 0 arcLength}] 0) (𝓝 1) := by
  refine ae_metric_speed_one_of_unit_length ENNReal.toReal_nonneg
    (hasIntervalIntegralControlOn_const_of_lipschitzOnWith (natural_factor_properties h hab).1) ?_
  intro _ _ h₁ h₂ _
  exact natural_factor_subinterval_length h hab h₁ h₂

private theorem tendsto_metric_quotient_on_subtype {L v : ℝ} (hv : v ∈ Icc 0 L) (f : ℝ → X)
    (h : Tendsto (fun r : ℝ => dist (f (v + r)) (f v) / |r|)
      (𝓝[{r : ℝ | r ≠ 0 ∧ v + r ∈ Icc 0 L}] 0) (𝓝 1)) :
    Tendsto (fun w : Icc (0 : ℝ) L => dist (f w) (f v) / |(w : ℝ) - v|)
      (𝓝[≠] (⟨v, hv⟩ : Icc (0 : ℝ) L)) (𝓝 1) := by
  let base : Icc (0 : ℝ) L := ⟨v, hv⟩
  let increment (w : Icc (0 : ℝ) L) := (w : ℝ) - v
  have hAdd (w : Icc (0 : ℝ) L) : v + increment w = (w : ℝ) := by
    dsimp [increment]
    ring
  have hIncrement : Tendsto increment (𝓝[≠] base)
      (𝓝[{r : ℝ | r ≠ 0 ∧ v + r ∈ Icc 0 L}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hContinuous : Continuous increment := continuous_subtype_val.sub continuous_const
      simpa only [increment, base, sub_self] using
        (hContinuous.continuousAt (x := base)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {base}ᶜ))
    · filter_upwards [self_mem_nhdsWithin (s := {base}ᶜ)] with w hw
      have hNe : w ≠ base := by simpa only [mem_compl_iff, mem_singleton_iff] using hw
      refine ⟨sub_ne_zero.mpr (fun he => hNe (Subtype.ext he)), ?_⟩
      simpa only [hAdd] using w.property
  refine (h.comp hIncrement).congr ?_
  intro w
  change dist (f (v + increment w)) (f v) / |increment w| =
    dist (f (w : ℝ)) (f v) / |increment w|
  rw [hAdd]

/-- On the actual length subtype, every factor of the original curve has metric speed one
almost everywhere with respect to parameter time. -/
theorem subtype_factor_ae_metric_speed_one (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b)
    {η : Icc (0 : ℝ) arcLength → X}
    (hFactor : ∀ t : Icc a b, η ⟨clock t, clock_mem_Icc h hab t.property⟩ = γ t) :
    ∀ᵐ v ∂volume.restrict (Ioo 0 arcLength), ∀ hv : v ∈ Icc 0 arcLength,
      Tendsto (fun w : Icc (0 : ℝ) arcLength => dist (η w) (η ⟨v, hv⟩) / |(w : ℝ) - v|)
        (𝓝[≠] (⟨v, hv⟩ : Icc (0 : ℝ) arcLength)) (𝓝 1) := by
  rw [subtypeFactor_eq_natural h hab hFactor]
  filter_upwards [natural_factor_ae_metric_speed_one h hab] with v hSpeed
  intro hv
  exact tendsto_metric_quotient_on_subtype hv naturalCurve hSpeed

/-- A curve with an integrable interval control has a unique 1-Lipschitz factor
through its length clock. On the closed length interval, each subinterval has
length equal to its elapsed parameter time and the metric speed is one almost everywhere.

Math Workspace anchor: h-5c870cb01d4b533b Arc length factorization and unit metric speed.
-/
theorem existsUnique_arclength_factor (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    ∃! η : Icc (0 : ℝ) arcLength → X, LipschitzWith 1 η ∧
      (∀ t : Icc a b, η ⟨clock t, clock_mem_Icc h hab t.property⟩ = γ t) ∧
      (∀ v₁ v₂ : Icc (0 : ℝ) arcLength,
        eVariationOn η (Icc v₁ v₂) = ENNReal.ofReal ((v₂ : ℝ) - (v₁ : ℝ))) ∧
      (∀ᵐ v ∂volume.restrict (Ioo 0 arcLength), ∀ hv : v ∈ Icc 0 arcLength,
        Tendsto (fun w : Icc (0 : ℝ) arcLength => dist (η w) (η ⟨v, hv⟩) / |(w : ℝ) - v|)
          (𝓝[≠] (⟨v, hv⟩ : Icc (0 : ℝ) arcLength)) (𝓝 1)) := by
  obtain ⟨η, hη, hUnique⟩ := existsUnique_lipschitz_factor h hab
  exact ⟨η, ⟨hη.1, hη.2, subtype_factor_subinterval_length h hab hη.2,
    subtype_factor_ae_metric_speed_one h hab hη.2⟩, fun f hf => hUnique f ⟨hf.1, hf.2.1⟩⟩

end
end MathLibrary.Analysis.MetricArcLengthParameterization
