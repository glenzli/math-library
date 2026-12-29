import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.CountableRegularCoarea
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.WithDensity

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The actual normalized Hausdorff integral of the weight divided by the gradient on the regular fiber. -/
noncomputable def scalarRegularPushforwardDensity {m : ℕ} (u : 𝔼[m+1] → ℝ) (U : Set 𝔼[m+1])
    (a : 𝔼[m+1] → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in scalarRegularPoints u U ∩ u ⁻¹' {t}, a x / ENNReal.ofReal ‖∇ u x‖ ∂(normalizedHausdorffMeasure m)

private noncomputable def scalarDomainExtension {d : ℕ} (u : 𝔼[d] → ℝ) (U : Set 𝔼[d]) : 𝔼[d] → ℝ := by
  classical
  exact U.piecewise u (fun _ => 0)

private theorem scalarDomainExtension_eq {d : ℕ} {u : 𝔼[d] → ℝ} {U : Set 𝔼[d]} {x : 𝔼[d]} (hx : x ∈ U) :
    scalarDomainExtension u U x = u x := by
  classical
  exact piecewise_eq_of_mem U u (fun _ => 0) hx

private theorem measurable_scalarDomainExtension {d : ℕ} {u : 𝔼[d] → ℝ} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hu : ContinuousOn u U) : Measurable (scalarDomainExtension u U) := by
  classical
  exact hu.measurable_piecewise continuous_const.continuousOn hU.measurableSet

private theorem scalarDomainExtension_inter_preimage {d : ℕ} {u : 𝔼[d] → ℝ} {U S : Set 𝔼[d]} (hSU : S ⊆ U)
    (B : Set ℝ) : S ∩ (scalarDomainExtension u U) ⁻¹' B = S ∩ u ⁻¹' B := by
  ext x
  simp only [mem_inter_iff, mem_preimage]
  exact and_congr_right fun hx => by rw [scalarDomainExtension_eq (hSU hx)]

private theorem scalarDomainExtension_ae_eq {d : ℕ} {u : 𝔼[d] → ℝ} {U S : Set 𝔼[d]}
    (μ : Measure 𝔼[d]) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    scalarDomainExtension u U =ᵐ[μ.restrict S] u := by
  filter_upwards [ae_restrict_mem hS (μ := μ)] with x hx
  exact scalarDomainExtension_eq (hSU hx)

private theorem scalarDomain_map_restrict_apply {d : ℕ} {u : 𝔼[d] → ℝ} {U S : Set 𝔼[d]}
    (hU : IsOpen U) (hu : ContinuousOn u U) (μ : Measure 𝔼[d]) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measure.map u (μ.restrict S) B = μ (S ∩ u ⁻¹' B) := by
  have hF := measurable_scalarDomainExtension hU hu
  rw [← Measure.map_congr (scalarDomainExtension_ae_eq μ hS hSU), Measure.map_apply hF hB,
    Measure.restrict_apply (hF hB), inter_comm, scalarDomainExtension_inter_preimage hSU]

/-- The actual pushforward of noncritical weighted volume has the exact Borel fiber density.

Only the restrictions of the height function and weight to the original domain are used.
The weight may take the value infinity.

Math Workspace anchor: h-850db7c90504ac77
-/
theorem scalarRegularPushforward_withDensity {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {a : 𝔼[m+1] → ℝ≥0∞}
    (ha : Measurable (fun x : U => a x)) :
    Measurable (scalarRegularPushforwardDensity u U a) ∧
    Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict (scalarRegularPoints u U)) =
      (volume : Measure ℝ).withDensity (scalarRegularPushforwardDensity u U a) := by
  classical
  let R := scalarRegularPoints u U
  let ν := (volume : Measure 𝔼[m+1]).withDensity a
  let F := scalarDomainExtension u U
  have hR : MeasurableSet R := (isOpen_scalarRegularPoints hU hu).measurableSet
  have hRU : R ⊆ U := fun _ hx => hx.1
  have hF : Measurable F := measurable_scalarDomainExtension hU hu.continuousOn
  have hGrad : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ 𝔼[m+1]).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)
  let D (x : 𝔼[m+1]) := ENNReal.ofReal (scalarDomainExtension (fun p => ‖∇ u p‖) U x)
  have hD : Measurable D := (measurable_scalarDomainExtension hU hGrad.norm).ennreal_ofReal
  obtain ⟨A, hA, hAeq⟩ := scalarCoarea_extend_domain_weight hU ha
  let g := R.indicator (fun x => A x / D x)
  have hg : Measurable g := (hA.div hD).indicator hR
  have hgEq (x : 𝔼[m+1]) (hx : x ∈ R) : g x = a x / ENNReal.ofReal ‖∇ u x‖ := by
    rw [show g x = A x / D x from indicator_of_mem hx _]
    change A x / ENNReal.ofReal (scalarDomainExtension (fun p => ‖∇ u p‖) U x) = _
    rw [hAeq ⟨x, hRU hx⟩, scalarDomainExtension_eq (hRU hx)]
  have hFiber (t : ℝ) : MeasurableSet (R ∩ u ⁻¹' {t}) :=
    scalarLevel_inter_measurableSet hU hu.continuousOn hR hRU t
  have hFiberDensity (t : ℝ) :
      (∫⁻ x in R ∩ u ⁻¹' {t}, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) =
        scalarRegularPushforwardDensity u U a t :=
    setLIntegral_congr_fun (hFiber t) (fun x hx => hgEq x hx.1)
  constructor
  · rw [← funext hFiberDensity]
    exact (scalarCoarea_regular hU hu hg).1
  · ext B hB
    rw [withDensity_apply _ hB]
    let gB := (F ⁻¹' B).indicator g
    have hgB : Measurable gB := hg.indicator (hF hB)
    have hFpreimage : R ∩ F ⁻¹' B = R ∩ u ⁻¹' B := scalarDomainExtension_inter_preimage hRU B
    calc
      Measure.map u (ν.restrict R) B = ν (R ∩ u ⁻¹' B) :=
        scalarDomain_map_restrict_apply hU hu.continuousOn ν hR hRU hB
      _ = ∫⁻ x in R, (F ⁻¹' B).indicator a x := by
        rw [← hFpreimage, withDensity_apply _ (hR.inter (hF hB)), lintegral_indicator (hF hB),
          Measure.restrict_restrict (hF hB), inter_comm]
      _ = ∫⁻ x in R, gB x * ENNReal.ofReal ‖∇ u x‖ := by
        apply setLIntegral_congr_fun hR
        intro x hx
        by_cases hxB : x ∈ F ⁻¹' B
        · simp only [gB, indicator_of_mem hxB, hgEq x hx]
          have hPos := ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx.2)
          exact (ENNReal.div_mul_cancel hPos.ne' ENNReal.ofReal_ne_top).symm
        · simp only [gB, indicator_of_notMem hxB, zero_mul]
      _ = ∫⁻ t : ℝ, (∫⁻ x in R ∩ u ⁻¹' {t}, gB x ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) :=
        (scalarCoarea_regular hU hu hgB).2
      _ = ∫⁻ t, B.indicator (scalarRegularPushforwardDensity u U a) t := by
        apply lintegral_congr
        intro t
        have hLevel (x : 𝔼[m+1]) (hx : x ∈ R ∩ u ⁻¹' {t}) : F x = t :=
          (scalarDomainExtension_eq (hRU hx.1)).trans hx.2
        by_cases ht : t ∈ B
        · rw [indicator_of_mem ht, ← hFiberDensity]
          apply setLIntegral_congr_fun (hFiber t)
          intro x hx
          have hxB : x ∈ F ⁻¹' B := by simpa only [mem_preimage, hLevel x hx] using ht
          exact indicator_of_mem hxB _
        · rw [indicator_of_notMem ht]
          calc
            _ = ∫⁻ _ in R ∩ u ⁻¹' {t}, (0 : ℝ≥0∞) ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1]) := by
              apply setLIntegral_congr_fun (hFiber t)
              intro x hx
              have hxB : x ∉ F ⁻¹' B := by simpa only [mem_preimage, hLevel x hx] using ht
              exact indicator_of_notMem hxB _
            _ = 0 := lintegral_zero
      _ = _ := lintegral_indicator hB _

/-- The exact source and fiber formulas hold for every Borel target set.

Math Workspace anchor: h-850db7c90504ac77
-/
theorem scalarRegularPushforward_apply_borel {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {a : 𝔼[m+1] → ℝ≥0∞} (ha : Measurable (fun x : U => a x))
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict (scalarRegularPoints u U)) B =
      (∫⁻ x in scalarRegularPoints u U ∩ u ⁻¹' B, a x) ∧
    Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict (scalarRegularPoints u U)) B =
      ∫⁻ t in B, scalarRegularPushforwardDensity u U a t := by
  let R := scalarRegularPoints u U
  have hR : MeasurableSet R := (isOpen_scalarRegularPoints hU hu).measurableSet
  have hRU : R ⊆ U := fun _ hx => hx.1
  have hPreimage : MeasurableSet (R ∩ u ⁻¹' B) := by
    rw [← scalarDomainExtension_inter_preimage hRU]
    exact hR.inter (measurable_scalarDomainExtension hU hu.continuousOn hB)
  constructor
  · rw [scalarDomain_map_restrict_apply hU hu.continuousOn _ hR hRU hB, withDensity_apply _ hPreimage]
  · rw [(scalarRegularPushforward_withDensity hU hu ha).2, withDensity_apply _ hB]

/-- The pushforward of weighted volume on the whole domain adds the true critical pushforward.

Math Workspace anchor: h-850db7c90504ac77
-/
theorem scalarWeightedPushforward_eq_regular_add_critical {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (a : 𝔼[m+1] → ℝ≥0∞) :
    Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict U) =
      Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict (scalarRegularPoints u U)) +
      Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict (U \ scalarRegularPoints u U)) := by
  let R := scalarRegularPoints u U
  let C := U \ R
  let ν := (volume : Measure 𝔼[m+1]).withDensity a
  have hR : MeasurableSet R := (isOpen_scalarRegularPoints hU hu).measurableSet
  have hRU : R ⊆ U := fun _ hx => hx.1
  have hC : MeasurableSet C := hU.measurableSet.diff hR
  have hCR : Disjoint R C := disjoint_left.2 fun _ hx hy => hy.2 hx
  have hJoin : R ∪ C = U := by
    ext x
    change (x ∈ R ∨ x ∈ U ∧ x ∉ R) ↔ x ∈ U
    have h : x ∈ R → x ∈ U := fun hx => hRU hx
    tauto
  have hSplit := Measure.restrict_union (μ := ν) hCR hC
  rw [hJoin] at hSplit
  have hMeasR := (measurable_scalarDomainExtension hU hu.continuousOn).aemeasurable.congr
    (scalarDomainExtension_ae_eq ν hR hRU)
  have hMeasC := (measurable_scalarDomainExtension hU hu.continuousOn).aemeasurable.congr
    (scalarDomainExtension_ae_eq ν hC (fun _ hx => hx.1))
  rw [hSplit, AEMeasurable.map_add₀ hMeasR hMeasC]

/-- Weighted mass on a flat open region contributes at its single height to the critical pushforward.

Math Workspace anchor: h-850db7c90504ac77
-/
theorem criticalScalarPushforward_singleton_ge_of_flat_open {m : ℕ} {u : 𝔼[m+1] → ℝ}
    {U S : Set 𝔼[m+1]} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hS : IsOpen S) (hSU : S ⊆ U)
    {t : ℝ} (hFlat : EqOn u (fun _ => t) S) (a : 𝔼[m+1] → ℝ≥0∞) :
    ((volume : Measure 𝔼[m+1]).withDensity a) S ≤
      Measure.map u (((volume : Measure 𝔼[m+1]).withDensity a).restrict (U \ scalarRegularPoints u U)) {t} := by
  have hCritical : MeasurableSet (U \ scalarRegularPoints u U) :=
    hU.measurableSet.diff (isOpen_scalarRegularPoints hU hu).measurableSet
  rw [scalarDomain_map_restrict_apply hU hu.continuousOn _ hCritical (fun _ hx => hx.1) (measurableSet_singleton t)]
  apply measure_mono
  intro x hx
  have hNear : ∀ᶠ y in nhds x, y ∈ S := hS.mem_nhds hx
  have hEq : u =ᶠ[nhds x] (fun _ => t) := hNear.mono fun _ hy => hFlat hy
  have hGrad : ∇ u x = 0 := by
    rw [gradient, hEq.fderiv_eq, fderiv_const_apply, map_zero]
  exact ⟨⟨hSU hx, fun hxR => hxR.2 hGrad⟩, hFlat hx⟩

end MathLibrary.GeometricMeasureTheory
