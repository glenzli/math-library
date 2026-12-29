import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceGeometry

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The ordinary speed on the actual parameter piece, extended by zero off it. -/
noncomputable def curvePieceSpeedDensity {n : ℕ} (γ : ℝ → 𝔼[n]) (A : Set ℝ) : ℝ → ℝ :=
  A.indicator (fun x => ‖deriv γ x‖)

theorem curvePieceSpeedDensity_nonneg {n : ℕ} (γ : ℝ → 𝔼[n]) (A : Set ℝ) (t : ℝ) :
    0 ≤ curvePieceSpeedDensity γ A t := indicator_nonneg (fun _ _ => norm_nonneg _) _

namespace BilipschitzCurvePiece

variable {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ}

/-- The actual curve restricted to its original time interval. -/
def curveOnInterval (γ : ℝ → 𝔼[n]) (a b : ℝ) : Icc a b → 𝔼[n] := fun t => γ t

/-- Clipping time gives a globally Lipschitz representative agreeing on the closed interval. -/
noncomputable def clippedCurve (P : BilipschitzCurvePiece γ a b A) : ℝ → 𝔼[n] :=
  IccExtend P.ordered (curveOnInterval γ a b)

theorem lipschitz_curveOnInterval (P : BilipschitzCurvePiece γ a b A) :
    LipschitzWith P.upper (curveOnInterval γ a b) := by
  intro s t
  exact P.lipschitz s.property t.property

theorem lipschitz_clippedCurve (P : BilipschitzCurvePiece γ a b A) : LipschitzWith P.upper P.clippedCurve :=
  lipschitzWith_closedCurveExtend P.ordered P.lipschitz_curveOnInterval

theorem clippedCurve_eq (P : BilipschitzCurvePiece γ a b A) {t : ℝ} (ht : t ∈ Icc a b) : P.clippedCurve t = γ t :=
  IccExtend_of_mem P.ordered (curveOnInterval γ a b) ht

theorem clippedCurve_eventuallyEq (P : BilipschitzCurvePiece γ a b A) {t : ℝ} (ht : t ∈ Ioo a b) :
    P.clippedCurve =ᶠ[𝓝 t] γ := by
  have hNear : ∀ᶠ x in 𝓝 t, x ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  exact hNear.mono fun _ hx => P.clippedCurve_eq (Ioo_subset_Icc_self hx)

private theorem ae_speed_agree (P : BilipschitzCurvePiece γ a b A) {S : Set ℝ}
    (hS : MeasurableSet S) (hSI : S ⊆ Icc a b) :
    closedCurveSpeed P.ordered (curveOnInterval γ a b) =ᵐ[(volume : Measure ℝ).restrict S]
      (fun t => ‖deriv γ t‖) := by
  have hI : Ioo a b =ᵐ[(volume : Measure ℝ)] Icc a b := Ioo_ae_eq_Icc
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hI] with t ht hInside
  have ht' : t ∈ Ioo a b := hInside.mpr (hSI ht)
  rw [closedCurveSpeed_eq_norm_deriv_of_mem_Ioo P.ordered _ ht']
  exact congrArg norm (P.clippedCurve_eventuallyEq ht').deriv_eq

theorem measurable_speedDensity (P : BilipschitzCurvePiece γ a b A) :
    Measurable (curvePieceSpeedDensity γ A) := (measurable_deriv γ).norm.indicator P.measurableSet

theorem integrable_speedDensity (P : BilipschitzCurvePiece γ a b A) : Integrable (curvePieceSpeedDensity γ A) := by
  have h : IntegrableOn (fun t => ‖deriv γ t‖) A :=
    (integrableOn_closedCurveSpeed P.ordered P.lipschitz_curveOnInterval P.measurableSet P.subset_interval).congr
      (P.ae_speed_agree P.measurableSet P.subset_interval)
  exact h.integrable_indicator P.measurableSet

private theorem fiber_count (P : BilipschitzCurvePiece γ a b A) {S : Set ℝ} (hSA : S ⊆ A) (y : 𝔼[n]) :
    (closedCurveFiber (curveOnInterval γ a b) S y).encard.toENNReal = (γ '' S).indicator (fun _ => 1) y := by
  classical
  by_cases hy : y ∈ γ '' S
  · obtain ⟨t, ht, hValue⟩ := hy
    let tI : Icc a b := ⟨t, P.subset_interval (hSA ht)⟩
    have hY : y ∈ γ '' S := ⟨t, ht, hValue⟩
    have hFiber : closedCurveFiber (curveOnInterval γ a b) S y = {tI} := by
      ext s
      constructor
      · intro hs
        exact Subtype.ext (P.injOn (hSA hs.1) (hSA ht) (hs.2.trans hValue.symm))
      · rintro rfl
        exact ⟨ht, hValue⟩
    simp only [hFiber, encard_singleton, indicator_of_mem hY, ENat.toENNReal_one]
  · have hFiber : closedCurveFiber (curveOnInterval γ a b) S y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun t ht => hy ⟨t, ht.1, ht.2⟩
    simp only [hFiber, encard_empty, indicator_of_notMem hy, ENat.toENNReal_zero]

/-- The single-piece curve area identity gives exactly its image length measure as a pushforward. -/
theorem map_speedDensity_eq_image_length (P : BilipschitzCurvePiece γ a b A) :
    Measure.map P.clippedCurve ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (curvePieceSpeedDensity γ A t))) =
      (μH[1] : Measure 𝔼[n]).restrict (γ '' A) := by
  classical
  have hDensity : (fun t => ENNReal.ofReal (curvePieceSpeedDensity γ A t)) =
      A.indicator (fun t => ENNReal.ofReal ‖deriv γ t‖) := by
    funext t
    by_cases ht : t ∈ A <;> simp [curvePieceSpeedDensity, ht]
  rw [hDensity, withDensity_indicator P.measurableSet, ← restrict_withDensity P.measurableSet]
  ext B hB
  let S := A ∩ P.clippedCurve ⁻¹' B
  have hB' := P.lipschitz_clippedCurve.continuous.measurable hB
  have hS : MeasurableSet S := P.measurableSet.inter hB'
  have hSA : S ⊆ A := inter_subset_left
  have hSI : S ⊆ Icc a b := hSA.trans P.subset_interval
  have hImageBorel : MeasurableSet (γ '' S) := hS.image_of_continuousOn_injOn
    (P.lipschitz.continuousOn.mono hSI) (P.injOn.mono hSA)
  have hImage : γ '' S = γ '' A ∩ B := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
      have htB : P.clippedCurve t ∈ B := ht.2
      rwa [P.clippedCurve_eq (hSI ht)] at htB
    · rintro ⟨⟨t, ht, rfl⟩, htB⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      change P.clippedCurve t ∈ B
      rwa [P.clippedCurve_eq (P.subset_interval ht)]
  calc
    _ = ∫⁻ t in S, ENNReal.ofReal ‖deriv γ t‖ := by
      rw [Measure.map_apply P.lipschitz_clippedCurve.continuous.measurable hB, Measure.restrict_apply hB',
        inter_comm, withDensity_apply _ hS]
    _ = ∫⁻ t in S, ENNReal.ofReal (closedCurveSpeed P.ordered (curveOnInterval γ a b) t) :=
      lintegral_congr_ae ((P.ae_speed_agree hS hSI).symm.mono fun _ he => congrArg ENNReal.ofReal he)
    _ = ∫⁻ y, (closedCurveFiber (curveOnInterval γ a b) S y).encard.toENNReal ∂(μH[1] : Measure 𝔼[n]) :=
      (lipschitz_curve_area_formula_Icc P.ordered P.lipschitz_curveOnInterval hS hSI).2
    _ = μH[1] (γ '' S) := by
      simp_rw [P.fiber_count hSA]
      exact lintegral_indicator_one hImageBorel
    _ = _ := by rw [hImage, Measure.restrict_apply hB, inter_comm]

end BilipschitzCurvePiece

end MathLibrary.GeometricMeasureTheory
