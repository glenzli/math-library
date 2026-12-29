import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportCurrentCore
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Finite measures on actual carriers as ambient zero-currents -/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Distributions ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

local notation "Test[" E "]" => 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)

private def restrictBoundedContinuous (f : E →ᵇ ℝ) (s : Set E) : s →ᵇ ℝ :=
  f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩

private def compactTransportBoundedIntegral (s : Set E) (μ : Measure s) [IsFiniteMeasure μ] :
    (E →ᵇ ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun f => ∫ x : s, f (x : E) ∂μ
     map_add' := fun f g => integral_add ((restrictBoundedContinuous f s).integrable μ)
       ((restrictBoundedContinuous g s).integrable μ)
     map_smul' := fun c f => integral_smul c (fun x : s => f (x : E)) } :
    (E →ᵇ ℝ) →ₗ[ℝ] ℝ).mkContinuous (μ.real univ) fun f => by
      calc
        _ ≤ μ.real univ * ‖restrictBoundedContinuous f s‖ :=
          (restrictBoundedContinuous f s).norm_integral_le_mul_norm μ
        _ ≤ μ.real univ * ‖f‖ :=
          mul_le_mul_of_nonneg_left (f.norm_compContinuous_le _) ENNReal.toReal_nonneg

private def compactTransportTestOn (s : Set E) (φ : Test[E]) : s →ᵇ ℝ :=
  restrictBoundedContinuous (TestFunction.toBoundedContinuousFunctionCLM ℝ φ) s

/-- A finite positive measure on the genuine subtype carrier defines a
zero-current in the ambient space by integration of the restricted test. -/
def compactTransportMeasureCurrent (μ : Measure s) [IsFiniteMeasure μ] :
    EuclideanZeroCurrent E :=
  (compactTransportBoundedIntegral s μ).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem compact_transport_measure_current_apply (μ : Measure s) [IsFiniteMeasure μ]
    (φ : Test[E]) :
    compactTransportMeasureCurrent μ φ = ∫ x : s, φ (x : E) ∂μ :=
  rfl

theorem compact_transport_measure_current_add (μ ν : Measure s)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    compactTransportMeasureCurrent (μ + ν) =
      compactTransportMeasureCurrent μ + compactTransportMeasureCurrent ν := by
  apply ContinuousLinearMap.ext
  intro φ
  simp only [ContinuousLinearMap.add_apply, compact_transport_measure_current_apply]
  exact integral_add_measure ((compactTransportTestOn s φ).integrable μ)
    ((compactTransportTestOn s φ).integrable ν)

theorem compact_transport_measure_current_norm_apply_le (μ : Measure s) [IsFiniteMeasure μ]
    (φ : Test[E]) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖compactTransportMeasureCurrent μ φ‖ ≤ μ.real univ := by
  rw [compact_transport_measure_current_apply]
  simpa only [one_mul] using
    (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (Eventually.of_forall fun x : s => hφ (x : E)))

theorem compact_transport_measure_current_mass_le (μ : Measure s) [IsFiniteMeasure μ] :
    euclideanCurrentMass (compactTransportMeasureCurrent μ) ≤ μ univ := by
  apply euclidean_current_mass_le
  intro φ hφ
  rw [← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal (compact_transport_measure_current_norm_apply_le μ φ hφ)).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top μ univ))

/-- The mass of the difference of two actual positive measure currents is
bounded by the sum of their masses, with no restriction on their overlap. -/
theorem compact_transport_measure_current_sub_mass_le (μ ν : Measure s)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    euclideanCurrentMass (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) ≤
      μ univ + ν univ := by
  apply euclidean_current_mass_le
  intro φ hφ
  have hle : ‖(compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) φ‖ ≤
      μ.real univ + ν.real univ := by
    rw [ContinuousLinearMap.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add
      (compact_transport_measure_current_norm_apply_le μ φ hφ)
      (compact_transport_measure_current_norm_apply_le ν φ hφ))
  rw [← Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  change ENNReal.ofReal ((μ univ).toReal + (ν univ).toReal) = μ univ + ν univ
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact congrArg₂ (· + ·) (ENNReal.ofReal_toReal (measure_ne_top μ univ))
    (ENNReal.ofReal_toReal (measure_ne_top ν univ))

theorem compact_transport_measure_current_supportedIn (μ : Measure s) [IsFiniteMeasure μ] :
    EuclideanCurrentSupportedIn (compactTransportMeasureCurrent μ) s := by
  intro φ hφ
  have hZero (x : s) : φ (x : E) = 0 := by
    by_contra hNonzero
    exact Set.disjoint_left.mp hφ (subset_tsupport (φ : E → ℝ) hNonzero) x.property
  rw [compact_transport_measure_current_apply]
  simp [hZero]

theorem compact_transport_measure_current_isCompactFinite (μ : Measure s) [IsFiniteMeasure μ]
    (hs : IsCompact s) : IsCompactFiniteEuclideanCurrent (compactTransportMeasureCurrent μ) :=
  ⟨⟨s, hs, compact_transport_measure_current_supportedIn μ⟩,
    ((compact_transport_measure_current_mass_le μ).trans_lt (measure_lt_top μ univ)).ne⟩

theorem compact_transport_measure_current_sub_isCompactFinite (μ ν : Measure s)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hs : IsCompact s) :
    IsCompactFiniteEuclideanCurrent
      (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) := by
  refine ⟨⟨s, hs, ?_⟩, ?_⟩
  · intro φ hφ
    rw [ContinuousLinearMap.sub_apply, compact_transport_measure_current_supportedIn μ φ hφ,
      compact_transport_measure_current_supportedIn ν φ hφ, sub_self]
  · exact ((compact_transport_measure_current_sub_mass_le μ ν).trans_lt
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, measure_lt_top ν univ⟩)).ne

/-- The ambient current of a pushforward integrates the pulled-back
test against the actual source measure. -/
theorem compact_transport_measure_current_map_apply {Y : Type*} [MeasurableSpace Y]
    (π : Measure Y) [IsFiniteMeasure π] {p : Y → s} (hp : Measurable p) (φ : Test[E]) :
    compactTransportMeasureCurrent (π.map p) φ = ∫ z, φ (p z : E) ∂π := by
  rw [compact_transport_measure_current_apply]
  exact integral_map hp.aemeasurable (compactTransportTestOn s φ).continuous.aestronglyMeasurable

/-- The difference of the actual two map marginals acts as the integral
of the endpoint difference against the same transport plan. -/
theorem compact_transport_measure_current_marginal_difference_apply (π : Measure (s × s))
    [IsFiniteMeasure π] (φ : Test[E]) :
    (compactTransportMeasureCurrent (π.map Prod.fst) -
      compactTransportMeasureCurrent (π.map Prod.snd)) φ =
      ∫ z, (φ (z.1 : E) - φ (z.2 : E)) ∂π := by
  rw [ContinuousLinearMap.sub_apply,
    compact_transport_measure_current_map_apply π measurable_fst,
    compact_transport_measure_current_map_apply π measurable_snd]
  let f := compactTransportTestOn s φ
  have h₁ := (f.integrable (π.map Prod.fst)).comp_measurable measurable_fst
  have h₂ := (f.integrable (π.map Prod.snd)).comp_measurable measurable_snd
  exact (integral_sub h₁ h₂).symm

end MathLibrary.GeometricMeasureTheory
