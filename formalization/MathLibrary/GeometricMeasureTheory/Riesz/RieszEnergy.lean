import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The Riesz kernel uses the actual metric and the extended negative power.

Math Workspace anchor: h-f960e29963f7d917
-/
noncomputable def rieszKernel {X : Type*} [EMetricSpace X] (t : ℝ) (x y : X) : ℝ≥0∞ :=
  edist x y ^ (-t)

/-- The actual extended nonnegative integral defining the Riesz potential.

Math Workspace anchor: h-f960e29963f7d917
-/
noncomputable def rieszPotential {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (t : ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, rieszKernel t x y ∂μ

/-- The Riesz energy is the iterated integral of the distance kernel.

Math Workspace anchor: h-f960e29963f7d917
-/
noncomputable def rieszEnergy {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, rieszPotential μ t x ∂μ

/-- At a positive exponent the distance kernel takes value infinity on the diagonal.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem rieszKernel_self {X : Type*} [EMetricSpace X] {t : ℝ} (ht : 0 < t) (x : X) :
    rieszKernel t x x = ∞ := by
  simp only [rieszKernel, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)]

/-- The distance kernel is jointly Borel measurable including its infinite values.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem measurable_rieszKernel {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (t : ℝ) : Measurable fun z : X × X => rieszKernel t z.1 z.2 :=
  (ENNReal.continuous_rpow_const (y := -t)).measurable.comp measurable_edist

/-- Integrating the measurable distance kernel gives a Borel potential.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem measurable_rieszPotential {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (t : ℝ) :
    Measurable (rieszPotential μ t) :=
  (measurable_rieszKernel (X := X) t).lintegral_prod_right'

/-- Tonelli identifies the iterated energy and the same kernel integrated over the product measure.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem rieszEnergy_eq_lintegral_prod {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (t : ℝ) :
    rieszEnergy μ t = ∫⁻ z : X × X, rieszKernel t z.1 z.2 ∂μ.prod μ :=
  (lintegral_prod _ (measurable_rieszKernel (X := X) t).aemeasurable).symm

/-- Either order of the two extended nonnegative integrals gives the same energy.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem rieszEnergy_eq_lintegral_swap {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (t : ℝ) :
    rieszEnergy μ t = ∫⁻ y, ∫⁻ x, rieszKernel t x y ∂μ ∂μ :=
  lintegral_lintegral_swap (f := rieszKernel t) (measurable_rieszKernel (X := X) t).aemeasurable

/-- A positive-mass atom contributes its own infinite diagonal term to the energy.

Math Workspace anchor: h-f960e29963f7d917
-/
theorem rieszEnergy_eq_top_of_atom {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {t : ℝ} (ht : 0 < t) (x : X) (hAtom : 0 < μ {x}) : rieszEnergy μ t = ∞ := by
  have hPotential : rieszPotential μ t x = ∞ := top_unique (by
    calc
      ∞ = ∫⁻ y in {x}, rieszKernel t x y ∂μ := by
        rw [lintegral_singleton, rieszKernel_self ht, ENNReal.top_mul hAtom.ne']
      _ ≤ rieszPotential μ t x := setLIntegral_le_lintegral _ _)
  apply top_unique
  calc
    ∞ = ∫⁻ y in {x}, rieszPotential μ t y ∂μ := by
      rw [lintegral_singleton, hPotential, ENNReal.top_mul hAtom.ne']
    _ ≤ rieszEnergy μ t := setLIntegral_le_lintegral _ _

end MathLibrary.GeometricMeasureTheory
