import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.VectorDensityVariation

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set VectorMeasure
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A Euclidean vector measure absolutely continuous with respect to a σ-finite
measure has a measurable Bochner density. Each coordinate is obtained by the
Radon–Nikodym theorem for the actual signed coordinate measure. -/
theorem exists_euclidean_vector_density_of_absolutelyContinuous {n : ℕ}
    (m : VectorMeasure X 𝔼[n]) (μ : Measure X) [SigmaFinite μ]
    (hAbs : m ≪ᵥ μ.toENNRealVectorMeasure) :
    ∃ G : X → 𝔼[n], Measurable G ∧ Integrable G μ ∧ μ.withDensityᵥ G = m := by
  let L (i : Fin n) : 𝔼[n] →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  let c (i : Fin n) : SignedMeasure X :=
    m.mapRange (L i).toLinearMap.toAddMonoidHom (L i).continuous
  have hc (i : Fin n) (s : Set X) : c i s = (m s) i := rfl
  have hcAbs (i : Fin n) : c i ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s hs
    rw [hc, hAbs hs]
    rfl
  let G (x : X) : 𝔼[n] := WithLp.toLp 2 (fun i : Fin n => (c i).rnDeriv μ x)
  have hMeas : Measurable G :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
      (measurable_pi_lambda _ fun i => SignedMeasure.measurable_rnDeriv (c i) μ)
  have hIntCoord (i : Fin n) : Integrable (fun x => G x i) μ :=
    SignedMeasure.integrable_rnDeriv (c i) μ
  have hInt : Integrable G μ := Integrable.of_eval_piLp hIntCoord
  refine ⟨G, hMeas, hInt, VectorMeasure.ext fun s hs => ?_⟩
  rw [withDensityᵥ_apply hInt hs]
  apply WithLp.ofLp_injective 2
  funext i
  change (∫ x in s, G x ∂μ) i = (m s) i
  calc
    _ = ∫ x in s, (c i).rnDeriv μ x ∂μ :=
      eval_integral_piLp (fun j => (hIntCoord j).integrableOn) i
    _ = (μ.withDensityᵥ ((c i).rnDeriv μ)) s := (withDensityᵥ_apply (hIntCoord i) hs).symm
    _ = c i s := congrArg (fun v : SignedMeasure X => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq (c i) μ (hcAbs i))
    _ = _ := hc i s

/-- A Euclidean vector measure with finite variation has a measurable,
integrable Bochner density with respect to its actual variation measure. -/
theorem exists_euclidean_vector_measure_rnDeriv {n : ℕ} (m : VectorMeasure X 𝔼[n])
    (hm : m.variation univ ≠ ⊤) :
    ∃ G : X → 𝔼[n], Measurable G ∧ Integrable G m.variation ∧ m.variation.withDensityᵥ G = m := by
  letI : IsFiniteMeasure m.variation := ⟨lt_top_iff_ne_top.mpr hm⟩
  apply exists_euclidean_vector_density_of_absolutelyContinuous m m.variation
  refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hZero => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hZero
  exact enorm_eq_zero.mp (le_antisymm ((enorm_vector_measure_le_variation m hs).trans_eq hZero) (zero_le _))

end MathLibrary.GeometricMeasureTheory
