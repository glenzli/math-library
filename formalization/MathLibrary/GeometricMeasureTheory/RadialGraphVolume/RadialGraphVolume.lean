import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => sphere (0 : 𝔼[d]) 1

/-- The actual subset of Euclidean space lying strictly below the radial graph,
including the origin whenever at least one radius is positive. -/
def radial_graph_domain {d : ℕ} (r : 𝕊[d] → ℝ) : Set 𝔼[d] :=
  {x | ∃ (θ : 𝕊[d]) (t : ℝ), 0 ≤ t ∧ t < r θ ∧ t • (θ : 𝔼[d]) = x}

private def radial_graph_under {d : ℕ} (r : 𝕊[d] → ℝ) : Set (𝕊[d] × Ioi (0 : ℝ)) :=
  {p | (p.2 : ℝ) < r p.1}

private theorem radial_graph_polar_image {d : ℕ} (r : 𝕊[d] → ℝ) :
    (fun x : ({0}ᶜ : Set 𝔼[d]) => (x : 𝔼[d])) ''
      ((homeomorphUnitSphereProd 𝔼[d]) ⁻¹' radial_graph_under r) = radial_graph_domain r \ {0} := by
  let e := homeomorphUnitSphereProd 𝔼[d]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨(e x).1, (e x).2, (e x).2.2.le, hx, ?_⟩, x.2⟩
    exact (homeomorphUnitSphereProd_symm_apply_coe _ (e x)).symm.trans
      (congrArg Subtype.val (e.symm_apply_apply x))
  · rintro ⟨⟨θ, t, ht, hlt, heq⟩, hz⟩
    have ht' : 0 < t := by
      refine lt_of_le_of_ne ht ?_
      intro ht0
      subst t
      exact hz (by simpa using heq.symm)
    let p : 𝕊[d] × Ioi (0 : ℝ) := (θ, ⟨t, ht'⟩)
    refine ⟨e.symm p, ?_, ?_⟩
    · change e (e.symm p) ∈ radial_graph_under r
      rw [e.apply_symm_apply]
      exact hlt
    · exact (homeomorphUnitSphereProd_symm_apply_coe _ p).trans heq

/-- Integrating the genuine polar radial measure below the graph gives its Lebesgue volume. -/
theorem volume_radial_graph_domain {m : ℕ} {r : 𝕊[m + 1] → ℝ} (hr : Continuous r)
    (hpos : ∀ θ, 0 < r θ) :
    (volume : Measure 𝔼[m + 1]) (radial_graph_domain r) =
      ∫⁻ θ, ENNReal.ofReal (r θ ^ (m + 1) / (m + 1 : ℕ))
        ∂((volume : Measure 𝔼[m + 1]).toSphere) := by
  let μ : Measure 𝔼[m + 1] := volume
  have hUnder : MeasurableSet (radial_graph_under r) :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_snd) (hr.measurable.comp measurable_fst)
  have hPolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ 𝔼[m + 1] - 1 = m by simp] at hPolar
  calc
    μ (radial_graph_domain r) = μ (radial_graph_domain r \ {0}) :=
      (measure_diff_null (measure_singleton (0 : 𝔼[m + 1]))).symm
    _ = (μ.toSphere.prod (Measure.volumeIoiPow m)) (radial_graph_under r) := by
      rw [← hPolar.measure_preimage hUnder.nullMeasurableSet,
        comap_subtype_coe_apply (measurableSet_singleton _).compl, radial_graph_polar_image]
    _ = _ := by
      rw [Measure.prod_apply hUnder]
      apply lintegral_congr
      intro θ
      have hSection : Prod.mk θ ⁻¹' radial_graph_under r = Iio (⟨r θ, hpos θ⟩ : Ioi (0 : ℝ)) := rfl
      rw [hSection, Measure.volumeIoiPow_apply_Iio]
      simp only [Nat.cast_add, Nat.cast_one]

/-- The same identity with ordinary real area or volume and a real surface integral. -/
theorem volume_real_radial_graph_domain {m : ℕ} {r : 𝕊[m + 1] → ℝ} (hr : Continuous r)
    (hpos : ∀ θ, 0 < r θ) :
    (volume : Measure 𝔼[m + 1]).real (radial_graph_domain r) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∫ θ, r θ ^ (m + 1) ∂((volume : Measure 𝔼[m + 1]).toSphere) := by
  let μ := (volume : Measure 𝔼[m + 1]).toSphere
  have hInt : Integrable (fun θ => r θ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) μ :=
    ((hr.pow _).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNonneg : 0 ≤ᵐ[μ] fun θ => r θ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) :=
    Filter.Eventually.of_forall fun θ => div_nonneg (pow_nonneg (hpos θ).le _) (by positivity)
  rw [measureReal_def, volume_radial_graph_domain hr hpos, ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg), integral_div, div_eq_mul_inv, one_div, mul_comm]

end MathLibrary.GeometricMeasureTheory
