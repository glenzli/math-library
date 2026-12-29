import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVDirectionalTranslationCore
import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVL1TestDuality

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Space[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The exact Lebesgue `L¹` translation difference is bounded by the absolute
step times the true directional variation, for every real step. -/
theorem bv_translation_l1_le_variation {d : ℕ} {u : Space[d] → ℝ} {θ : Space[d]}
    (hu : Integrable u volume) (hV : bvDirectionalVariation u θ ≠ ∞) (r : ℝ) :
    bvTranslationL1 u θ r ≤ (bvDirectionalVariation u θ).toReal * |r| := by
  unfold bvTranslationL1
  refine bv_integral_abs_le_of_test_pairings_le (bv_translation_difference_integrable hu θ r) ?_
  intro φ hφ
  have hTest : BVDirectionalTest φ := ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  exact (le_abs_self (bvTranslationPairing u φ θ r)).trans (bv_translation_pairing_abs_le_variation hu hV hTest r)

theorem bv_translation_l1_quotient_le_variation {d : ℕ} {u : Space[d] → ℝ} {θ : Space[d]}
    (hu : Integrable u volume) (hV : bvDirectionalVariation u θ ≠ ∞) {r : ℝ} (hr : 0 < r) :
    bvTranslationL1 u θ r / r ≤ (bvDirectionalVariation u θ).toReal :=
  (div_le_iff₀ hr).mpr (by simpa only [abs_of_pos hr] using bv_translation_l1_le_variation hu hV r)

/-- The right limit of true Lebesgue `L¹` difference quotients is exactly the
finite directional distributional variation of the input. -/
theorem bv_translation_l1_quotient_tendsto_variation {d : ℕ} {u : Space[d] → ℝ} {θ : Space[d]}
    (hu : Integrable u volume) (hV : bvDirectionalVariation u θ ≠ ∞) :
    Tendsto (fun r : ℝ => bvTranslationL1 u θ r / r) (𝓝[>] (0 : ℝ))
      (𝓝 ((bvDirectionalVariation u θ).toReal)) := by
  refine tendsto_order.2 ⟨fun _ hc => eventually_lt_bv_translation_l1_quotient hu hV hc, ?_⟩
  intro c hc
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (bv_translation_l1_quotient_le_variation hu hV (show 0 < r from hr)).trans_lt hc

/-- In a genuine unit direction, both the upper bound for every positive
step and the right-limit identity hold for the source's directional test
variation on the actual Euclidean space.

Math Workspace anchor: h-e819e360f38f435c
-/
theorem bv_directional_translation_characterization {d : ℕ} {u : Space[d] → ℝ}
    (hu : Integrable u volume) (θ : sphere (0 : Space[d]) 1)
    (hV : bvDirectionalVariation u (θ : Space[d]) ≠ ∞) :
    (∀ r > 0, bvTranslationL1 u (θ : Space[d]) r / r ≤ (bvDirectionalVariation u (θ : Space[d])).toReal) ∧
    Tendsto (fun r : ℝ => bvTranslationL1 u (θ : Space[d]) r / r) (𝓝[>] (0 : ℝ))
      (𝓝 ((bvDirectionalVariation u (θ : Space[d])).toReal)) :=
  ⟨fun _ hr => bv_translation_l1_quotient_le_variation hu hV hr,
    bv_translation_l1_quotient_tendsto_variation hu hV⟩

end MathLibrary.GeometricMeasureTheory
