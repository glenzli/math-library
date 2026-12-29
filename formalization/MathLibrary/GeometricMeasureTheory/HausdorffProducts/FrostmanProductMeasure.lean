import MathLibrary.GeometricMeasureTheory.HausdorffProducts.EuclideanHausdorffProduct
import MathLibrary.GeometricMeasureTheory.CompactFrostman.CompactFrostmanMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal NNReal
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Frostman's finite nonzero measure can be normalized to a probability
measure without losing its closed-ball growth exponent or concentration.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem exists_compact_frostman_probability {d : ℕ} (hd : 0 < d) {E : Set 𝔼[d]} (hE : IsCompact E)
    {s : ℝ} (hs : 0 < s) (hHausdorff : 0 < μH[s] E) :
    ∃ (μ : ProbabilityMeasure 𝔼[d]) (C : ℝ), 0 < C ∧ (μ : Measure 𝔼[d]) Eᶜ = 0 ∧
      ∀ x r, 0 < r → (μ : Measure 𝔼[d]) (closedBall x r) ≤ ENNReal.ofReal (C*r^s) := by
  obtain ⟨μ, hFinite, hNonzero, hSupport, _, hBall⟩ := exists_compact_frostman_measure hd hE hs hHausdorff
  let ν : FiniteMeasure 𝔼[d] := ⟨μ, hFinite⟩
  have hν : ν ≠ 0 := fun h => hNonzero (congrArg (fun η : FiniteMeasure 𝔼[d] => (η : Measure 𝔼[d])) h)
  let B := (5 : ℝ)^d * (2 : ℝ)^s
  let C := ((ν.mass⁻¹ : ℝ≥0) : ℝ) * B
  have hMass : 0 < ν.mass := pos_iff_ne_zero.2 (ν.mass_nonzero_iff.2 hν)
  have hC : 0 < C := mul_pos (NNReal.coe_pos.2 (inv_pos.2 hMass)) (by dsimp [B]; positivity)
  have hNorm : (ν.normalize : Measure 𝔼[d]) = ν.mass⁻¹ • μ := ν.toMeasure_normalize_eq_of_nonzero hν
  refine ⟨ν.normalize, C, hC, ?_, ?_⟩
  · rw [hNorm, Measure.coe_nnreal_smul_apply, hSupport, mul_zero]
  · intro x r hr
    rw [hNorm, Measure.coe_nnreal_smul_apply]
    refine (mul_le_mul_right (hBall x r hr) _).trans_eq ?_
    rw [show C*r^s = ((ν.mass⁻¹ : ℝ≥0) : ℝ) * (B*r^s) from mul_assoc _ _ _,
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- The actual product measure transported to the Euclidean space with joined
coordinates.

Math Workspace anchor: h-3c06dd106675ea2f
-/
noncomputable def euclideanProductMeasure {d k : ℕ} (μ : Measure 𝔼[d]) (ν : Measure 𝔼[k]) :
    Measure 𝔼[d+k] := (μ.prod ν).map euclideanProductJoin

theorem euclideanProductMeasure_isProbability {d k : ℕ} (μ : Measure 𝔼[d]) (ν : Measure 𝔼[k])
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (euclideanProductMeasure μ ν) :=
  Measure.isProbabilityMeasure_map continuous_euclideanProductJoin.measurable.aemeasurable

/-- Concentration of the two factors gives concentration of the transported
product on the true Euclidean product.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem euclideanProductMeasure_compl_eq_zero {d k : ℕ} (μ : Measure 𝔼[d]) (ν : Measure 𝔼[k])
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set 𝔼[d]} {F : Set 𝔼[k]}
    (hMeas : MeasurableSet (alignedEuclideanProduct E F)) (hμ : μ Eᶜ = 0) (hν : ν Fᶜ = 0) :
    euclideanProductMeasure μ ν (alignedEuclideanProduct E F)ᶜ = 0 := by
  unfold euclideanProductMeasure
  rw [Measure.map_apply continuous_euclideanProductJoin.measurable hMeas.compl]
  have hPre : euclideanProductJoin ⁻¹' (alignedEuclideanProduct E F)ᶜ = (E ×ˢ F)ᶜ := by
    ext p
    change euclideanProductSplit (euclideanProductJoin p) ∉ E ×ˢ F ↔ p ∉ E ×ˢ F
    rw [euclideanProductSplit_join]
  rw [hPre]
  have hSub : (E ×ˢ F)ᶜ ⊆ (Eᶜ ×ˢ (univ : Set 𝔼[k])) ∪ ((univ : Set 𝔼[d]) ×ˢ Fᶜ) := by
    intro p hp
    have hNot : ¬ (p.1 ∈ E ∧ p.2 ∈ F) := hp
    rcases not_and_or.1 hNot with h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  refine le_antisymm ((measure_mono hSub).trans ((measure_union_le _ _).trans ?_)) bot_le
  simp only [Measure.prod_prod, hμ, hν, zero_mul, mul_zero, add_zero]
  exact le_rfl

/-- The true Euclidean closed-ball growth bound of the product measure has
exponent `a+b` and the product of the growth constants.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem euclideanProductMeasure_closedBall_growth {d k : ℕ} (μ : Measure 𝔼[d]) (ν : Measure 𝔼[k])
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hμ : ∀ x r, 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal (C₁*r^a))
    (hν : ∀ y r, 0 < r → ν (closedBall y r) ≤ ENNReal.ofReal (C₂*r^b)) (z : 𝔼[d+k]) {r : ℝ} (hr : 0 < r) :
    euclideanProductMeasure μ ν (closedBall z r) ≤ ENNReal.ofReal ((C₁*C₂)*r^(a+b)) := by
  unfold euclideanProductMeasure
  rw [Measure.map_apply continuous_euclideanProductJoin.measurable measurableSet_closedBall]
  refine (measure_mono (euclideanProductJoin_preimage_closedBall_subset z r)).trans ?_
  rw [Measure.prod_prod]
  refine (mul_le_mul' (hμ (euclideanProductSplit z).1 r hr) (hν (euclideanProductSplit z).2 r hr)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (Real.rpow_nonneg hr.le _)), Real.rpow_add hr]
  congr 1
  ring

end MathLibrary.GeometricMeasureTheory
