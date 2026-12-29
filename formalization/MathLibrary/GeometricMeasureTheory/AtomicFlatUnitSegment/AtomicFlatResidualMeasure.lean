import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Residual signed measures for the two atoms in Exercise 34.1 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The actual signed source measure of the exercise. -/
def atomicFlatSource : SignedMeasure ℝ :=
  VectorMeasure.dirac 0 3 - VectorMeasure.dirac 1 2

/-- The boundary measure for moving mass from 1 to 0. -/
def atomicFlatBoundary (z : ℝ) : SignedMeasure ℝ :=
  VectorMeasure.dirac 0 z - VectorMeasure.dirac 1 z

/-- The signed residual measure after moving an amount z. -/
def atomicFlatResidual (z : ℝ) : SignedMeasure ℝ :=
  VectorMeasure.dirac 0 (3 - z) - VectorMeasure.dirac 1 (2 - z)

theorem atomic_flat_residual_zero : atomicFlatResidual 0 = atomicFlatSource := by
  simp [atomicFlatResidual, atomicFlatSource]

theorem atomic_flat_residual_eq_sub_boundary (z : ℝ) :
    atomicFlatSource - atomicFlatBoundary z = atomicFlatResidual z := by
  ext s hs
  by_cases h₀ : (0 : ℝ) ∈ s <;> by_cases h₁ : (1 : ℝ) ∈ s <;>
    simp [atomicFlatSource, atomicFlatBoundary, atomicFlatResidual, VectorMeasure.sub_apply, hs, h₀, h₁]
  ring

private theorem positiveDirac_toSignedMeasure {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (a.toNNReal • Measure.dirac x).toSignedMeasure = VectorMeasure.dirac x a := by
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_nnreal_smul_apply]
  by_cases hx : x ∈ s
  · simp [Measure.real, Measure.dirac_apply_of_mem hx, VectorMeasure.dirac_apply_of_mem hs hx,
      Real.coe_toNNReal a ha]
  · simp [Measure.real, Measure.dirac_apply, hx]

private theorem two_weighted_dirac_mutuallySingular (a b : ℝ≥0) :
    (a • Measure.dirac (0 : ℝ)) ⟂ₘ (b • Measure.dirac (1 : ℝ)) := by
  refine ⟨{1}, MeasurableSet.singleton 1, ?_, ?_⟩ <;>
    simp [Measure.smul_apply]

/-- The Jordan parts are the two actual mutually singular weighted Dirac
measures, including the vanishing negative part at full transport. -/
theorem atomic_flat_residual_jordan_parts {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    (atomicFlatResidual z).toJordanDecomposition.posPart = (3 - z).toNNReal • Measure.dirac 0 ∧
      (atomicFlatResidual z).toJordanDecomposition.negPart = (2 - z).toNNReal • Measure.dirac 1 := by
  have ha : 0 ≤ 3 - z := by linarith [hz.2]
  have hb : 0 ≤ 2 - z := sub_nonneg.mpr hz.2
  let j : JordanDecomposition ℝ :=
    ⟨(3 - z).toNNReal • Measure.dirac 0, (2 - z).toNNReal • Measure.dirac 1,
      two_weighted_dirac_mutuallySingular (3 - z).toNNReal (2 - z).toNNReal⟩
  have hJ : (atomicFlatResidual z).toJordanDecomposition = j := by
    apply SignedMeasure.toJordanDecomposition_eq
    change VectorMeasure.dirac (0 : ℝ) (3 - z) - VectorMeasure.dirac 1 (2 - z) =
      ((3 - z).toNNReal • Measure.dirac 0).toSignedMeasure -
      ((2 - z).toNNReal • Measure.dirac 1).toSignedMeasure
    rw [positiveDirac_toSignedMeasure ha, positiveDirac_toSignedMeasure hb]
  rw [hJ]
  exact ⟨rfl, rfl⟩

theorem atomic_flat_source_jordan_parts :
    atomicFlatSource.toJordanDecomposition.posPart = (3 : ℝ≥0) • Measure.dirac 0 ∧
      atomicFlatSource.toJordanDecomposition.negPart = (2 : ℝ≥0) • Measure.dirac 1 := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  simpa [atomic_flat_residual_zero] using atomic_flat_residual_jordan_parts h₀

theorem atomic_flat_residual_totalVariation {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    (atomicFlatResidual z).totalVariation =
      (3 - z).toNNReal • Measure.dirac 0 + (2 - z).toNNReal • Measure.dirac 1 := by
  obtain ⟨hp, hn⟩ := atomic_flat_residual_jordan_parts hz
  rw [SignedMeasure.totalVariation, hp, hn]

/-- The actual total variation is finite and is carried by the compact set of two atoms. -/
theorem atomic_flat_residual_finite_compact {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    (atomicFlatResidual z).totalVariation univ < ∞ ∧ IsCompact ({0, 1} : Set ℝ) ∧
      (atomicFlatResidual z).totalVariation ({0, 1} : Set ℝ)ᶜ = 0 := by
  letI : IsFiniteMeasure (atomicFlatResidual z).totalVariation := by
    rw [atomic_flat_residual_totalVariation hz]
    infer_instance
  refine ⟨measure_lt_top _ _, ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact, ?_⟩
  rw [atomic_flat_residual_totalVariation hz]
  simp [Measure.add_apply, Measure.smul_apply]

/-- Mass of the residual measured by real signed total variation. -/
theorem atomic_flat_residual_mass {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    (atomicFlatResidual z).totalVariation univ = ENNReal.ofReal (5 - 2 * z) := by
  have ha : 0 ≤ 3 - z := by linarith [hz.2]
  have hb : 0 ≤ 2 - z := sub_nonneg.mpr hz.2
  rw [atomic_flat_residual_totalVariation hz, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  change ENNReal.ofReal (3 - z) + ENNReal.ofReal (2 - z) = ENNReal.ofReal (5 - 2 * z)
  rw [← ENNReal.ofReal_add ha hb]
  congr 1
  ring

theorem atomic_flat_source_mass : atomicFlatSource.totalVariation univ = 5 := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  simpa [atomic_flat_residual_zero] using atomic_flat_residual_mass h₀

/-- Signed integration over the residual evaluates the test at the two atoms. -/
theorem atomic_flat_residual_test_integral {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (φ : ℝ → ℝ) :
    bvSignedTestIntegral (atomicFlatResidual z) φ = (3 - z) * φ 0 - (2 - z) * φ 1 := by
  have ha : 0 ≤ 3 - z := by linarith [hz.2]
  have hb : 0 ≤ 2 - z := sub_nonneg.mpr hz.2
  obtain ⟨hp, hn⟩ := atomic_flat_residual_jordan_parts hz
  rw [bvSignedTestIntegral, hp, hn]
  simp [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

theorem atomic_flat_source_test_integral (φ : ℝ → ℝ) :
    bvSignedTestIntegral atomicFlatSource φ = 3 * φ 0 - 2 * φ 1 := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  simpa [atomic_flat_residual_zero] using atomic_flat_residual_test_integral h₀ φ

/-- The partial-pairing cost uses the actual residual mass and the actual
distance crossed by the transported amount. -/
def atomicFlatPartialCost (scale z : ℝ) : ℝ :=
  (atomicFlatResidual z).totalVariation.real univ + scale * dist (0 : ℝ) 1 * z

theorem atomic_flat_partial_cost {z : ℝ} (scale : ℝ) (hz : z ∈ Icc (0 : ℝ) 2) :
    atomicFlatPartialCost scale z = 5 + (scale - 2) * z := by
  have hn : 0 ≤ 5 - 2 * z := by linarith [hz.2]
  have hd : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
  rw [atomicFlatPartialCost, Measure.real, atomic_flat_residual_mass hz, ENNReal.toReal_ofReal hn, hd]
  ring

/-- A minimizer among the feasible amounts moving from the negative atom to the positive atom. -/
def AtomicFlatPartialMinimizer (scale z : ℝ) : Prop :=
  z ∈ Icc (0 : ℝ) 2 ∧ ∀ w ∈ Icc (0 : ℝ) 2, atomicFlatPartialCost scale z ≤ atomicFlatPartialCost scale w

/-- Full classification of the minimizers of the actual partial-pairing cost.

Math Workspace anchor: h-7b32a3a9091fdd98
-/
theorem atomic_flat_partial_argmin (scale z : ℝ) :
    AtomicFlatPartialMinimizer scale z ↔
      (scale < 2 ∧ z = 2) ∨ (scale = 2 ∧ z ∈ Icc (0 : ℝ) 2) ∨ (2 < scale ∧ z = 0) := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have h₂ : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  constructor
  · rintro ⟨hz, hzmin⟩
    rcases lt_trichotomy scale 2 with hscale | hscale | hscale
    · refine Or.inl ⟨hscale, ?_⟩
      by_contra hne
      have hlt := lt_of_le_of_ne hz.2 hne
      have hprod := mul_pos (sub_pos.mpr hscale) (sub_pos.mpr hlt)
      have hcost := hzmin 2 h₂
      rw [atomic_flat_partial_cost scale hz, atomic_flat_partial_cost scale h₂] at hcost
      nlinarith
    · exact Or.inr (Or.inl ⟨hscale, hz⟩)
    · refine Or.inr (Or.inr ⟨hscale, ?_⟩)
      by_contra hne
      have hlt := lt_of_le_of_ne hz.1 (Ne.symm hne)
      have hprod := mul_pos (sub_pos.mpr hscale) hlt
      have hcost := hzmin 0 h₀
      rw [atomic_flat_partial_cost scale hz, atomic_flat_partial_cost scale h₀] at hcost
      nlinarith
  · rintro (⟨hscale, rfl⟩ | ⟨rfl, hz⟩ | ⟨hscale, rfl⟩)
    · refine ⟨h₂, fun w hw => ?_⟩
      rw [atomic_flat_partial_cost scale h₂, atomic_flat_partial_cost scale hw]
      have hprod := mul_nonneg (sub_nonneg.mpr hscale.le) (sub_nonneg.mpr hw.2)
      nlinarith
    · refine ⟨hz, fun w hw => ?_⟩
      rw [atomic_flat_partial_cost 2 hz, atomic_flat_partial_cost 2 hw]
      norm_num
    · refine ⟨h₀, fun w hw => ?_⟩
      rw [atomic_flat_partial_cost scale h₀, atomic_flat_partial_cost scale hw]
      have hprod := mul_nonneg (sub_nonneg.mpr hscale.le) hw.1
      nlinarith

private theorem inf_partial_cost_eq_of_minimizer {scale z : ℝ} (h : AtomicFlatPartialMinimizer scale z) :
    sInf (atomicFlatPartialCost scale '' Icc (0 : ℝ) 2) = atomicFlatPartialCost scale z := by
  refine IsLeast.csInf_eq ⟨⟨z, h.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact h.2 w hw

/-- The true minimum of the partial-pairing costs over the feasible closed interval. -/
theorem atomic_flat_partial_minimum (scale : ℝ) :
    sInf (atomicFlatPartialCost scale '' Icc (0 : ℝ) 2) = if scale < 2 then 1 + 2 * scale else 5 := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have h₂ : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  by_cases hscale : scale < 2
  · have hOpt := (atomic_flat_partial_argmin scale 2).2 (Or.inl ⟨hscale, rfl⟩)
    rw [if_pos hscale, inf_partial_cost_eq_of_minimizer hOpt, atomic_flat_partial_cost scale h₂]
    ring
  · have hOpt : AtomicFlatPartialMinimizer scale 0 := by
      apply (atomic_flat_partial_argmin scale 0).2
      rcases eq_or_lt_of_le (le_of_not_gt hscale) with he | hl
      · exact Or.inr (Or.inl ⟨he.symm, h₀⟩)
      · exact Or.inr (Or.inr ⟨hl, rfl⟩)
    rw [if_neg hscale, inf_partial_cost_eq_of_minimizer hOpt, atomic_flat_partial_cost scale h₀]
    ring

end MathLibrary.GeometricMeasureTheory
