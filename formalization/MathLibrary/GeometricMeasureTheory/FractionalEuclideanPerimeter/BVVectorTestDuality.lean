import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Euclidean vector tests for the (L^1) norm -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Compactly supported (C^1) vector fields of pointwise Euclidean norm at most one. -/
def BVVectorTestAdmissible {n : ℕ} (φ : 𝔼[n] → 𝔼[n]) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1

private def smoothUnitCutoff {n : ℕ} (δ : ℝ) (v : 𝔼[n]) : 𝔼[n] :=
  (Real.sqrt (⟪v, v⟫_ℝ + δ ^ 2))⁻¹ • v

private theorem smoothUnitCutoff_contDiff {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (smoothUnitCutoff (n := n) δ) := by
  unfold smoothUnitCutoff
  have hs : ContDiff ℝ ∞ (fun v : 𝔼[n] => ⟪v, v⟫_ℝ + δ ^ 2) :=
    (contDiff_id.inner ℝ contDiff_id).add contDiff_const
  have hp (v : 𝔼[n]) : 0 < ⟪v, v⟫_ℝ + δ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  exact ((hs.sqrt fun v => (hp v).ne').inv fun v => (Real.sqrt_pos.2 (hp v)).ne').smul contDiff_id

private theorem smoothUnitCutoff_estimates {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (v : 𝔼[n]) :
    ‖smoothUnitCutoff δ v‖ ≤ 1 ∧ ‖v‖ - ⟪smoothUnitCutoff δ v, v⟫_ℝ ≤ δ := by
  let a := Real.sqrt (‖v‖ ^ 2 + δ ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlower : ‖v‖ ≤ a := by
    calc
      ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ a := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have hupper : a ≤ ‖v‖ + δ := by
    dsimp [a]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (norm_nonneg v) hδ.le]
  have hratio : ‖v‖ / a ≤ 1 := (div_le_one ha).2 hlower
  have heq : smoothUnitCutoff δ v = a⁻¹ • v := by
    unfold smoothUnitCutoff a
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← div_eq_inv_mul]
    exact hratio
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hfactor : ‖v‖ - a⁻¹ * ‖v‖ ^ 2 = (‖v‖ / a) * (a - ‖v‖) := by
      field_simp [ha.ne']
    rw [hfactor]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hlower) hratio).trans
      (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hupper))

variable {n : ℕ} {μ : Measure 𝔼[n]} {G φ : 𝔼[n] → 𝔼[n]}

private theorem integrable_bv_test_inner (hG : Integrable G μ) (hφ : BVVectorTestAdmissible φ) :
    Integrable (fun x => ⟪φ x, G x⟫_ℝ) μ :=
  hG.norm.mono' (hφ.1.continuous.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (φ x) (G x)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hφ.2.2 x)))

variable [IsFiniteMeasure μ]

/-- Actual smooth, compactly supported vector tests of norm at most one approximate the
(L^1) norm from below. -/
theorem exists_bv_vector_test_pairing_approx (hG : Integrable G μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝔼[n] → 𝔼[n], BVVectorTestAdmissible φ ∧ ContDiff ℝ ∞ φ ∧
      (∫ x, ‖G x‖ ∂μ) - ε ≤ ∫ x, ⟪φ x, G x⟫_ℝ ∂μ := by
  obtain ⟨g, hgSupport, hgSmooth, hgApprox⟩ :=
    (memLp_one_iff_integrable.mpr hG).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
      (show 0 < ε / 4 by positivity)
  have hgInt : Integrable g μ := hgSmooth.continuous.integrable_of_hasCompactSupport hgSupport
  have hDiff : Integrable (G - g) μ := hG.sub hgInt
  have hApprox : (∫ x, ‖G x - g x‖ ∂μ) ≤ ε / 4 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 4)).mp
    change ENNReal.ofReal (∫ x, ‖(G - g) x‖ ∂μ) ≤ _
    rw [ofReal_integral_norm_eq_lintegral_enorm hDiff, ← eLpNorm_one_eq_lintegral_enorm]
    exact hgApprox
  let δ := ε / 2 / (μ.real univ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδMass : μ.real univ * δ ≤ ε / 2 := calc
    _ ≤ (μ.real univ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = _ := by
      dsimp [δ]
      field_simp [show μ.real univ + 1 ≠ 0 by positivity]
  let ψ := smoothUnitCutoff δ ∘ g
  have hSmooth : ContDiff ℝ ∞ ψ := (smoothUnitCutoff_contDiff hδ).comp hgSmooth
  have hψ : BVVectorTestAdmissible ψ :=
    ⟨hSmooth.of_le (by simp), hgSupport.comp_left (by simp [smoothUnitCutoff]),
      fun x => (smoothUnitCutoff_estimates hδ (g x)).1⟩
  have hPoint (x : 𝔼[n]) : ‖G x‖ ≤ ⟪ψ x, G x⟫_ℝ + 2 * ‖G x - g x‖ + δ := by
    have htri : ‖G x‖ ≤ ‖G x - g x‖ + ‖g x‖ := norm_le_norm_sub_add (G x) (g x)
    have hinner : ⟪ψ x, g x - G x⟫_ℝ ≤ ‖G x - g x‖ := calc
      _ ≤ ‖ψ x‖ * ‖g x - G x‖ := real_inner_le_norm _ _
      _ ≤ ‖G x - g x‖ := by
        rw [norm_sub_rev]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ.2.2 x)
    rw [inner_sub_right] at hinner
    have hgap : ‖g x‖ - ⟪ψ x, g x⟫_ℝ ≤ δ := (smoothUnitCutoff_estimates hδ (g x)).2
    linarith
  have hPairInt := integrable_bv_test_inner hG hψ
  have hErrorInt : Integrable (fun x => (2 : ℝ) * ‖G x - g x‖) μ := hDiff.norm.const_mul 2
  have hIntegral :
      (∫ x, ‖G x‖ ∂μ) ≤ (∫ x, ⟪ψ x, G x⟫_ℝ ∂μ) + 2 * (∫ x, ‖G x - g x‖ ∂μ) + μ.real univ * δ := calc
    _ ≤ ∫ x, ⟪ψ x, G x⟫_ℝ + 2 * ‖G x - g x‖ + δ ∂μ :=
      integral_mono hG.norm ((hPairInt.add hErrorInt).add (integrable_const δ)) hPoint
    _ = (∫ x, ⟪ψ x, G x⟫_ℝ + 2 * ‖G x - g x‖ ∂μ) + (∫ _ : 𝔼[n], δ ∂μ) :=
      integral_add (hPairInt.add hErrorInt) (integrable_const δ)
    _ = _ := by
      have hadd : (∫ x, ⟪ψ x, G x⟫_ℝ + 2 * ‖G x - g x‖ ∂μ) =
          (∫ x, ⟪ψ x, G x⟫_ℝ ∂μ) + (∫ x, 2 * ‖G x - g x‖ ∂μ) :=
        integral_add hPairInt hErrorInt
      rw [hadd, integral_const_mul, integral_const, smul_eq_mul]
  exact ⟨ψ, hψ, hSmooth, by linarith⟩

/-- The vector (L^1) norm is the supremum of pairings with actual bounded
(C^1), compactly supported vector tests. -/
theorem bv_vector_l1_norm_eq_test_sup (hG : Integrable G μ) :
    (⨆ φ : {φ : 𝔼[n] → 𝔼[n] // BVVectorTestAdmissible φ},
      ENNReal.ofReal (∫ x, ⟪φ.val x, G x⟫_ℝ ∂μ)) = ENNReal.ofReal (∫ x, ‖G x‖ ∂μ) := by
  let S := ⨆ φ : {φ : 𝔼[n] → 𝔼[n] // BVVectorTestAdmissible φ},
    ENNReal.ofReal (∫ x, ⟪φ.val x, G x⟫_ℝ ∂μ)
  have hUpper : S ≤ ENNReal.ofReal (∫ x, ‖G x‖ ∂μ) := by
    refine iSup_le fun φ => ENNReal.ofReal_le_ofReal (integral_mono
      (integrable_bv_test_inner hG φ.property) hG.norm fun x => ?_)
    exact (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (φ.property.2.2 x))
  have hFinite : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
  refine le_antisymm hUpper ?_
  have hReal : (∫ x, ‖G x‖ ∂μ) ≤ S.toReal := by
    by_contra hNo
    have hε : 0 < ((∫ x, ‖G x‖ ∂μ) - S.toReal) / 2 := by
      exact half_pos (sub_pos.mpr (lt_of_not_ge hNo))
    obtain ⟨φ, hφ, _, hPair⟩ := exists_bv_vector_test_pairing_approx hG hε
    have hBelow : ENNReal.ofReal (∫ x, ⟪φ x, G x⟫_ℝ ∂μ) ≤ S :=
      le_iSup (fun φ : {φ : 𝔼[n] → 𝔼[n] // BVVectorTestAdmissible φ} =>
        ENNReal.ofReal (∫ x, ⟪φ.val x, G x⟫_ℝ ∂μ)) ⟨φ, hφ⟩
    have hPairLe := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hBelow.trans_eq (ENNReal.ofReal_toReal hFinite).symm)
    linarith
  exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_toReal hFinite)

end MathLibrary.GeometricMeasureTheory
