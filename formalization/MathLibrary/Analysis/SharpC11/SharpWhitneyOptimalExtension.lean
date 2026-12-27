import MathLibrary.Analysis.SharpC11.SharpWhitneyPairConstant
import MathLibrary.Analysis.SharpC11.SharpWhitneyGlobalGluing
import MathLibrary.Analysis.SharpC11.EndpointC11Optimal
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set MathLibrary.Analysis
open scoped NNReal ENNReal ContDiff

private theorem c11_translate {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hLip : LipschitzWith M (deriv F)) (s : ℝ) :
    ContDiff ℝ 1 (fun x => F (x + s)) ∧
      LipschitzWith M (deriv (fun x => F (x + s))) := by
  refine ⟨hF.fun_comp (contDiff_id.add contDiff_const), LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [deriv_comp_add_const, deriv_comp_add_const, ← dist_add_right x y s]
  exact hLip.dist_le_mul (x + s) (y + s)

/-- The actual two-point cost is a lower bound for every global extension bound. -/
theorem sharpJetPairConstant_le_of_extension {f d F : ℝ → ℝ} {M : ℝ≥0} {p q : ℝ}
    (hpq : p < q) (hF : ContDiff ℝ 1 F) (hLip : LipschitzWith M (deriv F))
    (hFp : F p = f p) (hFq : F q = f q) (hDp : deriv F p = d p) (hDq : deriv F q = d q) :
    sharpJetPairConstant f d p q ≤ (M : ℝ) := by
  let ℓ := q - p
  let G := fun t : ℝ => F (t + p)
  have hℓ : 0 < ℓ := sub_pos.mpr hpq
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.mpr hℓ.le
  have hℓMem : ℓ ∈ Icc 0 ℓ := right_mem_Icc.mpr hℓ.le
  obtain ⟨hG, hGLip⟩ := c11_translate hF hLip p
  have hWithin : EqOn (derivWithin G (Icc 0 ℓ)) (deriv G) (Icc 0 ℓ) := by
    intro t ht
    exact (hG.differentiable_one t).derivWithin (uniqueDiffOn_Icc hℓ t ht)
  have hRestriction : LipschitzOnWith M (derivWithin G (Icc 0 ℓ)) (Icc 0 ℓ) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    rw [hWithin hx, hWithin hy]
    exact hGLip.dist_le_mul x y
  change endpointOptimalSlopeConstant ℓ (f q - f p - ℓ * (d p + d q) / 2) (d q - d p) ≤ (M : ℝ)
  apply (endpoint_c11_iff_optimal_le hℓ).mp
  refine ⟨G, hG.contDiffOn, hRestriction, ?_, ?_, ?_, ?_⟩
  · simpa only [G, zero_add] using hFp
  · simpa only [G, ℓ, sub_add_cancel] using hFq
  · rw [hWithin h0, show G = (fun t : ℝ => F (t + p)) from rfl, deriv_comp_add_const, zero_add]
    exact hDp
  · rw [hWithin hℓMem, show G = (fun t : ℝ => F (t + p)) from rfl, deriv_comp_add_const]
    simpa only [ℓ, sub_add_cancel] using hDq

/-- A bound on one pair's cost yields an actual interpolant at the original
endpoints, with the same global derivative Lipschitz bound. -/
theorem exists_global_endpoint_extension_of_sharpJetPairConstant_le
    {f d : ℝ → ℝ} {M : ℝ≥0} {p q : ℝ} (hpq : p < q)
    (hCost : sharpJetPairConstant f d p q ≤ (M : ℝ)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      F p = f p ∧ F q = f q ∧ deriv F p = d p ∧ deriv F q = d q := by
  obtain ⟨G, hG, hLip, hValue0, hValueℓ, hDeriv0, hDerivℓ⟩ :=
    exists_endpoint_c11_global_of_optimal_le (sub_pos.mpr hpq) hCost
  obtain ⟨hF, hFLip⟩ := c11_translate hG hLip (-p)
  refine ⟨fun t : ℝ => G (t + -p), hF, hFLip, ?_, ?_, ?_, ?_⟩
  · simpa only [add_neg_cancel] using hValue0
  · simpa only [sub_eq_add_neg] using hValueℓ
  · simpa only [deriv_comp_add_const, add_neg_cancel] using hDeriv0
  · simpa only [deriv_comp_add_const, sub_eq_add_neg] using hDerivℓ

/-- Feasible global Lipschitz bounds are exactly the bounds on the extended
supremum of the two-point constants. -/
theorem exists_global_c11_iff_sharpJetOptimalConstant_le {E : Set ℝ} (hE : IsCompact E)
    (hne : E.Nonempty) {f d : ℝ → ℝ} {M : ℝ≥0} :
    (∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      EqOn F f E ∧ EqOn (deriv F) d E) ↔ sharpJetOptimalConstant E f d ≤ (M : ℝ≥0∞) := by
  constructor
  · rintro ⟨F, hF, hLip, hVal, hDeriv⟩
    apply sharpJetOptimalConstant_le_iff.mpr
    intro p hp q hq hpq
    exact sharpJetPairConstant_le_of_extension hpq hF hLip
      (hVal hp) (hVal hq) (hDeriv hp) (hDeriv hq)
  · intro hOpt
    have hPair := sharpJetOptimalConstant_le_iff.mp hOpt
    apply exists_global_c11_of_pairwise_extensions hE hne
    intro p hp q hq hpq
    exact exists_global_endpoint_extension_of_sharpJetPairConstant_le hpq (hPair p hp q hq hpq)

/-- A global continuously differentiable extension with Lipschitz derivative
exists exactly when the two-point supremum is finite.

Math Workspace anchor: h-93035be62745905b
-/
theorem exists_global_c11_iff_sharpJetOptimalConstant_finite {E : Set ℝ} (hE : IsCompact E)
    (hne : E.Nonempty) {f d : ℝ → ℝ} :
    (∃ (M : ℝ≥0) (F : ℝ → ℝ), ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      EqOn F f E ∧ EqOn (deriv F) d E) ↔ sharpJetOptimalConstant E f d ≠ ⊤ := by
  constructor
  · rintro ⟨M, F, hF, hLip, hVal, hDeriv⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((exists_global_c11_iff_sharpJetOptimalConstant_le hE hne).mp ⟨F, hF, hLip, hVal, hDeriv⟩)
  · intro hFinite
    let M := (sharpJetOptimalConstant E f d).toNNReal
    use M
    apply (exists_global_c11_iff_sharpJetOptimalConstant_le hE hne).mpr
    rw [show (M : ℝ≥0∞) = sharpJetOptimalConstant E f d from ENNReal.coe_toNNReal hFinite]

/-- The finite two-point supremum is attained as the least feasible global
derivative Lipschitz bound.

Math Workspace anchor: h-93035be62745905b
-/
theorem isLeast_global_c11_sharpJetOptimalConstant {E : Set ℝ} (hE : IsCompact E)
    (hne : E.Nonempty) {f d : ℝ → ℝ} (hFinite : sharpJetOptimalConstant E f d ≠ ⊤) :
    IsLeast {M : ℝ≥0 | ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      EqOn F f E ∧ EqOn (deriv F) d E} (sharpJetOptimalConstant E f d).toNNReal := by
  refine ⟨?_, fun M hM => ?_⟩
  · apply (exists_global_c11_iff_sharpJetOptimalConstant_le hE hne).mpr
    rw [ENNReal.coe_toNNReal hFinite]
  · have hBound := (exists_global_c11_iff_sharpJetOptimalConstant_le hE hne).mp hM
    exact ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal hFinite])

end MathLibrary.Analysis.WhitneyFiniteOrder
