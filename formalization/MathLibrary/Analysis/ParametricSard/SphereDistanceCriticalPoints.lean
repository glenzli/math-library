import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace MathLibrary.Analysis

open Metric
open scoped Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sphereHalfSquaredDistance (b q : E) : ℝ := (1 / 2 : ℝ) * ‖q - b‖ ^ 2

theorem sphereHalfSquaredDistance_formula {b q : E} (hq : ‖q‖ = 1) :
    sphereHalfSquaredDistance b q = (1 + ‖b‖ ^ 2) / 2 - ⟪q, b⟫_ℝ := by
  rw [sphereHalfSquaredDistance, norm_sub_sq_real, hq, one_pow]
  ring

theorem hasFDerivAt_sphereHalfSquaredDistance (b q : E) :
    HasFDerivAt (sphereHalfSquaredDistance b) (innerSL ℝ (q - b)) q := by
  have hSub : HasFDerivAt (fun x : E => x - b) (ContinuousLinearMap.id ℝ E) q :=
    (hasFDerivAt_id q).sub_const b
  have h := hSub.norm_sq.const_mul (1 / 2 : ℝ)
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, two_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem fderiv_sphereHalfSquaredDistance_tangent (b q v : E) (hv : ⟪q, v⟫_ℝ = 0) :
    fderiv ℝ (sphereHalfSquaredDistance b) q v = -⟪b, v⟫_ℝ := by
  rw [(hasFDerivAt_sphereHalfSquaredDistance b q).fderiv, innerSL_apply_apply, inner_sub_left, hv, zero_sub]

theorem sphereHalfSquaredDistance_tangent_critical_iff_parallel (b q : E) (hq : ‖q‖ = 1) :
    (∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0) ↔
      b = ⟪q, b⟫_ℝ • q := by
  constructor
  · intro hCritical
    let v := b - ⟪q, b⟫_ℝ • q
    have hqSelf : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
    have hv : ⟪q, v⟫_ℝ = 0 := by
      change ⟪q, b - ⟪q, b⟫_ℝ • q⟫_ℝ = 0
      rw [inner_sub_right, real_inner_smul_right, hqSelf, mul_one, sub_self]
    have hAt := hCritical v hv
    rw [fderiv_sphereHalfSquaredDistance_tangent b q v hv, neg_eq_zero] at hAt
    have hvSelf : ⟪v, v⟫_ℝ = 0 := by
      change ⟪b - ⟪q, b⟫_ℝ • q, v⟫_ℝ = 0
      simp [inner_sub_left, real_inner_smul_left, hv, hAt]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hvSelf)
  · intro hb v hv
    rw [fderiv_sphereHalfSquaredDistance_tangent b q v hv]
    have hInner := congrArg (fun w : E => ⟪w, v⟫_ℝ) hb
    simp only [real_inner_smul_left, hv, mul_zero] at hInner
    rw [hInner, neg_zero]

theorem sphereHalfSquaredDistance_tangent_critical_iff_poles {b q : E} (hb : b ≠ 0) (hq : ‖q‖ = 1) :
    (∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0) ↔
      q = ‖b‖⁻¹ • b ∨ q = -(‖b‖⁻¹ • b) := by
  constructor
  · intro hCritical
    have hParallel := (sphereHalfSquaredDistance_tangent_critical_iff_parallel b q hq).mp hCritical
    let c := ⟪q, b⟫_ℝ
    change b = c • q at hParallel
    have hc : c ≠ 0 := by
      intro hcZero
      apply hb
      rwa [hcZero, zero_smul] at hParallel
    have hNorm : ‖b‖ = |c| := by
      calc
        ‖b‖ = ‖c • q‖ := congrArg norm hParallel
        _ = |c| := by rw [norm_smul, Real.norm_eq_abs, hq, mul_one]
    have hNormalize : q = c⁻¹ • b := by
      have h := congrArg (fun z : E => c⁻¹ • z) hParallel
      simpa only [inv_smul_smul₀ hc] using h.symm
    rcases le_or_gt 0 c with hPositive | hNegative
    · left
      rwa [hNorm, abs_of_nonneg hPositive]
    · right
      rwa [hNorm, abs_of_neg hNegative, inv_neg, neg_smul, neg_neg]
  · intro hPole v hv
    rw [fderiv_sphereHalfSquaredDistance_tangent b q v hv]
    rcases hPole with hp | hp
    · rw [hp, real_inner_smul_left] at hv
      exact neg_eq_zero.mpr ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hb)))
    · rw [hp, inner_neg_left, neg_eq_zero, real_inner_smul_left] at hv
      exact neg_eq_zero.mpr ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hb)))

theorem sphereHalfSquaredDistance_poles_unit_distinct {b : E} (hb : b ≠ 0) :
    ‖‖b‖⁻¹ • b‖ = 1 ∧ ‖-(‖b‖⁻¹ • b)‖ = 1 ∧ ‖b‖⁻¹ • b ≠ -(‖b‖⁻¹ • b) := by
  have hUnit : ‖‖b‖⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg b),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  refine ⟨hUnit, by rwa [norm_neg], ?_⟩
  intro h
  let q := ‖b‖⁻¹ • b
  have hSum : (2 : ℝ) • q = 0 := by
    rw [two_smul]
    exact (congrArg (fun x : E => x + q) h).trans (neg_add_cancel q)
  have hZero : q = 0 := (smul_eq_zero.mp hSum).resolve_left two_ne_zero
  change ‖q‖ = 1 at hUnit
  rw [hZero, norm_zero] at hUnit
  norm_num at hUnit

/-- The ambient orthogonality criterion uses the actual manifold differential of the sphere. -/
theorem mfderiv_sphereHalfSquaredDistance_critical_iff {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (b : E) (q : sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun x : sphere (0 : E) 1 => sphereHalfSquaredDistance b x) q = 0 ↔
      ∀ v, ⟪(q : E), v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) (q : E) v = 0 := by
  let inclusion : sphere (0 : E) 1 → E := (↑)
  let J : TangentSpace (𝓡 n) q →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) inclusion q
  have hInclusion := (contMDiff_coe_sphere (n := n) q).mdifferentiableAt one_ne_zero
  have hOuter := (hasFDerivAt_sphereHalfSquaredDistance b (q : E)).differentiableAt.mdifferentiableAt
  have hDerivative : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (sphereHalfSquaredDistance b ∘ inclusion) q =
      (fderiv ℝ (sphereHalfSquaredDistance b) (q : E)).comp J := by
    rw [mfderiv_comp q hOuter hInclusion, mfderiv_eq_fderiv]
    rfl
  have hRange : J.range = (ℝ ∙ (q : E))ᗮ := range_mfderiv_coe_sphere q
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (sphereHalfSquaredDistance b ∘ inclusion) q = 0 ↔ _
  rw [hDerivative]
  constructor
  · intro h v hv
    have hOrth : v ∈ (ℝ ∙ (q : E))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
    have hInRange : v ∈ J.range := hRange.symm ▸ hOrth
    obtain ⟨w, rfl⟩ := hInRange
    exact DFunLike.congr_fun h w
  · intro h
    ext w
    exact h (J w) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (hRange ▸ LinearMap.mem_range_self J.toLinearMap w))

/-- Math Workspace anchor: h-c9088fd09192915e
-/
theorem mfderiv_sphereHalfSquaredDistance_critical_iff_poles {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {b : E} (hb : b ≠ 0) (q : sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun x : sphere (0 : E) 1 => sphereHalfSquaredDistance b x) q = 0 ↔
      (q : E) = ‖b‖⁻¹ • b ∨ (q : E) = -(‖b‖⁻¹ • b) :=
  (mfderiv_sphereHalfSquaredDistance_critical_iff b q).trans
    (sphereHalfSquaredDistance_tangent_critical_iff_poles hb (mem_sphere_zero_iff_norm.mp q.property))

end MathLibrary.Analysis
