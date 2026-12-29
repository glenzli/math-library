import MathLibrary.FunctionalAnalysis.ControlledExtensions
import MathLibrary.FunctionalAnalysis.CoordinateAtomicDuals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Boundary cases and norm-preserving Hahn–Banach extensions

The examples compare the assumptions of the dominated extension theorem, the
effect of changing the norm on the plane, and the extension data retained by
the real part of a complex functional.
-/

open Set

namespace MathLibrary.FunctionalAnalysis

section BoundaryCases

/-- The control in the counterexample without subadditivity. -/
noncomputable def minimumPlaneControl (x : ℝ × ℝ) : ℝ := min |x.1| |x.2|

theorem minimumPlaneControl_hom_nonneg (r : ℝ) (hr : 0 ≤ r) (x : ℝ × ℝ) :
    minimumPlaneControl (r • x) = r * minimumPlaneControl x := by
  change min |r * x.1| |r * x.2| = r * min |x.1| |x.2|
  rw [abs_mul, abs_mul, abs_of_nonneg hr, mul_min_of_nonneg _ _ hr]

theorem minimumPlaneControl_diagonal (s : ℝ) : minimumPlaneControl (s, s) = |s| := min_self _

theorem minimumPlaneControl_dominates_diagonal (s : ℝ) : s ≤ minimumPlaneControl (s, s) :=
  minimumPlaneControl_diagonal s ▸ le_abs_self s

theorem minimumPlaneControl_not_subadditive :
    ¬ ∀ x y, minimumPlaneControl (x + y) ≤ minimumPlaneControl x + minimumPlaneControl y := by
  intro h
  have haxes := h (1, 0) (0, 1)
  rw [show (1, 0) + (0, 1) = ((1, 1) : ℝ × ℝ) by apply Prod.ext <;> norm_num] at haxes
  norm_num [minimumPlaneControl, min_def] at haxes

/-- Domination forces a linear map to vanish on both coordinate vectors.

Math Workspace anchor: h-1b9e7fe303a0c4b2
-/
theorem minimumPlaneControl_no_extension :
    ¬ ∃ F : (ℝ × ℝ) →ₗ[ℝ] ℝ, (∀ s : ℝ, F (s, s) = s) ∧ ∀ x, F x ≤ minimumPlaneControl x := by
  rintro ⟨F, hdiag, hcontrol⟩
  have hp₁ : F (1, 0) ≤ 0 := by
    simpa [minimumPlaneControl, min_def] using hcontrol (1, 0)
  have hp₂ : F (0, 1) ≤ 0 := by
    simpa [minimumPlaneControl, min_def] using hcontrol (0, 1)
  have hn₁ : -F (1, 0) ≤ 0 := by
    have h := hcontrol (-((1, 0) : ℝ × ℝ))
    rw [map_neg] at h
    simpa [minimumPlaneControl, min_def] using h
  have hn₂ : -F (0, 1) ≤ 0 := by
    have h := hcontrol (-((0, 1) : ℝ × ℝ))
    rw [map_neg] at h
    simpa [minimumPlaneControl, min_def] using h
  have hs : F (1, 1) = F (1, 0) + F (0, 1) := by
    simpa using F.map_add ((1, 0) : ℝ × ℝ) (0, 1)
  have h₁ : F (1, 0) = 0 := by linarith
  have h₂ : F (0, 1) = 0 := by linarith
  rw [hdiag 1, h₁, h₂] at hs
  norm_num at hs

/-- The open upper half-plane together with the origin. -/
def positiveVerticalCone : Set (ℝ × ℝ) := {x | 0 < x.2 ∨ x = 0}

private theorem positiveVerticalCone_add_mem {x y : ℝ × ℝ}
    (hx : x ∈ positiveVerticalCone) (hy : y ∈ positiveVerticalCone) : x + y ∈ positiveVerticalCone := by
  rcases hx with hx | rfl
  · rcases hy with hy | rfl
    · exact Or.inl (add_pos hx hy)
    · simpa only [add_zero] using (Or.inl hx : x ∈ positiveVerticalCone)
  · simpa only [zero_add] using hy

private theorem positiveVerticalCone_smul_iff {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ) :
    r • x ∈ positiveVerticalCone ↔ x ∈ positiveVerticalCone := by
  change (0 < r * x.2 ∨ r • x = 0) ↔ (0 < x.2 ∨ x = 0)
  rw [mul_pos_iff_of_pos_left hr, smul_eq_zero]
  simp only [hr.ne', false_or]

/-- The zero and positive-infinity control in Exercise 4.2. -/
noncomputable def extendedPlaneControl (x : ℝ × ℝ) : EReal := by
  classical exact if x ∈ positiveVerticalCone then 0 else ⊤

theorem extendedPlaneControl_subadditive (x y : ℝ × ℝ) :
    extendedPlaneControl (x + y) ≤ extendedPlaneControl x + extendedPlaneControl y := by
  by_cases hx : x ∈ positiveVerticalCone <;> by_cases hy : y ∈ positiveVerticalCone
  · have hxy := positiveVerticalCone_add_mem hx hy
    simp [extendedPlaneControl, hx, hy, hxy]
  · simp [extendedPlaneControl, hx, hy]
  · simp [extendedPlaneControl, hx, hy]
  · simp [extendedPlaneControl, hx, hy]

theorem extendedPlaneControl_hom_nonneg (r : ℝ) (hr : 0 ≤ r) (x : ℝ × ℝ) :
    extendedPlaneControl (r • x) = (r : EReal) * extendedPlaneControl x := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp [extendedPlaneControl, positiveVerticalCone]
  · by_cases hx : x ∈ positiveVerticalCone
    · have hx' := (positiveVerticalCone_smul_iff hr x).mpr hx
      simp [extendedPlaneControl, hx, hx']
    · have hx' := mt (positiveVerticalCone_smul_iff hr x).mp hx
      simp [extendedPlaneControl, hx, hx', EReal.coe_mul_top_of_pos hr]

theorem extendedPlaneControl_horizontal_dominated (s : ℝ) : (s : EReal) ≤ extendedPlaneControl (s, 0) := by
  by_cases hs : s = 0
  · subst s
    simp [extendedPlaneControl, positiveVerticalCone, Prod.ext_iff]
  · simp [extendedPlaneControl, positiveVerticalCone, Prod.ext_iff, hs]

theorem extendedPlaneControl_height_one (s : ℝ) : extendedPlaneControl (s, 1) = 0 := by
  simp [extendedPlaneControl, positiveVerticalCone]

theorem extendedPlaneControl_height_neg_one (s : ℝ) : extendedPlaneControl (s, -1) = ⊤ := by
  simp [extendedPlaneControl, positiveVerticalCone, Prod.ext_iff]

/-- Fixing height one would bound every real horizontal coordinate from above.

Math Workspace anchor: h-b48d1e6ffd780a34
-/
theorem extendedPlaneControl_no_extension :
    ¬ ∃ F : (ℝ × ℝ) →ₗ[ℝ] ℝ, (∀ s : ℝ, F (s, 0) = s) ∧
      ∀ x, (F x : EReal) ≤ extendedPlaneControl x := by
  rintro ⟨F, haxis, hcontrol⟩
  let s := 1 - F (0, 1)
  have hs : F (s, 1) = 1 := by
    rw [show (s, (1 : ℝ)) = (s, 0) + (0, 1) by simp, map_add, haxis]
    dsimp [s]
    ring
  have h := hcontrol (s, 1)
  rw [hs, extendedPlaneControl_height_one, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
  norm_num at h

/-- Both extended endpoints are negative infinity. The upper endpoint excludes every real parameter.

Math Workspace anchor: h-1091c593011d8707
-/
theorem extendedPlaneControl_endpoints :
    sSup (range fun s : ℝ => (s : EReal) - extendedPlaneControl (s, -1)) = ⊥ ∧
      sInf (range fun s : ℝ => extendedPlaneControl (s, 1) - (s : EReal)) = ⊥ := by
  constructor
  · refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨s, rfl⟩
    simp [extendedPlaneControl_height_neg_one, EReal.sub_top]
  · refine le_antisymm ?_ bot_le
    by_contra! h
    obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hmem : (r : EReal) ∈ range (fun s : ℝ => extendedPlaneControl (s, 1) - (s : EReal)) := by
      exact ⟨-r, by simp [extendedPlaneControl_height_one, EReal.coe_neg]⟩
    exact (not_lt_of_ge (sInf_le hmem)) hr

end BoundaryCases

section PlaneNorms

variable {𝕜 : Type*} [RCLike 𝕜]

private def finTwoPlaneIsometry (𝕜 : Type*) [RCLike 𝕜] : (Fin 2 → 𝕜) ≃ₗᵢ[𝕜] (𝕜 × 𝕜) where
  toLinearEquiv := LinearEquiv.finTwoArrow 𝕜 𝕜
  norm_map' x := by
    change max ‖x 0‖ ‖x 1‖ = ‖x‖
    have hx := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl
    refine le_antisymm (max_le (hx 0) (hx 1)) ?_
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg (x 0)).trans (le_max_left _ _))).mpr ?_
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- On the plane with the maximum norm, the two coefficients determine the dual norm.

Math Workspace anchor: h-532a83036c7ab8f0
-/
theorem maxNormPlaneDual_norm (F : StrongDual 𝕜 (𝕜 × 𝕜)) :
    ‖F‖ = ‖F (1, 0)‖ + ‖F (0, 1)‖ := by
  let e := finTwoPlaneIsometry 𝕜
  let g := F.comp e.toLinearIsometry.toContinuousLinearMap
  have hnorm : ‖g‖ = ‖F‖ := by
    apply le_antisymm
    · refine g.opNorm_le_bound (norm_nonneg _) fun x => ?_
      change ‖F (e x)‖ ≤ ‖F‖ * ‖x‖
      rw [← e.norm_map x]
      exact F.le_opNorm (e x)
    · refine F.opNorm_le_bound (norm_nonneg _) fun x => ?_
      have h := g.le_opNorm (e.symm x)
      change ‖F (e (e.symm x))‖ ≤ ‖g‖ * ‖e.symm x‖ at h
      simpa only [e.apply_symm_apply, e.symm.norm_map] using h
  have hg : g.toLinearMap.toContinuousLinearMap = g := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  calc
    ‖F‖ = ‖g‖ := hnorm.symm
    _ = ∑ i, ‖finiteDualCoefficients g.toLinearMap i‖ := by
      simpa only [hg] using norm_finiteDualLinearMap g.toLinearMap
    _ = ‖F (1, 0)‖ + ‖F (0, 1)‖ := by
      rw [Fin.sum_univ_two]
      let e₀ : Fin 2 → 𝕜 := Pi.single 0 1
      let e₁ : Fin 2 → 𝕜 := Pi.single 1 1
      change ‖F (e₀ 0, e₀ 1)‖ + ‖F (e₁ 0, e₁ 1)‖ = _
      simp [e₀, e₁]

/-- The scalar linear form on the plane carrying the maximum norm. -/
noncomputable def maxNormPlaneForm (a b : 𝕜) : StrongDual 𝕜 (𝕜 × 𝕜) :=
  a • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 + b • ContinuousLinearMap.snd 𝕜 𝕜 𝕜

theorem maxNormPlaneForm_apply (a b s t : 𝕜) : maxNormPlaneForm a b (s, t) = a * s + b * t := rfl

theorem maxNormPlaneForm_norm (a b : 𝕜) : ‖maxNormPlaneForm a b‖ = ‖a‖ + ‖b‖ := by
  simp [maxNormPlaneDual_norm, maxNormPlaneForm_apply]

theorem maxNormPlaneForm_of_coefficients (F : StrongDual 𝕜 (𝕜 × 𝕜)) :
    F = maxNormPlaneForm (F (1, 0)) (F (0, 1)) := by
  apply ContinuousLinearMap.ext
  rintro ⟨s, t⟩
  have hvec : (s, t) = s • ((1, 0) : 𝕜 × 𝕜) + t • ((0, 1) : 𝕜 × 𝕜) := by
    apply Prod.ext <;> simp [smul_eq_mul]
  rw [maxNormPlaneForm_apply]
  conv_lhs => rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def sumNormPlaneLinearForm (a b : ℝ) : WithLp 1 (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (planeForm a b).comp (WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).toLinearMap

private theorem sumNormPlaneForm_bound (a b : ℝ) (x : WithLp 1 (ℝ × ℝ)) :
    ‖sumNormPlaneLinearForm a b x‖ ≤ max ‖a‖ ‖b‖ * ‖x‖ := by
  change ‖a * x.fst + b * x.snd‖ ≤ _
  rw [WithLp.prod_norm_eq_of_L1, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- The scalar linear form on the real plane carrying the sum norm. -/
noncomputable def sumNormPlaneForm (a b : ℝ) : StrongDual ℝ (WithLp 1 (ℝ × ℝ)) :=
  (sumNormPlaneLinearForm a b).mkContinuous (max ‖a‖ ‖b‖) (sumNormPlaneForm_bound a b)

theorem sumNormPlaneForm_apply (a b s t : ℝ) : sumNormPlaneForm a b (WithLp.toLp 1 (s, t)) =
    a * s + b * t := rfl

theorem sumNormPlaneForm_norm (a b : ℝ) : ‖sumNormPlaneForm a b‖ = max ‖a‖ ‖b‖ := by
  apply le_antisymm
  · exact (sumNormPlaneForm a b).opNorm_le_bound ((norm_nonneg a).trans (le_max_left _ _))
      (sumNormPlaneForm_bound a b)
  · apply max_le
    · have h := (sumNormPlaneForm a b).le_opNorm (WithLp.toLp 1 ((1, 0) : ℝ × ℝ))
      simpa [sumNormPlaneForm_apply, WithLp.norm_toLp_fst] using h
    · have h := (sumNormPlaneForm a b).le_opNorm (WithLp.toLp 1 ((0, 1) : ℝ × ℝ))
      simpa [sumNormPlaneForm_apply, WithLp.norm_toLp_snd] using h

theorem sumNormPlaneForm_of_coefficients (F : StrongDual ℝ (WithLp 1 (ℝ × ℝ))) :
    F = sumNormPlaneForm (F (WithLp.toLp 1 (1, 0))) (F (WithLp.toLp 1 (0, 1))) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← WithLp.toLp_ofLp 1 x]
  generalize x.ofLp = p
  rcases p with ⟨s, t⟩
  have hvec : WithLp.toLp 1 ((s, t) : ℝ × ℝ) = s • WithLp.toLp 1 ((1, 0) : ℝ × ℝ) +
      t • WithLp.toLp 1 ((0, 1) : ℝ × ℝ) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    apply Prod.ext <;> simp [smul_eq_mul]
  rw [sumNormPlaneForm_apply]
  conv_lhs => rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The diagonal submodule of the plane with the maximum norm. -/
def maxNormDiagonal (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (𝕜 × 𝕜) :=
  (LinearMap.fst 𝕜 𝕜 𝕜 - LinearMap.snd 𝕜 𝕜 𝕜).ker

theorem mem_maxNormDiagonal_iff (x : 𝕜 × 𝕜) : x ∈ maxNormDiagonal 𝕜 ↔ x.1 = x.2 := by
  change x.1 - x.2 = 0 ↔ _
  exact sub_eq_zero

/-- Coordinate reading on the diagonal of the maximum-norm plane. -/
noncomputable def maxNormDiagonalForm (𝕜 : Type*) [RCLike 𝕜] : StrongDual 𝕜 (maxNormDiagonal 𝕜) :=
  (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).comp (maxNormDiagonal 𝕜).subtypeL

theorem maxNormDiagonalForm_apply (x : maxNormDiagonal 𝕜) : maxNormDiagonalForm 𝕜 x = x.val.1 := rfl

set_option backward.isDefEq.respectTransparency false in
theorem maxNormDiagonalForm_norm (𝕜 : Type*) [RCLike 𝕜] : ‖maxNormDiagonalForm 𝕜‖ = 1 := by
  apply le_antisymm
  · refine (maxNormDiagonalForm 𝕜).opNorm_le_bound zero_le_one fun x => ?_
    change ‖x.val.1‖ ≤ 1 * ‖x.val‖
    rw [one_mul, Prod.norm_def]
    exact le_max_left _ _
  · let x : maxNormDiagonal 𝕜 := ⟨(1, 1), (mem_maxNormDiagonal_iff (1, 1)).mpr rfl⟩
    have h := (maxNormDiagonalForm 𝕜).le_opNorm x
    change ‖(1 : 𝕜)‖ ≤ ‖maxNormDiagonalForm 𝕜‖ * ‖((1, 1) : 𝕜 × 𝕜)‖ at h
    simpa [Prod.norm_def] using h

/-- The diagonal submodule of the real plane with the sum norm. -/
noncomputable def sumNormDiagonal : Submodule ℝ (WithLp 1 (ℝ × ℝ)) :=
  (maxNormDiagonal ℝ).comap (WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).toLinearMap

/-- Coordinate reading on the diagonal of the sum-norm plane. -/
noncomputable def sumNormDiagonalForm : StrongDual ℝ sumNormDiagonal :=
  (sumNormPlaneForm (1 / 2) (1 / 2)).comp sumNormDiagonal.subtypeL

theorem sumNormDiagonalForm_apply (x : sumNormDiagonal) : sumNormDiagonalForm x = x.val.fst := by
  have hx : x.val.fst = x.val.snd := (mem_maxNormDiagonal_iff x.val.ofLp).mp x.property
  change (1 / 2) * x.val.fst + (1 / 2) * x.val.snd = x.val.fst
  rw [← hx]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem sumNormDiagonalForm_norm : ‖sumNormDiagonalForm‖ = 1 / 2 := by
  apply le_antisymm
  · refine sumNormDiagonalForm.opNorm_le_bound (by norm_num) fun x => ?_
    have h := (sumNormPlaneForm (1 / 2) (1 / 2)).le_opNorm x.val
    rw [sumNormPlaneForm_norm] at h
    change ‖sumNormPlaneForm (1 / 2) (1 / 2) x.val‖ ≤ (1 / 2) * ‖x.val‖
    simpa [Real.norm_eq_abs] using h
  · let x : sumNormDiagonal := ⟨WithLp.toLp 1 (1, 1), (mem_maxNormDiagonal_iff (1, 1)).mpr rfl⟩
    have hx : ‖x‖ = 2 := by
      change ‖WithLp.toLp 1 ((1, 1) : ℝ × ℝ)‖ = 2
      rw [WithLp.prod_norm_eq_of_L1]
      norm_num
    have h := sumNormDiagonalForm.le_opNorm x
    rw [hx, sumNormDiagonalForm_apply] at h
    change ‖(1 : ℝ)‖ ≤ ‖sumNormDiagonalForm‖ * 2 at h
    rw [norm_one] at h
    linarith

set_option backward.isDefEq.respectTransparency false in
/-- In the sum norm, the only norm-preserving diagonal extension is the coordinate average.

Math Workspace anchor: h-532a83036c7ab8f0
-/
theorem sumNormDiagonal_extension_iff (F : StrongDual ℝ (WithLp 1 (ℝ × ℝ))) :
    ((∀ s : ℝ, F (WithLp.toLp 1 (s, s)) = s) ∧ ‖F‖ = ‖sumNormDiagonalForm‖) ↔
      F = sumNormPlaneForm (1 / 2) (1 / 2) := by
  let a := F (WithLp.toLp 1 (1, 0))
  let b := F (WithLp.toLp 1 (0, 1))
  have hF : F = sumNormPlaneForm a b := sumNormPlaneForm_of_coefficients F
  constructor
  · rintro ⟨hdiag, hnorm⟩
    have hs := hdiag 1
    rw [hF, sumNormPlaneForm_apply, mul_one, mul_one] at hs
    rw [hF, sumNormPlaneForm_norm, sumNormDiagonalForm_norm, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    have ha := (le_abs_self a).trans (le_max_left |a| |b|)
    have hb := (le_abs_self b).trans (le_max_right |a| |b|)
    rw [hF, show a = 1 / 2 by linarith, show b = 1 / 2 by linarith]
  · rintro rfl
    constructor
    · intro s
      rw [sumNormPlaneForm_apply]
      ring
    · rw [sumNormPlaneForm_norm, sumNormDiagonalForm_norm]
      norm_num [Real.norm_eq_abs]

/-- The positive norm-one functionals at `(1,1)` in the real maximum-norm plane.

Math Workspace anchor: h-746aaffa958e69cb
-/
theorem maxNormPlane_at_one_one (F : StrongDual ℝ (ℝ × ℝ)) :
    (‖F‖ = 1 ∧ F (1, 1) = 1) ↔ ∃ a ∈ Icc (0 : ℝ) 1, F = maxNormPlaneForm a (1 - a) := by
  let a := F (1, 0)
  let b := F (0, 1)
  have hF : F = maxNormPlaneForm a b := maxNormPlaneForm_of_coefficients F
  constructor
  · rintro ⟨hnorm, hval⟩
    rw [hF, maxNormPlaneForm_norm, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    rw [hF, maxNormPlaneForm_apply, mul_one, mul_one] at hval
    have ha : 0 ≤ a := by linarith [le_abs_self b, abs_nonneg a]
    have hb : 0 ≤ b := by linarith [le_abs_self a, abs_nonneg b]
    exact ⟨a, ⟨ha, by linarith⟩, by rw [hF, show b = 1 - a by linarith]⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [maxNormPlaneForm_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.1,
        abs_of_nonneg (sub_nonneg.mpr ha.2)]
      ring
    · rw [maxNormPlaneForm_apply]
      ring

/-- At `(1,0)`, the first coordinate is the only positive norm-one functional.

Math Workspace anchor: h-746aaffa958e69cb
-/
theorem maxNormPlane_at_one_zero (F : StrongDual ℝ (ℝ × ℝ)) :
    (‖F‖ = 1 ∧ F (1, 0) = 1) ↔ F = maxNormPlaneForm 1 0 := by
  constructor
  · rintro ⟨hnorm, hval⟩
    have h := (maxNormPlaneDual_norm F).symm.trans hnorm
    rw [hval, norm_one, add_eq_left] at h
    rw [maxNormPlaneForm_of_coefficients F, hval, norm_eq_zero.mp h]
  · rintro rfl
    simp [maxNormPlaneForm_norm, maxNormPlaneForm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The real maximum-norm diagonal admits all convex combinations of coordinates.

Math Workspace anchor: h-532a83036c7ab8f0
-/
theorem maxNormRealDiagonal_extension_iff (F : StrongDual ℝ (ℝ × ℝ)) :
    ((∀ s : ℝ, F (s, s) = s) ∧ ‖F‖ = ‖maxNormDiagonalForm ℝ‖) ↔
      ∃ a ∈ Icc (0 : ℝ) 1, F = maxNormPlaneForm a (1 - a) := by
  rw [maxNormDiagonalForm_norm]
  constructor
  · intro h
    exact (maxNormPlane_at_one_one F).mp ⟨h.2, h.1 1⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun s => ?_, ((maxNormPlane_at_one_one _).mpr ⟨a, ha, rfl⟩).1⟩
    rw [maxNormPlaneForm_apply]
    ring

end PlaneNorms

section DualAttainment

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The norm is the greatest modulus of a reading by a dual functional of norm at most one.

Math Workspace anchor: h-0edc8a317164615d
-/
theorem norm_isGreatest_dualUnitBall (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] (x : E) :
    IsGreatest {r : ℝ | ∃ F : StrongDual 𝕜 E, ‖F‖ ≤ 1 ∧ ‖F x‖ = r} ‖x‖ := by
  obtain ⟨F, hF, hx⟩ := exists_dual_vector'' 𝕜 x
  refine ⟨⟨F, hF, ?_⟩, ?_⟩
  · rw [hx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
  · rintro _ ⟨G, hG, rfl⟩
    exact (G.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hG)

end DualAttainment

section SubspaceDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance from `x` to the real subspace `M`. -/
noncomputable def distanceToRealSubspace (M : Submodule ℝ E) (x : E) : ℝ := Metric.infDist x (M : Set E)

theorem distanceToRealSubspace_eq_iInf (M : Submodule ℝ E) (x : E) :
    distanceToRealSubspace M x = ⨅ m : M, ‖x - (m : E)‖ := by
  simp only [distanceToRealSubspace, Metric.infDist_eq_iInf, dist_eq_norm]
  rfl

theorem distanceToRealSubspace_control {M : Submodule ℝ E} (x : E) (F : StrongDual ℝ E)
    (hzero : ∀ m : M, F m = 0) : ‖F x‖ ≤ ‖F‖ * distanceToRealSubspace M x := by
  rw [distanceToRealSubspace_eq_iInf, Real.mul_iInf_of_nonneg (norm_nonneg F)]
  apply le_ciInf
  intro m
  simpa only [map_sub, hzero m, sub_zero] using F.le_opNorm (x - (m : E))

private theorem distanceToRealSubspace_oneStepBound {M : Submodule ℝ E} {x : E} (hx : x ∉ M)
    (y : oneStepSubspace M x) :
    ‖oneStepLinearForm (0 : M →ₗ[ℝ] ℝ) x hx (distanceToRealSubspace M x) y‖ ≤ 1 * ‖y‖ := by
  obtain ⟨m, t, rfl⟩ := exists_oneStepVector y
  rw [oneStepLinearForm_apply, LinearMap.zero_apply, zero_add, one_mul]
  change ‖t * distanceToRealSubspace M x‖ ≤ ‖(m : E) + t • x‖
  by_cases ht : t = 0
  · simp [ht]
  · let k : M := (-t⁻¹) • m
    have hvec : t • (x - (k : E)) = (m : E) + t • x := by
      rw [smul_sub, show (k : E) = (-t⁻¹) • (m : E) from rfl, smul_smul,
        mul_neg, mul_inv_cancel₀ ht, neg_smul, one_smul, sub_neg_eq_add, add_comm]
    have hd : 0 ≤ distanceToRealSubspace M x := Metric.infDist_nonneg
    rw [← hvec, norm_smul, norm_mul, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [distanceToRealSubspace, dist_eq_norm] using
        (Metric.infDist_le_dist_of_mem (x := x) k.property)) (norm_nonneg t)

set_option backward.isDefEq.respectTransparency false in
/-- When the distance is positive, a norm-one functional vanishing on the subspace attains it.

Math Workspace anchor: h-a68eb31caa0091b0
-/
theorem distanceToRealSubspace_exists_normOne {M : Submodule ℝ E} {x : E}
    (h : 0 < distanceToRealSubspace M x) :
    ∃ F : StrongDual ℝ E, ‖F‖ = 1 ∧ (∀ m : M, F m = 0) ∧ F x = distanceToRealSubspace M x := by
  have hx : x ∉ M := by
    intro hx
    have hd := Metric.infDist_le_dist_of_mem (x := x) hx
    exact (not_le_of_gt h) (by simpa only [distanceToRealSubspace, dist_self] using hd)
  let d := distanceToRealSubspace M x
  let g : StrongDual ℝ (oneStepSubspace M x) :=
    (oneStepLinearForm (0 : M →ₗ[ℝ] ℝ) x hx d).mkContinuous 1 (distanceToRealSubspace_oneStepBound hx)
  obtain ⟨F, hF, hnorm⟩ := Real.exists_extension_norm_eq (oneStepSubspace M x) g
  have hzero (m : M) : F m = 0 := by
    have hm := hF (oneStepVector M x m 0)
    change F ((m : E) + (0 : ℝ) • x) = oneStepLinearForm (0 : M →ₗ[ℝ] ℝ) x hx d
      (oneStepVector M x m 0) at hm
    simpa only [oneStepLinearForm_apply, zero_smul, add_zero,
      LinearMap.zero_apply, zero_mul] using hm
  have hvalue : F x = d := by
    have h₁ := hF (oneStepVector M x 0 1)
    change F ((0 : E) + (1 : ℝ) • x) = oneStepLinearForm (0 : M →ₗ[ℝ] ℝ) x hx d
      (oneStepVector M x 0 1) at h₁
    simpa only [oneStepLinearForm_apply, LinearMap.zero_apply, one_smul, zero_add, one_mul] using h₁
  refine ⟨F, le_antisymm ?_ ?_, hzero, hvalue⟩
  · exact hnorm.trans_le (g.opNorm_le_bound zero_le_one (distanceToRealSubspace_oneStepBound hx))
  · apply (mul_le_mul_iff_of_pos_right h).mp
    change F x = distanceToRealSubspace M x at hvalue
    simpa only [hvalue, one_mul, Real.norm_of_nonneg h.le] using distanceToRealSubspace_control x F hzero

theorem distanceToRealSubspace_zero_reading {M : Submodule ℝ E} {x : E}
    (h : distanceToRealSubspace M x = 0) (F : StrongDual ℝ E) (hzero : ∀ m : M, F m = 0) :
    F x = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa [h] using distanceToRealSubspace_control x F hzero) (norm_nonneg _)

/-- The distance is the greatest reading by an annihilating functional in the dual unit ball.

Math Workspace anchor: h-36d3fe8e0819b6c8
-/
theorem distanceToRealSubspace_isGreatest (M : Submodule ℝ E) (x : E) :
    IsGreatest {r : ℝ | ∃ F : StrongDual ℝ E, ‖F‖ ≤ 1 ∧ (∀ m : M, F m = 0) ∧ F x = r}
      (distanceToRealSubspace M x) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := (M : Set E))) with h | h
    · have hd : distanceToRealSubspace M x = 0 := h.symm
      exact ⟨0, by simp, by simp, by simp [hd]⟩
    · obtain ⟨F, hnorm, hzero, hvalue⟩ := distanceToRealSubspace_exists_normOne h
      exact ⟨F, hnorm.le, hzero, hvalue⟩
  · rintro _ ⟨F, hnorm, hzero, rfl⟩
    calc
      F x ≤ ‖F x‖ := le_abs_self _
      _ ≤ ‖F‖ * distanceToRealSubspace M x := distanceToRealSubspace_control x F hzero
      _ ≤ distanceToRealSubspace M x := mul_le_of_le_one_left Metric.infDist_nonneg hnorm

theorem closedRealSubspace_pointSeparation {M : Submodule ℝ E} {x : E}
    (hM : IsClosed (M : Set E)) (hx : x ∉ M) :
    ∃ F : StrongDual ℝ E, ‖F‖ = 1 ∧ (∀ m : M, F m = 0) ∧ 0 < F x := by
  have hd := (hM.notMem_iff_infDist_pos ⟨0, M.zero_mem⟩).mp hx
  obtain ⟨F, hnorm, hzero, hvalue⟩ := distanceToRealSubspace_exists_normOne hd
  exact ⟨F, hnorm, hzero, hvalue.symm ▸ hd⟩

end SubspaceDistance

section ComplexExtensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {M : Submodule ℂ E}

set_option backward.isDefEq.respectTransparency false in
/-- The norm-preserving extensions of the real part, using restricted real scalars. -/
abbrev RealPartNormPreservingExtensions (f : StrongDual ℂ M) :=
  {u : StrongDual ℝ E // (∀ m : M, u (m : E) = (f m).re) ∧
    ‖u‖ = ‖(StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)).symm f‖}

set_option backward.isDefEq.respectTransparency false in
/-- The norm-preserving complex-linear extensions of the original functional. -/
abbrev ComplexNormPreservingExtensions (f : StrongDual ℂ M) :=
  {F : StrongDual ℂ E // (∀ m : M, F (m : E) = f m) ∧ ‖F‖ = ‖f‖}

set_option backward.isDefEq.respectTransparency false in
/-- Complexification restricts to a bijection between the two sets of norm-preserving extensions.

Math Workspace anchor: h-f7d27e91da0b99db
-/
noncomputable def normPreservingRealPartEquiv (f : StrongDual ℂ M) :
    RealPartNormPreservingExtensions f ≃ ComplexNormPreservingExtensions f := by
  let e : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℂ E := StrongDual.extendRCLikeₗᵢ
  let eM : StrongDual ℝ M ≃ₗᵢ[ℝ] StrongDual ℂ M := StrongDual.extendRCLikeₗᵢ
  refine { toFun := fun u => ⟨e u.val, ?_, ?_⟩
           invFun := fun F => ⟨e.symm F.val, ?_, ?_⟩
           left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
           right_inv := fun F => Subtype.ext (e.apply_symm_apply F.val) }
  · intro m
    change (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) u.val) (m : E) = f m
    rw [StrongDual.extendRCLikeₗᵢ_apply, StrongDual.extendRCLike_apply, ← Submodule.coe_smul,
      u.property.1 m, u.property.1 ((RCLike.I : ℂ) • m)]
    simp
    rw [mul_comm Complex.I, Complex.re_add_im]
  · calc
      ‖e u.val‖ = ‖u.val‖ := e.norm_map _
      _ = ‖eM.symm f‖ := u.property.2
      _ = ‖f‖ := eM.symm.norm_map _
  · intro m
    change ((StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)).symm F.val) (m : E) = (f m).re
    rw [StrongDual.extendRCLikeₗᵢ_symm_apply]
    change (F.val (m : E)).re = (f m).re
    rw [F.property.1 m]
  · calc
      ‖e.symm F.val‖ = ‖F.val‖ := e.symm.norm_map _
      _ = ‖f‖ := F.property.2
      _ = ‖eM.symm f‖ := (eM.symm.norm_map _).symm

set_option backward.isDefEq.respectTransparency false in
theorem normPreservingRealPartEquiv_apply (f : StrongDual ℂ M)
    (u : RealPartNormPreservingExtensions f) (x : E) :
    (normPreservingRealPartEquiv f u).val x = (u.val x : ℂ) - Complex.I * (u.val (Complex.I • x) : ℂ) := by
  change (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) u.val) x = _
  rw [StrongDual.extendRCLikeₗᵢ_apply, StrongDual.extendRCLike_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem normPreservingRealPartEquiv_symm_apply (f : StrongDual ℂ M)
    (F : ComplexNormPreservingExtensions f) (x : E) :
    ((normPreservingRealPartEquiv f).symm F).val x = (F.val x).re := by
  change ((StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)).symm F.val) x = _
  rw [StrongDual.extendRCLikeₗᵢ_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem realPartNormPreservingExtensions_nonempty (f : StrongDual ℂ M) :
    Nonempty (RealPartNormPreservingExtensions f) := by
  let fr : StrongDual ℝ M := (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)).symm f
  obtain ⟨u, ⟨(hext : ∀ m : M, u (m : E) = fr m), hnorm⟩⟩ :=
    Real.exists_extension_norm_eq (M.restrictScalars ℝ) fr
  refine ⟨⟨u, fun m => (hext m).trans ?_, hnorm⟩⟩
  change ((StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)).symm f) m = _
  rw [StrongDual.extendRCLikeₗᵢ_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The complex maximum-norm diagonal has exactly the same real interval of extension parameters.

Math Workspace anchor: h-056d4177eea7a07f
-/
theorem maxNormComplexDiagonal_extension_iff (F : StrongDual ℂ (ℂ × ℂ)) :
    ((∀ s : ℂ, F (s, s) = s) ∧ ‖F‖ = ‖maxNormDiagonalForm ℂ‖) ↔
      ∃ a ∈ Icc (0 : ℝ) 1, F = maxNormPlaneForm (a : ℂ) (1 - (a : ℂ)) := by
  let a := F (1, 0)
  let b := F (0, 1)
  have hF : F = maxNormPlaneForm a b := maxNormPlaneForm_of_coefficients F
  rw [maxNormDiagonalForm_norm]
  constructor
  · rintro ⟨hdiag, hnorm⟩
    have hab := hdiag 1
    rw [hF, maxNormPlaneForm_apply, mul_one, mul_one] at hab
    rw [hF, maxNormPlaneForm_norm] at hnorm
    have hre : a.re + b.re = 1 := by simpa using congrArg Complex.re hab
    have ha : ‖a‖ ≤ a.re := by linarith [Complex.re_le_norm b]
    have hb : ‖b‖ ≤ b.re := by linarith [Complex.re_le_norm a]
    have hcast : (a.re : ℂ) = a := RCLike.re_eq_self_of_le ha
    have hcoef : b = 1 - (a.re : ℂ) := by
      calc
        b = (a + b) - a := by ring
        _ = 1 - (a.re : ℂ) := by rw [hab, hcast]
    refine ⟨a.re, ⟨(norm_nonneg a).trans ha, by linarith [(norm_nonneg b).trans hb]⟩, hF.trans ?_⟩
    rw [hcoef, hcast]
  · rintro ⟨a, ha, rfl⟩
    constructor
    · intro s
      rw [maxNormPlaneForm_apply]
      ring
    · rw [maxNormPlaneForm_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.1,
        abs_of_nonneg (sub_nonneg.mpr ha.2)]
      ring

end ComplexExtensions

end MathLibrary.FunctionalAnalysis
