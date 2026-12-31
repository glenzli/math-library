import MathLibrary.AffineProjectiveGeometry.ProjectiveIncidence
import Mathlib.Algebra.Module.LinearMap.DivisionRing

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveLineEquations

open AffineLinesAndPlanes (Space3)
open ProjectiveIncidence

noncomputable section

/-- The linear form with the given triple of coefficients. -/
def normalForm (a : Space3) : Space3 →ₗ[ℝ] ℝ where
  toFun v := a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2
  map_add' v w := by
    change a.1 * (v.1 + w.1) + a.2.1 * (v.2.1 + w.2.1) + a.2.2 * (v.2.2 + w.2.2) =
      (a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2) +
        (a.1 * w.1 + a.2.1 * w.2.1 + a.2.2 * w.2.2)
    ring
  map_smul' k v := by
    change a.1 * (k * v.1) + a.2.1 * (k * v.2.1) + a.2.2 * (k * v.2.2) =
      k * (a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2)
    ring

@[simp] theorem normalForm_apply (a v : Space3) :
    normalForm a v = a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2 := rfl

private def coefficients (F : Space3 →ₗ[ℝ] ℝ) : Space3 :=
  (F (1, 0, 0), F (0, 1, 0), F (0, 0, 1))

private theorem normalForm_coefficients (F : Space3 →ₗ[ℝ] ℝ) :
    normalForm (coefficients F) = F := by
  apply LinearMap.ext
  intro v
  have hv : v = v.1 • ((1, 0, 0) : Space3) + v.2.1 • ((0, 1, 0) : Space3) +
      v.2.2 • ((0, 0, 1) : Space3) := by
    ext <;> simp [smul_eq_mul]
  have hF := congrArg (fun w : Space3 => F w) hv
  simpa only [normalForm_apply, coefficients, map_add, map_smul, smul_eq_mul, mul_comm] using hF.symm

private theorem coefficients_normalForm (a : Space3) : coefficients (normalForm a) = a := by
  ext <;> simp [coefficients]

private theorem normalForm_injective : Function.Injective normalForm := by
  intro a b h
  have he := congrArg coefficients h
  simpa only [coefficients_normalForm] using he

private theorem normalForm_zero : normalForm 0 = 0 := LinearMap.ext fun v => by simp

private theorem normalForm_smul (k : ℝ) (a : Space3) : normalForm (k • a) = k • normalForm a := by
  apply LinearMap.ext
  intro v
  change (k * a.1) * v.1 + (k * a.2.1) * v.2.1 + (k * a.2.2) * v.2.2 =
    k * (a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2)
  ring

/-- Nonzero coefficients give a two-dimensional solution space. -/
theorem normalForm_ker_finrank {a : Space3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (normalForm a)) = 2 := by
  have hn : normalForm a ≠ 0 := fun h => ha (normalForm_injective (h.trans normalForm_zero.symm))
  have hr := LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hn)
  have h := (normalForm a).finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self, homogeneous_finrank] at h
  omega

/-- The line whose homogeneous equation has coefficients `a`. -/
def equationLine (a : Space3) (ha : a ≠ 0) : Line := ⟨LinearMap.ker (normalForm a), normalForm_ker_finrank ha⟩

/-- A representative satisfies the homogeneous equation exactly when its point is incident. -/
theorem on_equationLine_iff {a v : Space3} (ha : a ≠ 0) (hv : v ≠ 0) :
    OnLine (Projectivization.mk ℝ v hv) (equationLine a ha) ↔ normalForm a v = 0 :=
  mk_onLine_iff hv (equationLine a ha)

/-- Math Workspace anchor: h-a833d05eeb52f1b1. Every projective line has a homogeneous equation. -/
theorem exists_equationLine (L : Line) : ∃ (a : Space3) (ha : a ≠ 0), equationLine a ha = L := by
  have hq := L.val.finrank_quotient_add_finrank
  rw [L.property, homogeneous_finrank] at hq
  let e : (Space3 ⧸ L.val) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_self]
    omega)
  let F : Space3 →ₗ[ℝ] ℝ := e.toLinearMap.comp L.val.mkQ
  have hker : LinearMap.ker F = L.val :=
    (LinearMap.ker_comp_of_ker_eq_bot L.val.mkQ e.ker).trans L.val.ker_mkQ
  have hF : F ≠ 0 := by
    intro h
    have htop : L.val = ⊤ := hker.symm.trans (LinearMap.ker_eq_top.mpr h)
    have hr := L.property
    rw [htop, finrank_top, homogeneous_finrank] at hr
    omega
  refine ⟨coefficients F, fun h => hF ?_, Subtype.ext ?_⟩
  · rw [← normalForm_coefficients F, h, normalForm_zero]
  · change LinearMap.ker (normalForm (coefficients F)) = L.val
    rwa [normalForm_coefficients]

private theorem scalar_eq_of_ker_eq {F G : Space3 →ₗ[ℝ] ℝ} (hF : F ≠ 0) (hG : G ≠ 0)
    (hker : LinearMap.ker F = LinearMap.ker G) : ∃ k : ℝ, k ≠ 0 ∧ G = k • F := by
  obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hF 1
  have values (v : Space3) : G v = F v * G u := by
    have h : v - F v • u ∈ LinearMap.ker F := by
      simp [hu, smul_eq_mul]
    rw [hker] at h
    simpa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using h
  refine ⟨G u, ?_, LinearMap.ext fun v => ?_⟩
  · intro h
    exact hG (LinearMap.ext fun v => by simpa [h] using values v)
  · simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using values v

/-- Nonzero homogeneous coefficient triples give the same line exactly when proportional. -/
theorem equationLine_eq_iff {a b : Space3} (ha : a ≠ 0) (hb : b ≠ 0) :
    equationLine a ha = equationLine b hb ↔ ∃ k : ℝ, k ≠ 0 ∧ a = k • b := by
  constructor
  · intro h
    have hker := congrArg Subtype.val h.symm
    obtain ⟨k, hk, he⟩ := scalar_eq_of_ker_eq
      (fun hz => hb (normalForm_injective (hz.trans normalForm_zero.symm)))
      (fun hz => ha (normalForm_injective (hz.trans normalForm_zero.symm))) hker
    rw [← normalForm_smul] at he
    exact ⟨k, hk, normalForm_injective he⟩
  · rintro ⟨k, hk, rfl⟩
    apply Subtype.ext
    change LinearMap.ker (normalForm (k • b)) = LinearMap.ker (normalForm b)
    rw [normalForm_smul]
    ext v
    simp [LinearMap.smul_apply, smul_eq_mul, hk]

/-- Zero coefficients give the entire homogeneous coordinate space. -/
theorem zero_normalForm_ker : LinearMap.ker (normalForm (0 : Space3)) = ⊤ := by
  rw [normalForm_zero, LinearMap.ker_zero]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveLineEquations
