import MathLibrary.MathematicalRelativity.CuspFermatReduction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Lemmas

/-! The exact signed real-image cancellation and the first two weighted moments. -/

open Asymptotics Bornology Filter
open scoped Topology

namespace MathLibrary.MathematicalRelativity

private theorem cubic_root_relations {u v a b c : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a + b + c = 0 ∧ u = a * b + a * c + b * c ∧ v = a * b * c := by
  unfold cuspCubic at hA hB hC
  have Eab : a ^ 2 + a * b + b ^ 2 + u = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hab)
    linear_combination hA - hB
  have Eac : a ^ 2 + a * c + c ^ 2 + u = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hac)
    linear_combination hA - hC
  have hs : a + b + c = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hbc)
    linear_combination Eab - Eac
  have hu : u = a * b + a * c + b * c := by
    linear_combination Eab - (a + b) * hs
  rw [hu] at hA
  exact ⟨hs, hu, by linear_combination -hA + a ^ 2 * hs⟩

private theorem cubic_factored {u v a b c : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : ℝ) :
    cuspCubic u v z = (z - a) * (z - b) * (z - c) := by
  obtain ⟨hS, hU, hV⟩ := cubic_root_relations hA hB hC hab hac hbc
  rw [cuspCubic, hU, hV]
  linear_combination z ^ 2 * hS

/-- cusp magnification at distinct roots.
Math Workspace anchor: h-20475c46ab91b961 -/
theorem cusp_magnification_at_distinct_roots {u v a b c : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cuspSignedMagnification u a = ((a - b) * (a - c))⁻¹ ∧
      cuspSignedMagnification u b = ((b - a) * (b - c))⁻¹ ∧
      cuspSignedMagnification u c = ((c - a) * (c - b))⁻¹ := by
  obtain ⟨hS, hU, _⟩ := cubic_root_relations hA hB hC hab hac hbc
  rw [cusp_signed_magnification_eq u v a, cusp_signed_magnification_eq u v b, cusp_signed_magnification_eq u v c]
  simp only [(cusp_cubic_hasDerivAt _ _ _).deriv, hU]
  refine ⟨congrArg Inv.inv ?_, congrArg Inv.inv ?_, congrArg Inv.inv ?_⟩
  · linear_combination (2 * a) * hS
  · linear_combination (2 * b) * hS
  · linear_combination (2 * c) * hS

private theorem cleared_cusp_fractions {u v a b c : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : ℝ) :
    cuspSignedMagnification u a * (z - b) * (z - c) +
      cuspSignedMagnification u b * (z - a) * (z - c) +
      cuspSignedMagnification u c * (z - a) * (z - b) = 1 := by
  obtain ⟨ha, hb, hc⟩ := cusp_magnification_at_distinct_roots hA hB hC hab hac hbc
  rw [ha, hb, hc]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc,
    sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm]
  ring

/-- The exact rational partial fraction identity for the actual normalized cusp magnifications.
Math Workspace anchor: h-20475c46ab91b961 -/
theorem cusp_partial_fractions {u v a b c z : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) :
    1 / cuspCubic u v z = cuspSignedMagnification u a / (z - a) +
      cuspSignedMagnification u b / (z - b) + cuspSignedMagnification u c / (z - c) := by
  rw [cubic_factored hA hB hC hab hac hbc]
  have h₁ := sub_ne_zero.mpr hza
  have h₂ := sub_ne_zero.mpr hzb
  have h₃ := sub_ne_zero.mpr hzc
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)).mpr
  calc
    1 = cuspSignedMagnification u a * (z - b) * (z - c) +
      cuspSignedMagnification u b * (z - a) * (z - c) +
      cuspSignedMagnification u c * (z - a) * (z - b) :=
      (cleared_cusp_fractions hA hB hC hab hac hbc z).symm
    _ = (cuspSignedMagnification u a / (z - a) + cuspSignedMagnification u b / (z - b) +
      cuspSignedMagnification u c / (z - c)) * ((z - a) * (z - b) * (z - c)) := by
      field_simp [h₁, h₂, h₃]

/-- The constant, first, and second signed magnification moments are 0, 0, and 1.
These are the three coefficient identities of the cleared partial fractions.
Math Workspace anchor: h-20475c46ab91b961 -/
theorem cusp_signed_magnification_moments {u v a b c : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let A := cuspSignedMagnification u a
    let B := cuspSignedMagnification u b
    let C := cuspSignedMagnification u c
    A + B + C = 0 ∧ a * A + b * B + c * C = 0 ∧
      a ^ 2 * A + b ^ 2 * B + c ^ 2 * C = 1 := by
  let A := cuspSignedMagnification u a
  let B := cuspSignedMagnification u b
  let C := cuspSignedMagnification u c
  have hPoly (z : ℝ) : A * (z - b) * (z - c) + B * (z - a) * (z - c) + C * (z - a) * (z - b) = 1 :=
    cleared_cusp_fractions hA hB hC hab hac hbc z
  obtain ⟨hS, hU, _⟩ := cubic_root_relations hA hB hC hab hac hbc
  have h0 := hPoly 0
  have h1 := hPoly 1
  have hm := hPoly (-1)
  have hZero : A + B + C = 0 := by
    linear_combination (h1 + hm) / 2 - h0
  have hWeight : a * A + b * B + c * C = 0 := by
    linear_combination (h1 - hm) / 2 + (A + B + C) * hS
  have hBC : b * c = u + a ^ 2 := by linear_combination -hU - a * hS
  have hAC : a * c = u + b ^ 2 := by linear_combination -hU - b * hS
  have hAB : a * b = u + c ^ 2 := by linear_combination -hU - c * hS
  have hConst : A * (b * c) + B * (a * c) + C * (a * b) = 1 := by linear_combination h0
  rw [hBC, hAC, hAB] at hConst
  exact ⟨hZero, hWeight, by linear_combination hConst - u * hZero⟩

/-- The exact reciprocal expansion used for comparing coefficients at infinity.
Math Workspace anchor: h-53a3cb56df52b441 -/
theorem cusp_reciprocal_simple_asymptotic (r : ℝ) :
    (fun z : ℝ => (z - r)⁻¹ - (z⁻¹ + r * (z⁻¹) ^ 2 + r ^ 2 * (z⁻¹) ^ 3))
      =O[cobounded ℝ] (fun z : ℝ => (z⁻¹) ^ 4) := by
  let k := fun t : ℝ => r ^ 3 / (1 - r * t)
  have hk : ContinuousAt k 0 := by
    apply continuousAt_const.div (by fun_prop)
    norm_num
  have hb := hk.tendsto.isBigO_one ℝ
  have hT : Tendsto (Inv.inv : ℝ → ℝ) (cobounded ℝ) (𝓝 0) := tendsto_inv₀_cobounded
  have hO := (isBigO_refl (fun z : ℝ => (z⁻¹) ^ 4) (cobounded ℝ)).mul (hb.comp_tendsto hT)
  refine hO.congr' ?_ (Eventually.of_forall fun z => mul_one _)
  filter_upwards [eventually_ne_cobounded (0 : ℝ), eventually_ne_cobounded r] with z hz hzr
  have hDen : 1 - r * z⁻¹ = (z - r) / z := by field_simp
  dsimp [k]
  rw [hDen]
  field_simp [hz, sub_ne_zero.mpr hzr]
  ring

/-- The reciprocal cubic has leading term z⁻³ and remainder of order z⁻⁵.
Math Workspace anchor: h-53a3cb56df52b441 -/
theorem cusp_reciprocal_cubic_asymptotic (u v : ℝ) :
    (fun z : ℝ => (cuspCubic u v z)⁻¹ - (z⁻¹) ^ 3)
      =O[cobounded ℝ] (fun z : ℝ => (z⁻¹) ^ 5) := by
  let denom := fun t : ℝ => 1 + u * t ^ 2 - v * t ^ 3
  let k := fun t : ℝ => (v * t - u) / denom t
  have hDenC : ContinuousAt denom 0 := by unfold denom; fun_prop
  have hDenN : denom 0 ≠ 0 := by norm_num [denom]
  have hk : ContinuousAt k 0 := (by fun_prop : ContinuousAt (fun t : ℝ => v * t - u) 0).div hDenC hDenN
  have hb := hk.tendsto.isBigO_one ℝ
  have hT : Tendsto (Inv.inv : ℝ → ℝ) (cobounded ℝ) (𝓝 0) := tendsto_inv₀_cobounded
  have hO := (isBigO_refl (fun z : ℝ => (z⁻¹) ^ 5) (cobounded ℝ)).mul (hb.comp_tendsto hT)
  refine hO.congr' ?_ (Eventually.of_forall fun z => mul_one _)
  filter_upwards [eventually_ne_cobounded (0 : ℝ), hT.eventually (hDenC.eventually_ne hDenN)] with z hz hd
  change denom z⁻¹ ≠ 0 at hd
  have hFact : cuspCubic u v z = z ^ 3 * denom z⁻¹ := by
    unfold cuspCubic denom
    field_simp [hz]
  change (z⁻¹) ^ 5 * ((v * z⁻¹ - u) / denom z⁻¹) = _
  rw [hFact]
  field_simp [hz, hd]
  unfold denom
  field_simp [hz]
  ring

/-- cusp unsigned magnification positive.
Math Workspace anchor: h-20475c46ab91b961 -/
theorem cusp_unsigned_magnification_positive {u v a b c : ℝ}
    (hA : cuspCubic u v a = 0) (hB : cuspCubic u v b = 0) (hC : cuspCubic u v c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 < |cuspSignedMagnification u a| + |cuspSignedMagnification u b| + |cuspSignedMagnification u c| := by
  have ha := (cusp_magnification_at_distinct_roots hA hB hC hab hac hbc).1
  have hp : 0 < |cuspSignedMagnification u a| := by
    rw [ha]
    exact abs_pos.mpr (inv_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)))
  linarith [abs_nonneg (cuspSignedMagnification u b), abs_nonneg (cuspSignedMagnification u c)]

end MathLibrary.MathematicalRelativity
