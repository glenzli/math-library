import MathLibrary.Analysis.Derivatives
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Multivariate derivative exercises

Cartesian products provide the coordinate models. The estimates that use the
Euclidean length explicitly use the square root of the sum of squares.
-/

open Filter Set Asymptotics
open scoped Topology Matrix

namespace MathLibrary.Analysis

noncomputable section

private abbrev firstCoordinate := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev secondCoordinate := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The differential of the quadratic pair at `(1,-2)` is obtained by
separating its quadratic remainder. Its rows and a directional value are included. -/
theorem quadratic_pair_at_one_neg_two :
    let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * p.2, p.1 ^ 2 - p.2 ^ 2)
    let A := ((-2 : ℝ) • firstCoordinate + secondCoordinate).prod
      ((2 : ℝ) • firstCoordinate + (4 : ℝ) • secondCoordinate)
    (∀ h : ℝ × ℝ, F ((1, -2) + h) - F (1, -2) - A h =
      (h.1 * h.2, h.1 ^ 2 - h.2 ^ 2)) ∧
    (∀ h : ℝ × ℝ, Real.sqrt ((h.1 * h.2) ^ 2 + (h.1 ^ 2 - h.2 ^ 2) ^ 2) ≤
      (3 / 2) * (h.1 ^ 2 + h.2 ^ 2)) ∧
    HasFDerivAt F A (1, -2) ∧
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap =
      !![-2, 1; 2, 4] ∧
    HasLineDerivAt ℝ F (-3, 8) (1, -2) (2, 1) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * p.2, p.1 ^ 2 - p.2 ^ 2)
  let A := ((-2 : ℝ) • firstCoordinate + secondCoordinate).prod
    ((2 : ℝ) • firstCoordinate + (4 : ℝ) • secondCoordinate)
  have hrem (h : ℝ × ℝ) :
      F ((1, -2) + h) - F (1, -2) - A h = (h.1 * h.2, h.1 ^ 2 - h.2 ^ 2) := by
    ext <;> simp [F, A] <;> ring
  have hbound (h : ℝ × ℝ) : |h.1 * h.2| + |h.1 ^ 2 - h.2 ^ 2| ≤
      (3 / 2) * (h.1 ^ 2 + h.2 ^ 2) := by
    have huv : |h.1 * h.2| ≤ (h.1 ^ 2 + h.2 ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|h.1| - |h.2|), sq_abs h.1, sq_abs h.2]
    have huvv : |h.1 ^ 2 - h.2 ^ 2| ≤ h.1 ^ 2 + h.2 ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg h.1], by linarith [sq_nonneg h.2]⟩
    linarith
  have heuclid (h : ℝ × ℝ) :
      Real.sqrt ((h.1 * h.2) ^ 2 + (h.1 ^ 2 - h.2 ^ 2) ^ 2) ≤
        (3 / 2) * (h.1 ^ 2 + h.2 ^ 2) := by
    refine le_trans ?_ (hbound h)
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
    nlinarith [sq_abs (h.1 * h.2), sq_abs (h.1 ^ 2 - h.2 ^ 2),
      mul_nonneg (abs_nonneg (h.1 * h.2)) (abs_nonneg (h.1 ^ 2 - h.2 ^ 2))]
  have hFd : HasFDerivAt F A (1, -2) := by
    apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    have hbig :
        (fun h : ℝ × ℝ => F ((1, -2) + h) - F (1, -2) - A h) =O[𝓝 0]
          fun h => ‖h‖ ^ 2 := by
      apply IsBigO.of_bound (3 : ℝ)
      refine Eventually.of_forall fun h => ?_
      rw [hrem, Prod.norm_def]
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
      have hs₁ := pow_le_pow_left₀ (abs_nonneg h.1)
        (by simpa only [Real.norm_eq_abs] using norm_fst_le h) 2
      have hs₂ := pow_le_pow_left₀ (abs_nonneg h.2)
        (by simpa only [Real.norm_eq_abs] using norm_snd_le h) 2
      have hsum : |h.1 * h.2| + |h.1 ^ 2 - h.2 ^ 2| ≤ 3 * ‖h‖ ^ 2 := by
        nlinarith [hbound h, sq_abs h.1, sq_abs h.2]
      exact max_le (by linarith [abs_nonneg (h.1 ^ 2 - h.2 ^ 2)])
        (by linarith [abs_nonneg (h.1 * h.2)])
    exact hbig.trans_isLittleO (isLittleO_norm_pow_id (by decide : 1 < 2))
  refine ⟨hrem, heuclid, hFd, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, LinearMap.toMatrix_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  · convert hFd.hasLineDerivAt (2, 1) using 1
    norm_num [A]

/-- This function has zero derivative on every line through the origin. Its
values along a parabola give a nonzero normalized remainder. -/
theorem zero_directional_derivatives_with_parabolic_remainder :
    let F : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 * p.2 / (p.1 ^ 4 + p.2 ^ 2)
    ContinuousAt F 0 ∧
      (∀ v : ℝ × ℝ, HasLineDerivAt ℝ F 0 0 v) ∧
      (∀ A : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt F A 0 → A = 0) ∧
      (∀ t : ℝ, F (t, t ^ 2) = t / 2) ∧
      Tendsto (fun t : ℝ => |F (t, t ^ 2)| / Real.sqrt (t ^ 2 + (t ^ 2) ^ 2))
        (𝓝[≠] 0) (𝓝 (1 / 2)) ∧
      ¬ DifferentiableAt ℝ F 0 := by
  let F : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 * p.2 / (p.1 ^ 4 + p.2 ^ 2)
  have hzero : F 0 = 0 := by simp [F]
  have hFbound (p : ℝ × ℝ) : |F p| ≤ |p.1| / 2 := by
    obtain ⟨x, y⟩ := p
    have hsum : 0 ≤ x ^ 4 + y ^ 2 := by positivity
    have hnum : |x ^ 3 * y| = |x| * (x ^ 2 * |y|) := by
      rw [show x ^ 3 * y = x * (x ^ 2 * y) by ring, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg x)]
    change |x ^ 3 * y / (x ^ 4 + y ^ 2)| ≤ |x| / 2
    rw [abs_div, hnum, abs_of_nonneg hsum]
    rcases hsum.eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      positivity
    · rw [div_le_iff₀ hz]
      have hxy : 2 * (x ^ 2 * |y|) ≤ x ^ 4 + y ^ 2 := by
        nlinarith [sq_nonneg (x ^ 2 - |y|), sq_abs y]
      have hmul := mul_le_mul_of_nonneg_left hxy (abs_nonneg x)
      linarith
  have hFcont : ContinuousAt F 0 := by
    rw [ContinuousAt, hzero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hx : Tendsto (fun p : ℝ × ℝ => |p.1| / 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => |p.1| / 2) :=
        (continuous_abs.comp continuous_fst).div_const _
      simpa using (hc.continuousAt (x := (0 : ℝ × ℝ))).tendsto
    exact squeeze_zero (fun _ => norm_nonneg _) (fun p => by simpa [Real.norm_eq_abs] using hFbound p) hx
  have hline (v : ℝ × ℝ) : HasLineDerivAt ℝ F 0 0 v := by
    obtain ⟨a, b⟩ := v
    by_cases hb : b = 0
    · subst b
      simpa [HasLineDerivAt, F] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · rw [hasLineDerivAt_iff_tendsto_slope_zero]
      let q (t : ℝ) := t * a ^ 3 * b / (t ^ 2 * a ^ 4 + b ^ 2)
      have hden : (fun t : ℝ => t ^ 2 * a ^ 4 + b ^ 2) 0 ≠ 0 := by
        simpa using pow_ne_zero 2 hb
      have hq : ContinuousAt q 0 := by
        exact (show ContinuousAt (fun t : ℝ => t * a ^ 3 * b) 0 by fun_prop).div
          (by fun_prop) hden
      have hlim : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa [q] using hq.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      refine hlim.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have hden0 : t ^ 2 * a ^ 4 + b ^ 2 ≠ 0 :=
        (lt_of_lt_of_le (sq_pos_of_ne_zero hb) (le_add_of_nonneg_left (by positivity))).ne'
      have hdenEq : (t * a) ^ 4 + (t * b) ^ 2 = t ^ 2 * (t ^ 2 * a ^ 4 + b ^ 2) := by ring
      rw [hzero, zero_add, sub_zero, smul_eq_mul]
      change q t = t⁻¹ * ((t * a) ^ 3 * (t * b) / ((t * a) ^ 4 + (t * b) ^ 2))
      rw [hdenEq]
      dsimp [q]
      field_simp
  have hcurve (t : ℝ) : F (t, t ^ 2) = t / 2 := by
    by_cases ht : t = 0
    · simp [F, ht]
    · have hden : t ^ 4 + (t ^ 2) ^ 2 ≠ 0 := by positivity
      change t ^ 3 * t ^ 2 / (t ^ 4 + (t ^ 2) ^ 2) = t / 2
      field_simp
      ring
  have hratio (t : ℝ) (ht : t ≠ 0) :
      |F (t, t ^ 2)| / Real.sqrt (t ^ 2 + (t ^ 2) ^ 2) =
        1 / (2 * Real.sqrt (1 + t ^ 2)) := by
    rw [hcurve, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      show t ^ 2 + (t ^ 2) ^ 2 = t ^ 2 * (1 + t ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have ha := abs_ne_zero.mpr ht
    have hsqrt : Real.sqrt (1 + t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  have hcurvelim :
      Tendsto (fun t : ℝ => |F (t, t ^ 2)| / Real.sqrt (t ^ 2 + (t ^ 2) ^ 2))
        (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hden : Continuous (fun t : ℝ => 2 * Real.sqrt (1 + t ^ 2)) := by fun_prop
    have hcont : ContinuousAt (fun t : ℝ => 1 / (2 * Real.sqrt (1 + t ^ 2))) 0 :=
      continuousAt_const.div hden.continuousAt (by norm_num)
    have hl : Tendsto (fun t : ℝ => 1 / (2 * Real.sqrt (1 + t ^ 2)))
        (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    exact hl.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hratio t ht).symm)
  have hforce (A : (ℝ × ℝ) →L[ℝ] ℝ) (hA : HasFDerivAt F A 0) : A = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hA.hasLineDerivAt v).unique (hline v)
  refine ⟨hFcont, hline, hforce, hcurve, hcurvelim, ?_⟩
  rintro ⟨A, hA⟩
  have hAxis : A (1, 0) = 0 := by rw [hforce A hA, ContinuousLinearMap.zero_apply]
  have hparabola : HasDerivAt (fun t : ℝ => (t, t ^ 2)) (1, 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  have hcomp : HasDerivAt (fun t : ℝ => F (t, t ^ 2)) 0 0 := by
    have hA' : HasFDerivAt F A (0, 0 ^ 2) := by simpa using hA
    simpa only [Function.comp_def, hAxis] using
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t ^ 2)) 0 hA' hparabola
  have hhalf : HasDerivAt (fun t : ℝ => F (t, t ^ 2)) (1 / 2) 0 := by
    simpa only [hcurve] using (hasDerivAt_id' (0 : ℝ)).div_const 2
  have hbad := hcomp.unique hhalf
  norm_num at hbad

/-- The intermediate maps are differentiated at their respective points,
then their differentials are composed to obtain the requested matrix and direction. -/
theorem two_stage_quadratic_chain_example :
    let H : ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (v.1, v.2, v.1 * v.2)
    let K : ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (v.1 * v.2.2, v.2.1 + v.2.2 ^ 2)
    let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Y := firstCoordinate.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let Z := secondCoordinate.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let DH := firstCoordinate.prod (secondCoordinate.prod ((2 : ℝ) • firstCoordinate + secondCoordinate))
    let DK := ((2 : ℝ) • X + Z).prod (Y + (4 : ℝ) • Z)
    HasFDerivAt H DH (1, 2) ∧ HasFDerivAt K DK (H (1, 2)) ∧
      (∀ h : ℝ × ℝ, H ((1, 2) + h) - H (1, 2) - DH h = (0, 0, h.1 * h.2)) ∧
      (∀ h : ℝ × ℝ × ℝ, K (H (1, 2) + h) - K (H (1, 2)) - DK h =
        (h.1 * h.2.2, h.2.2 ^ 2)) ∧
      HasFDerivAt (K ∘ H) (DK.comp DH) (1, 2) ∧
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (DK.comp DH).toLinearMap = !![4, 1; 8, 5] ∧
      HasLineDerivAt ℝ (K ∘ H) (2, -2) (1, 2) (1, -2) := by
  let H : ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (v.1, v.2, v.1 * v.2)
  let K : ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (v.1 * v.2.2, v.2.1 + v.2.2 ^ 2)
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y := firstCoordinate.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z := secondCoordinate.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let DH := firstCoordinate.prod (secondCoordinate.prod ((2 : ℝ) • firstCoordinate + secondCoordinate))
  let DK := ((2 : ℝ) • X + Z).prod (Y + (4 : ℝ) • Z)
  have hdiffH : HasFDerivAt H DH (1, 2) := by
    have hx : HasFDerivAt (fun v : ℝ × ℝ => v.1) firstCoordinate (1, 2) := hasFDerivAt_fst
    have hy : HasFDerivAt (fun v : ℝ × ℝ => v.2) secondCoordinate (1, 2) := hasFDerivAt_snd
    convert hx.prodMk (hy.prodMk (hx.mul hy)) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [DH, add_comm]
  have hdiffK : HasFDerivAt K DK (H (1, 2)) := by
    have hx : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) X (H (1, 2)) := hasFDerivAt_fst
    have hc : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        (H (1, 2)) := hasFDerivAt_snd
    have hy : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1) Y (H (1, 2)) :=
      hasFDerivAt_fst.comp (H (1, 2)) hc
    have hz : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2) Z (H (1, 2)) :=
      hasFDerivAt_snd.comp (H (1, 2)) hc
    convert (hx.mul hz).prodMk (hy.add (hz.pow 2)) using 1
    apply ContinuousLinearMap.ext
    intro v
    norm_num [DK, H, add_comm]
  have hcomp := hdiffK.comp (1, 2) hdiffH
  refine ⟨hdiffH, hdiffK, ?_, ?_, hcomp, ?_, ?_⟩
  · intro h
    ext <;> simp
    ring
  · intro h
    ext <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [DH, DK, X, Y, Z, LinearMap.toMatrix_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  · convert hcomp.hasLineDerivAt (1, -2) using 1
    norm_num [DH, DK, X, Y, Z]

/-- Two inner maps have zero differentials at the origin. Composing them
with the same nonsmooth outer map yields different differentiability behavior. -/
theorem zero_inner_derivatives_do_not_decide_composition :
    let g : ℝ → ℝ := fun t => Real.sqrt |t|
    let f₁ : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
    let f₂ : ℝ × ℝ → ℝ := fun p => f₁ p ^ 2
    (¬ DifferentiableAt ℝ g 0) ∧
      HasFDerivAt f₁ (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
      HasFDerivAt f₂ (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
      (∀ p : ℝ × ℝ, g (f₁ p) = Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ∧
      (g ∘ f₂ = f₁) ∧
      (¬ DifferentiableAt ℝ (g ∘ f₁) 0) ∧
      HasFDerivAt (g ∘ f₂) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  let g : ℝ → ℝ := fun t => Real.sqrt |t|
  let f₁ : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
  let f₂ : ℝ × ℝ → ℝ := fun p => f₁ p ^ 2
  have hpos (p : ℝ × ℝ) : 0 ≤ f₁ p := by dsimp [f₁]; positivity
  have h₁ : HasFDerivAt f₁ (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1) firstCoordinate 0 := hasFDerivAt_fst
    have hy : HasFDerivAt (fun p : ℝ × ℝ => p.2) secondCoordinate 0 := hasFDerivAt_snd
    simpa [f₁] using (hx.pow 2).add (hy.pow 2)
  have h₂ : HasFDerivAt f₂ (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    simpa [f₂] using h₁.pow 2
  have hcomp₁ (p : ℝ × ℝ) : g (f₁ p) = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [show g (f₁ p) = Real.sqrt |f₁ p| from rfl, abs_of_nonneg (hpos p)]
  have hcomp₂ : g ∘ f₂ = f₁ := by
    funext p
    change Real.sqrt |f₁ p ^ 2| = f₁ p
    rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (hpos p)]
  refine ⟨?_, h₁, h₂, hcomp₁, hcomp₂, ?_, hcomp₂.symm ▸ h₁⟩
  · intro hd
    have hlim := hd.hasDerivAt.hasDerivWithinAt.congr_of_mem
      (f₁ := Real.sqrt) (s := Icc 0 1)
      (fun t ht => by rw [abs_of_nonneg ht.1])
      (by constructor <;> norm_num)
    exact sqrt_unit_interval_endpoints.2.2.2.1 hlim.differentiableWithinAt
  · rintro ⟨A, hA⟩
    have haxis : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 0)
    have hA' : HasFDerivAt (g ∘ f₁) A ((fun t : ℝ => (t, (0 : ℝ))) 0) := hA
    have haxis_comp := HasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t, (0 : ℝ))) 0 hA' haxis
    have habs : HasDerivAt (fun t : ℝ => |t|) (A (1, 0)) 0 := by
      convert haxis_comp using 1
      funext t
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (hcomp₁ (t, 0)).symm
    exact not_differentiableAt_abs_zero habs.differentiableAt

end

end MathLibrary.Analysis
