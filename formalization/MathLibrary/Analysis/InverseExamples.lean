import MathLibrary.Analysis.InverseImplicit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Local inversion and global bijectivity -/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The real cube root, with the negative branch defined by oddness. -/
noncomputable def signedCubeRoot (s : ℝ) : ℝ :=
  if 0 ≤ s then s ^ (1 / 3 : ℝ) else -((-s) ^ (1 / 3 : ℝ))

private theorem cube_rpow_one_third {s : ℝ} (hs : 0 ≤ s) :
    (s ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs,
    show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num, Real.rpow_one]

private theorem signedCubeRoot_rightInverse :
    Function.RightInverse signedCubeRoot (fun t : ℝ ↦ t ^ 3) := by
  intro s
  by_cases hs : 0 ≤ s
  · simpa only [signedCubeRoot, if_pos hs] using cube_rpow_one_third hs
  · have hneg : 0 ≤ -s := by linarith
    simp only [signedCubeRoot, if_neg hs]
    rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) by intro x; ring, cube_rpow_one_third hneg, neg_neg]

/-- Cubing is bijective with the signed cube root as inverse. At the
origin its derivative is zero and the inverse difference quotient diverges. -/
theorem cubic_inverse_difference_quotient :
    Function.LeftInverse signedCubeRoot (fun t : ℝ ↦ t ^ 3) ∧
    Function.RightInverse signedCubeRoot (fun t : ℝ ↦ t ^ 3) ∧
    HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 ∧
    (∀ s : ℝ, s ≠ 0 → (signedCubeRoot s - signedCubeRoot 0) / s = |s| ^ (-2 / 3 : ℝ)) ∧
    Tendsto (fun s : ℝ ↦ (signedCubeRoot s - signedCubeRoot 0) / s) (𝓝[≠] 0) atTop ∧
    ¬ DifferentiableAt ℝ signedCubeRoot 0 := by
  have hmono : StrictMono (fun t : ℝ ↦ t ^ 3) := Odd.strictMono_pow (by decide : Odd (3 : ℕ))
  have hleft : Function.LeftInverse signedCubeRoot (fun t : ℝ ↦ t ^ 3) :=
    fun t ↦ hmono.injective (signedCubeRoot_rightInverse (t ^ 3))
  have hz : signedCubeRoot 0 = 0 := by
    rw [signedCubeRoot, if_pos le_rfl, Real.zero_rpow (by norm_num)]
  have hquot (s : ℝ) (hs : s ≠ 0) : (signedCubeRoot s - signedCubeRoot 0) / s = |s| ^ (-2 / 3 : ℝ) := by
    rw [hz, sub_zero, signedCubeRoot]
    have hp : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
    rcases lt_or_gt_of_ne hs with hn | hpos
    · rw [if_neg hn.not_ge, abs_of_neg hn, ← hp, Real.rpow_sub_one (neg_ne_zero.mpr hs),
        div_neg, neg_div]
    · rw [if_pos hpos.le, abs_of_pos hpos, ← hp, Real.rpow_sub_one hs]
  have habs : Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact abs_pos.mpr (show s ≠ 0 from hs)
  have hlim : Tendsto (fun s : ℝ ↦ (signedCubeRoot s - signedCubeRoot 0) / s) (𝓝[≠] 0) atTop := by
    have hpow := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-2 / 3 : ℝ) < 0)).comp habs
    apply hpow.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hquot s (show s ≠ 0 from hs)).symm
  refine ⟨hleft, signedCubeRoot_rightInverse, ?_, hquot, hlim, ?_⟩
  · simpa using (hasDerivAt_pow 3 (0 : ℝ))
  · intro hd
    have hs := hd.hasDerivAt.tendsto_slope
    rw [show slope signedCubeRoot 0 = (fun s ↦ (signedCubeRoot s - signedCubeRoot 0) / s) from
      funext fun _ ↦ by simp only [slope_fun_def_field, sub_zero]] at hs
    exact not_tendsto_nhds_of_tendsto_atTop hlim _ hs

private theorem rotationScale_bijective (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {a b : ℝ}
    (hA : ∀ w, A w = (a * w.1 - b * w.2, b * w.1 + a * w.2))
    (h : 0 < a ^ 2 + b ^ 2) : Function.Bijective A := by
  let B (w : ℝ × ℝ) : ℝ × ℝ :=
    ((a * w.1 + b * w.2) / (a ^ 2 + b ^ 2), (a * w.2 - b * w.1) / (a ^ 2 + b ^ 2))
  have hleft : Function.LeftInverse B A := by
    intro w
    rw [hA]
    ext <;> dsimp [B] <;> apply (div_eq_iff h.ne').mpr <;> ring
  have hright : Function.RightInverse B A := by
    intro w
    rw [hA]
    ext <;> dsimp [B] <;> field_simp [h.ne'] <;> ring
  exact ⟨hleft.injective, hright.surjective⟩

/-- The real polar exponential has the stated derivative matrix and an
invertible derivative at every point. It is periodic in its second input. -/
theorem exponential_polar_locally_invertible :
    let P := fun p : ℝ × ℝ ↦ (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2)
    ContDiff ℝ 1 P ∧
    (∀ p, ∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), HasFDerivAt P A p ∧
      (∀ h, A h = (Real.exp p.1 * (Real.cos p.2 * h.1 - Real.sin p.2 * h.2),
        Real.exp p.1 * (Real.sin p.2 * h.1 + Real.cos p.2 * h.2))) ∧
      (Real.exp p.1 * Real.cos p.2) ^ 2 + (Real.exp p.1 * Real.sin p.2) ^ 2 =
        Real.exp (2 * p.1) ∧
      ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
        (e : (ℝ × ℝ) → ℝ × ℝ) = P ∧ p ∈ e.source ∧ P p ∈ e.target ∧
          ContDiffOn ℝ 1 e.symm e.target) ∧
    (∀ p, P (p.1, p.2 + 2 * Real.pi) = P p) ∧ ¬ Function.Injective P := by
  intro P
  have hC : ContDiff ℝ 1 P := by dsimp [P]; fun_prop
  have hperiod (p : ℝ × ℝ) : P (p.1, p.2 + 2 * Real.pi) = P p := by
    simp only [P, Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨hC, ?_, hperiod, ?_⟩
  · intro p
    let a := Real.exp p.1 * Real.cos p.2
    let b := Real.exp p.1 * Real.sin p.2
    let fst : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let A := (a • fst - b • snd).prod (b • fst + a • snd)
    have hA (w : ℝ × ℝ) : A w = (a * w.1 - b * w.2, b * w.1 + a * w.2) := by
      simp [A, fst, snd, smul_eq_mul]
    have hexp := (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p fst.hasFDerivAt
    have hcos := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p snd.hasFDerivAt
    have hsin := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p snd.hasFDerivAt
    have hD := (hexp.mul hcos).prodMk (hexp.mul hsin)
    have hder : HasFDerivAt P A p := by
      convert hD using 1
      apply ContinuousLinearMap.ext
      intro w
      rw [hA]
      ext <;> simp [fst, snd, a, b, smul_eq_mul] <;> ring
    have hdet : a ^ 2 + b ^ 2 = Real.exp (2 * p.1) := by
      calc
        _ = (Real.exp p.1) ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by dsimp [a, b]; ring
        _ = Real.exp (2 * p.1) := by
          rw [Real.sin_sq_add_cos_sq, mul_one, show 2 * p.1 = p.1 + p.1 by ring, Real.exp_add, pow_two]
    have hbij := rotationScale_bijective A hA (by rw [hdet]; positivity)
    let E := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
    have hinv : (fderiv ℝ P p).IsInvertible := ⟨E, hder.fderiv.symm⟩
    obtain ⟨e, he, hp, hy, _, _, hsmooth, _⟩ :=
      exists_lipschitz_contDiff_local_inverse isOpen_univ hC.contDiffOn (mem_univ p) hinv
    refine ⟨A, hder, fun w ↦ ?_, hdet, e, he, hp, hy, hsmooth⟩
    rw [hA]
    ext <;> dsimp [a, b] <;> ring
  · intro hinj
    have h := congrArg Prod.snd (hinj (hperiod (0, 0)))
    change (0 : ℝ) + 2 * Real.pi = 0 at h
    rw [zero_add] at h
    exact (by positivity : (0 : ℝ) < 2 * Real.pi).ne' h

end MathLibrary.Analysis
