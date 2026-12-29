import MathLibrary.MathematicalRelativity.CuspCubicRegions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The two real fold branches and their actual normalized Fermat delay. -/

open Asymptotics Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

private noncomputable def foldScale (t z : ℝ) : ℝ := z * Real.sqrt (1 + z / (3 * t))

private theorem fold_scale_strict (t : ℝ) : HasStrictDerivAt (foldScale t) 1 0 := by
  have h : HasDerivAt (fun z : ℝ => 1 + z / (3 * t)) (1 / (3 * t)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const _).const_add 1
  have hS := (hasDerivAt_id (0 : ℝ)).mul (h.sqrt (by norm_num))
  have hDeriv : HasDerivAt (foldScale t) 1 0 := by
    convert hS using 1
    norm_num
  have hC : ContDiffAt ℝ 1 (foldScale t) 0 := by
    unfold foldScale
    apply contDiffAt_id.mul
    apply ContDiffAt.sqrt (by fun_prop)
    norm_num
  exact hC.hasStrictDerivAt' hDeriv (by norm_num)

/-- cuspFoldDisplacement.
Math Workspace anchor: h-77910f4eb756f417 -/
noncomputable def cuspFoldDisplacement (t : ℝ) : ℝ → ℝ :=
  (fold_scale_strict t).localInverse (foldScale t) 1 0 one_ne_zero

private theorem fold_displacement_zero (t : ℝ) : cuspFoldDisplacement t 0 = 0 := by
  have h := ((fold_scale_strict t).eventually_left_inverse one_ne_zero).self_of_nhds
  simpa [cuspFoldDisplacement, foldScale] using h

private theorem fold_displacement_hasDerivAt (t : ℝ) : HasDerivAt (cuspFoldDisplacement t) 1 0 := by
  have h := ((fold_scale_strict t).to_localInverse one_ne_zero).hasDerivAt
  simpa [cuspFoldDisplacement, foldScale] using h

private theorem fold_inverse_near (t : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), foldScale t (cuspFoldDisplacement t h) = h := by
  simpa only [cuspFoldDisplacement, foldScale, zero_mul] using
    (fold_scale_strict t).eventually_right_inverse one_ne_zero

private theorem fold_radicand_near (t : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), 0 < 1 + cuspFoldDisplacement t h / (3 * t) := by
  have hC := ((fold_displacement_hasDerivAt t).continuousAt.div_const (3 * t)).const_add 1
  have hP : (0 : ℝ) < 1 + cuspFoldDisplacement t 0 / (3 * t) := by simp [fold_displacement_zero]
  exact hC.tendsto.eventually (eventually_gt_nhds hP)

/-- cusp fold displacement expansion.
Math Workspace anchor: h-77910f4eb756f417 -/
theorem cusp_fold_displacement_expansion {t : ℝ} (ht : t ≠ 0) :
    (fun s => cuspFoldDisplacement t s - s) =O[𝓝 (0 : ℝ)] (fun s => s ^ 2) := by
  let w := cuspFoldDisplacement t
  let D := fun s : ℝ => 3 * t * (1 + Real.sqrt (1 + w s / (3 * t)))
  have hW : w =O[𝓝 (0 : ℝ)] id := by
    simpa [w, fold_displacement_zero] using (fold_displacement_hasDerivAt t).isBigO_sub
  have hT : (3 * t : ℝ) ≠ 0 := mul_ne_zero (by norm_num) ht
  have hDC : ContinuousAt D 0 := by
    unfold D
    exact continuousAt_const.mul
      (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
        (((fold_displacement_hasDerivAt t).continuousAt.div_const _).const_add 1)))
  have hD0 : D 0 ≠ 0 := by
    dsimp [D,w]
    rw [fold_displacement_zero, zero_div, add_zero, Real.sqrt_one]
    exact mul_ne_zero hT (by norm_num)
  have hB := ((hDC.inv₀ hD0).neg.tendsto).isBigO_one ℝ
  have hO := (hW.pow 2).mul hB
  refine hO.congr' ?_ (Eventually.of_forall fun s => mul_one _)
  filter_upwards [fold_inverse_near t, fold_radicand_near t, hDC.eventually_ne hD0] with s hs hPos hd
  let R := Real.sqrt (1 + w s / (3 * t))
  have hR : R ^ 2 = 1 + w s / (3 * t) := Real.sq_sqrt hPos.le
  change w s * R = s at hs
  change w s ^ 2 * -(D s)⁻¹ = w s - s
  calc
    _ = -(w s ^ 2) / D s := by rw [div_eq_mul_inv, neg_mul, mul_neg]
    _ = _ := by
      apply (div_eq_iff hd).mpr
      change -(w s ^ 2) = (w s - s) * (3 * t * (1 + R))
      calc
        _ = (w s - w s * R) * (3 * t * (1 + R)) := by
          field_simp [hT] at hR
          linear_combination w s * hR
        _ = _ := congrArg (fun x => (w s - x) * (3 * t * (1 + R))) hs

private theorem fold_displacement_linear_bound (t : ℝ) :
    cuspFoldDisplacement t =O[𝓝 (0 : ℝ)] id := by
  simpa [fold_displacement_zero] using (fold_displacement_hasDerivAt t).isBigO_sub

/-- cusp fold displaced exact roots.
Math Workspace anchor: h-77910f4eb756f417 -/
theorem cusp_fold_displaced_exact_roots {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      cuspCubic (-3 * t ^ 2) (-2 * t ^ 3 + 3 * t * s ^ 2)
        (t + cuspFoldDisplacement t s) = 0 ∧
      (0 < s → 0 < cuspFoldDisplacement t s) ∧ (s < 0 → cuspFoldDisplacement t s < 0) := by
  let w := cuspFoldDisplacement t
  filter_upwards [fold_inverse_near t, fold_radicand_near t] with s hs hPos
  let R := Real.sqrt (1 + w s / (3 * t))
  have hR : R ^ 2 = 1 + w s / (3 * t) := Real.sq_sqrt hPos.le
  have hRp : 0 < R := Real.sqrt_pos.mpr hPos
  change w s * R = s at hs
  have hSq : w s ^ 2 * (1 + w s / (3 * t)) = s ^ 2 := by
    rw [← hR, ← mul_pow, hs]
  have ht' : (3 * t : ℝ) ≠ 0 := mul_ne_zero (by norm_num) ht
  have he : 3 * t * (w s) ^ 2 + (w s) ^ 3 - 3 * t * s ^ 2 = 0 := by
    field_simp [ht'] at hSq
    linear_combination hSq
  refine ⟨?_, fun h => (mul_pos_iff_of_pos_right hRp).mp (by rwa [hs]),
    fun h => ?_⟩
  · unfold cuspCubic
    change (t + w s) ^ 3 + (-3 * t ^ 2) * (t + w s) -
      (-2 * t ^ 3 + 3 * t * s ^ 2) = 0
    linear_combination he
  · have h' : w s * R < 0 := by rwa [hs]
    have hh : w s * R < 0 * R := by simpa using h'
    exact (mul_lt_mul_iff_left₀ hRp).mp hh

/-- cusp fold potential offset.
Math Workspace anchor: h-77910f4eb756f417 -/
theorem cusp_fold_potential_offset (t ε z : ℝ) :
    cuspFermatReduced (-3 * t ^ 2) (-2 * t ^ 3 + ε) (t + z) -
        cuspFermatReduced (-3 * t ^ 2) (-2 * t ^ 3 + ε) t =
      -ε * z + t * z ^ 3 + z ^ 4 / 4 := by
  unfold cuspFermatReduced
  ring

private noncomputable def foldPotentialWithScale (t s : ℝ) : ℝ :=
  cuspFermat (-3 * t ^ 2) (-2 * t ^ 3 + 3 * t * s ^ 2)
    (cuspImage (-3 * t ^ 2) (t + cuspFoldDisplacement t s))

private noncomputable def foldCentreWithScale (t s : ℝ) : ℝ :=
  cuspFermatReduced (-3 * t ^ 2) (-2 * t ^ 3 + 3 * t * s ^ 2) t

private theorem fold_branch_scaled_delay {t : ℝ} (ht : t ≠ 0) :
    (fun s => foldPotentialWithScale t s - foldCentreWithScale t s + 2 * t * s ^ 3)
      =O[𝓝 (0 : ℝ)] (fun s => s ^ 4) := by
  let w := cuspFoldDisplacement t
  have hC : ContinuousAt (fun s : ℝ => t * (w s + 2 * s)) 0 :=
    (((fold_displacement_hasDerivAt t).continuousAt).add (continuousAt_id.const_mul 2)).const_mul t
  have hO₁ : (fun s : ℝ => (w s - s) ^ 2 * (t * (w s + 2 * s))) =O[𝓝 (0 : ℝ)] (fun s => s ^ 4) := by
    have hh := ((cusp_fold_displacement_expansion ht).pow 2).mul (hC.tendsto.isBigO_one ℝ)
    refine hh.congr_right fun s => ?_
    ring
  have hO₂ : (fun s : ℝ => w s ^ 4 / 4) =O[𝓝 (0 : ℝ)] (fun s => s ^ 4) := by
    have hh := ((fold_displacement_linear_bound t).pow 4).const_mul_left (1 / 4 : ℝ)
    refine hh.congr_left fun s => ?_
    ring
  refine (hO₁.add hO₂).congr_left fun s => ?_
  rw [foldPotentialWithScale, cusp_fermat_at_image, foldCentreWithScale, cusp_fold_potential_offset]
  ring

/-- cusp fold scaled gap.
Math Workspace anchor: h-8f216ddebb57de91 -/
theorem cusp_fold_scaled_gap {t : ℝ} (ht : t ≠ 0) :
    (fun s => cuspFoldDisplacement t s - cuspFoldDisplacement t (-s) - 2 * s)
      =O[𝓝 (0 : ℝ)] (fun s => s ^ 2) := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt : ContinuousAt (fun s : ℝ => -s) 0).tendsto
  have h := (cusp_fold_displacement_expansion ht).sub
    ((cusp_fold_displacement_expansion ht).comp_tendsto hn |>.congr_right fun s => neg_sq s)
  exact h.congr_left fun s => by simp only [Function.comp_apply]; ring

private theorem cusp_fold_scaled_signed_delay {t : ℝ} (ht : t ≠ 0) :
    (fun s => foldPotentialWithScale t s - foldPotentialWithScale t (-s) + 4 * t * s ^ 3)
      =O[𝓝 (0 : ℝ)] (fun s => s ^ 4) := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt : ContinuousAt (fun s : ℝ => -s) 0).tendsto
  have h := (fold_branch_scaled_delay ht).sub
    ((fold_branch_scaled_delay ht).comp_tendsto hn |>.congr_right fun s => by dsimp [Function.comp_def]; ring)
  refine h.congr_left fun s => ?_
  simp only [Function.comp_apply]
  have he : foldCentreWithScale t (-s) = foldCentreWithScale t s := by
    unfold foldCentreWithScale
    rw [neg_sq]
  rw [he]
  ring

/-- cuspFoldSide.
Math Workspace anchor: h-77910f4eb756f417 -/
def cuspFoldSide (t : ℝ) : Set ℝ := {ε | 0 < t * ε}

/-- cuspFoldH.
Math Workspace anchor: h-77910f4eb756f417 -/
noncomputable def cuspFoldH (t ε : ℝ) : ℝ := Real.sqrt (ε / (3 * t))

/-- cuspFoldNearPlus.
Math Workspace anchor: h-77910f4eb756f417 -/
noncomputable def cuspFoldNearPlus (t ε : ℝ) : ℝ := t + cuspFoldDisplacement t (cuspFoldH t ε)

/-- cuspFoldNearMinus.
Math Workspace anchor: h-77910f4eb756f417 -/
noncomputable def cuspFoldNearMinus (t ε : ℝ) : ℝ := t + cuspFoldDisplacement t (-cuspFoldH t ε)

/-- cuspFoldArrivalDifference.
Math Workspace anchor: h-77910f4eb756f417 -/
noncomputable def cuspFoldArrivalDifference (t ε : ℝ) : ℝ :=
  let u := -3 * t ^ 2
  let v := -2 * t ^ 3 + ε
  cuspFermat u v (cuspImage u (cuspFoldNearPlus t ε)) -
    cuspFermat u v (cuspImage u (cuspFoldNearMinus t ε))

private theorem cusp_fold_h_cont (t : ℝ) : ContinuousAt (cuspFoldH t) 0 := by
  unfold cuspFoldH
  exact Real.continuous_sqrt.continuousAt.comp (continuousAt_id.div_const _)

private theorem cusp_fold_h_tendsto (t : ℝ) : Tendsto (cuspFoldH t) (𝓝[cuspFoldSide t] 0) (𝓝 0) := by
  have h : Tendsto (cuspFoldH t) (𝓝[cuspFoldSide t] 0) (𝓝 (cuspFoldH t 0)) :=
    (cusp_fold_h_cont t).tendsto.mono_left nhdsWithin_le_nhds
  simpa [cuspFoldH] using h

private theorem cusp_fold_h_eq {t ε : ℝ} (he : ε ∈ cuspFoldSide t) :
    0 < cuspFoldH t ε ∧ ε = 3 * t * (cuspFoldH t ε) ^ 2 := by
  change 0 < t * ε at he
  have hP : 0 < ε / (3 * t) := by
    rcases mul_pos_iff.mp he with ⟨ht, hε⟩ | ⟨ht, hε⟩
    · exact div_pos hε (by positivity)
    · exact div_pos_of_neg_of_neg hε (by linarith)
  have ht : (3 * t : ℝ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro ht
    simp [ht] at he
  refine ⟨Real.sqrt_pos.mpr hP, ?_⟩
  rw [cuspFoldH, Real.sq_sqrt hP.le, mul_div_cancel₀ _ ht]

/-- cusp fold near limits.
Math Workspace anchor: h-77910f4eb756f417 -/
theorem cusp_fold_near_limits (t : ℝ) :
    Tendsto (cuspFoldNearPlus t) (𝓝 0) (𝓝 t) ∧
      Tendsto (cuspFoldNearMinus t) (𝓝 0) (𝓝 t) := by
  have hz : ContinuousAt (cuspFoldDisplacement t) 0 := (fold_displacement_hasDerivAt t).continuousAt
  have he : cuspFoldH t 0 = 0 := by simp [cuspFoldH]
  have hp := (hz.comp_of_eq (cusp_fold_h_cont t) he).const_add t
  have hm := (hz.comp_of_eq (cusp_fold_h_cont t).neg (by rw [he, neg_zero])).const_add t
  exact ⟨by simpa [cuspFoldNearPlus, he, fold_displacement_zero] using hp.tendsto,
    by simpa [cuspFoldNearMinus, he, fold_displacement_zero] using hm.tendsto⟩

/-- cusp fold near pair.
Math Workspace anchor: h-77910f4eb756f417 -/
theorem cusp_fold_near_pair {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ ε in 𝓝[cuspFoldSide t] 0,
      cuspCubic (-3 * t ^ 2) (-2 * t ^ 3 + ε) (cuspFoldNearMinus t ε) = 0 ∧
      cuspCubic (-3 * t ^ 2) (-2 * t ^ 3 + ε) (cuspFoldNearPlus t ε) = 0 ∧
      cuspFoldNearMinus t ε < t ∧ t < cuspFoldNearPlus t ε := by
  have hT := cusp_fold_h_tendsto t
  have hn : Tendsto (fun e : ℝ => -cuspFoldH t e) (𝓝[cuspFoldSide t] 0) (𝓝 0) := by
    simpa using hT.neg
  filter_upwards [hT.eventually (cusp_fold_displaced_exact_roots ht),
    hn.eventually (cusp_fold_displaced_exact_roots ht), self_mem_nhdsWithin] with ε hp hm he
  obtain ⟨hs, hε⟩ := cusp_fold_h_eq he
  have hM := hm.2.2 (neg_lt_zero.mpr hs)
  have hP := hp.2.1 hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cuspFoldNearMinus
    rw [congrArg (fun r : ℝ => -2 * t ^ 3 + r) hε]
    simpa only [neg_sq] using hm.1
  · unfold cuspFoldNearPlus
    rw [congrArg (fun r : ℝ => -2 * t ^ 3 + r) hε]
    exact hp.1
  · unfold cuspFoldNearMinus
    linarith
  · unfold cuspFoldNearPlus
    linarith

private theorem cusp_fold_h_sq_bigO {t : ℝ} (ht : t ≠ 0) :
    (fun ε : ℝ => (cuspFoldH t ε) ^ 2) =O[𝓝[cuspFoldSide t] 0] id := by
  refine ((isBigO_refl (id : ℝ → ℝ) (𝓝[cuspFoldSide t] 0)).const_mul_left (3 * t)⁻¹).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with e he
  have hEq := (cusp_fold_h_eq he).2
  change (3 * t)⁻¹ * e = (cuspFoldH t e) ^ 2
  conv_lhs => rw [hEq, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) ht), one_mul]

/-- cusp fold gap expansion.
Math Workspace anchor: h-8f216ddebb57de91 -/
theorem cusp_fold_gap_expansion {t : ℝ} (ht : t ≠ 0) :
    (fun ε => cuspFoldNearPlus t ε - cuspFoldNearMinus t ε - 2 * cuspFoldH t ε)
      =O[𝓝[cuspFoldSide t] 0] (fun ε => |ε|) := by
  have h := (cusp_fold_scaled_gap ht).comp_tendsto (cusp_fold_h_tendsto t)
  have hGap : (fun ε => cuspFoldNearPlus t ε - cuspFoldNearMinus t ε - 2 * cuspFoldH t ε)
      =O[𝓝[cuspFoldSide t] 0] id := (h.trans (cusp_fold_h_sq_bigO ht)).congr_left (fun e => by
    unfold cuspFoldNearPlus cuspFoldNearMinus
    dsimp only [Function.comp_apply]
    ring)
  simpa only [Real.norm_eq_abs, id_eq] using hGap.norm_right

private theorem cusp_fold_principal_term {t ε : ℝ} (he : ε ∈ cuspFoldSide t) :
    4 * |t| * (cuspFoldH t ε) ^ 3 =
      4 / (3 * Real.sqrt (3 * |t|)) * (Real.sqrt |ε|) ^ 3 := by
  let h := cuspFoldH t ε
  let R := Real.sqrt (3 * |t|)
  obtain ⟨hh, hε⟩ := cusp_fold_h_eq he
  have ht : t ≠ 0 := by
    change 0 < t * ε at he
    intro h
    simp [h] at he
  have hRP : 0 < 3 * |t| := mul_pos (by norm_num) (abs_pos.mpr ht)
  have hR : 0 < R := Real.sqrt_pos.mpr hRP
  have hRSq : R ^ 2 = 3 * |t| := Real.sq_sqrt hRP.le
  have hAbs : |ε| = (3 * |t|) * h ^ 2 := by
    calc
      |ε| = |3 * t * (cuspFoldH t ε) ^ 2| := congrArg abs hε
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow,
        abs_of_nonneg hh.le]
  have hRoot : Real.sqrt |ε| = R * h := by
    rw [hAbs, Real.sqrt_mul hRP.le, Real.sqrt_sq hh.le]
  change 4 * |t| * h ^ 3 = 4 / (3 * R) * (Real.sqrt |ε|) ^ 3
  rw [hRoot, mul_pow, pow_succ R 2, hRSq]
  field_simp [hR.ne']

/-- For every fixed nonzero fold point, the difference of the actual Fermat
values has the three-halves coefficient and a true one-sided quadratic remainder.
Math Workspace anchor: h-77910f4eb756f417 -/
theorem cusp_fold_arrival_expansion {t : ℝ} (ht : t ≠ 0) :
    (fun ε => |cuspFoldArrivalDifference t ε| -
      4 / (3 * Real.sqrt (3 * |t|)) * (Real.sqrt |ε|) ^ 3)
      =O[𝓝[cuspFoldSide t] 0] (fun ε => |ε| ^ 2) := by
  let Δ := fun s : ℝ => foldPotentialWithScale t s - foldPotentialWithScale t (-s)
  have hAbs : (fun s => |Δ s| - |-(4 * t * s ^ 3)|) =O[𝓝 (0 : ℝ)]
      (fun s => Δ s + 4 * t * s ^ 3) :=
    isBigO_of_le _ fun s => by
      simpa only [Real.norm_eq_abs, sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub (Δ s) (-(4 * t * s ^ 3))
  have hO := ((hAbs.trans (cusp_fold_scaled_signed_delay ht)).comp_tendsto (cusp_fold_h_tendsto t))
  have hFourth : (fun e => cuspFoldH t e ^ 4) =O[𝓝[cuspFoldSide t] 0] (fun e => |e| ^ 2) := by
    refine ((cusp_fold_h_sq_bigO ht).pow 2).congr ?_ ?_
    · intro e
      ring
    · intro e
      exact (sq_abs e).symm
  refine (hO.trans hFourth).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε he
  let h := cuspFoldH t ε
  have heq := (cusp_fold_h_eq he).2
  have hp := (cusp_fold_h_eq he).1
  have hTime : Δ h = cuspFoldArrivalDifference t ε := by
    unfold Δ foldPotentialWithScale cuspFoldArrivalDifference cuspFoldNearPlus cuspFoldNearMinus
    rw [neg_sq, ← heq]
  have hLeading : |-(4 * t * h ^ 3)| = 4 * |t| * h ^ 3 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow,
      abs_of_nonneg hp.le]
  change |Δ h| - |-(4 * t * h ^ 3)| = _
  rw [hTime, hLeading, cusp_fold_principal_term he]

/-- cusp fold one outside.
Math Workspace anchor: h-8f216ddebb57de91 -/
theorem cusp_fold_one_outside {ε : ℝ} (he : ε < 0) : ∃! q : ℝ, cuspCubic (-3) (-2 + ε) q = 0 := by
  apply cusp_cubic_outside_unique (by norm_num)
  have h : -2 + ε < 0 := by linarith
  rw [abs_of_neg h]
  have hC : cuspCubicHeight (-3) = 2 := by norm_num [cuspCubicHeight]
  rw [hC]
  linarith

/-- cusp fold one gap.
Math Workspace anchor: h-8f216ddebb57de91 -/
theorem cusp_fold_one_gap :
    (fun ε => cuspFoldNearPlus 1 ε - cuspFoldNearMinus 1 ε - 2 * Real.sqrt (ε / 3))
      =O[𝓝[>] (0 : ℝ)] (fun ε => |ε|) := by
  simpa [cuspFoldSide, cuspFoldH, Ioi] using cusp_fold_gap_expansion (t := 1) one_ne_zero

/-- cusp fold one delay.
Math Workspace anchor: h-8f216ddebb57de91 -/
theorem cusp_fold_one_delay :
    (fun ε => |cuspFoldArrivalDifference 1 ε| - 4 / (3 * Real.sqrt 3) * (Real.sqrt |ε|) ^ 3)
      =O[𝓝[>] (0 : ℝ)] (fun ε => |ε| ^ 2) := by
  simpa [cuspFoldSide, Ioi] using cusp_fold_arrival_expansion (t := 1) one_ne_zero

end MathLibrary.MathematicalRelativity
