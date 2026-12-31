import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-! # Changing the local angles on the circle's two-arc cover -/

namespace MathLibrary.SheafTheory

open Set

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The turn coordinate on `ℝ/ℤ` corresponds to the normalized complex exponential.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_turns_apply (t : ℝ) :
    AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (t : UnitAddCircle) =
      Circle.exp (2 * Real.pi * t) := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The two cut points are the antipode and the base point on the complex circle.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_turns_cuts :
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero ((-1 / 2 : ℝ) : UnitAddCircle) :
      Circle) : ℂ) = -1 ∧
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero ((0 : ℝ) : UnitAddCircle) :
      Circle) : ℂ) = 1 := by
  constructor
  · have h : 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi := by ring
    simp only [circleCech_turns_apply, h, Circle.coe_exp, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · simp only [AddCircle.homeomorphCircle_apply, AddCircle.coe_zero, AddCircle.toCircle_zero,
      Circle.coe_one]

/-- The turn angle with cut at `a`, taking its representative in `[a, a + 1)`.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
def circleCechAngle (a : ℝ) (z : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) a z).val

/-- A turn angle lifts its point on the circle.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCechAngle_lift (a : ℝ) (z : UnitAddCircle) :
    (circleCechAngle a z : UnitAddCircle) = z :=
  (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply z

/-- An integer shift preserves the point lifted by each real angle.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCechAngle_shift_lift (a : ℝ) (z : UnitAddCircle) (n : ℤ) :
    ((circleCechAngle a z + (n : ℝ) : ℝ) : UnitAddCircle) = z := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, circleCechAngle_lift, hn, add_zero]

/-- Away from the cut, the turn angle is a continuous local lift.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCechAngle_continuousOn (a : ℝ) :
    ContinuousOn (circleCechAngle a) ({(a : UnitAddCircle)}ᶜ) := by
  intro z hz
  have h := AddCircle.continuousAt_equivIco (p := (1 : ℝ)) (a := a) (x := z) hz
  exact (continuous_subtype_val.continuousAt.comp h).continuousWithinAt

private theorem circleCechAngle_eq_of_mem {a t : ℝ} (ht : t ∈ Ico a (a + 1)) :
    circleCechAngle a (t : UnitAddCircle) = t :=
  congrArg Subtype.val (AddCircle.equivIco_coe_eq ht)

/-- The angle on the punctured circle takes values in the open turn interval.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCechAngle_mem_Ioo {a : ℝ} {z : UnitAddCircle} (hz : z ≠ (a : UnitAddCircle)) :
    circleCechAngle a z ∈ Ioo a (a + 1) := by
  apply (eq_left_or_mem_Ioo_of_mem_Ico (AddCircle.equivIco (1 : ℝ) a z).property).resolve_left
  exact fun h => hz ((circleCechAngle_lift a z).symm.trans (congrArg (fun t : ℝ =>
    (t : UnitAddCircle)) h))

private theorem circleCech_half_turn : ((1 / 2 : ℝ) : UnitAddCircle) =
    ((-1 / 2 : ℝ) : UnitAddCircle) := by
  have h : -1 / 2 + 1 = (1 / 2 : ℝ) := by norm_num
  simpa only [h] using AddCircle.coe_add_period (p := (1 : ℝ)) (-1 / 2 : ℝ)

private theorem circleCech_sub_one (t : ℝ) :
    ((t - 1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  simpa only [sub_add_cancel] using (AddCircle.coe_add_period (p := (1 : ℝ)) (t - 1)).symm

private theorem circleCech_turns_im (t : ℝ) :
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (t : UnitAddCircle) : Circle) : ℂ).im =
      Real.sin (2 * Real.pi * t) := by
  rw [circleCech_turns_apply, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Relative to the second turn coordinate the two overlap arcs occupy `(0, 1/2)` and `(1/2, 1)`.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_overlap_iff (z : UnitAddCircle) :
    (z ≠ ((-1 / 2 : ℝ) : UnitAddCircle) ∧ z ≠ ((0 : ℝ) : UnitAddCircle)) ↔
      circleCechAngle 0 z ∈ Ioo 0 (1 / 2) ∨ circleCechAngle 0 z ∈ Ioo (1 / 2) 1 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have ht : circleCechAngle 0 z ∈ Ioo 0 1 := by
      simpa only [zero_add] using circleCechAngle_mem_Ioo h₂
    have hhalf : circleCechAngle 0 z ≠ 1 / 2 := by
      intro heq
      apply h₁
      rw [← circleCechAngle_lift 0 z, heq, circleCech_half_turn]
    exact (lt_or_gt_of_ne hhalf).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)
  · intro h
    have hzero : circleCechAngle 0 ((0 : ℝ) : UnitAddCircle) = 0 :=
      circleCechAngle_eq_of_mem (by norm_num)
    have hhalf : circleCechAngle 0 ((-1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
      rw [← circleCech_half_turn]
      exact circleCechAngle_eq_of_mem (by norm_num)
    constructor
    · intro hz
      rw [hz, hhalf] at h
      exact h.elim (fun hu => lt_irrefl _ hu.2) (fun hl => lt_irrefl _ hl.1)
    · intro hz
      rw [hz, hzero] at h
      rcases h with hu | hl
      · exact lt_irrefl _ hu.1
      · have hpos := hl.1
        norm_num at hpos

/-- The upper and lower turn intervals land in the respective complex half-planes.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_overlap_arcSigns (z : UnitAddCircle) :
    let y : ℂ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero z : Circle)
    (circleCechAngle 0 z ∈ Ioo 0 (1 / 2) → 0 < y.im) ∧
    (circleCechAngle 0 z ∈ Ioo (1 / 2) 1 → y.im < 0) := by
  let t := circleCechAngle 0 z
  have ht : (t : UnitAddCircle) = z := circleCechAngle_lift 0 z
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · intro hu
    change t ∈ Ioo 0 (1 / 2) at hu
    rw [← ht, circleCech_turns_im]
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hu.1)
    linarith [mul_lt_mul_of_pos_left hu.2 hp]
  · intro hl
    change t ∈ Ioo (1 / 2) 1 at hl
    have hq : ((t - 1 : ℝ) : UnitAddCircle) = z := (circleCech_sub_one t).trans ht
    rw [← hq, circleCech_turns_im]
    apply Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hp (sub_neg.mpr hl.2))
    have h : -1 / 2 < t - 1 := by linarith [hl.1]
    linarith [mul_lt_mul_of_pos_left h hp]

/-- The original difference is zero on the upper arc and one on the lower arc.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_angleDifference {z : UnitAddCircle}
    (h₁ : z ≠ ((-1 / 2 : ℝ) : UnitAddCircle)) (h₂ : z ≠ ((0 : ℝ) : UnitAddCircle)) :
    circleCechAngle 0 z - circleCechAngle (-1 / 2) z =
      if circleCechAngle 0 z < 1 / 2 then 0 else 1 := by
  let t := circleCechAngle 0 z
  have ht : (t : UnitAddCircle) = z := circleCechAngle_lift 0 z
  change t - circleCechAngle (-1 / 2) z = if t < 1 / 2 then 0 else 1
  rcases (circleCech_overlap_iff z).mp ⟨h₁, h₂⟩ with hu | hl
  · change t ∈ Ioo 0 (1 / 2) at hu
    have ha : circleCechAngle (-1 / 2) z = t := by
      rw [← ht]
      exact circleCechAngle_eq_of_mem ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [if_pos hu.2, ha, sub_self]
  · change t ∈ Ioo (1 / 2) 1 at hl
    have hq : ((t - 1 : ℝ) : UnitAddCircle) = z := (circleCech_sub_one t).trans ht
    have ha : circleCechAngle (-1 / 2) z = t - 1 := by
      rw [← hq]
      exact circleCechAngle_eq_of_mem ⟨by linarith [hl.1], by linarith [hl.2]⟩
    rw [if_neg (not_lt_of_gt hl.1), ha]
    ring

/-- The integer overlap cochain after shifting the two angle lifts by `a` and `b`.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
def circleCechShiftedOverlap (a b : ℤ) : ℤ × ℤ := (b - a, 1 + b - a)

/-- The shifted cochain gives the actual difference of the shifted real lifts on both arcs.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_shiftedAngleDifference (a b : ℤ) {z : UnitAddCircle}
    (h₁ : z ≠ ((-1 / 2 : ℝ) : UnitAddCircle)) (h₂ : z ≠ ((0 : ℝ) : UnitAddCircle)) :
    (circleCechAngle 0 z + b) - (circleCechAngle (-1 / 2) z + a) =
      if circleCechAngle 0 z < 1 / 2 then (circleCechShiftedOverlap a b).1
        else (circleCechShiftedOverlap a b).2 := by
  have h := circleCech_angleDifference h₁ h₂
  by_cases hu : circleCechAngle 0 z < 1 / 2
  · rw [if_pos hu] at h ⊢
    simp only [circleCechShiftedOverlap, Int.cast_sub]
    linarith
  · rw [if_neg hu] at h ⊢
    simp only [circleCechShiftedOverlap, Int.cast_sub, Int.cast_add, Int.cast_one]
    linarith

private def pairDifference : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

/-- For the integer Čech complex the restrictions repeat the difference on both arcs.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
def circleCechCoboundary : ℤ × ℤ →+ ℤ × ℤ := (-pairDifference).prod (-pairDifference)

private theorem circleCechCoboundary_range : circleCechCoboundary.range = pairDifference.ker := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    change (-(a - b)) - (-(a - b)) = 0
    exact sub_self _
  · intro hx
    have heq : x.1 = x.2 := sub_eq_zero.mp hx
    refine ⟨(0, x.1), ?_⟩
    change (-(0 - x.1), -(0 - x.1)) = x
    simp only [zero_sub, neg_neg]
    exact Prod.ext rfl heq

/-- The integer Čech cokernel is identified with `ℤ` by first minus second.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
def circleCechCokernelIso : ((ℤ × ℤ) ⧸ circleCechCoboundary.range) ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq circleCechCoboundary_range).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse pairDifference (fun n => (n, 0)) (by
      intro n
      exact sub_zero n))

/-- The cokernel identification evaluates a representative by first minus second.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCechCokernelIso_mk (c : ℤ × ℤ) :
    circleCechCokernelIso (QuotientAddGroup.mk c) = c.1 - c.2 := rfl

/-- The change in overlap cochain is exactly the coboundary of the two integer shifts.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_shiftedOverlap_sub (a b : ℤ) :
    circleCechShiftedOverlap a b - (0, 1) = circleCechCoboundary (a, b) := by
  apply Prod.ext
  · change b - a - 0 = -(a - b)
    ring
  · change 1 + b - a - 1 = -(a - b)
    ring

/-- The shifted overlap cochain represents the original class in the Čech cokernel.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_shiftedClass (a b : ℤ) :
    (QuotientAddGroup.mk (circleCechShiftedOverlap a b) : (ℤ × ℤ) ⧸ circleCechCoboundary.range) =
      QuotientAddGroup.mk (0, 1) := by
  apply sub_eq_zero.mp
  rw [← QuotientAddGroup.mk_sub, circleCech_shiftedOverlap_sub, QuotientAddGroup.eq_zero_iff]
  exact ⟨(a, b), rfl⟩

/-- After any integer shifts the resulting cokernel coordinate remains `-1`.

Math Workspace anchor: h-6f2f64a7f8d21df7 -/
theorem circleCech_shiftedClass_coordinate (a b : ℤ) :
    circleCechCokernelIso (QuotientAddGroup.mk (circleCechShiftedOverlap a b)) = -1 := by
  rw [circleCech_shiftedClass, circleCechCokernelIso_mk]
  rfl

end

end MathLibrary.SheafTheory
