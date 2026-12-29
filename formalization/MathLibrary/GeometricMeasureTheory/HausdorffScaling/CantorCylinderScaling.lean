import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCriticalExponent
import MathLibrary.GeometricMeasureTheory.HausdorffScaling.CutoffLipschitz

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory MathLibrary.Analysis.Whitney
open scoped ENNReal NNReal MeasureTheory

local notation "pre" => OuterMeasure.mkMetric'.pre

private theorem lipschitz_with_real_affine (b : ℝ≥0) (a : ℝ) :
    LipschitzWith b (fun x : ℝ => a + (b : ℝ) * x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq,
    show (a + (b : ℝ) * x) - (a + (b : ℝ) * y) = (b : ℝ) * (x - y) by ring,
    abs_mul, abs_of_nonneg b.coe_nonneg]

/-- The closed-scale content transforms exactly under a positive affine
similarity, by applying the same cover bound to the map and its inverse.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem hausdorff_pre_real_affine_image_eq {b : ℝ≥0} (hb : 0 < b) (a : ℝ) (E : Set ℝ)
    {t : ℝ} (ht : 0 ≤ t) (δ : ℝ≥0∞) :
    pre (fun U : Set ℝ => ediam U ^ t) δ ((fun x : ℝ => a + (b : ℝ) * x) '' E) =
      (b : ℝ≥0∞)^t * pre (fun U : Set ℝ => ediam U ^ t) ((b : ℝ≥0∞)⁻¹ * δ) E := by
  let f (x : ℝ) := a + (b : ℝ) * x
  let g (x : ℝ) := (x - a) / (b : ℝ)
  have hB0 : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
  have hC0 : (b : ℝ≥0∞)^t ≠ 0 := by simp [hb.ne']
  have hCtop : (b : ℝ≥0∞)^t ≠ ∞ := by simp [ht]
  have hf : LipschitzWith b f := lipschitz_with_real_affine b a
  have hg : LipschitzWith b⁻¹ g := by
    have hG : g = (fun x : ℝ => -((b⁻¹ : ℝ≥0) : ℝ) * a + ((b⁻¹ : ℝ≥0) : ℝ) * x) := by
      funext x
      simp only [g, NNReal.coe_inv, div_eq_mul_inv]
      ring
    rw [hG]
    exact lipschitz_with_real_affine b⁻¹ _
  have hLeft : g '' (f '' E) = E := by
    rw [image_image]
    have hEq : (fun x => g (f x)) = id := by
      funext x
      dsimp only [g, f, id_eq]
      rw [show a + (b : ℝ) * x - a = (b : ℝ) * x by ring]
      field_simp [NNReal.coe_ne_zero.mpr hb.ne']
    rw [hEq, image_id]
  have hForward := hausdorff_pre_image_le_of_lipschitzOnWith hb (E := E) hf.lipschitzOnWith ht
    ((b : ℝ≥0∞)⁻¹ * δ)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 ENNReal.coe_ne_top, one_mul] at hForward
  refine le_antisymm hForward ?_
  have hBackward := hausdorff_pre_image_le_of_lipschitzOnWith (inv_pos.mpr hb)
    (s := t) (E := f '' E) hg.lipschitzOnWith ht δ
  rw [hLeft, ENNReal.coe_inv hb.ne', ENNReal.inv_rpow] at hBackward
  calc
    _ ≤ (b : ℝ≥0∞)^t * (((b : ℝ≥0∞)^t)⁻¹ *
          pre (fun U : Set ℝ => ediam U ^ t) δ (f '' E)) := by
      gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 hCtop, one_mul]

private theorem cantor_prefix_three_affine (p : List Bool) (x : ℝ) :
    cantorPrefixValue 3 p x = cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * x := by
  rw [cantor_prefix_three_eq_digit_sum p x, cantor_prefix_three_eq_digit_sum p 0]
  ring

/-- Appending a suffix gives the expected affine left endpoint and sends the
entire suffix interval into the resulting word interval.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem cantor_retained_interval_append_affine (p q : List Bool) :
    let a := cantorPrefixValue 3 p 0
    let b := (3⁻¹ : ℝ)^p.length
    cantorPrefixValue 3 (p ++ q) 0 = a + b * cantorPrefixValue 3 q 0 ∧
      cantorRetainedInterval (p ++ q) = (fun x : ℝ => a + b * x) '' cantorRetainedInterval q := by
  let F (x : ℝ) := cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * x
  have hComp (x : ℝ) :
      cantorPrefixValue 3 (p ++ q) x = cantorPrefixValue 3 p (cantorPrefixValue 3 q x) := by
    induction p with
    | nil => rfl
    | cons d p ih => simp only [List.cons_append, cantorPrefixValue, ih]
  have hFP (x : ℝ) : cantorPrefixValue 3 (p ++ q) x = F (cantorPrefixValue 3 q x) :=
    (hComp x).trans (cantor_prefix_three_affine p _)
  refine ⟨hFP 0, ?_⟩
  change cantorRetainedInterval (p ++ q) = F '' cantorRetainedInterval q
  simp only [cantorRetainedInterval, hFP]
  have hq : cantorPrefixValue 3 q 0 ≤ cantorPrefixValue 3 q 1 := by
    rw [cantor_prefix_three_affine q 1]
    have hb : 0 ≤ (3⁻¹ : ℝ)^q.length := by positivity
    linarith
  have hContinuous : Continuous F := by dsimp [F]; fun_prop
  refine (hContinuous.continuousOn.image_Icc_of_monotoneOn hq ?_).symm
  intro x _ y _ hxy
  dsimp only [F]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by positivity))

private theorem cantor_retained_interval_append_subset_prefix (p q : List Bool) :
    cantorRetainedInterval (p ++ q) ⊆ cantorRetainedInterval p := by
  have hNil :
      cantorRetainedInterval p =
        (fun x : ℝ => cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * x) '' Icc 0 1 := by
    simpa only [List.append_nil, cantorRetainedInterval, cantorPrefixValue] using
      (cantor_retained_interval_append_affine p []).2
  rw [(cantor_retained_interval_append_affine p q).2, hNil]
  apply image_mono
  intro x hx
  apply preCantorSet_subset_unitInterval (n := q.length)
  rw [preCantorSet_eq_word_intervals]
  exact ⟨q, rfl, hx⟩

/-- Among the intervals at level `p.length + n`, exactly those extending
`p` can intersect the word interval of `p`.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem preCantorSet_inter_retained_interval_eq_affine (p : List Bool) (n : ℕ) :
    preCantorSet (p.length + n) ∩ cantorRetainedInterval p =
      (fun x : ℝ => cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * x) '' preCantorSet n := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    rw [preCantorSet_eq_word_intervals] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    let u := w.take p.length
    let v := w.drop p.length
    have huw : u ++ v = w := List.take_append_drop _ _
    have hul : u.length = p.length := by
      dsimp only [u]
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have hv : v.length = n := by
      dsimp only [v]
      rw [List.length_drop, hw, Nat.add_sub_cancel_left]
    rw [← huw] at hxw
    have hu : x ∈ cantorRetainedInterval u := cantor_retained_interval_append_subset_prefix u v hxw
    have hup : u = p := by
      by_contra hne
      have hgap := cantor_retained_interval_separation hul hne hu hp
      rw [dist_self] at hgap
      exact (show 0 < (3⁻¹ : ℝ)^u.length by positivity).not_ge hgap
    rw [hup, (cantor_retained_interval_append_affine p v).2] at hxw
    obtain ⟨y, hyv, rfl⟩ := hxw
    refine mem_image_of_mem _ ?_
    rw [preCantorSet_eq_word_intervals]
    exact ⟨v, hv, hyv⟩
  · rintro ⟨y, hy, rfl⟩
    rw [preCantorSet_eq_word_intervals] at hy
    obtain ⟨v, hv, hyv⟩ := hy
    have h : cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * y ∈
        cantorRetainedInterval (p ++ v) := by
      rw [(cantor_retained_interval_append_affine p v).2]
      exact mem_image_of_mem _ hyv
    refine ⟨?_, cantor_retained_interval_append_subset_prefix p v h⟩
    rw [preCantorSet_eq_word_intervals]
    exact ⟨p ++ v, by rw [List.length_append, hv], h⟩

/-- The actual Cantor cylinder is the affine image with the left endpoint
and scale from the word formula.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem cantor_cylinder_eq_affine_image (p : List Bool) :
    cantorSet ∩ cantorRetainedInterval p =
      (fun x : ℝ => cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * x) '' cantorSet := by
  rw [← funext (cantor_prefix_three_affine p), cantor_prefix_image, inter_comm]

private theorem cantor_scale_rpow (p : List Bool) (t : ℝ) :
    ((↑((3⁻¹ : ℝ≥0)^p.length) : ℝ≥0∞)) ^ t =
      ENNReal.ofReal ((3 : ℝ)^(-(p.length : ℝ) * t)) := by
  have hcoe : (↑((3⁻¹ : ℝ≥0)^p.length) : ℝ≥0∞) = ENNReal.ofReal ((3⁻¹ : ℝ)^p.length) := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using
      (ENNReal.ofReal_coe_nnreal (p := (3⁻¹ : ℝ≥0)^p.length)).symm
  rw [hcoe, ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 1
  calc
    _ = (3⁻¹ : ℝ)^((p.length : ℝ) * t) := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ = _ := by
      rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3)]

/-- The exact fixed-scale Hausdorff identity for a Cantor cylinder.
The cutoff on the unscaled Cantor set is multiplied by three to the word length.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem cantor_cylinder_hausdorff_pre_eq (p : List Bool) {t : ℝ} (ht : 0 ≤ t) (δ : ℝ≥0∞) :
    pre (fun U : Set ℝ => ediam U ^ t) δ (cantorSet ∩ cantorRetainedInterval p) =
      ENNReal.ofReal ((3 : ℝ)^(-(p.length : ℝ) * t)) *
        pre (fun U : Set ℝ => ediam U ^ t) ((3 : ℝ≥0∞)^p.length * δ) cantorSet := by
  let a := cantorPrefixValue 3 p 0
  let b := (3⁻¹ : ℝ≥0)^p.length
  have hb : 0 < b := by dsimp [b]; positivity
  have hReal : (b : ℝ) = (3⁻¹ : ℝ)^p.length := by simp [b]
  have hRecenter : ((fun x : ℝ => a + (b : ℝ) * x) '' cantorSet) =
      cantorSet ∩ cantorRetainedInterval p := by
    rw [hReal]
    exact (cantor_cylinder_eq_affine_image p).symm
  have hRadius : (b : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)^p.length := by
    simp [b, inv_pow]
  simpa only [hRecenter, hRadius, show (b : ℝ≥0∞)^t = _ from cantor_scale_rpow p t] using
    hausdorff_pre_real_affine_image_eq hb a cantorSet ht δ

private theorem hausdorff_measure_real_eq_iSup_pre (t : ℝ) (s : Set ℝ) :
    μH[t] s = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), pre (fun U : Set ℝ => ediam U ^ t) δ s := by
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric,
    OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply]

/-- The Hausdorff measure of an actual cylinder is the measure of the
Cantor set multiplied by the exact power of its similarity ratio.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem cantor_cylinder_hausdorff_measure_eq (p : List Bool) {t : ℝ} (ht : 0 ≤ t) :
    μH[t] (cantorSet ∩ cantorRetainedInterval p) =
      ENNReal.ofReal ((3 : ℝ)^(-(p.length : ℝ) * t)) * μH[t] cantorSet := by
  simp only [hausdorff_measure_real_eq_iSup_pre, ENNReal.mul_iSup]
  let A : ℝ≥0∞ := 3^p.length
  have hA0 : A ≠ 0 := by dsimp [A]; positivity
  have hAtop : A ≠ ∞ := by simp [A]
  apply le_antisymm
  · refine iSup₂_le fun δ hδ => ?_
    rw [cantor_cylinder_hausdorff_pre_eq p ht]
    exact le_iSup₂_of_le (A * δ) (ENNReal.mul_pos hA0 hδ.ne') le_rfl
  · refine iSup₂_le fun δ hδ => ?_
    have hInv : 0 < A⁻¹ := ENNReal.inv_pos.2 hAtop
    refine le_iSup₂_of_le (A⁻¹ * δ) (ENNReal.mul_pos hInv.ne' hδ.ne') ?_
    rw [cantor_cylinder_hausdorff_pre_eq p ht,
      show (3 : ℝ≥0∞)^p.length * (A⁻¹ * δ) = δ by
        change A * (A⁻¹ * δ) = δ
        rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 hAtop, one_mul]]

/-- At the critical exponent the measure scales by the reciprocal power of two indexed by the word length.

Math Workspace anchor: h-9e179d6afee72afe
-/
theorem cantor_cylinder_hausdorff_measure_critical_eq (p : List Bool) :
    μH[cantorCriticalExponent] (cantorSet ∩ cantorRetainedInterval p) =
      ENNReal.ofReal ((2⁻¹ : ℝ)^p.length) * μH[cantorCriticalExponent] cantorSet := by
  rw [cantor_cylinder_hausdorff_measure_eq p cantor_critical_exponent_pos.le]
  rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_comm (p.length : ℝ) cantorCriticalExponent,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), three_rpow_cantor_critical_exponent,
    Real.rpow_natCast, inv_pow]

end MathLibrary.GeometricMeasureTheory
