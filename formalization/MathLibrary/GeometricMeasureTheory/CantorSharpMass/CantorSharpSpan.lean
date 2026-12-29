import MathLibrary.GeometricMeasureTheory.CantorMass.DyadicCantorProbability
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCriticalExponent
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal

private theorem exponent_le_one : cantorCriticalExponent ≤ 1 :=
  (div_le_one (Real.log_pos (by norm_num))).2 (Real.log_le_log (by norm_num) (by norm_num))

private noncomputable def branchOffset (d : Bool) : ℝ := cond d 2 0

private noncomputable def clipLower (a : ℝ) (d : Bool) : ℝ := max a (branchOffset d / 3)

private noncomputable def clipUpper (b : ℝ) (d : Bool) : ℝ := min b ((branchOffset d + 1) / 3)

private noncomputable def clipWidth (a b : ℝ) (d : Bool) : ℝ :=
  max 0 (clipUpper b d - clipLower a d)

private theorem clipWidth_le_width {a b : ℝ} (hab : a ≤ b) (d : Bool) :
    clipWidth a b d ≤ b - a :=
  max_le (sub_nonneg.2 hab) (sub_le_sub (min_le_left ..) (le_max_left ..))

private theorem clipWidth_le_third (a b : ℝ) (d : Bool) : clipWidth a b d ≤ 1 / 3 := by
  refine max_le (by norm_num) ?_
  calc
    clipUpper b d - clipLower a d ≤ (branchOffset d + 1) / 3 - branchOffset d / 3 :=
      sub_le_sub (min_le_right ..) (le_max_right ..)
    _ = 1 / 3 := by ring

private theorem clipWidth_eq_of_ne_zero {a b : ℝ} {d : Bool} (h : clipWidth a b d ≠ 0) :
    clipWidth a b d = clipUpper b d - clipLower a d := by
  refine max_eq_right (le_of_not_gt fun hlt => h (max_eq_left hlt.le))

private theorem two_branch_powers_le_width {a b : ℝ} (hab : a ≤ b) :
    (clipWidth a b false) ^ cantorCriticalExponent + (clipWidth a b true) ^ cantorCriticalExponent ≤
      (b - a) ^ cantorCriticalExponent := by
  let L := clipWidth a b false
  let R := clipWidth a b true
  change L ^ cantorCriticalExponent + R ^ cantorCriticalExponent ≤ (b - a) ^ cantorCriticalExponent
  have hL0 : 0 ≤ L := le_max_left ..
  have hR0 : 0 ≤ R := le_max_left ..
  by_cases hL : L = 0
  · rw [hL, Real.zero_rpow cantor_critical_exponent_pos.ne', zero_add]
    exact Real.rpow_le_rpow hR0 (clipWidth_le_width hab true) cantor_critical_exponent_pos.le
  by_cases hR : R = 0
  · rw [hR, Real.zero_rpow cantor_critical_exponent_pos.ne', add_zero]
    exact Real.rpow_le_rpow hL0 (clipWidth_le_width hab false) cantor_critical_exponent_pos.le
  have hClipSum : L + R ≤ 2 / 3 := by
    linarith only [clipWidth_le_third a b false, clipWidth_le_third a b true]
  have hGap : L + R + 1 / 3 ≤ b - a := by
    change clipWidth a b false + clipWidth a b true + 1 / 3 ≤ b - a
    rw [clipWidth_eq_of_ne_zero hL, clipWidth_eq_of_ne_zero hR]
    simp only [clipLower, clipUpper, branchOffset, Bool.cond_false, Bool.cond_true,
      zero_div, zero_add, show ((2 : ℝ) + 1) / 3 = 1 by norm_num]
    linarith only [le_max_left a (0 : ℝ), min_le_right b (1 / 3 : ℝ),
      le_max_right a (2 / 3 : ℝ), min_le_left b (1 : ℝ)]
  have hMid := (Real.concaveOn_rpow cantor_critical_exponent_pos.le exponent_le_one).2 hL0 hR0
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hJensen : (L ^ cantorCriticalExponent + R ^ cantorCriticalExponent) / 2 ≤
      ((L + R) / 2) ^ cantorCriticalExponent := by
    simp only [smul_eq_mul] at hMid
    rw [show (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * R = (L + R) / 2 by ring] at hMid
    linarith only [hMid]
  calc
    L ^ cantorCriticalExponent + R ^ cantorCriticalExponent ≤ 2 * (((L + R) / 2) ^ cantorCriticalExponent) := by
      linarith only [hJensen]
    _ = (3 * ((L + R) / 2)) ^ cantorCriticalExponent := by
      rw [Real.mul_rpow (by norm_num) (by positivity), three_rpow_cantor_critical_exponent]
    _ ≤ (b - a) ^ cantorCriticalExponent :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hClipSum, hGap]) cantor_critical_exponent_pos.le

private def branchWords (words : Finset (List Bool)) (d : Bool) : Finset (List Bool) :=
  words.filter fun w => w.head? = some d

private def branchTails (words : Finset (List Bool)) (d : Bool) : Finset (List Bool) :=
  (branchWords words d).image List.tail

private theorem mem_branchWords_eq_cons_tail {words : Finset (List Bool)} {d : Bool}
    {w : List Bool} (hw : w ∈ branchWords words d) : w = d :: w.tail := by
  have h := (Finset.mem_filter.1 hw).2
  cases w with
  | nil => simp at h
  | cons e p =>
    have he : e = d := by simpa using h
    subst e
    rfl

private theorem cons_mem_of_tail {words : Finset (List Bool)} {d : Bool} {p : List Bool}
    (hp : p ∈ branchTails words d) : d :: p ∈ words := by
  obtain ⟨w, hw, hwp⟩ := Finset.mem_image.1 hp
  have h := (mem_branchWords_eq_cons_tail hw).trans (congrArg (List.cons d) hwp)
  rw [← h]
  exact (Finset.mem_filter.1 hw).1

private theorem card_branchTails {words : Finset (List Bool)} {n : ℕ}
    (hLevel : ∀ w ∈ words, w.length = n + 1) :
    words.card = (branchTails words false).card + (branchTails words true).card := by
  have hInj (d : Bool) : Set.InjOn (@List.tail Bool) (↑(branchWords words d) : Set (List Bool)) := by
    intro p hp q hq heq
    exact (mem_branchWords_eq_cons_tail hp).trans
      ((congrArg (List.cons d) heq).trans (mem_branchWords_eq_cons_tail hq).symm)
  have hUnion : branchWords words false ∪ branchWords words true = words := by
    ext w
    simp only [Finset.mem_union, branchWords, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      cases w with
      | nil => simpa using hLevel [] hw
      | cons e p => cases e <;> simp [hw]
  have hDisjoint : Disjoint (branchWords words false) (branchWords words true) := by
    refine Finset.disjoint_left.2 fun w hl hr => ?_
    have e := (Finset.mem_filter.1 hl).2.symm.trans (Finset.mem_filter.1 hr).2
    simp at e
  simp only [branchTails, Finset.card_image_of_injOn (hInj false), Finset.card_image_of_injOn (hInj true)]
  rw [← Finset.card_union_of_disjoint hDisjoint, hUnion]

private theorem cantorRetainedInterval_subset_unit (p : List Bool) :
    cantorRetainedInterval p ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  apply preCantorSet_subset_unitInterval (n := p.length)
  rw [preCantorSet_eq_word_intervals]
  exact ⟨p, rfl, hx⟩

private theorem mem_retainedInterval_cons_affine (d : Bool) {p : List Bool} {x : ℝ}
    (hx : x ∈ cantorRetainedInterval p) :
    (branchOffset d + x) / 3 ∈ cantorRetainedInterval (d :: p) := by
  have hb : (3 : ℝ) > 0 := by norm_num
  simp only [cantorRetainedInterval, cantorPrefixValue, branchOffset, mem_Icc,
    show (3 : ℝ) - 1 = 2 by norm_num]
  exact ⟨(div_le_div_iff_of_pos_right hb).2 (by linarith only [hx.1]),
    (div_le_div_iff_of_pos_right hb).2 (by linarith only [hx.2])⟩

private theorem retainedInterval_tail_subset_pullback_clip {a b : ℝ} {words : Finset (List Bool)}
    {d : Bool} {p : List Bool} (hp : p ∈ branchTails words d)
    (hInside : ∀ w ∈ words, cantorRetainedInterval w ⊆ Icc a b) :
    cantorRetainedInterval p ⊆ Icc (3 * clipLower a d - branchOffset d)
      (3 * clipUpper b d - branchOffset d) := by
  intro x hx
  have hxClipped := hInside (d :: p) (cons_mem_of_tail hp) (mem_retainedInterval_cons_affine d hx)
  have hxUnit := cantorRetainedInterval_subset_unit p hx
  have hLeft : clipLower a d ≤ (branchOffset d + x) / 3 :=
    max_le hxClipped.1 (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3) |>.2
      (by linarith only [hxUnit.1]))
  have hRight : (branchOffset d + x) / 3 ≤ clipUpper b d :=
    le_min hxClipped.2 (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3) |>.2
      (by linarith only [hxUnit.2]))
  exact ⟨by linarith only [hLeft], by linarith only [hRight]⟩

/-- The sum of the individual masses of any chosen level words is bounded
by the critical power of the width of every closed interval containing them.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem cantor_retained_words_card_le_span (n : ℕ) (words : Finset (List Bool)) {a b : ℝ} (hab : a ≤ b)
    (hLevel : ∀ w ∈ words, w.length = n)
    (hInside : ∀ w ∈ words, cantorRetainedInterval w ⊆ Icc a b) :
    (words.card : ℝ) * (1 / 2 : ℝ)^n ≤ (b - a) ^ cantorCriticalExponent := by
  induction n generalizing words a b with
  | zero =>
    by_cases hNonempty : words.Nonempty
    · obtain ⟨p, hp⟩ := hNonempty
      have hp0 := List.length_eq_zero_iff.1 (hLevel p hp)
      subst p
      have hIncludes := hInside [] hp
      have h0 : (0 : ℝ) ∈ Icc a b := hIncludes (by norm_num [cantorRetainedInterval, cantorPrefixValue])
      have h1 : (1 : ℝ) ∈ Icc a b := hIncludes (by norm_num [cantorRetainedInterval, cantorPrefixValue])
      have hSubset : words ⊆ ({[]} : Finset (List Bool)) :=
        fun w hw => Finset.mem_singleton.2 (List.length_eq_zero_iff.1 (hLevel w hw))
      have hCard : (words.card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hSubset).trans_eq (Finset.card_singleton [])
      calc
        _ ≤ 1 := by simpa only [pow_zero, mul_one] using hCard
        _ = (1 : ℝ) ^ cantorCriticalExponent := (Real.one_rpow _).symm
        _ ≤ _ := Real.rpow_le_rpow zero_le_one (by linarith only [h0.1, h1.2]) cantor_critical_exponent_pos.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
      simpa using (Real.rpow_nonneg (sub_nonneg.2 hab) cantorCriticalExponent)
  | succ n ih =>
    have hPart (d : Bool) :
        ((branchTails words d).card : ℝ) * (1 / 2 : ℝ)^(n + 1) ≤
          (clipWidth a b d) ^ cantorCriticalExponent := by
      by_cases hNonempty : (branchTails words d).Nonempty
      · obtain ⟨p, hp⟩ := hNonempty
        have hpMem := retainedInterval_tail_subset_pullback_clip hp hInside
          (cantor_cylinder_endpoints_mem p).1.2
        have hOrder := hpMem.1.trans hpMem.2
        have hWidth : (3 * clipUpper b d - branchOffset d) -
            (3 * clipLower a d - branchOffset d) = 3 * clipWidth a b d := by
          rw [clipWidth, max_eq_right (by linarith only [hOrder])]
          ring
        have hExpanded := ih (branchTails words d) hOrder
          (fun q hq => Nat.succ.inj (hLevel (d :: q) (cons_mem_of_tail hq)))
          (fun _ hq => retainedInterval_tail_subset_pullback_clip hq hInside)
        have hPower : (3 * clipWidth a b d) ^ cantorCriticalExponent =
            2 * (clipWidth a b d) ^ cantorCriticalExponent := by
          have hNonneg : 0 ≤ clipWidth a b d := le_max_left _ _
          rw [Real.mul_rpow (x := (3 : ℝ)) (y := clipWidth a b d)
            (z := cantorCriticalExponent) (by norm_num) hNonneg, three_rpow_cantor_critical_exponent]
        rw [hWidth, hPower] at hExpanded
        calc
          _ = (1 / 2 : ℝ) * (((branchTails words d).card : ℝ) * (1 / 2 : ℝ)^n) := by
            rw [pow_succ]; ring
          _ ≤ (1 / 2 : ℝ) * (2 * (clipWidth a b d) ^ cantorCriticalExponent) :=
            mul_le_mul_of_nonneg_left hExpanded (by norm_num)
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
        simpa using (Real.rpow_nonneg (le_max_left 0 (clipUpper b d - clipLower a d)) cantorCriticalExponent)
    have hCard : (words.card : ℝ) =
        ((branchTails words false).card : ℝ) + ((branchTails words true).card : ℝ) := by
      exact_mod_cast card_branchTails hLevel
    calc
      _ = ((branchTails words false).card : ℝ) * (1 / 2 : ℝ)^(n + 1) +
          ((branchTails words true).card : ℝ) * (1 / 2 : ℝ)^(n + 1) := by rw [hCard, add_mul]
      _ ≤ _ := (add_le_add (hPart false) (hPart true)).trans (two_branch_powers_le_width hab)

/-- Distinct retained intervals of the same level are disjoint, so their
union has exactly the number of intervals times the common cylinder mass.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem dyadicCantorProbability_biUnion_retained {n : ℕ} (words : Finset (List Bool))
    (hLevel : ∀ w ∈ words, w.length = n) :
    dyadicCantorProbability (⋃ w ∈ words, cantorRetainedInterval w) =
      (words.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)^n := by
  have hDisjoint : (↑words : Set (List Bool)).PairwiseDisjoint cantorRetainedInterval := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have h := cantor_retained_interval_separation ((hLevel p hp).trans (hLevel q hq).symm) hpq hx hy
    rw [dist_self] at h
    exact not_le_of_gt (by positivity) h
  rw [measure_biUnion_finset hDisjoint (fun _ _ => measurableSet_Icc)]
  calc
    _ = ∑ _w ∈ words, (1 / 2 : ℝ≥0∞)^n := Finset.sum_congr rfl fun w hw => by
      rw [dyadicCantorProbability_retainedInterval, hLevel w hw]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The actual mass of any finite level family is bounded by the critical
power of the length of a containing interval.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem dyadicCantorProbability_biUnion_retained_le_span {n : ℕ} (words : Finset (List Bool))
    {a b : ℝ} (hab : a ≤ b) (hLevel : ∀ w ∈ words, w.length = n)
    (hInside : ∀ w ∈ words, cantorRetainedInterval w ⊆ Icc a b) :
    dyadicCantorProbability (⋃ w ∈ words, cantorRetainedInterval w) ≤
      ENNReal.ofReal ((b - a) ^ cantorCriticalExponent) := by
  rw [dyadicCantorProbability_biUnion_retained words hLevel]
  have hHalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num [one_div]
  have hCost : ENNReal.ofReal ((words.card : ℝ) * (1 / 2 : ℝ)^n) =
      (words.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)^n := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), hHalf]
  rw [← hCost]
  exact ENNReal.ofReal_le_ofReal (cantor_retained_words_card_le_span n words hab hLevel hInside)

/-- The shortest closed containing interval gives the span bound for the
actual mass of a selected nonempty family of retained intervals.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem dyadicCantorProbability_biUnion_retained_le_hull {n : ℕ} (words : Finset (List Bool))
    (hWords : words.Nonempty) (hLevel : ∀ w ∈ words, w.length = n) :
    let covered := ⋃ w ∈ words, cantorRetainedInterval w
    dyadicCantorProbability covered ≤
      ENNReal.ofReal ((sSup covered - sInf covered) ^ cantorCriticalExponent) := by
  let covered := ⋃ w ∈ words, cantorRetainedInterval w
  change dyadicCantorProbability covered ≤
    ENNReal.ofReal ((sSup covered - sInf covered) ^ cantorCriticalExponent)
  have hSub : covered ⊆ Icc (0 : ℝ) 1 :=
    iUnion_subset fun w => iUnion_subset fun _ => cantorRetainedInterval_subset_unit w
  have hBelow : BddBelow covered := ⟨0, fun _ hx => (hSub hx).1⟩
  have hAbove : BddAbove covered := ⟨1, fun _ hx => (hSub hx).2⟩
  obtain ⟨p, hp⟩ := hWords
  have hx : cantorPrefixValue 3 p 0 ∈ covered :=
    mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, (cantor_cylinder_endpoints_mem p).1.2⟩⟩
  have hOrder : sInf covered ≤ sSup covered := (csInf_le hBelow hx).trans (le_csSup hAbove hx)
  exact dyadicCantorProbability_biUnion_retained_le_span words hOrder hLevel fun w hw x hxw =>
    subset_Icc_csInf_csSup hBelow hAbove (mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hw, hxw⟩⟩)

end MathLibrary.GeometricMeasureTheory
