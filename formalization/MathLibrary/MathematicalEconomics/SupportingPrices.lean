import MathLibrary.MathematicalEconomics.QuantityAggregates
import Mathlib.Analysis.Convex.Deriv
open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

def right_qty_domain (X q : ℝ) : Set ℝ := Icc 0 X ∩ Ioi q
def left_qty_domain (X q : ℝ) : Set ℝ := Icc 0 X ∩ Iio q

theorem quantity_secant_bound (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) {z : ℝ} (hz : z∈Icc 0 X) (hne : z≠q) :
    0≤slope f q z ∧ slope f q z≤(K:ℝ) := by
  refine ⟨hm.slope_nonneg hq hz,?_⟩
  have H := hL.dist_le_mul z hz q hq
  rw [Real.dist_eq,Real.dist_eq] at H
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with h|h
  · have hf := hm hz hq h.le
    rw [abs_of_nonpos (sub_nonpos.mpr hf),abs_of_neg (sub_neg.mpr h)] at H
    exact (div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)
  · have hf := hm hq hz h.le
    rw [abs_of_nonneg (sub_nonneg.mpr hf),abs_of_pos (sub_pos.mpr h)] at H
    exact (div_le_iff₀ (sub_pos.mpr h)).mpr H

theorem right_qty_nonempty {q X : ℝ} (hq : q∈Icc 0 X) (h : q<X) :
    (right_qty_domain X q).Nonempty := ⟨X,⟨hq.1.trans h.le,le_rfl⟩,h⟩

theorem left_qty_nonempty {q X : ℝ} (hq : q∈Icc 0 X) (h : 0<q) :
    (left_qty_domain X q).Nonempty := ⟨0,⟨le_rfl,hq.1.trans hq.2⟩,h⟩

theorem right_qty_secant_bdd (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) :
    BddBelow (slope f q '' right_qty_domain X q) ∧
    BddAbove (slope f q '' right_qty_domain X q) := by
  constructor
  · refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (quantity_secant_bound f X q K hL hm hq hz.1 hz.2.ne').1
  · refine ⟨(K:ℝ),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (quantity_secant_bound f X q K hL hm hq hz.1 hz.2.ne').2

theorem left_qty_secant_bdd (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) :
    BddBelow (slope f q '' left_qty_domain X q) ∧
    BddAbove (slope f q '' left_qty_domain X q) := by
  constructor
  · refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (quantity_secant_bound f X q K hL hm hq hz.1 hz.2.ne).1
  · refine ⟨(K:ℝ),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (quantity_secant_bound f X q K hL hm hq hz.1 hz.2.ne).2

noncomputable def concave_right_slope (f : ℝ→ℝ) (X q : ℝ) : ℝ :=
  sSup (slope f q '' right_qty_domain X q)
noncomputable def concave_left_slope (f : ℝ→ℝ) (X q : ℝ) : ℝ :=
  sInf (slope f q '' left_qty_domain X q)
noncomputable def convex_right_slope (f : ℝ→ℝ) (X q : ℝ) : ℝ :=
  sInf (slope f q '' right_qty_domain X q)
noncomputable def convex_left_slope (f : ℝ→ℝ) (X q : ℝ) : ℝ :=
  sSup (slope f q '' left_qty_domain X q)

theorem convex_right_actual (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hc : ConvexOn ℝ (Icc 0 X) f) (hq : q∈Icc 0 X) (h : q<X) :
    HasDerivWithinAt f (convex_right_slope f X q) (Ioi q) q := by
  have hsub : Ioo q X ⊆ right_qty_domain X q :=
    fun z hz=>⟨⟨hq.1.trans hz.1.le,hz.2.le⟩,hz.1⟩
  have hmono : MonotoneOn (slope f q) (right_qty_domain X q) := hc.monotoneOn_slope_gt hq
  have hbdd := (right_qty_secant_bdd f X q K hL hm hq).1
  have H := (hmono.mono hsub).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr h) (hbdd.mono (image_mono hsub))
  have he : sInf (slope f q '' Ioo q X)=convex_right_slope f X q := by
    unfold convex_right_slope
    apply hmono.csInf_eq_of_subset_of_forall_exists_le hbdd hsub
    rintro z hz
    obtain ⟨a,ha,ha'⟩ := exists_between (lt_min h hz.2)
    exact ⟨a,⟨ha,ha'.trans_le (min_le_left _ _)⟩,ha'.le.trans (min_le_right _ _)⟩
  rw [he] at H
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [mem_Ioi,lt_self_iff_false,not_false_eq_true,diff_singleton_eq_self] using H

theorem convex_left_actual (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hc : ConvexOn ℝ (Icc 0 X) f) (hq : q∈Icc 0 X) (h : 0<q) :
    HasDerivWithinAt f (convex_left_slope f X q) (Iio q) q := by
  have hsub : Ioo 0 q ⊆ left_qty_domain X q :=
    fun z hz=>⟨⟨hz.1.le,hz.2.le.trans hq.2⟩,hz.2⟩
  have hmono : MonotoneOn (slope f q) (left_qty_domain X q) := hc.monotoneOn_slope_lt hq
  have hbdd := (left_qty_secant_bdd f X q K hL hm hq).2
  have H := (hmono.mono hsub).tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr h) (hbdd.mono (image_mono hsub))
  have he : sSup (slope f q '' Ioo 0 q)=convex_left_slope f X q := by
    unfold convex_left_slope
    apply hmono.csSup_eq_of_subset_of_forall_exists_le hbdd hsub
    rintro z hz
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt h hz.2)
    exact ⟨a,⟨(le_max_left _ _).trans_lt ha,ha'⟩,(le_max_right _ _).trans ha.le⟩
  rw [he] at H
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [mem_Iio,lt_self_iff_false,not_false_eq_true,diff_singleton_eq_self] using H

theorem concave_right_actual (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hc : ConcaveOn ℝ (Icc 0 X) f) (hq : q∈Icc 0 X) (h : q<X) :
    HasDerivWithinAt f (concave_right_slope f X q) (Ioi q) q := by
  have hsub : Ioo q X ⊆ right_qty_domain X q :=
    fun z hz=>⟨⟨hq.1.trans hz.1.le,hz.2.le⟩,hz.1⟩
  have hmono : AntitoneOn (slope f q) (right_qty_domain X q) := hc.antitoneOn_slope_gt hq
  have hbdd := (right_qty_secant_bdd f X q K hL hm hq).2
  have H := (hmono.mono hsub).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr h) (hbdd.mono (image_mono hsub))
  have he : sSup (slope f q '' Ioo q X)=concave_right_slope f X q := by
    unfold concave_right_slope
    apply le_antisymm
    · apply csSup_le ((nonempty_Ioo.mpr h).image _)
      rintro _ ⟨z,hz,rfl⟩
      exact le_csSup hbdd (mem_image_of_mem _ (hsub hz))
    · apply csSup_le ((right_qty_nonempty hq h).image _)
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨a,ha,ha'⟩ := exists_between (lt_min h hz.2)
      have ha'' : a∈Ioo q X := ⟨ha,ha'.trans_le (min_le_left _ _)⟩
      exact (hmono (hsub ha'') hz (ha'.le.trans (min_le_right _ _))).trans
        (le_csSup (hbdd.mono (image_mono hsub)) (mem_image_of_mem _ ha''))
  rw [he] at H
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [mem_Ioi,lt_self_iff_false,not_false_eq_true,diff_singleton_eq_self] using H

theorem concave_left_actual (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hc : ConcaveOn ℝ (Icc 0 X) f) (hq : q∈Icc 0 X) (h : 0<q) :
    HasDerivWithinAt f (concave_left_slope f X q) (Iio q) q := by
  have hsub : Ioo 0 q ⊆ left_qty_domain X q :=
    fun z hz=>⟨⟨hz.1.le,hz.2.le.trans hq.2⟩,hz.2⟩
  have hmono : AntitoneOn (slope f q) (left_qty_domain X q) := hc.antitoneOn_slope_lt hq
  have hbdd := (left_qty_secant_bdd f X q K hL hm hq).1
  have H := (hmono.mono hsub).tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr h) (hbdd.mono (image_mono hsub))
  have he : sInf (slope f q '' Ioo 0 q)=concave_left_slope f X q := by
    unfold concave_left_slope
    apply le_antisymm
    · apply le_csInf ((left_qty_nonempty hq h).image _)
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨a,ha,ha'⟩ := exists_between (max_lt h hz.2)
      have ha'' : a∈Ioo 0 q := ⟨(le_max_left _ _).trans_lt ha,ha'⟩
      exact (csInf_le (hbdd.mono (image_mono hsub)) (mem_image_of_mem _ ha'')).trans
        (hmono hz (hsub ha'') ((le_max_right _ _).trans ha.le))
    · apply le_csInf ((nonempty_Ioo.mpr h).image _)
      rintro _ ⟨z,hz,rfl⟩
      exact csInf_le hbdd (mem_image_of_mem _ (hsub hz))
  rw [he] at H
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [mem_Iio,lt_self_iff_false,not_false_eq_true,diff_singleton_eq_self] using H


def benefit_support (B : ℝ→ℝ) (X q p : ℝ) : Prop :=
  ∀ z∈Icc 0 X,B z≤B q+p*(z-q)
def cost_support (C : ℝ→ℝ) (Y q p : ℝ) : Prop :=
  ∀ z∈Icc 0 Y,C q+p*(z-q)≤C z

theorem concave_support_iff (f : ℝ→ℝ) (X q p : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) :
    benefit_support f X q p ↔
      (q<X → concave_right_slope f X q≤p) ∧ (0<q → p≤concave_left_slope f X q) := by
  obtain ⟨_hl,hu⟩ := right_qty_secant_bdd f X q K hL hm hq
  obtain ⟨hl',_hu'⟩ := left_qty_secant_bdd f X q K hL hm hq
  constructor
  · intro hs
    constructor
    · intro H
      apply csSup_le ((right_qty_nonempty hq H).image _)
      rintro _ ⟨z,hz,rfl⟩
      rw [slope_def_field]
      exact (div_le_iff₀ (sub_pos.mpr hz.2)).mpr (by linarith [hs z hz.1])
    · intro H
      apply le_csInf ((left_qty_nonempty hq H).image _)
      rintro _ ⟨z,hz,rfl⟩
      rw [slope_def_field]
      exact (le_div_iff_of_neg (sub_neg.mpr hz.2)).mpr (by linarith [hs z hz.1])
  · rintro ⟨hr,hlft⟩ z hz
    rcases lt_trichotomy z q with h|rfl|h
    · have H : p≤slope f q z := (hlft (hz.1.trans_lt h)).trans
        (csInf_le hl' (mem_image_of_mem _ (show z∈left_qty_domain X q from ⟨hz,h⟩)))
      rw [slope_def_field] at H
      have E := (le_div_iff_of_neg (sub_neg.mpr h)).mp H
      linarith
    · simp
    · have H : slope f q z≤p := (le_csSup hu
        (mem_image_of_mem _ (show z∈right_qty_domain X q from ⟨hz,h⟩))).trans (hr (h.trans_le hz.2))
      rw [slope_def_field] at H
      have E := (div_le_iff₀ (sub_pos.mpr h)).mp H
      linarith

theorem convex_support_iff (f : ℝ→ℝ) (X q p : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) :
    cost_support f X q p ↔
      (0<q → convex_left_slope f X q≤p) ∧ (q<X → p≤convex_right_slope f X q) := by
  obtain ⟨hl,_hu⟩ := right_qty_secant_bdd f X q K hL hm hq
  obtain ⟨_hl',hu'⟩ := left_qty_secant_bdd f X q K hL hm hq
  constructor
  · intro hs
    constructor
    · intro H
      apply csSup_le ((left_qty_nonempty hq H).image _)
      rintro _ ⟨z,hz,rfl⟩
      rw [slope_def_field]
      exact (div_le_iff_of_neg (sub_neg.mpr hz.2)).mpr (by linarith [hs z hz.1])
    · intro H
      apply le_csInf ((right_qty_nonempty hq H).image _)
      rintro _ ⟨z,hz,rfl⟩
      rw [slope_def_field]
      exact (le_div_iff₀ (sub_pos.mpr hz.2)).mpr (by linarith [hs z hz.1])
  · rintro ⟨hlft,hr⟩ z hz
    rcases lt_trichotomy z q with h|rfl|h
    · have H : slope f q z≤p := (le_csSup hu'
        (mem_image_of_mem _ (show z∈left_qty_domain X q from ⟨hz,h⟩))).trans (hlft (hz.1.trans_lt h))
      rw [slope_def_field] at H
      have E := (div_le_iff_of_neg (sub_neg.mpr h)).mp H
      linarith
    · simp
    · have H : p≤slope f q z := (hr (h.trans_le hz.2)).trans
        (csInf_le hl (mem_image_of_mem _ (show z∈right_qty_domain X q from ⟨hz,h⟩)))
      rw [slope_def_field] at H
      have E := (le_div_iff₀ (sub_pos.mpr h)).mp H
      linarith

theorem convex_side_order (f : ℝ→ℝ) (X q : ℝ) 
    (hc : ConvexOn ℝ (Icc 0 X) f) (hq : q∈Icc 0 X) (hl : 0<q) (hr:q<X) :
    convex_left_slope f X q≤convex_right_slope f X q := by
  apply le_csInf ((right_qty_nonempty hq hr).image _)
  rintro _ ⟨z,hz,rfl⟩
  apply csSup_le ((left_qty_nonempty hq hl).image _)
  rintro _ ⟨w,hw,rfl⟩
  exact hc.slope_mono hq ⟨hw.1,hw.2.ne⟩ ⟨hz.1,hz.2.ne'⟩ (hw.2.trans hz.2).le

theorem concave_side_order (f : ℝ→ℝ) (X q : ℝ) 
    (hc : ConcaveOn ℝ (Icc 0 X) f) (hq : q∈Icc 0 X) (hl : 0<q) (hr:q<X) :
    concave_right_slope f X q≤concave_left_slope f X q := by
  apply le_csInf ((left_qty_nonempty hq hl).image _)
  rintro _ ⟨w,hw,rfl⟩
  apply csSup_le ((right_qty_nonempty hq hr).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact hc.slope_anti hq ⟨hw.1,hw.2.ne⟩ ⟨hz.1,hz.2.ne'⟩ (hw.2.trans hz.2).le


theorem surplus_left_cross (B C : ℝ→ℝ) (X Y q : ℝ) (KB KC : NNReal)
    (hB : ConcaveOn ℝ (Icc 0 X) B) (hC : ConvexOn ℝ (Icc 0 Y) C)
    (hLB : LipschitzOnWith KB B (Icc 0 X)) (hLC : LipschitzOnWith KC C (Icc 0 Y))
    (hmB : MonotoneOn B (Icc 0 X)) (hmC : MonotoneOn C (Icc 0 Y))
    (hq : q∈Icc 0 (min X Y)) (hmax : IsMaxOn (fun t=>B t-C t) (Icc 0 (min X Y)) q)
    (hl : 0<q) : convex_left_slope C Y q≤concave_left_slope B X q := by
  have hqB : q∈Icc 0 X := ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  have hqC : q∈Icc 0 Y := ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  have hdB := (hasDerivWithinAt_iff_tendsto_slope' (show q∉Iio q by simp)).mp
    (concave_left_actual B X q KB hLB hmB hB hqB hl)
  have hdC := (hasDerivWithinAt_iff_tendsto_slope' (show q∉Iio q by simp)).mp
    (convex_left_actual C Y q KC hLC hmC hC hqC hl)
  apply le_of_tendsto_of_tendsto hdC hdB
  filter_upwards [Ioo_mem_nhdsLT hl] with z hz
  have h := hmax (show z∈Icc 0 (min X Y) from ⟨hz.1.le,hz.2.le.trans hq.2⟩)
  change B z-C z≤B q-C q at h
  rw [slope_def_field,slope_def_field]
  exact (div_le_div_right_of_neg (sub_neg.mpr hz.2)).mpr (by linarith)

theorem surplus_right_cross (B C : ℝ→ℝ) (X Y q : ℝ) (KB KC : NNReal)
    (hB : ConcaveOn ℝ (Icc 0 X) B) (hC : ConvexOn ℝ (Icc 0 Y) C)
    (hLB : LipschitzOnWith KB B (Icc 0 X)) (hLC : LipschitzOnWith KC C (Icc 0 Y))
    (hmB : MonotoneOn B (Icc 0 X)) (hmC : MonotoneOn C (Icc 0 Y))
    (hq : q∈Icc 0 (min X Y)) (hmax : IsMaxOn (fun t=>B t-C t) (Icc 0 (min X Y)) q)
    (hr : q<min X Y) : concave_right_slope B X q≤convex_right_slope C Y q := by
  have hqB : q∈Icc 0 X := ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  have hqC : q∈Icc 0 Y := ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  have hdB := (hasDerivWithinAt_iff_tendsto_slope' (show q∉Ioi q by simp)).mp
    (concave_right_actual B X q KB hLB hmB hB hqB (hr.trans_le (min_le_left _ _)))
  have hdC := (hasDerivWithinAt_iff_tendsto_slope' (show q∉Ioi q by simp)).mp
    (convex_right_actual C Y q KC hLC hmC hC hqC (hr.trans_le (min_le_right _ _)))
  apply le_of_tendsto_of_tendsto hdB hdC
  filter_upwards [Ioo_mem_nhdsGT hr] with z hz
  have h := hmax (show z∈Icc 0 (min X Y) from ⟨hq.1.trans hz.1.le,hz.2.le⟩)
  change B z-C z≤B q-C q at h
  rw [slope_def_field,slope_def_field]
  exact (div_le_div_iff_of_pos_right (sub_pos.mpr hz.1)).mpr (by linarith)

theorem concave_left_nonneg (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) (h:0<q) : 0≤concave_left_slope f X q := by
  apply le_csInf ((left_qty_nonempty hq h).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact (quantity_secant_bound f X q K hL hm hq hz.1 hz.2.ne).1

theorem convex_right_nonneg (f : ℝ→ℝ) (X q : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K f (Icc 0 X)) (hm : MonotoneOn f (Icc 0 X))
    (hq : q∈Icc 0 X) (h:q<X) : 0≤convex_right_slope f X q := by
  apply le_csInf ((right_qty_nonempty hq h).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact (quantity_secant_bound f X q K hL hm hq hz.1 hz.2.ne').1

theorem real_surplus_support_exists (B C : ℝ→ℝ) (X Y q : ℝ) (KB KC : NNReal)
    (hB : ConcaveOn ℝ (Icc 0 X) B) (hC : ConvexOn ℝ (Icc 0 Y) C)
    (hLB : LipschitzOnWith KB B (Icc 0 X)) (hLC : LipschitzOnWith KC C (Icc 0 Y))
    (hmB : MonotoneOn B (Icc 0 X)) (hmC : MonotoneOn C (Icc 0 Y))
    (hq : q∈Icc 0 (min X Y)) (hmax : IsMaxOn (fun t=>B t-C t) (Icc 0 (min X Y)) q) :
    ∃ p≥0, benefit_support B X q p ∧ cost_support C Y q p := by
  have hqB : q∈Icc 0 X := ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  have hqC : q∈Icc 0 Y := ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  let lB := if q<X then concave_right_slope B X q else 0
  let lC := if 0<q then convex_left_slope C Y q else 0
  let p := max 0 (max lB lC)
  refine ⟨p,le_max_left _ _,(concave_support_iff B X q p KB hLB hmB hqB).mpr ⟨?_,?_⟩,
    (convex_support_iff C Y q p KC hLC hmC hqC).mpr ⟨?_,?_⟩⟩
  · intro hr
    simp [lB,hr,p]
  · intro hl
    unfold p
    apply max_le (concave_left_nonneg B X q KB hLB hmB hqB hl)
    apply max_le
    · by_cases hr:q<X
      · simpa [lB,hr] using concave_side_order B X q hB hqB hl hr
      · simpa [lB,hr] using concave_left_nonneg B X q KB hLB hmB hqB hl
    · simpa [lC,hl] using surplus_left_cross B C X Y q KB KC hB hC hLB hLC hmB hmC hq hmax hl
  · intro hl
    simp [lC,hl,p]
  · intro hr
    unfold p
    apply max_le (convex_right_nonneg C Y q KC hLC hmC hqC hr)
    apply max_le
    · by_cases hB':q<X
      · simpa [lB,hB'] using surplus_right_cross B C X Y q KB KC hB hC hLB hLC hmB hmC hq hmax (lt_min hB' hr)
      · simpa [lB,hB'] using convex_right_nonneg C Y q KC hLC hmC hqC hr
    · by_cases hl:0<q
      · simpa [lC,hl] using convex_side_order C Y q hC hqC hl hr
      · simpa [lC,hl] using convex_right_nonneg C Y q KC hLC hmC hqC hr


noncomputable def benefit_right_endpoint (B : ℝ→ℝ) (X q : ℝ) : EReal :=
  if q<X then (concave_right_slope B X q : EReal) else ⊥
noncomputable def benefit_left_endpoint (B : ℝ→ℝ) (X q : ℝ) : EReal :=
  if 0<q then (concave_left_slope B X q : EReal) else ⊤
noncomputable def cost_left_endpoint (C : ℝ→ℝ) (Y q : ℝ) : EReal :=
  if 0<q then (convex_left_slope C Y q : EReal) else ⊥
noncomputable def cost_right_endpoint (C : ℝ→ℝ) (Y q : ℝ) : EReal :=
  if q<Y then (convex_right_slope C Y q : EReal) else ⊤

theorem benefit_ereal_interval_iff (B : ℝ→ℝ) (X q p : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K B (Icc 0 X)) (hm : MonotoneOn B (Icc 0 X))
    (hq : q∈Icc 0 X) :
    benefit_support B X q p ↔
      benefit_right_endpoint B X q≤(p:EReal) ∧ (p:EReal)≤benefit_left_endpoint B X q := by
  rw [concave_support_iff B X q p K hL hm hq]
  by_cases hr:q<X <;> by_cases hl:0<q <;>
    simp [benefit_right_endpoint,benefit_left_endpoint,hr,hl,EReal.coe_le_coe_iff]

theorem cost_ereal_interval_iff (C : ℝ→ℝ) (Y q p : ℝ) (K : NNReal)
    (hL : LipschitzOnWith K C (Icc 0 Y)) (hm : MonotoneOn C (Icc 0 Y))
    (hq : q∈Icc 0 Y) :
    cost_support C Y q p ↔
      cost_left_endpoint C Y q≤(p:EReal) ∧ (p:EReal)≤cost_right_endpoint C Y q := by
  rw [convex_support_iff C Y q p K hL hm hq]
  by_cases hr:q<Y <;> by_cases hl:0<q <;>
    simp [cost_left_endpoint,cost_right_endpoint,hr,hl,EReal.coe_le_coe_iff]

def quasilinear_price_set (B C : ℝ→ℝ) (X Y q : ℝ) : Set ℝ :=
  {p| (p:EReal)∈Icc (benefit_right_endpoint B X q) (benefit_left_endpoint B X q) ∧
    (p:EReal)∈Icc (cost_left_endpoint C Y q) (cost_right_endpoint C Y q) ∧ 0≤p}

theorem quasilinear_price_set_nonempty (B C : ℝ→ℝ) (X Y q : ℝ) (KB KC : NNReal)
    (hB : ConcaveOn ℝ (Icc 0 X) B) (hC : ConvexOn ℝ (Icc 0 Y) C)
    (hLB : LipschitzOnWith KB B (Icc 0 X)) (hLC : LipschitzOnWith KC C (Icc 0 Y))
    (hmB : MonotoneOn B (Icc 0 X)) (hmC : MonotoneOn C (Icc 0 Y))
    (hq : q∈Icc 0 (min X Y)) (hmax : IsMaxOn (fun t=>B t-C t) (Icc 0 (min X Y)) q) :
    (quasilinear_price_set B C X Y q).Nonempty ∧
    ∀ p, p∈quasilinear_price_set B C X Y q ↔
      0≤p ∧ benefit_support B X q p ∧ cost_support C Y q p := by
  have hqB : q∈Icc 0 X := ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  have hqC : q∈Icc 0 Y := ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  have HE (p:ℝ) : p∈quasilinear_price_set B C X Y q ↔
      0≤p ∧ benefit_support B X q p ∧ cost_support C Y q p := by
    simp only [quasilinear_price_set,mem_setOf_eq,mem_Icc,
      benefit_ereal_interval_iff B X q p KB hLB hmB hqB,
      cost_ereal_interval_iff C Y q p KC hLC hmC hqC]
    tauto
  obtain ⟨p,hp,hb,hc⟩ := real_surplus_support_exists B C X Y q KB KC hB hC hLB hLC hmB hmC hq hmax
  exact ⟨⟨p,(HE p).mpr ⟨hp,hb,hc⟩⟩,HE⟩


theorem box_quantity_mem {n : ℕ} {cap x : Goods n} (hx : x∈Icc 0 cap) :
    quantity_sum x∈Icc 0 (quantity_sum cap) := by
  refine ⟨?_,quantity_sum_mono x cap hx.2⟩
  exact Finset.sum_nonneg (fun i _=>hx.1 i)

theorem box_quantity_update {n : ℕ} {cap x : Goods n} (hx : x∈Icc 0 cap)
    (i : Fin (n+1)) {z : ℝ} (hz : z∈Icc 0 (cap i)) :
    Function.update x i z∈Icc 0 cap := by
  constructor
  · intro j
    by_cases h:j=i
    · subst j; simpa using hz.1
    · simpa [Function.update_of_ne h] using hx.1 j
  · intro j
    by_cases h:j=i
    · subst j; simpa using hz.2
    · simpa [Function.update_of_ne h] using hx.2 j

theorem objective_update_diff {n : ℕ} (f : Fin (n+1)→ℝ→ℝ) (x : Goods n)
    (i : Fin (n+1)) (z : ℝ) :
    allocation_objective f (Function.update x i z)-allocation_objective f x =
      f i z-f i (x i) := by
  unfold allocation_objective
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

theorem quantity_update_diff {n : ℕ} (x : Goods n) (i : Fin (n+1)) (z : ℝ) :
    quantity_sum (Function.update x i z)-quantity_sum x=z-x i := by
  exact objective_update_diff (fun _ y=>y) x i z

theorem benefit_support_individual {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap x : Goods n)
    (Q p : ℝ) (hcap : positive_prices cap) (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hx : x∈capacity_fiber cap Q) (he : allocation_objective v x=aggregate_benefit v cap Q)
    (hs : benefit_support (aggregate_benefit v cap) (quantity_sum cap) Q p) :
    ∀ i,IsMaxOn (fun z=>v i z-p*z) (Icc 0 (cap i)) (x i) := by
  intro i z hz
  let x' := Function.update x i z
  have hx' := box_quantity_update hx.1 i hz
  let q' := quantity_sum x'
  have hq' := box_quantity_mem hx'
  obtain ⟨_,_,_,hmax⟩ := aggregate_benefit_attained v cap q' hcap hq' hv
  have H := hmax.2 ⟨x',⟨hx',rfl⟩,rfl⟩
  have H' := hs q' hq'
  have hdiff := objective_update_diff v x i z
  have hqdiff := quantity_update_diff x i z
  change allocation_objective v x' - allocation_objective v x = v i z-v i (x i) at hdiff
  change q'-quantity_sum x = z-x i at hqdiff
  have hq := hx.2
  change quantity_sum x=Q at hq
  rw [hq] at hqdiff
  change v i z-p*z≤v i (x i)-p*x i
  have HH := congrArg (fun t:ℝ=>p*t) hqdiff
  nlinarith

theorem cost_support_individual {n : ℕ} (c : Fin (n+1)→ℝ→ℝ) (cap y : Goods n)
    (Q p : ℝ) (hcap : positive_prices cap) (hc : ∀ i,ContinuousOn (c i) (Icc 0 (cap i)))
    (hy : y∈capacity_fiber cap Q) (he : allocation_objective c y=aggregate_cost c cap Q)
    (hs : cost_support (aggregate_cost c cap) (quantity_sum cap) Q p) :
    ∀ i,IsMaxOn (fun z=>p*z-c i z) (Icc 0 (cap i)) (y i) := by
  intro i z hz
  let y' := Function.update y i z
  have hy' := box_quantity_update hy.1 i hz
  let q' := quantity_sum y'
  have hq' := box_quantity_mem hy'
  obtain ⟨_,_,_,hmin⟩ := aggregate_cost_attained c cap q' hcap hq' hc
  have H := hmin.2 ⟨y',⟨hy',rfl⟩,rfl⟩
  have H' := hs q' hq'
  have hdiff := objective_update_diff c y i z
  have hqdiff := quantity_update_diff y i z
  change allocation_objective c y' - allocation_objective c y = c i z-c i (y i) at hdiff
  change q'-quantity_sum y = z-y i at hqdiff
  have hq := hy.2
  change quantity_sum y=Q at hq
  rw [hq] at hqdiff
  change p*z-c i z≤p*y i-c i (y i)
  have HH := congrArg (fun t:ℝ=>p*t) hqdiff
  nlinarith

def quasilinear_clearing {n f : ℕ} (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ)
    (cap : Goods n) (prodCap : Goods f) (p : ℝ) (x : Goods n) (y : Goods f) : Prop :=
  0≤p ∧ x∈Icc 0 cap ∧ y∈Icc 0 prodCap ∧ quantity_sum x=quantity_sum y ∧
  (∀ i,IsMaxOn (fun z=>v i z-p*z) (Icc 0 (cap i)) (x i)) ∧
  (∀ j,IsMaxOn (fun z=>p*z-c j z) (Icc 0 (prodCap j)) (y j))

theorem quasilinear_clearing_net_optimal {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ)
    (cap : Goods n) (prodCap : Goods f) (p : ℝ)
    (x : Goods n) (y : Goods f) (h : quasilinear_clearing v c cap prodCap p x y)
    {x' : Goods n} {y' : Goods f} (hx' : x'∈Icc 0 cap) (hy' : y'∈Icc 0 prodCap)
    (hcl : quantity_sum x'=quantity_sum y') :
    allocation_objective v x'-allocation_objective c y'≤allocation_objective v x-allocation_objective c y := by
  obtain ⟨_,_,_,hcl',hmx,hmy⟩ := h
  have hb : (∑ i, (v i (x' i)-p*x' i))≤∑ i,(v i (x i)-p*x i) :=
    Finset.sum_le_sum (fun i _=>hmx i ⟨hx'.1 i,hx'.2 i⟩)
  have hc : (∑ j,(p*y' j-c j (y' j)))≤∑ j,(p*y j-c j (y j)) :=
    Finset.sum_le_sum (fun j _=>hmy j ⟨hy'.1 j,hy'.2 j⟩)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hb hc
  change allocation_objective v x'-p*quantity_sum x'≤allocation_objective v x-p*quantity_sum x at hb
  change p*quantity_sum y'-allocation_objective c y'≤p*quantity_sum y-allocation_objective c y at hc
  rw [hcl,hcl'] at hb
  linarith

theorem quasilinear_clearing_aggregates {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ)
    (cap : Goods n) (prodCap : Goods f) (p : ℝ)
    (x : Goods n) (y : Goods f) (h : quasilinear_clearing v c cap prodCap p x y)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hc : ∀ j,ContinuousOn (c j) (Icc 0 (prodCap j))) :
    let Q := quantity_sum x
    x∈capacity_fiber cap Q ∧ y∈capacity_fiber prodCap Q ∧
    allocation_objective v x=aggregate_benefit v cap Q ∧ allocation_objective c y=aggregate_cost c prodCap Q ∧
    IsMaxOn (fun q=>aggregate_benefit v cap q-aggregate_cost c prodCap q)
      (Icc 0 (min (quantity_sum cap) (quantity_sum prodCap))) Q := by
  dsimp only
  let Q:=quantity_sum x
  have hcopy := h
  obtain ⟨_,hx,hy,hcl,_,_⟩ := hcopy
  have hxQ : x∈capacity_fiber cap Q := ⟨hx,rfl⟩
  have hyQ : y∈capacity_fiber prodCap Q := ⟨hy,hcl.symm⟩
  have hQx := box_quantity_mem hx
  have hQy : Q∈Icc 0 (quantity_sum prodCap) := by simpa [Q,hcl] using box_quantity_mem hy
  obtain ⟨x',hx',hxval,hxmax⟩ := aggregate_benefit_attained v cap Q hcap hQx hv
  obtain ⟨y',hy',hyval,hymin⟩ := aggregate_cost_attained c prodCap Q hpcap hQy hc
  have hxle := hxmax.2 ⟨x,hxQ,rfl⟩
  have hyle := hymin.2 ⟨y,hyQ,rfl⟩
  have hnet := quasilinear_clearing_net_optimal v c cap prodCap p x y h hx'.1 hy'.1 (hx'.2.trans hy'.2.symm)
  have hxe : allocation_objective v x=aggregate_benefit v cap Q := by linarith
  have hye : allocation_objective c y=aggregate_cost c prodCap Q := by linarith
  refine ⟨hxQ,hyQ,hxe,hye,?_⟩
  intro q hq
  have hqX : q∈Icc 0 (quantity_sum cap) := ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  have hqY : q∈Icc 0 (quantity_sum prodCap) := ⟨hq.1,hq.2.trans (min_le_right _ _)⟩
  obtain ⟨u,hu,huval,_⟩ := aggregate_benefit_attained v cap q hcap hqX hv
  obtain ⟨w,hw,hwval,_⟩ := aggregate_cost_attained c prodCap q hpcap hqY hc
  have hnet' := quasilinear_clearing_net_optimal v c cap prodCap p x y h hu.1 hw.1 (hu.2.trans hw.2.symm)
  change aggregate_benefit v cap q-aggregate_cost c prodCap q≤
    aggregate_benefit v cap Q-aggregate_cost c prodCap Q
  linarith

/-- Math Workspace anchor: h-1edc688bf33fb3e2 — quasilinear_aggregate_support_clearing. -/
theorem quasilinear_aggregate_support_clearing {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ)
    (cap : Goods n) (prodCap : Goods f) (Kv : Fin (n+1)→NNReal) (Kc : Fin (f+1)→NNReal)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hLv : ∀ i,LipschitzOnWith (Kv i) (v i) (Icc 0 (cap i)))
    (hLc : ∀ i,LipschitzOnWith (Kc i) (c i) (Icc 0 (prodCap i)))
    (hmv : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hmc : ∀ j,MonotoneOn (c j) (Icc 0 (prodCap j)))
    (hCv : ∀ i,ConcaveOn ℝ (Icc 0 (cap i)) (v i))
    (hCc : ∀ j,ConvexOn ℝ (Icc 0 (prodCap j)) (c j))
    (_hc0 : ∀ j,c j 0=0)
    (Q : ℝ) (hQ : Q∈Icc 0 (min (quantity_sum cap) (quantity_sum prodCap)))
    (hopt : IsMaxOn (fun q=>aggregate_benefit v cap q-aggregate_cost c prodCap q)
      (Icc 0 (min (quantity_sum cap) (quantity_sum prodCap))) Q)
    (x : Goods n) (y : Goods f) (hx : x∈capacity_fiber cap Q) (hy : y∈capacity_fiber prodCap Q)
    (heX : allocation_objective v x=aggregate_benefit v cap Q)
    (heY : allocation_objective c y=aggregate_cost c prodCap Q) :
    (quasilinear_price_set (aggregate_benefit v cap) (aggregate_cost c prodCap)
      (quantity_sum cap) (quantity_sum prodCap) Q).Nonempty ∧
    ∀ p∈quasilinear_price_set (aggregate_benefit v cap) (aggregate_cost c prodCap)
        (quantity_sum cap) (quantity_sum prodCap) Q,
      quasilinear_clearing v c cap prodCap p x y := by
  obtain ⟨hB,hmB,hLB⟩ := aggregate_benefit_shape v cap Kv hcap hLv hmv hCv
  obtain ⟨hC,hmC,hLC⟩ := aggregate_cost_shape c prodCap Kc hpcap hLc hmc hCc
  obtain ⟨hne,hs⟩ := quasilinear_price_set_nonempty _ _ _ _ Q _ _ hB hC hLB hLC hmB hmC hQ hopt
  refine ⟨hne,?_⟩
  intro p hp
  obtain ⟨hn,hb,hc⟩ := (hs p).mp hp
  exact ⟨hn,hx.1,hy.1,hx.2.trans hy.2.symm,
      benefit_support_individual v cap x Q p hcap (fun i=>(hLv i).continuousOn) hx heX hb,
      cost_support_individual c prodCap y Q p hpcap (fun j=>(hLc j).continuousOn) hy heY hc⟩

theorem quasilinear_aggregate_true_derivatives {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ)
    (cap : Goods n) (prodCap : Goods f) (Kv : Fin (n+1)→NNReal) (Kc : Fin (f+1)→NNReal)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hLv : ∀ i,LipschitzOnWith (Kv i) (v i) (Icc 0 (cap i)))
    (hLc : ∀ j,LipschitzOnWith (Kc j) (c j) (Icc 0 (prodCap j)))
    (hmv : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hmc : ∀ j,MonotoneOn (c j) (Icc 0 (prodCap j)))
    (hCv : ∀ i,ConcaveOn ℝ (Icc 0 (cap i)) (v i))
    (hCc : ∀ j,ConvexOn ℝ (Icc 0 (prodCap j)) (c j))
    (Q : ℝ) (hQ : Q∈Icc 0 (min (quantity_sum cap) (quantity_sum prodCap))) :
    (Q<quantity_sum cap → HasDerivWithinAt (aggregate_benefit v cap)
      (concave_right_slope (aggregate_benefit v cap) (quantity_sum cap) Q) (Ioi Q) Q) ∧
    (0<Q → HasDerivWithinAt (aggregate_benefit v cap)
      (concave_left_slope (aggregate_benefit v cap) (quantity_sum cap) Q) (Iio Q) Q) ∧
    (Q<quantity_sum prodCap → HasDerivWithinAt (aggregate_cost c prodCap)
      (convex_right_slope (aggregate_cost c prodCap) (quantity_sum prodCap) Q) (Ioi Q) Q) ∧
    (0<Q → HasDerivWithinAt (aggregate_cost c prodCap)
      (convex_left_slope (aggregate_cost c prodCap) (quantity_sum prodCap) Q) (Iio Q) Q) := by
  obtain ⟨hB,hmB,hLB⟩ := aggregate_benefit_shape v cap Kv hcap hLv hmv hCv
  obtain ⟨hC,hmC,hLC⟩ := aggregate_cost_shape c prodCap Kc hpcap hLc hmc hCc
  have hQx : Q∈Icc 0 (quantity_sum cap) := ⟨hQ.1,hQ.2.trans (min_le_left _ _)⟩
  have hQy : Q∈Icc 0 (quantity_sum prodCap) := ⟨hQ.1,hQ.2.trans (min_le_right _ _)⟩
  exact ⟨concave_right_actual _ _ _ _ hLB hmB hB hQx,
    concave_left_actual _ _ _ _ hLB hmB hB hQx,
    convex_right_actual _ _ _ _ hLC hmC hC hQy,
    convex_left_actual _ _ _ _ hLC hmC hC hQy⟩

theorem quasilinear_clearing_supports_aggregates {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ)
    (cap : Goods n) (prodCap : Goods f) (p : ℝ)
    (x : Goods n) (y : Goods f) (h : quasilinear_clearing v c cap prodCap p x y)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hc : ∀ j,ContinuousOn (c j) (Icc 0 (prodCap j))) :
    benefit_support (aggregate_benefit v cap) (quantity_sum cap) (quantity_sum x) p ∧
    cost_support (aggregate_cost c prodCap) (quantity_sum prodCap) (quantity_sum x) p := by
  obtain ⟨_,_,hxval,hyval,_⟩ := quasilinear_clearing_aggregates v c cap prodCap p x y h hcap hpcap hv hc
  change allocation_objective v x=aggregate_benefit v cap (quantity_sum x) at hxval
  change allocation_objective c y=aggregate_cost c prodCap (quantity_sum x) at hyval
  have hcopy := h
  obtain ⟨_,_,_,hcl,hmx,hmy⟩ := hcopy
  constructor
  · intro q hq
    obtain ⟨u,hu,huval,_⟩ := aggregate_benefit_attained v cap q hcap hq hv
    have hsum : (∑ i,(v i (u i)-p*u i))≤∑ i,(v i (x i)-p*x i) :=
      Finset.sum_le_sum (fun i _=>hmx i ⟨hu.1.1 i,hu.1.2 i⟩)
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hsum
    change allocation_objective v u-p*quantity_sum u≤allocation_objective v x-p*quantity_sum x at hsum
    have hqty : quantity_sum u=q := hu.2
    rw [hqty,huval,hxval] at hsum
    linarith
  · intro q hq
    obtain ⟨w,hw,hwval,_⟩ := aggregate_cost_attained c prodCap q hpcap hq hc
    have hsum : (∑ j,(p*w j-c j (w j)))≤∑ j,(p*y j-c j (y j)) :=
      Finset.sum_le_sum (fun j _=>hmy j ⟨hw.1.1 j,hw.1.2 j⟩)
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hsum
    change p*quantity_sum w-allocation_objective c w≤p*quantity_sum y-allocation_objective c y at hsum
    have hqty : quantity_sum w=q := hw.2
    rw [hqty,hwval,←hcl,hyval] at hsum
    linarith

theorem quasilinear_dividend_balance {n f : ℕ}
    (c : Fin (f+1)→ℝ→ℝ) (p : ℝ) (x : Goods n) (y : Goods f) (initial : Goods n)
    (θ : Fin (n+1)→Fin (f+1)→ℝ)
    (hshares : ∀ j,∑ i,θ i j=1) (hclear : quantity_sum x=quantity_sum y) :
    quantity_sum (fun i=>initial i+∑ j,θ i j*(p*y j-c j (y j))-p*x i) =
      quantity_sum initial-allocation_objective c y := by
  have H : (∑ i,∑ j,θ i j*(p*y j-c j (y j)))=∑ j,(p*y j-c j (y j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_mul,hshares,one_mul]
  unfold quantity_sum allocation_objective
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,H,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  unfold quantity_sum at hclear
  rw [hclear]
  ring

def scalar_quasilinear_clearing (v c : ℝ→ℝ) (X Y p q : ℝ) : Prop :=
  0≤p ∧ q∈Icc 0 X ∧ q∈Icc 0 Y ∧
  IsMaxOn (fun x=>v x-p*x) (Icc 0 X) q ∧
  IsMaxOn (fun y=>p*y-c y) (Icc 0 Y) q

theorem scalar_clearing_support (B C : ℝ→ℝ) (X Y p q : ℝ)
    (hB : q∈Icc 0 X) (hC : q∈Icc 0 Y) :
    scalar_quasilinear_clearing B C X Y p q ↔
      0≤p ∧ benefit_support B X q p ∧ cost_support C Y q p := by
  constructor
  · rintro ⟨hp,_,_,hb,hc⟩
    refine ⟨hp,?_,?_⟩
    · intro z hz
      have h := hb hz
      change B z-p*z≤B q-p*q at h
      linarith
    · intro z hz
      have h := hc hz
      change p*z-C z≤p*q-C q at h
      linarith
  · rintro ⟨hp,hb,hc⟩
    refine ⟨hp,hB,hC,?_,?_⟩
    · intro z hz
      change B z-p*z≤B q-p*q
      linarith [hb z hz]
    · intro z hz
      change p*z-C z≤p*q-C q
      linarith [hc z hz]

theorem scalar_clearing_welfare (B C : ℝ→ℝ) (X Y p q : ℝ)
    (h : scalar_quasilinear_clearing B C X Y p q) :
    IsMaxOn (fun z=>B z-C z) (Icc 0 (min X Y)) q := by
  obtain ⟨_,_,_,hb,hc⟩ := h
  intro z hz
  have hzB : z∈Icc 0 X := ⟨hz.1,hz.2.trans (min_le_left _ _)⟩
  have hzC : z∈Icc 0 Y := ⟨hz.1,hz.2.trans (min_le_right _ _)⟩
  have H := hb hzB
  have H' := hc hzC
  change B z-p*z≤B q-p*q at H
  change p*z-C z≤p*q-C q at H'
  change B z-C z≤B q-C q
  linarith

theorem linear_trade_quantity {X p q : ℝ} (hX : 1≤X)
    (h : scalar_quasilinear_clearing (fun t=>5*t) (fun t=>2*t) X 1 p q) : q=1 := by
  have hopt := scalar_clearing_welfare _ _ _ _ _ _ h
  have H := hopt (show (1:ℝ)∈Icc 0 (min X 1) from ⟨by norm_num,le_min hX le_rfl⟩)
  change 5*1-2*1≤5*q-2*q at H
  exact le_antisymm h.2.2.1.2 (by linarith)

theorem linear_trade_one_cap (p q : ℝ) :
    scalar_quasilinear_clearing (fun t=>5*t) (fun t=>2*t) 1 1 p q ↔
      q=1 ∧ p∈Icc 2 5 := by
  constructor
  · intro h
    have he := linear_trade_quantity (X:=1) le_rfl h
    subst q
    obtain ⟨_,_,_,hb,hc⟩ := h
    have H := hb (show (0:ℝ)∈Icc 0 1 by norm_num)
    have H' := hc (show (0:ℝ)∈Icc 0 1 by norm_num)
    change 5*0-p*0≤5*1-p*1 at H
    change p*0-2*0≤p*1-2*1 at H'
    exact ⟨rfl,by constructor <;> linarith⟩
  · rintro ⟨rfl,hp⟩
    refine ⟨by linarith [hp.1],by norm_num,by norm_num,?_,?_⟩
    · intro z hz
      change 5*z-p*z≤5*1-p*1
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hz.2)]
    · intro z hz
      change p*z-2*z≤p*1-2*1
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hz.2)]

theorem linear_trade_three_cap (p q : ℝ) :
    scalar_quasilinear_clearing (fun t=>5*t) (fun t=>2*t) 3 1 p q ↔ q=1 ∧ p=5 := by
  constructor
  · intro h
    have he := linear_trade_quantity (X:=3) (by norm_num) h
    subst q
    obtain ⟨_,_,_,hb,_⟩ := h
    have H := hb (show (0:ℝ)∈Icc 0 3 by norm_num)
    have H' := hb (show (2:ℝ)∈Icc 0 3 by norm_num)
    change 5*0-p*0≤5*1-p*1 at H
    change 5*2-p*2≤5*1-p*1 at H'
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
    · intro z _
      change 5*z-5*z≤5*1-5*1
      ring_nf; rfl
    · intro z hz
      change 5*z-2*z≤5*1-2*1
      linarith [hz.2]



theorem linear_left_slopes (a X q : ℝ) (hq : q∈Icc 0 X) (h : 0<q) :
    concave_left_slope (fun t=>a*t) X q=a ∧ convex_left_slope (fun t=>a*t) X q=a := by
  have hs : slope (fun t=>a*t) q '' left_qty_domain X q = {a} := by
    ext k
    constructor
    · rintro ⟨z,hz,rfl⟩
      simp only [mem_singleton_iff,slope_def_field]
      exact (div_eq_iff (sub_ne_zero.mpr hz.2.ne)).mpr (by ring)
    · intro hk
      rw [mem_singleton_iff] at hk
      subst k
      obtain ⟨z,hz⟩ := left_qty_nonempty hq h
      refine ⟨z,hz,?_⟩
      rw [slope_def_field]
      exact (div_eq_iff (sub_ne_zero.mpr hz.2.ne)).mpr (by ring)
  simp [concave_left_slope,convex_left_slope,hs]

theorem linear_right_slopes (a X q : ℝ) (hq : q∈Icc 0 X) (h : q<X) :
    concave_right_slope (fun t=>a*t) X q=a ∧ convex_right_slope (fun t=>a*t) X q=a := by
  have hs : slope (fun t=>a*t) q '' right_qty_domain X q = {a} := by
    ext k
    constructor
    · rintro ⟨z,hz,rfl⟩
      simp only [mem_singleton_iff,slope_def_field]
      exact (div_eq_iff (sub_ne_zero.mpr hz.2.ne')).mpr (by ring)
    · intro hk
      rw [mem_singleton_iff] at hk
      subst k
      obtain ⟨z,hz⟩ := right_qty_nonempty hq h
      refine ⟨z,hz,?_⟩
      rw [slope_def_field]
      exact (div_eq_iff (sub_ne_zero.mpr hz.2.ne')).mpr (by ring)
  simp [concave_right_slope,convex_right_slope,hs]

/-- Math Workspace anchor: h-301191d86803c0bf — supporting_exercise_12_3. -/
theorem supporting_exercise_12_3 :
    quasilinear_price_set (fun t=>5*t) (fun t=>2*t) 1 1 1=Icc 2 5 ∧
    ∀ p q,scalar_quasilinear_clearing (fun t=>5*t) (fun t=>2*t) 1 1 p q ↔
      q=1 ∧ p∈Icc 2 5 := by
  refine ⟨?_,linear_trade_one_cap⟩
  have HB := (linear_left_slopes 5 1 1 (by norm_num) (by norm_num)).1
  have HC := (linear_left_slopes 2 1 1 (by norm_num) (by norm_num)).2
  ext p
  simp [quasilinear_price_set,benefit_right_endpoint,benefit_left_endpoint,cost_right_endpoint,
    cost_left_endpoint,HB,HC,EReal.coe_le_coe_iff]
  constructor
  · rintro ⟨hp₁,hp₂,_⟩
    exact ⟨hp₂,hp₁⟩
  · rintro ⟨hp₂,hp₁⟩
    exact ⟨hp₁,hp₂,by linarith⟩

/-- Math Workspace anchor: h-bcb3a3f6de8a1445 — supporting_linear_example. -/
theorem supporting_linear_example :
    (∀ q∈Icc (0:ℝ) 1, 5*q-2*q≤5*1-2*1 ∧ (5*q-2*q=5*1-2*1 ↔ q=1)) ∧
    quasilinear_price_set (fun t=>5*t) (fun t=>2*t) 3 1 1={5} ∧
    quasilinear_price_set (fun t=>5*t) (fun t=>2*t) 1 1 1=Icc 2 5 ∧
    (∀ p q, scalar_quasilinear_clearing (fun t=>5*t) (fun t=>2*t) 3 1 p q ↔ q=1 ∧ p=5) ∧
    (∀ p q, scalar_quasilinear_clearing (fun t=>5*t) (fun t=>2*t) 1 1 p q ↔ q=1 ∧ p∈Icc 2 5) := by
  refine ⟨?_,?_,supporting_exercise_12_3.1,linear_trade_three_cap,linear_trade_one_cap⟩
  · intro q hq
    refine ⟨by linarith [hq.2],?_⟩
    constructor <;> intro H <;> linarith
  · have HB₁ := (linear_left_slopes 5 3 1 (by norm_num) (by norm_num)).1
    have HB₂ := (linear_right_slopes 5 3 1 (by norm_num) (by norm_num)).1
    have HC := (linear_left_slopes 2 1 1 (by norm_num) (by norm_num)).2
    ext p
    simp [quasilinear_price_set,benefit_right_endpoint,benefit_left_endpoint,cost_right_endpoint,
      cost_left_endpoint,HB₁,HB₂,HC,EReal.coe_le_coe_iff]
    rintro rfl
    norm_num

theorem supporting_zero_trade_unique (p q : ℝ) :
    scalar_quasilinear_clearing (fun t=>t) (fun t=>3*t+t^2/2) 2 2 p q ↔
      q=0 ∧ p∈Icc 1 3 := by
  constructor
  · intro h
    have hopt := scalar_clearing_welfare _ _ _ _ _ _ h
    have H := hopt (show (0:ℝ)∈Icc 0 (min 2 2) by norm_num)
    change 0-(3*0+0^2/2)≤q-(3*q+q^2/2) at H
    have hq0 := h.2.1.1
    have he : q=0 := by nlinarith [sq_nonneg q]
    subst q
    obtain ⟨_,_,_,hb,hc⟩ := h
    have H' := hb (show (1:ℝ)∈Icc 0 2 by norm_num)
    change 1-p*1≤0-p*0 at H'
    have hp0 : 1≤p := by linarith
    have hle : p≤3 := by
      by_contra! hn
      let t := min 1 (p-3)
      have ht : 0<t := lt_min (by norm_num) (sub_pos.mpr hn)
      have ht1 : t≤1 := min_le_left _ _
      have ht2 : t≤p-3 := min_le_right _ _
      have H'' := hc (show t∈Icc 0 2 from ⟨ht.le,by linarith⟩)
      change p*t-(3*t+t^2/2)≤p*0-(3*0+0^2/2) at H''
      nlinarith [mul_le_mul_of_nonneg_left ht2 ht.le,sq_pos_of_pos ht]
    exact ⟨rfl,hp0,hle⟩
  · rintro ⟨rfl,hp⟩
    refine ⟨by linarith [hp.1],by norm_num,by norm_num,?_,?_⟩
    · intro z hz
      change z-p*z≤0-p*0
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) hz.1]
    · intro z hz
      change p*z-(3*z+z^2/2)≤p*0-(3*0+0^2/2)
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) hz.1,sq_nonneg z]

theorem zero_cost_right_slope :
    convex_right_slope (fun t=>3*t+t^2/2) 2 0=3 := by
  have hformula {z:ℝ} (hz:z∈right_qty_domain 2 0) :
      slope (fun t=>3*t+t^2/2) 0 z=3+z/2 := by
    rw [slope_def_field]
    apply (div_eq_iff (sub_ne_zero.mpr (show 0<z from hz.2).ne')).mpr
    ring
  unfold convex_right_slope
  have hne : (right_qty_domain 2 0).Nonempty := right_qty_nonempty (by norm_num) (by norm_num)
  have hbdd : BddBelow (slope (fun t=>3*t+t^2/2) 0 '' right_qty_domain 2 0) := by
    refine ⟨3,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hformula hz]
    linarith [show 0<z from hz.2]
  apply le_antisymm
  · by_contra! hn
    let z:=min 1 (sInf (slope (fun t=>3*t+t^2/2) 0 '' right_qty_domain 2 0)-3)
    have hz0:0<z := lt_min (by norm_num) (sub_pos.mpr hn)
    have hz1:z≤1 := min_le_left _ _
    have hz2:z≤sInf (slope (fun t=>3*t+t^2/2) 0 '' right_qty_domain 2 0)-3 := min_le_right _ _
    have hz : z∈right_qty_domain 2 0 := ⟨⟨hz0.le,by linarith⟩,hz0⟩
    have H := csInf_le hbdd (mem_image_of_mem (slope (fun t=>3*t+t^2/2) 0) hz)
    rw [hformula hz] at H
    linarith
  · apply le_csInf (hne.image _)
    rintro _ ⟨z,hz,rfl⟩
    rw [hformula hz]
    linarith [show 0<z from hz.2]

theorem zero_trade_slope_interval :
    quasilinear_price_set (fun t=>t) (fun t=>3*t+t^2/2) 2 2 0=Icc 1 3 := by
  have HB : concave_right_slope (fun t=>t) 2 0=1 := by
    simpa only [one_mul] using (linear_right_slopes 1 2 0 (by norm_num) (by norm_num)).1
  ext p
  simp [quasilinear_price_set,benefit_right_endpoint,benefit_left_endpoint,cost_right_endpoint,
    cost_left_endpoint,HB,zero_cost_right_slope,EReal.coe_le_coe_iff]
  constructor
  · rintro ⟨hp₁,hp₂,_⟩
    exact ⟨by exact_mod_cast hp₁,hp₂⟩
  · rintro ⟨hp₁,hp₂⟩
    exact ⟨by exact_mod_cast hp₁,hp₂,by linarith⟩

theorem zero_cost_right_derivative :
    HasDerivWithinAt (fun t:ℝ=>3*t+t^2/2) 3 (Ioi 0) 0 := by
  apply HasDerivAt.hasDerivWithinAt
  convert ((hasDerivAt_const (0:ℝ) (3:ℝ)).mul (hasDerivAt_id (0:ℝ))).add
    (((hasDerivAt_id (0:ℝ)).pow 2).div_const 2) using 1
  norm_num [id_eq]

/-- Math Workspace anchor: h-0a9829afb77adb54 — supporting_exercise_12_4. -/
theorem supporting_exercise_12_4 :
    (∀ q∈Icc (0:ℝ) 2, q-(3*q+q^2/2)≤0 ∧ (q-(3*q+q^2/2)=0 ↔ q=0)) ∧
    quasilinear_price_set (fun t=>t) (fun t=>3*t+t^2/2) 2 2 0=Icc 1 3 ∧
    ∀ p q,scalar_quasilinear_clearing (fun t=>t) (fun t=>3*t+t^2/2) 2 2 p q ↔
      q=0 ∧ p∈Icc 1 3 := by
  refine ⟨?_,zero_trade_slope_interval,supporting_zero_trade_unique⟩
  intro q hq
  refine ⟨by nlinarith [hq.1,sq_nonneg q],?_⟩
  constructor
  · intro H; nlinarith [hq.1,sq_nonneg q]
  · rintro rfl; norm_num



noncomputable def kink_benefit (q : ℝ) : ℝ := 3*q-q^2/2
noncomputable def kink_cost (q : ℝ) : ℝ := q+2*max (q-1) 0

theorem kink_surplus_unique (q : ℝ) (hq : q∈Icc 0 3) :
    kink_benefit q-kink_cost q≤kink_benefit 1-kink_cost 1 ∧
      (kink_benefit q-kink_cost q=kink_benefit 1-kink_cost 1 ↔ q=1) := by
  unfold kink_benefit kink_cost
  norm_num
  rcases le_total q 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have H : 0≤(1-q)*(3-q) := mul_nonneg (by linarith) (by linarith)
    refine ⟨by nlinarith,?_⟩
    constructor
    · intro he
      have he' : (1-q)*(3-q)=0 := by nlinarith
      rcases mul_eq_zero.mp he' with h1|h2 <;> linarith
    · rintro rfl; norm_num
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have H : 0≤(q-1)*(q+1) := mul_nonneg (by linarith) (by linarith)
    refine ⟨by nlinarith,?_⟩
    constructor
    · intro he
      have he' : (q-1)*(q+1)=0 := by nlinarith
      rcases mul_eq_zero.mp he' with h1|h2 <;> linarith
    · rintro rfl; norm_num

theorem kink_benefit_support_iff (p : ℝ) :
    benefit_support kink_benefit 3 1 p ↔ p=2 := by
  constructor
  · intro h
    have hmax : IsMaxOn (fun z=>kink_benefit z-p*z) (Icc 0 3) 1 := by
      intro z hz
      change kink_benefit z-p*z≤kink_benefit 1-p*1
      linarith [h z hz]
    have loc := hmax.isLocalMax (Icc_mem_nhds (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<3))
    have hd : HasDerivAt (fun z=>kink_benefit z-p*z) (3-1-p) 1 := by
      unfold kink_benefit
      convert (((hasDerivAt_const (1:ℝ) (3:ℝ)).mul (hasDerivAt_id (1:ℝ))).sub
          (((hasDerivAt_id (1:ℝ)).pow 2).div_const 2)).sub
          ((hasDerivAt_const (1:ℝ) p).mul (hasDerivAt_id (1:ℝ))) using 1
      simp only [id_eq]
      ring
    have hh := loc.hasDerivAt_eq_zero hd
    linarith
  · rintro rfl z _
    unfold kink_benefit
    nlinarith [sq_nonneg (z-1)]

theorem kink_cost_support_iff (p : ℝ) :
    cost_support kink_cost 3 1 p ↔ p∈Icc 1 3 := by
  constructor
  · intro h
    have H := h 0 (by norm_num)
    have H' := h 2 (by norm_num)
    norm_num [kink_cost] at H H'
    exact ⟨by linarith,by linarith⟩
  · rintro hp z hz
    unfold kink_cost
    norm_num
    rcases le_total z 1 with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h)]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h)]

theorem kink_cost_side_slopes :
    convex_left_slope kink_cost 3 1=1 ∧ convex_right_slope kink_cost 3 1=3 := by
  have hleft : slope kink_cost 1 '' left_qty_domain 3 1={1} := by
    ext k
    have H {z:ℝ} (hz:z∈left_qty_domain 3 1) : slope kink_cost 1 z=1 := by
      rw [slope_def_field]
      unfold kink_cost
      rw [max_eq_right (sub_nonpos.mpr hz.2.le)]
      apply (div_eq_iff (sub_ne_zero.mpr (show z<1 from hz.2).ne)).mpr
      norm_num
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using H hz
    · intro hk
      rw [mem_singleton_iff] at hk
      subst k
      obtain ⟨z,hz⟩ := left_qty_nonempty (X:=3) (q:=1) (by norm_num) (by norm_num)
      exact ⟨z,hz,H hz⟩
  have hright : slope kink_cost 1 '' right_qty_domain 3 1={3} := by
    ext k
    have H {z:ℝ} (hz:z∈right_qty_domain 3 1) : slope kink_cost 1 z=3 := by
      rw [slope_def_field]
      unfold kink_cost
      rw [max_eq_left (sub_nonneg.mpr hz.2.le)]
      apply (div_eq_iff (sub_ne_zero.mpr (show 1<z from hz.2).ne')).mpr
      norm_num
      ring
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using H hz
    · intro hk
      rw [mem_singleton_iff] at hk
      subst k
      obtain ⟨z,hz⟩ := right_qty_nonempty (X:=3) (q:=1) (by norm_num) (by norm_num)
      exact ⟨z,hz,H hz⟩
  simp [convex_left_slope,convex_right_slope,hleft,hright]

theorem kink_cost_actual_derivatives :
    HasDerivWithinAt kink_cost 1 (Iio 1) 1 ∧ HasDerivWithinAt kink_cost 3 (Ioi 1) 1 := by
  constructor
  · have H : HasDerivWithinAt (fun t:ℝ=>t) 1 (Iio 1) 1 := (hasDerivAt_id _).hasDerivWithinAt
    apply H.congr
    · intro z hz
      unfold kink_cost
      rw [max_eq_right (sub_nonpos.mpr hz.le)]
      ring
    · norm_num [kink_cost]
  · have H : HasDerivWithinAt (fun t:ℝ=>3*t-2) 3 (Ioi 1) 1 := by
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_const (1:ℝ) (3:ℝ)).mul (hasDerivAt_id (1:ℝ))).sub
        (hasDerivAt_const (1:ℝ) (2:ℝ))) using 1
      norm_num
    apply H.congr
    · intro z hz
      unfold kink_cost
      rw [max_eq_left (sub_nonneg.mpr hz.le)]
      ring
    · norm_num [kink_cost]

theorem kink_benefit_actual_derivative : HasDerivAt kink_benefit 2 1 := by
  unfold kink_benefit
  convert ((hasDerivAt_const (1:ℝ) (3:ℝ)).mul (hasDerivAt_id (1:ℝ))).sub
    (((hasDerivAt_id (1:ℝ)).pow 2).div_const 2) using 1
  norm_num [id_eq]

/-- Math Workspace anchor: h-b54b1e1b5bfd07ad — supporting_exercise_12_5. -/
theorem supporting_exercise_12_5 :
    (∀ q∈Icc (0:ℝ) 3,kink_benefit q-kink_cost q≤kink_benefit 1-kink_cost 1 ∧
      (kink_benefit q-kink_cost q=kink_benefit 1-kink_cost 1 ↔ q=1)) ∧
    (∀ p,benefit_support kink_benefit 3 1 p ∧ cost_support kink_cost 3 1 p ∧ 0≤p ↔ p=2) ∧
    convex_left_slope kink_cost 3 1=1 ∧ convex_right_slope kink_cost 3 1=3 := by
  refine ⟨kink_surplus_unique,?_,kink_cost_side_slopes⟩
  intro p
  rw [kink_benefit_support_iff,kink_cost_support_iff]
  constructor
  · exact And.left
  · rintro rfl
    norm_num

end MathLibrary.MathematicalEconomics
