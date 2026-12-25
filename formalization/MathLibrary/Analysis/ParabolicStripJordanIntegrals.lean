import MathLibrary.Analysis.DarbouxStep
import MathLibrary.Analysis.RectangularRiemannFubini
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Jordan region between the unit parabola and the diagonal

The closed vertical and horizontal sections give the same ordinary Darboux
integrals. The calculation includes the endpoint slices and identifies the
values with the rectangular Riemann integrals used for Jordan regions.
-/

namespace MathLibrary.Analysis

open Set MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev unitInterval : Set ℝ := Icc 0 1
private abbrev unitSquare : Set Plane := RectangularDarboux.rectangle 0 1 0 1

def parabolicStrip : Set Plane := {p | p.1 ∈ Icc 0 1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ p.1}

private theorem square_le_self_on_unit {x : ℝ} (hx : x ∈ unitInterval) : x ^ 2 ≤ x := by
  rw [pow_two]
  exact mul_le_of_le_one_right hx.1 hx.2

theorem parabolicStrip_vertical_slice (x : ℝ) (hx : x ∈ Icc 0 1) :
    {y : ℝ | (x, y) ∈ parabolicStrip} = Icc (x ^ 2) x := by
  ext y
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem mem_parabolicStrip_horizontal {x y : ℝ} :
    (x, y) ∈ parabolicStrip ↔ y ∈ Icc 0 1 ∧ x ∈ Icc y (Real.sqrt y) := by
  constructor
  · rintro ⟨hx, hxy, hyx⟩
    have hy₀ := (sq_nonneg x).trans hxy
    exact ⟨⟨hy₀, hyx.trans hx.2⟩, ⟨hyx, (Real.le_sqrt hx.1 hy₀).mpr hxy⟩⟩
  · rintro ⟨hy, hyx, hxS⟩
    have hx₀ := hy.1.trans hyx
    have hS₁ : Real.sqrt y ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hy.2⟩)
    exact ⟨⟨hx₀, hxS.trans hS₁⟩, (Real.le_sqrt hx₀ hy.1).mp hxS, hyx⟩

theorem parabolicStrip_horizontal_slice (y : ℝ) (hy : y ∈ Icc 0 1) :
    {x : ℝ | (x, y) ∈ parabolicStrip} = Icc y (Real.sqrt y) := by
  ext x
  exact ⟨fun h => (mem_parabolicStrip_horizontal.mp h).2,
    fun h => mem_parabolicStrip_horizontal.mpr ⟨hy, h⟩⟩

theorem parabolicStrip_subset_unitSquare : parabolicStrip ⊆ RectangularDarboux.rectangle 0 1 0 1 := by
  rintro ⟨x, y⟩ hp
  exact ⟨hp.1, (mem_parabolicStrip_horizontal.mp hp).1⟩

private theorem isCompact_unitSquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

private theorem isClosed_parabolicStrip : IsClosed parabolicStrip :=
  (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (continuous_fst.pow 2) continuous_snd).inter (isClosed_le continuous_snd continuous_fst))

private theorem isCompact_parabolicStrip : IsCompact parabolicStrip :=
  isCompact_unitSquare.of_isClosed_subset isClosed_parabolicStrip parabolicStrip_subset_unitSquare

theorem parabolicStrip_frontier :
    frontier parabolicStrip = {p : Plane | p.1 ∈ Icc 0 1 ∧ (p.2 = p.1 ^ 2 ∨ p.2 = p.1)} := by
  let inside : Set Plane := {p | p.1 ^ 2 < p.2 ∧ p.2 < p.1}
  have hInsideOpen : IsOpen inside :=
    (isOpen_lt (continuous_fst.pow 2) continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  have hInside : inside ⊆ parabolicStrip := by
    rintro ⟨x, y⟩ ⟨h₁, h₂⟩
    have hx₀ := (sq_nonneg x).trans (h₁.trans h₂).le
    have hx₁ : x ≤ 1 := by
      by_contra! hn
      have hpos := mul_pos ((zero_lt_one : (0 : ℝ) < 1).trans hn) (sub_pos.mpr hn)
      dsimp at h₁ h₂
      nlinarith
    exact ⟨⟨hx₀, hx₁⟩, h₁.le, h₂.le⟩
  ext p
  constructor
  · intro hp
    have hStrip := (frontier_subset_iff_isClosed.mpr isClosed_parabolicStrip) hp
    refine ⟨hStrip.1, ?_⟩
    by_contra! hne
    have hpInside : p ∈ inside := ⟨lt_of_le_of_ne hStrip.2.1 (Ne.symm hne.1),
      lt_of_le_of_ne hStrip.2.2 hne.2⟩
    exact hp.2 (interior_maximal hInside hInsideOpen hpInside)
  · rintro ⟨hx, hpos⟩
    have hSq := square_le_self_on_unit hx
    rw [frontier_eq_closure_inter_closure]
    constructor
    · apply subset_closure
      rcases hpos with h | h
      · exact ⟨hx, h.ge, h.trans_le hSq⟩
      · exact ⟨hx, hSq.trans h.ge, h.le⟩
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      rcases hpos with h | h
      · refine ⟨(p.1, p.2 - ε / 2), ?_, ?_⟩
        · intro hp
          have hh := hp.2.1
          dsimp at hh
          linarith
        · rw [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_lt]
          constructor
          · exact hε
          · constructor <;> linarith
      · refine ⟨(p.1, p.2 + ε / 2), ?_, ?_⟩
        · intro hp
          have hh := hp.2.2
          dsimp at hh
          linarith
        · rw [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_lt]
          constructor
          · exact hε
          · constructor <;> linarith

private theorem volume_continuous_graph_eq_zero {g : ℝ → ℝ} (hg : Continuous g) :
    volume ({p : Plane | p.2 = g p.1} : Set Plane) = 0 := by
  let G : Set Plane := {p | p.2 = g p.1}
  have hG : IsClosed G := isClosed_eq continuous_snd (hg.comp continuous_fst)
  have hSlice (x : ℝ) : Prod.mk x ⁻¹' G = {g x} := by ext y; rfl
  change volume G = 0
  simp [Measure.volume_eq_prod, Measure.prod_apply hG.measurableSet, hSlice]

/-- The two closed arcs form a Jordan-null boundary. -/
theorem parabolicStrip_compact_jordan :
    IsCompact parabolicStrip ∧ HasJordanZeroArea (frontier parabolicStrip) := by
  refine ⟨isCompact_parabolicStrip, hasJordanZeroArea_of_isCompact_of_volume_eq_zero
    (isCompact_parabolicStrip.of_isClosed_subset isClosed_frontier
      (frontier_subset_iff_isClosed.mpr isClosed_parabolicStrip)) ?_⟩
  rw [parabolicStrip_frontier]
  exact measure_mono_null (fun _ hp => hp.2)
    (measure_union_null (volume_continuous_graph_eq_zero (continuous_id.pow 2))
      (volume_continuous_graph_eq_zero continuous_id))

private theorem darboux_indicator_Icc {a u v b : ℝ} {g : ℝ → ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hg : Continuous g) :
    Darboux.IntegrableOn ((Icc u v).indicator g) a b ∧
      Darboux.lowerIntegral ((Icc u v).indicator g) a b = ∫ t in u..v, g t := by
  let G := (Icc u v).indicator g
  have hZeroInt {l r : ℝ} (hlr : l ≤ r) :
      Darboux.lowerIntegral (fun _ => (0 : ℝ)) l r = 0 := by
    rw [← Darboux.orientedIntegral_of_le hlr, Darboux.orientedIntegral_const, zero_mul]
  have hL := Darboux.integrableOn_congr_off_finset
    (Darboux.integrableOn_of_continuousOn (f := fun _ => (0 : ℝ)) hau continuousOn_const) {u}
    (g := G) (by
      intro p hp
      have hne : p ≠ u := by simpa using hp.2
      exact (indicator_of_notMem (fun hm => hne (le_antisymm hp.1.2 hm.1)) g).symm)
  have hM := Darboux.integrableOn_congr_off_finset
    (Darboux.integrableOn_of_continuousOn huv hg.continuousOn) ∅ (g := G)
    (fun _ hp => (indicator_of_mem hp.1 g).symm)
  have hR := Darboux.integrableOn_congr_off_finset
    (Darboux.integrableOn_of_continuousOn (f := fun _ => (0 : ℝ)) hvb continuousOn_const) {v}
    (g := G) (by
      intro p hp
      have hne : p ≠ v := by simpa using hp.2
      exact (indicator_of_notMem (fun hm => hne (le_antisymm hm.2 hp.1.1)) g).symm)
  have hLM := (Darboux.integrableOn_split_iff hau huv).mpr ⟨hL.1, hM.1⟩
  have hAll := (Darboux.integrableOn_split_iff (hau.trans huv) hvb).mpr ⟨hLM, hR.1⟩
  refine ⟨hAll, ?_⟩
  calc
    Darboux.lowerIntegral G a b = Darboux.lowerIntegral G a v + Darboux.lowerIntegral G v b :=
      (Darboux.lowerIntegral_add_of_le hAll (hau.trans huv) hvb).symm
    _ = Darboux.lowerIntegral G a u + Darboux.lowerIntegral G u v + Darboux.lowerIntegral G v b := by
      rw [Darboux.lowerIntegral_add_of_le hLM hau huv]
    _ = Darboux.lowerIntegral g u v := by
      rw [hL.2, hM.2, hR.2, hZeroInt hau, hZeroInt hvb, zero_add, add_zero]
    _ = ∫ t in u..v, g t := by
      rw [← Darboux.orientedIntegral_of_le huv]
      exact Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn hg.continuousOn

/-- Every vertical section, including the singleton endpoint sections, has
the ordinary Darboux integral of the weight between the stated limits. -/
theorem parabolicStrip_vertical_darboux {w : Plane → ℝ} (hw : Continuous w)
    (x : ℝ) (hx : x ∈ Icc 0 1) :
    Darboux.IntegrableOn (fun y => parabolicStrip.indicator w (x, y)) 0 1 ∧
      Darboux.lowerIntegral (fun y => parabolicStrip.indicator w (x, y)) 0 1 =
        ∫ y in (x ^ 2)..x, w (x, y) := by
  have hSlice : (fun y => parabolicStrip.indicator w (x, y)) =
      (Icc (x ^ 2) x).indicator (fun y => w (x, y)) := by
    funext y
    have hMem : (x, y) ∈ parabolicStrip ↔ y ∈ Icc (x ^ 2) x :=
      Set.ext_iff.mp (parabolicStrip_vertical_slice x hx) y
    by_cases hp : y ∈ Icc (x ^ 2) x
    · rw [indicator_of_mem (hMem.mpr hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (mt hMem.mp hp), indicator_of_notMem hp]
  rw [hSlice]
  exact darboux_indicator_Icc (sq_nonneg x) (square_le_self_on_unit hx) hx.2
    (hw.comp (continuous_const.prodMk continuous_id))

/-- Every horizontal section has endpoints (y) and (sqrt y). -/
theorem parabolicStrip_horizontal_darboux {w : Plane → ℝ} (hw : Continuous w)
    (y : ℝ) (hy : y ∈ Icc 0 1) :
    Darboux.IntegrableOn (fun x => parabolicStrip.indicator w (x, y)) 0 1 ∧
      Darboux.lowerIntegral (fun x => parabolicStrip.indicator w (x, y)) 0 1 =
        ∫ x in y..Real.sqrt y, w (x, y) := by
  have hSlice : (fun x => parabolicStrip.indicator w (x, y)) =
      (Icc y (Real.sqrt y)).indicator (fun x => w (x, y)) := by
    funext x
    have hMem : (x, y) ∈ parabolicStrip ↔ x ∈ Icc y (Real.sqrt y) :=
      Set.ext_iff.mp (parabolicStrip_horizontal_slice y hy) x
    by_cases hp : x ∈ Icc y (Real.sqrt y)
    · rw [indicator_of_mem (hMem.mpr hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (mt hMem.mp hp), indicator_of_notMem hp]
  rw [hSlice]
  exact darboux_indicator_Icc hy.1 (Real.le_sqrt_of_sq_le (square_le_self_on_unit hy))
    (by simpa using Real.sqrt_le_sqrt hy.2)
    (hw.comp (continuous_id.prodMk continuous_const))

private def parabolicGap (p : Plane) : ℝ := min (p.2 - p.1 ^ 2) (p.1 - p.2)

private theorem continuous_parabolicGap : Continuous parabolicGap :=
  (continuous_snd.sub (continuous_fst.pow 2)).min (continuous_fst.sub continuous_snd)

private theorem mem_parabolicStrip_iff_gap {p : Plane} (hp : p ∈ unitSquare) :
    p ∈ parabolicStrip ↔ 0 ≤ parabolicGap p := by
  simp only [parabolicStrip, mem_setOf_eq, hp.1, true_and, parabolicGap, le_min_iff, sub_nonneg]

private theorem volume_gap_zero : volume ({p : Plane | parabolicGap p = 0} : Set Plane) = 0 := by
  apply measure_mono_null ?_ (measure_union_null
    (volume_continuous_graph_eq_zero (continuous_id.pow 2))
    (volume_continuous_graph_eq_zero continuous_id))
  intro p hp
  rcases le_total (p.2 - p.1 ^ 2) (p.1 - p.2) with h | h
  · exact Or.inl (sub_eq_zero.mp ((min_eq_left h).symm.trans hp))
  · exact Or.inr (sub_eq_zero.mp ((min_eq_right h).symm.trans hp)).symm

private def clamp01 (t : ℝ) : ℝ := min (max 0 t) 1

private theorem clamp01_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  simp [clamp01, max_eq_left ht]

private theorem clamp01_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  simp [clamp01, max_eq_right (zero_le_one.trans ht), min_eq_right ht]

private theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc 0 1 :=
  ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩

private theorem tendsto_clamp01_shift {s : ℝ} (hs : s ≠ 0) (k : ℝ) :
    Tendsto (fun n : ℕ => clamp01 (k + (n : ℝ) * s)) atTop (𝓝 (if 0 ≤ s then 1 else 0)) := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [if_neg (not_le.mpr hneg)]
    obtain ⟨N, hN⟩ := exists_nat_gt (k / (-s))
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hns := mul_le_mul_of_nonneg_right hnR (neg_nonneg.mpr hneg.le)
    have hNs := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hN
    exact (clamp01_zero (by linarith)).symm
  · rw [if_pos hpos.le]
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - k) / s)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hns := mul_le_mul_of_nonneg_right hnR hpos.le
    have hNs := (div_lt_iff₀ hpos).mp hN
    exact (clamp01_one (by linarith)).symm

private def stripApproximation (w : Plane → ℝ) (k : ℝ) (n : ℕ) (p : Plane) : ℝ :=
  clamp01 (k + (n : ℝ) * parabolicGap p) * w p

private theorem continuous_stripApproximation {w : Plane → ℝ} (hw : Continuous w) (k : ℝ) (n : ℕ) :
    Continuous (stripApproximation w k n) := by
  unfold stripApproximation clamp01
  exact ((continuous_const.max (continuous_const.add
    (continuous_const.mul continuous_parabolicGap))).min continuous_const).mul hw

private theorem tendsto_stripApproximation_integral {w : Plane → ℝ} (hw : Continuous w) (k : ℝ) :
    Tendsto (fun n : ℕ => ∫ p in unitSquare, stripApproximation w k n p) atTop
      (𝓝 (∫ p in parabolicStrip, w p)) := by
  have hSquareMeas : MeasurableSet unitSquare := isCompact_unitSquare.isClosed.measurableSet
  rw [← Set.inter_eq_right.mpr parabolicStrip_subset_unitSquare,
    ← setIntegral_indicator isClosed_parabolicStrip.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖w p‖)
    (fun n => (continuous_stripApproximation hw k n).aestronglyMeasurable)
    (hw.norm.continuousOn.integrableOn_compact isCompact_unitSquare) ?_ ?_
  · intro n
    filter_upwards with p
    rw [stripApproximation, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (clamp01_mem (k + (n : ℝ) * parabolicGap p)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (clamp01_mem _).2
  · have hZero : ∀ᵐ p ∂(volume : Measure Plane), parabolicGap p ≠ 0 :=
      ae_iff.mpr (by simpa using volume_gap_zero)
    filter_upwards [ae_restrict_mem hSquareMeas, ae_mono Measure.restrict_le_self hZero] with p hp hne
    have ht := (tendsto_clamp01_shift hne k).mul (tendsto_const_nhds (x := w p) (f := atTop))
    by_cases hD : p ∈ parabolicStrip
    · simpa only [stripApproximation, if_pos ((mem_parabolicStrip_iff_gap hp).mp hD),
        indicator_of_mem hD, one_mul] using ht
    · simpa only [stripApproximation, if_neg (mt (mem_parabolicStrip_iff_gap hp).mpr hD),
        indicator_of_notMem hD, zero_mul] using ht

open MathLibrary.Analysis.Darboux (Partition closedCell width width_nonneg)
open MathLibrary.Analysis.RectangularDarboux (rectCellInf rectCellSup)

private theorem closedGridCell_subset_unitSquare {P Q : Partition 0 1} {I J : Darboux.Cell}
    (hI : I ∈ P.cells) (hJ : J ∈ Q.cells) : closedCell I ×ˢ closedCell J ⊆ unitSquare :=
  Set.prod_mono (P.closedCell_subset hI) (Q.closedCell_subset hJ)

private theorem gridLowerSum_mono {u v : Plane → ℝ}
    (h : ∀ p ∈ unitSquare, u p ≤ v p) (hb : BddBelow (u '' unitSquare)) (P Q : Partition 0 1) :
    RectangularDarboux.lowerSum u P Q ≤ RectangularDarboux.lowerSum v P Q := by
  change (∑ I ∈ P.cells, (∑ J ∈ Q.cells, rectCellInf u I J * width J) * width I) ≤
    ∑ I ∈ P.cells, (∑ J ∈ Q.cells, rectCellInf v I J * width J) * width I
  refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J))
    (width_nonneg I)
  have hCell := closedGridCell_subset_unitSquare hI hJ
  have hNe : (closedCell I ×ˢ closedCell J).Nonempty :=
    (nonempty_Icc.mpr (I.lower_le_upper 0)).prod (nonempty_Icc.mpr (J.lower_le_upper 0))
  refine le_csInf (hNe.image v) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (csInf_le (hb.mono (Set.image_mono hCell)) (mem_image_of_mem u hp)).trans (h p (hCell hp))

private theorem gridUpperSum_mono {u v : Plane → ℝ}
    (h : ∀ p ∈ unitSquare, u p ≤ v p) (hb : BddAbove (v '' unitSquare)) (P Q : Partition 0 1) :
    RectangularDarboux.upperSum u P Q ≤ RectangularDarboux.upperSum v P Q := by
  change (∑ I ∈ P.cells, (∑ J ∈ Q.cells, rectCellSup u I J * width J) * width I) ≤
    ∑ I ∈ P.cells, (∑ J ∈ Q.cells, rectCellSup v I J * width J) * width I
  refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J))
    (width_nonneg I)
  have hCell := closedGridCell_subset_unitSquare hI hJ
  have hNe : (closedCell I ×ˢ closedCell J).Nonempty :=
    (nonempty_Icc.mpr (I.lower_le_upper 0)).prod (nonempty_Icc.mpr (J.lower_le_upper 0))
  refine csSup_le (hNe.image u) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (h p (hCell hp)).trans (le_csSup (hb.mono (Set.image_mono hCell)) (mem_image_of_mem v hp))

/-- Continuous lower and upper approximations identify the actual closed-grid
integral of a nonnegative weight cut off to the parabolic strip. -/
theorem parabolicStrip_weight_rectangular_darboux {w : Plane → ℝ} (hw : Continuous w)
    (hw₀ : ∀ p ∈ RectangularDarboux.rectangle 0 1 0 1, 0 ≤ w p) :
    RectangularDarboux.IntegrableOn (parabolicStrip.indicator w) 0 1 0 1 ∧
      RectangularDarboux.lowerIntegral (parabolicStrip.indicator w) 0 1 0 1 =
        ∫ p in parabolicStrip, w p := by
  let F := parabolicStrip.indicator w
  have hFBounds (p : Plane) (hp : p ∈ unitSquare) : 0 ≤ F p ∧ F p ≤ w p := by
    by_cases hD : p ∈ parabolicStrip <;> simp [F, hD, hw₀ p hp]
  have hF₁ : BddBelow (F '' unitSquare) :=
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hFBounds p hp).1⟩
  have hF₂ : BddAbove (F '' unitSquare) := by
    obtain ⟨M, hM⟩ := (isCompact_unitSquare.image_of_continuousOn hw.continuousOn).bddAbove
    exact ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact (hFBounds p hp).2.trans (hM (mem_image_of_mem w hp))⟩
  have hLower (n : ℕ) (p : Plane) (hp : p ∈ unitSquare) :
      stripApproximation w 0 n p ≤ F p := by
    change stripApproximation w 0 n p ≤ parabolicStrip.indicator w p
    by_cases hD : p ∈ parabolicStrip
    · rw [indicator_of_mem hD]
      exact mul_le_of_le_one_left (hw₀ p hp) (clamp01_mem _).2
    · have hGap : parabolicGap p ≤ 0 := (lt_of_not_ge (mt (mem_parabolicStrip_iff_gap hp).mpr hD)).le
      rw [indicator_of_notMem hD, stripApproximation, zero_add,
        clamp01_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hGap), zero_mul]
  have hUpper (n : ℕ) (p : Plane) (hp : p ∈ unitSquare) :
      F p ≤ stripApproximation w 1 n p := by
    change parabolicStrip.indicator w p ≤ stripApproximation w 1 n p
    by_cases hD : p ∈ parabolicStrip
    · have hGap := (mem_parabolicStrip_iff_gap hp).mp hD
      rw [indicator_of_mem hD, stripApproximation,
        clamp01_one (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hGap)), one_mul]
    · rw [indicator_of_notMem hD, stripApproximation]
      exact mul_nonneg (clamp01_mem _).1 (hw₀ p hp)
  haveI := Partition.nonempty_of_le (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨P₀⟩ := ‹Nonempty (Partition 0 1)›
  have hLowIntegral (n : ℕ) : (∫ p in unitSquare, stripApproximation w 0 n p) ≤
      RectangularDarboux.lowerIntegral F 0 1 0 1 := by
    have hC := (continuous_stripApproximation hw 0 n).continuousOn (s := unitSquare)
    rw [← RectangularDarboux.lowerIntegral_eq_setIntegral_of_continuousOn zero_le_one zero_le_one hC]
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨⟨P, Q⟩, rfl⟩
    exact (gridLowerSum_mono (hLower n) (isCompact_unitSquare.image_of_continuousOn hC).bddBelow P Q).trans
      (RectangularDarboux.integrals_between_sums P Q hF₁ hF₂).1
  have hHighIntegral (n : ℕ) : RectangularDarboux.upperIntegral F 0 1 0 1 ≤
      ∫ p in unitSquare, stripApproximation w 1 n p := by
    have hC := (continuous_stripApproximation hw 1 n).continuousOn (s := unitSquare)
    have hA := (RectangularDarboux.integrableOn_of_continuousOn zero_le_one zero_le_one hC).2.2.2.2
    rw [← RectangularDarboux.lowerIntegral_eq_setIntegral_of_continuousOn zero_le_one zero_le_one hC, hA]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨⟨P, Q⟩, rfl⟩
    exact (RectangularDarboux.integrals_between_sums P Q hF₁ hF₂).2.2.trans
      (gridUpperSum_mono (hUpper n) (isCompact_unitSquare.image_of_continuousOn hC).bddAbove P Q)
  have hlo := le_of_tendsto' (tendsto_stripApproximation_integral hw 0) hLowIntegral
  have hhi := ge_of_tendsto' (tendsto_stripApproximation_integral hw 1) hHighIntegral
  have hmid := (RectangularDarboux.integrals_between_sums P₀ P₀ hF₁ hF₂).2.1
  exact ⟨⟨zero_le_one, zero_le_one, hF₁, hF₂, le_antisymm hmid (hhi.trans hlo)⟩,
    le_antisymm (hmid.trans hhi) hlo⟩

/-- The Jordan integral in any containing box agrees with each order of the
ordinary Darboux integral on the two closed coordinate intervals. -/
theorem parabolicStrip_jordan_eq_iterated_darboux {w : Plane → ℝ}
    (hw : Continuous w) (hw₀ : ∀ p ∈ RectangularDarboux.rectangle 0 1 0 1, 0 ≤ w p)
    (I : BoxIntegral.Box (Fin 2))
    (hBox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' parabolicStrip ⊆ I.Icc) :
    jordanIntegralOnBox I parabolicStrip w =
      Darboux.lowerIntegral
        (fun x => Darboux.lowerIntegral (fun y => parabolicStrip.indicator w (x, y)) 0 1) 0 1 ∧
    jordanIntegralOnBox I parabolicStrip w =
      Darboux.lowerIntegral
        (fun y => Darboux.lowerIntegral (fun x => parabolicStrip.indicator w (x, y)) 0 1) 0 1 := by
  obtain ⟨hGrid, hValue⟩ := parabolicStrip_weight_rectangular_darboux hw hw₀
  have hJ := jordanIntegralOnBox_eq_setIntegral I isCompact_parabolicStrip.isBounded
    parabolicStrip_compact_jordan.2 hw.continuousOn
    (by rwa [isClosed_parabolicStrip.closure_eq])
  refine ⟨(hJ.trans hValue.symm).trans ?_, (hJ.trans hValue.symm).trans ?_⟩
  · exact (RectangularDarboux.fubini_vertical hGrid (fun x hx => (parabolicStrip_vertical_darboux hw x hx).1)).2
  · exact (RectangularDarboux.fubini_horizontal hGrid (fun y hy =>
      (parabolicStrip_horizontal_darboux hw y hy).1)).2

private theorem darboux_unit_eq_intervalIntegral_of_eqOn {f g : ℝ → ℝ}
    (h : EqOn f g (Icc 0 1)) (hg : Continuous g) :
    Darboux.lowerIntegral f 0 1 = ∫ t in (0 : ℝ)..1, g t := by
  have hEq := Darboux.integrableOn_congr_off_finset
    (Darboux.integrableOn_of_continuousOn zero_le_one hg.continuousOn) ∅
    (g := f) (fun _ ht => (h ht.1).symm)
  rw [hEq.2, ← Darboux.orientedIntegral_of_le zero_le_one]
  exact Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn hg.continuousOn

private theorem vertical_area_calculation : (∫ x : ℝ in (0 : ℝ)..1, x - x ^ 2) = 1 / 6 := by
  have h₁ : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂, integral_id, integral_pow]
  norm_num

private theorem vertical_weight_calculation :
    (∫ x : ℝ in (0 : ℝ)..1, (x ^ 2 - x ^ 4) / 2) = 1 / 15 := by
  have h₂ : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun x : ℝ => x ^ 4) volume 0 1 := (continuous_id.pow 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h₂ h₄]
  simp only [integral_pow]
  norm_num

private theorem horizontal_area_calculation :
    (∫ y : ℝ in (0 : ℝ)..1, Real.sqrt y - y) = 1 / 6 := by
  have hS : IntervalIntegrable Real.sqrt volume 0 1 := Real.continuous_sqrt.intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun y : ℝ => y) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hS h₁, integral_id]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : -1 < (1 / 2 : ℝ)))]
  norm_num [Real.zero_rpow (show (1 / 2 : ℝ) + 1 ≠ 0 by norm_num)]

private theorem integral_mul_sqrt_unit : (∫ y : ℝ in (0 : ℝ)..1, y * Real.sqrt y) = 2 / 5 := by
  calc
    (∫ y : ℝ in (0 : ℝ)..1, y * Real.sqrt y) = ∫ y : ℝ in (0 : ℝ)..1, y ^ (3 / 2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy
      change y * Real.sqrt y = y ^ (3 / 2 : ℝ)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hy.1 (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    _ = 2 / 5 := by
      rw [integral_rpow (Or.inl (by norm_num : -1 < (3 / 2 : ℝ)))]
      norm_num [Real.zero_rpow (show (3 / 2 : ℝ) + 1 ≠ 0 by norm_num)]

private theorem horizontal_weight_calculation :
    (∫ y : ℝ in (0 : ℝ)..1, y * (Real.sqrt y - y)) = 1 / 15 := by
  simp_rw [mul_sub, ← pow_two]
  have hS : IntervalIntegrable (fun y : ℝ => y * Real.sqrt y) volume 0 1 :=
    (continuous_id.mul Real.continuous_sqrt).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun y : ℝ => y ^ 2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hS h₂, integral_mul_sqrt_unit, integral_pow]
  norm_num

/-- Vertical slices give the area (1/6) and the integral of the height (1/15). -/
theorem parabolicStrip_vertical_jordan_values (I : BoxIntegral.Box (Fin 2))
    (hBox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' parabolicStrip ⊆ I.Icc) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      Darboux.lowerIntegral (fun y => parabolicStrip.indicator (fun _ => (1 : ℝ)) (x, y)) 0 1 = x - x ^ 2 ∧
      Darboux.lowerIntegral (fun y => parabolicStrip.indicator Prod.snd (x, y)) 0 1 = (x ^ 2 - x ^ 4) / 2) ∧
    jordanAreaOnBox I parabolicStrip = 1 / 6 ∧ jordanIntegralOnBox I parabolicStrip Prod.snd = 1 / 15 := by
  have hSlice (x : ℝ) (hx : x ∈ Icc 0 1) :
      Darboux.lowerIntegral (fun y => parabolicStrip.indicator (fun _ => (1 : ℝ)) (x, y)) 0 1 = x - x ^ 2 ∧
      Darboux.lowerIntegral (fun y => parabolicStrip.indicator Prod.snd (x, y)) 0 1 = (x ^ 2 - x ^ 4) / 2 := by
    constructor
    · rw [(parabolicStrip_vertical_darboux continuous_const x hx).2, intervalIntegral.integral_const]
      simp
    · rw [(parabolicStrip_vertical_darboux continuous_snd x hx).2, integral_id]
      ring
  refine ⟨hSlice, ?_, ?_⟩
  · change jordanIntegralOnBox I parabolicStrip (fun _ => (1 : ℝ)) = 1 / 6
    rw [(parabolicStrip_jordan_eq_iterated_darboux continuous_const (fun _ _ => zero_le_one) I hBox).1]
    exact (darboux_unit_eq_intervalIntegral_of_eqOn
      (fun x hx => (hSlice x hx).1) (continuous_id.sub (continuous_id.pow 2))).trans vertical_area_calculation
  · rw [(parabolicStrip_jordan_eq_iterated_darboux continuous_snd (fun _ hp => hp.2.1) I hBox).1]
    exact (darboux_unit_eq_intervalIntegral_of_eqOn
      (fun x hx => (hSlice x hx).2) ((continuous_id.pow 2).sub (continuous_id.pow 4) |>.div_const 2)).trans
        vertical_weight_calculation

/-- Horizontal slices describe the same Jordan region and give the same two values. -/
theorem parabolicStrip_horizontal_jordan_values (I : BoxIntegral.Box (Fin 2))
    (hBox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' parabolicStrip ⊆ I.Icc) :
    (∀ y ∈ Icc (0 : ℝ) 1,
      Darboux.lowerIntegral (fun x => parabolicStrip.indicator (fun _ => (1 : ℝ)) (x, y)) 0 1 = Real.sqrt y - y ∧
      Darboux.lowerIntegral (fun x => parabolicStrip.indicator Prod.snd (x, y)) 0 1 = y * (Real.sqrt y - y)) ∧
    jordanAreaOnBox I parabolicStrip = 1 / 6 ∧ jordanIntegralOnBox I parabolicStrip Prod.snd = 1 / 15 := by
  have hSlice (y : ℝ) (hy : y ∈ Icc 0 1) :
      Darboux.lowerIntegral (fun x => parabolicStrip.indicator (fun _ => (1 : ℝ)) (x, y)) 0 1 = Real.sqrt y - y ∧
      Darboux.lowerIntegral (fun x => parabolicStrip.indicator Prod.snd (x, y)) 0 1 = y * (Real.sqrt y - y) := by
    constructor
    · rw [(parabolicStrip_horizontal_darboux continuous_const y hy).2, intervalIntegral.integral_const]
      simp
    · rw [(parabolicStrip_horizontal_darboux continuous_snd y hy).2, intervalIntegral.integral_const]
      simp [mul_comm]
  refine ⟨hSlice, ?_, ?_⟩
  · change jordanIntegralOnBox I parabolicStrip (fun _ => (1 : ℝ)) = 1 / 6
    rw [(parabolicStrip_jordan_eq_iterated_darboux continuous_const (fun _ _ => zero_le_one) I hBox).2]
    exact (darboux_unit_eq_intervalIntegral_of_eqOn
      (fun y hy => (hSlice y hy).1) (Real.continuous_sqrt.sub continuous_id)).trans horizontal_area_calculation
  · rw [(parabolicStrip_jordan_eq_iterated_darboux continuous_snd (fun _ hp => hp.2.1) I hBox).2]
    exact (darboux_unit_eq_intervalIntegral_of_eqOn
      (fun y hy => (hSlice y hy).2) (continuous_id.mul (Real.continuous_sqrt.sub continuous_id))).trans
        horizontal_weight_calculation

end

end MathLibrary.Analysis
