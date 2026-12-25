import MathLibrary.Analysis.PlanarSubstitution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Compact Jordan-null sets

Finite open rectangle covers characterize Lebesgue-null compact planar sets.
For the reverse implication, Vitali's selection inside an open neighborhood
controls the area of the enlarged squares. Compactness makes the cover finite.
-/

open Set Metric MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Analysis

noncomputable section

private theorem volume_open_rectangle {a b c d : ℝ} (hab : a ≤ b) :
    volume (Ioo a b ×ˢ Ioo c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private theorem volume_closed_square (x : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  obtain ⟨a, b⟩ := x
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_closedBall, pow_two, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]

/-- The finite-rectangle Jordan condition implies Lebesgue nullity. -/
theorem HasJordanZeroArea.volume_eq_zero {K : Set (ℝ × ℝ)} (hK : HasJordanZeroArea K) : volume K = 0 := by
  classical
  apply le_antisymm ?_ bot_le
  apply le_of_forall_gt
  intro δ hδ
  obtain ⟨e, he0, heδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have he : 0 < (e : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp he0)
  obtain ⟨n, a, b, c, d, hlt, hcover, hsum⟩ := hK.2 (e : ℝ) he
  have harea : (∑ i : Fin n, volume (Ioo (a i) (b i) ×ˢ Ioo (c i) (d i))) =
      ENNReal.ofReal (∑ i : Fin n, (b i - a i) * (d i - c i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hlt i).1.le)
      (sub_nonneg.mpr (hlt i).2.le))]
    exact Finset.sum_congr rfl fun i _ => volume_open_rectangle (hlt i).1.le
  calc
    volume K ≤ volume (⋃ i : Fin n, Ioo (a i) (b i) ×ˢ Ioo (c i) (d i)) := measure_mono hcover
    _ ≤ ∑ i : Fin n, volume (Ioo (a i) (b i) ×ˢ Ioo (c i) (d i)) := by
      simpa only [tsum_fintype] using measure_iUnion_le (μ := volume)
        (fun i : Fin n => Ioo (a i) (b i) ×ˢ Ioo (c i) (d i))
    _ = ENNReal.ofReal (∑ i : Fin n, (b i - a i) * (d i - c i)) := harea
    _ ≤ (e : ℝ≥0∞) := by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hsum.le
    _ < δ := heδ

/-- A compact Lebesgue-null planar set satisfies the finite open rectangle
cover definition of Jordan area zero. -/
theorem hasJordanZeroArea_of_isCompact_of_volume_eq_zero {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hzero : volume K = 0) : HasJordanZeroArea K := by
  classical
  refine ⟨hK.isBounded, ?_⟩
  intro ε hε
  have hε' : 0 < ε / 25 := by positivity
  have hlt : volume K < ENNReal.ofReal (ε / 25) := hzero ▸ ENNReal.ofReal_pos.mpr hε'
  obtain ⟨U, hKU, hU, hμU⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal (ε / 25)) hlt
  have hsmall (x : K) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ closedBall x.val r ⊆ U := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU x.property))
    refine ⟨min (r / 2) 1, lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
    exact (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hball
  choose r hr0 hr1 hrU using hsmall
  obtain ⟨S, _, hdisjoint, hlarge⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (Set.univ : Set K) Subtype.val r 1 (fun x _ => hr1 x) 4 (by norm_num)
  let enlarged (x : S) : Set (ℝ × ℝ) := ball x.val.val (5 * r x.val)
  have hcover : K ⊆ ⋃ x, enlarged x := by
    intro x hx
    let a : K := ⟨x, hx⟩
    obtain ⟨b, hb, h₁⟩ := hlarge a (mem_univ _)
    have hmem : x ∈ closedBall b.val (4 * r b) := h₁ (mem_closedBall_self (hr0 a).le)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, closedBall_subset_ball (by linarith [hr0 b]) hmem⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover enlarged (fun _ => isOpen_ball) hcover
  let n := Fintype.card t
  let e : Fin n ≃ t := (Fintype.equivFin t).symm
  let index (i : Fin n) : K := (e i).val.val
  let center (i : Fin n) : ℝ × ℝ := (index i).val
  let radius (i : Fin n) : ℝ := r (index i)
  have hrad (i : Fin n) : 0 < radius i := hr0 _
  have hballs : Pairwise fun i j : Fin n => Disjoint (closedBall (center i) (radius i))
      (closedBall (center j) (radius j)) := by
    intro i j hij
    refine hdisjoint (e i).val.property (e j).val.property ?_
    intro h
    exact hij (e.injective (Subtype.ext (Subtype.ext h)))
  have hinside : (⋃ i : Fin n, closedBall (center i) (radius i)) ⊆ U :=
    iUnion_subset fun i => hrU (index i)
  have hmass : (∑ i : Fin n, (2 * radius i) ^ 2) < ε / 25 := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε').mp
    have hsum : (∑ i : Fin n, ENNReal.ofReal ((2 * radius i) ^ 2)) =
        ∑ i : Fin n, volume (closedBall (center i) (radius i)) :=
      Finset.sum_congr rfl fun i _ => (volume_closed_square (center i) (hrad i).le).symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (2 * radius i))]
    have hunion : volume (⋃ i : Fin n, closedBall (center i) (radius i)) =
        ∑ i : Fin n, volume (closedBall (center i) (radius i)) := by
      simpa only [tsum_fintype] using measure_iUnion (μ := volume) hballs (fun _ => measurableSet_closedBall)
    rw [hsum, ← hunion]
    exact (measure_mono hinside).trans_lt hμU
  refine ⟨n, fun i => (center i).1 - 5 * radius i, fun i => (center i).1 + 5 * radius i,
    fun i => (center i).2 - 5 * radius i, fun i => (center i).2 + 5 * radius i, ?_, ?_, ?_⟩
  · intro i
    constructor <;> linarith [hrad i]
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hjmem, hxj⟩ := mem_iUnion.mp hj
    let i : Fin n := e.symm ⟨j, hjmem⟩
    have hmem : x ∈ ball (center i) (5 * radius i) := by
      simpa only [center, radius, index, i, Equiv.apply_symm_apply, enlarged] using hxj
    refine mem_iUnion.mpr ⟨i, ?_⟩
    simpa only [← Real.ball_eq_Ioo, ball_prod_same, Prod.mk.eta] using hmem
  · have ha (i : Fin n) : ((center i).1 + 5 * radius i - ((center i).1 - 5 * radius i)) *
        ((center i).2 + 5 * radius i - ((center i).2 - 5 * radius i)) = 25 * (2 * radius i) ^ 2 := by
      ring
    simp only [ha, ← Finset.mul_sum]
    linarith

/-- The compact-set equivalence uses the same open rectangle cover
definition as the textbook. -/
theorem hasJordanZeroArea_iff_volume_eq_zero_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    HasJordanZeroArea K ↔ volume K = 0 :=
  ⟨HasJordanZeroArea.volume_eq_zero, hasJordanZeroArea_of_isCompact_of_volume_eq_zero hK⟩

/-- A compact Jordan-null set has a Jordan-null image under a `C¹` map
defined on an open neighborhood. -/
theorem hasJordanZeroArea_image_of_contDiffOn {T : ℝ × ℝ → ℝ × ℝ} {K U : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hT : ContDiffOn ℝ 1 T U)
    (hzero : HasJordanZeroArea K) : HasJordanZeroArea (T '' K) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  have hcompact := hK.image_of_continuousOn (hT.continuousOn.mono hKU)
  have hdiff : DifferentiableOn ℝ T K := by
    intro x hx
    exact ((hT.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by decide)).differentiableWithinAt
  exact hasJordanZeroArea_of_isCompact_of_volume_eq_zero hcompact
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hzero.volume_eq_zero)

/-- A `C¹` map injective on an open neighborhood with nonzero determinant
maps the boundary of a compact subset onto the boundary of its image. -/
theorem frontier_image_eq_of_contDiffOn_injOn_det_ne_zero
    {T : ℝ × ℝ → ℝ × ℝ} {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hT : ContDiffOn ℝ 1 T U) (hinj : InjOn T U) (hdet : ∀ x ∈ U, (fderiv ℝ T x).det ≠ 0) :
    frontier (T '' K) = T '' frontier K := by
  have hmap (x : ℝ × ℝ) (hx : x ∈ U) : map T (𝓝 x) = 𝓝 (T x) := by
    let L := ((fderiv ℝ T x).toLinearMap.equivOfDetNeZero (hdet x hx)).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt T (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x :=
      (hT.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt (by decide)
    exact hs.map_nhds_eq_of_equiv
  have hinterior : interior (T '' K) = T '' interior K := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := interior_subset hy
      have hxU := hKU hx
      have hpre : T ⁻¹' interior (T '' K) ∈ 𝓝 x :=
        (hT.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds
          (isOpen_interior.mem_nhds hy)
      have hsub : T ⁻¹' interior (T '' K) ∩ U ⊆ K := by
        rintro z ⟨hz, hzU⟩
        obtain ⟨w, hw, hEq⟩ := interior_subset hz
        exact (hinj (hKU hw) hzU hEq) ▸ hw
      exact ⟨x, mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (inter_mem hpre (hU.mem_nhds hxU)) hsub), rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      apply mem_interior_iff_mem_nhds.mpr
      rw [← hmap x (hKU (interior_subset hx))]
      exact image_mem_map (mem_interior_iff_mem_nhds.mp hx)
  have hcompact := hK.image_of_continuousOn (hT.continuousOn.mono hKU)
  simp only [frontier, hK.isClosed.closure_eq, hcompact.isClosed.closure_eq, hinterior]
  exact ((hinj.mono hKU).image_diff_subset interior_subset).symm

/-- The same map preserves compact Jordan regions: the image is compact and
its boundary admits finite open rectangle covers of arbitrarily small area. -/
theorem compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
    {T : ℝ × ℝ → ℝ × ℝ} {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hT : ContDiffOn ℝ 1 T U) (hinj : InjOn T U) (hdet : ∀ x ∈ U, (fderiv ℝ T x).det ≠ 0)
    (hboundary : HasJordanZeroArea (frontier K)) : IsCompact (T '' K) ∧ HasJordanZeroArea (frontier (T '' K)) := by
  refine ⟨hK.image_of_continuousOn (hT.continuousOn.mono hKU), ?_⟩
  rw [frontier_image_eq_of_contDiffOn_injOn_det_ne_zero hK hU hKU hT hinj hdet]
  have hsub : frontier K ⊆ K := frontier_subset_iff_isClosed.mpr hK.isClosed
  exact hasJordanZeroArea_image_of_contDiffOn (hK.of_isClosed_subset isClosed_frontier hsub)
    hU (hsub.trans hKU) hT hboundary

/-- A closed coordinate rectangle is a compact Jordan region. In particular
this covers the parameter squares used in planar substitution. -/
theorem compact_rectangle_and_jordan_null_frontier {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsCompact (Icc a b ×ˢ Icc c d) ∧ HasJordanZeroArea (frontier (Icc a b ×ˢ Icc c d)) := by
  have hcompact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  refine ⟨hcompact, hasJordanZeroArea_of_isCompact_of_volume_eq_zero
    (hcompact.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hcompact.isClosed)) ?_⟩
  rw [frontier_prod_eq, frontier_Icc hab, frontier_Icc hcd,
    isClosed_Icc.closure_eq, isClosed_Icc.closure_eq]
  have hpair (x y : ℝ) : volume ({x, y} : Set ℝ) = 0 := by
    rw [show ({x, y} : Set ℝ) = {x} ∪ {y} by ext z; simp [or_comm]]
    exact measure_union_null (by simp) (by simp)
  apply measure_union_null
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [hpair]
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [hpair]

end

end MathLibrary.Analysis
