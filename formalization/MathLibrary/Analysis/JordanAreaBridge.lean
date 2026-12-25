import MathLibrary.Analysis.JordanNullSets
import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Jordan area and Lebesgue volume

On a compact planar set with Jordan-null boundary, the rectangle Riemann
integral of the indicator is the product Lebesgue volume. A constant gauge
controls every finite tagged partition into axis-parallel boxes.
-/

open Set Metric MeasureTheory BoxIntegral
open scoped ENNReal NNReal

namespace MathLibrary.Analysis

noncomputable section

private theorem box_interior_subset {ι : Type*} [Fintype ι] (I : Box ι) :
    interior I.Icc ⊆ (I : Set (ι → ℝ)) := by
  rw [Box.Icc_eq_pi, interior_pi_set (finite_univ), Box.coe_eq_pi]
  exact Set.pi_mono fun _ _ => by rw [interior_Icc]; exact Ioo_subset_Ioc_self

private theorem integralSum_indicator_one {ι : Type*} [Fintype ι] {I : Box ι}
    (S : Set (ι → ℝ)) (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] (π : TaggedPrepartition I) :
    integralSum (S.indicator fun _ => (1 : ℝ)) μ.toBoxAdditive.toSMul π =
      μ.real ((π.filter (π.tag · ∈ S)).iUnion) := by
  classical
  rw [← TaggedPrepartition.iUnion_toPrepartition, Prepartition.measure_iUnion_toReal]
  change _ = ∑ J ∈ (π.toPrepartition.filter (π.tag · ∈ S)).boxes, μ.real J
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
    Set.indicator_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Prepartition.filter_boxes]

private theorem indicator_has_riemann_integral_of_compact_of_null_frontier {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] [Measure.OuterRegular μ]
    {S : Set (ι → ℝ)} (I : Box ι) (hS : IsCompact S) (hinside : S ⊆ I.Icc)
    (hfrontier : μ (frontier S) = 0) :
    HasIntegral I IntegrationParams.Riemann (S.indicator fun _ => (1 : ℝ))
      μ.toBoxAdditive.toSMul (μ.real S) := by
  classical
  apply hasIntegral_iff.mpr
  intro ε hε
  have hεenn : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hSfin : μ S ≠ ∞ := hS.measure_lt_top.ne
  obtain ⟨U, hSU, hUopen, hμU⟩ := S.exists_isOpen_lt_of_lt (μ S + ENNReal.ofReal ε)
    (ENNReal.lt_add_right hSfin hεenn.ne')
  have hUfin : μ U ≠ ∞ := hμU.ne_top
  obtain ⟨V, hFV, hVopen, hμV⟩ := (frontier S).exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (by rw [hfrontier]; exact hεenn)
  have hVfin : μ V ≠ ∞ := hμV.ne_top
  let F := S \ V
  have hF : IsCompact F := hS.diff hVopen
  have hFfin : μ F ≠ ∞ := hF.measure_lt_top.ne
  have hFinside : F ⊆ interior S := by
    intro x hx
    by_contra h
    exact hx.2 (hFV ⟨subset_closure hx.1, h⟩)
  have hSsubset : S ⊆ F ∪ V := by
    intro x hx
    by_cases h : x ∈ V
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hFbound : μ.real S ≤ μ.real F + ε := by
    have hsub := measureReal_mono (μ := μ) hSsubset (measure_union_lt_top hFfin.lt_top hVfin.lt_top).ne
    exact hsub.trans ((measureReal_union_le F V).trans
      (add_le_add (le_refl _) (ENNReal.toReal_lt_of_lt_ofReal hμV).le))
  have hUbound : μ.real U ≤ μ.real S + ε := by
    have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSfin, ENNReal.ofReal_ne_top⟩) hμU.le
    rwa [ENNReal.toReal_add hSfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hsum
  obtain ⟨u, hu, hUδ⟩ := hS.exists_cthickening_subset_open hUopen hSU
  obtain ⟨v, hv, hFδ⟩ := hF.exists_cthickening_subset_open isOpen_interior hFinside
  let δ := min u v
  have hδ : 0 < δ := lt_min hu hv
  have hUpper : cthickening δ S ⊆ U := (cthickening_mono (min_le_left u v) S).trans hUδ
  have hLower : cthickening δ F ⊆ interior S := (cthickening_mono (min_le_right u v) F).trans hFδ
  refine ⟨fun _ _ => ⟨δ, hδ⟩, fun _ _ _ => rfl, ?_⟩
  intro c π hπ hπp
  let A := (π.filter (π.tag · ∈ S)).iUnion
  have hAU : A ⊆ U := by
    simp only [A, TaggedPrepartition.iUnion_def, iUnion_subset_iff, TaggedPrepartition.mem_filter, and_imp]
    intro J hJ htag x hx
    exact hUpper (closedBall_subset_cthickening htag δ (hπ.1 J hJ (Box.coe_subset_Icc hx)))
  have hFA : F ⊆ A := by
    intro x hx
    have hxI : x ∈ (I : Set (ι → ℝ)) := (box_interior_subset I) ((interior_mono hinside) (hFinside hx))
    obtain ⟨J, hJ, hxJ⟩ := hπp x hxI
    have hxtag : dist x (π.tag J) ≤ δ := hπ.1 J hJ (Box.coe_subset_Icc hxJ)
    have htag : π.tag J ∈ S := interior_subset (hLower (closedBall_subset_cthickening hx δ
      (by rw [mem_closedBall, dist_comm]; exact hxtag)))
    change x ∈ (π.filter (π.tag · ∈ S)).iUnion
    rw [TaggedPrepartition.mem_iUnion]
    exact ⟨J, by rw [TaggedPrepartition.mem_filter]; exact ⟨hJ, htag⟩, hxJ⟩
  have hAfin : μ A ≠ ∞ := measure_ne_top_of_subset hAU hUfin
  rw [integralSum_indicator_one, Real.dist_eq, abs_le]
  change -ε ≤ μ.real A - μ.real S ∧ μ.real A - μ.real S ≤ ε
  constructor
  · linarith [measureReal_mono (μ := μ) hFA hAfin]
  · linarith [measureReal_mono (μ := μ) hAU hUfin]

/-- The area of `K` according to the rectangle Riemann integral of its
indicator, computed in the coordinates `(x 0, x 1)` of a bounding box. -/
def jordanAreaOnBox (I : Box (Fin 2)) (K : Set (ℝ × ℝ)) : ℝ :=
  BoxIntegral.integral I IntegrationParams.Riemann
    (((Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K).indicator fun _ => (1 : ℝ))
    (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul

/-- The indicator of a compact Jordan region is Riemann integrable on
every bounding rectangle and its integral is exactly its Lebesgue volume. -/
theorem has_riemann_integral_indicator_of_compact_jordan {K : Set (ℝ × ℝ)}
    (I : Box (Fin 2)) (hK : IsCompact K) (hfrontier : HasJordanZeroArea (frontier K))
    (hbox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc) :
    HasIntegral I IntegrationParams.Riemann
      (((Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K).indicator fun _ => (1 : ℝ))
      (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul (volume.real K) := by
  let coords := Homeomorph.finTwoArrow (X := ℝ)
  let μ : Measure (Fin 2 → ℝ) := volume
  letI : Measure.OuterRegular μ := by dsimp [μ]; infer_instance
  have hpres : MeasurePreserving coords μ (volume : Measure (ℝ × ℝ)) := volume_preserving_finTwoArrow ℝ
  have hμK : μ.real (coords ⁻¹' K) = volume.real K := by
    exact congrArg ENNReal.toReal (hpres.measure_preimage hK.isClosed.measurableSet.nullMeasurableSet)
  have hμF : μ (frontier (coords ⁻¹' K)) = 0 := by
    have hMF : MeasurableSet (frontier K) := isClosed_frontier.measurableSet
    rw [← coords.preimage_frontier, hpres.measure_preimage hMF.nullMeasurableSet, hfrontier.volume_eq_zero]
  change HasIntegral I IntegrationParams.Riemann ((coords ⁻¹' K).indicator fun _ => (1 : ℝ))
    μ.toBoxAdditive.toSMul (volume.real K)
  rw [← hμK]
  exact indicator_has_riemann_integral_of_compact_of_null_frontier μ I (coords.isCompact_preimage.mpr hK)
    hbox hμF

/-- Jordan area equals planar Lebesgue volume on compact Jordan regions. -/
theorem jordanAreaOnBox_eq_volume_of_compact_jordan {K : Set (ℝ × ℝ)}
    (I : Box (Fin 2)) (hK : IsCompact K) (hfrontier : HasJordanZeroArea (frontier K))
    (hbox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc) : jordanAreaOnBox I K = volume.real K :=
  (has_riemann_integral_indicator_of_compact_jordan I hK hfrontier hbox).integral_eq

/-- Every compact planar set is contained in a nondegenerate coordinate box. -/
theorem exists_bounding_box_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ I : Box (Fin 2), (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc := by
  have hpre := (Homeomorph.finTwoArrow (X := ℝ)).isCompact_preimage.mpr hK
  obtain ⟨r, hr, hbound⟩ := hpre.isBounded.subset_closedBall_lt 0 (0 : Fin 2 → ℝ)
  let I : Box (Fin 2) := ⟨fun _ => -r, fun _ => r, fun _ => by linarith⟩
  refine ⟨I, ?_⟩
  intro x hx
  have hx' : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hbound hx
  rw [Box.Icc_eq_pi]
  intro i _
  change -r ≤ x i ∧ x i ≤ r
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hx')

/-- The rectangle used to compute the area may be any bounding rectangle. -/
theorem jordanAreaOnBox_congr_bounding_box {K : Set (ℝ × ℝ)} {I J : Box (Fin 2)}
    (hK : IsCompact K) (hfrontier : HasJordanZeroArea (frontier K))
    (hI : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc)
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ J.Icc) :
    jordanAreaOnBox I K = jordanAreaOnBox J K := by
  rw [jordanAreaOnBox_eq_volume_of_compact_jordan I hK hfrontier hI,
    jordanAreaOnBox_eq_volume_of_compact_jordan J hK hfrontier hJ]

/-- The normalized square bounds hold for Jordan area of the image, measured
by the Riemann integral on any bounding rectangle. The normalization and
Lipschitz estimate for the error are hypotheses. -/
theorem jordan_area_bounds_of_normalized_square
    {T : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hT : ContDiffOn ℝ 1 T U) (hinj : InjOn T U) (hdet : ∀ x ∈ U, (fderiv ℝ T x).det ≠ 0)
    (a : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) (hQU : closedBall a r ⊆ U)
    (E : ℝ × ℝ → ℝ × ℝ) (η : ℝ≥0) (hη : η < 1) (hzero : E 0 = 0)
    (hE : LipschitzOnWith η E (closedBall 0 r))
    (hnormalize : ∀ y ∈ closedBall 0 r, T (a + y) = T a + fderiv ℝ T a (y + E y))
    (I : Box (Fin 2)) (hbox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' (T '' closedBall a r) ⊆ I.Icc) :
    |(fderiv ℝ T a).det| * (1 - (η : ℝ)) ^ 2 * (2 * r) ^ 2 ≤ jordanAreaOnBox I (T '' closedBall a r) ∧
      jordanAreaOnBox I (T '' closedBall a r) ≤ |(fderiv ℝ T a).det| * (1 + (η : ℝ)) ^ 2 * (2 * r) ^ 2 := by
  have hQfrontier : HasJordanZeroArea (frontier (closedBall a r)) := by
    obtain ⟨x, y⟩ := a
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
    exact (compact_rectangle_and_jordan_null_frontier (by linarith : x - r ≤ x + r)
      (by linarith : y - r ≤ y + r)).2
  obtain ⟨hK, hKfrontier⟩ := compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
    (isCompact_closedBall (x := a) (r := r)) hU hQU hT hinj hdet hQfrontier
  rw [jordanAreaOnBox_eq_volume_of_compact_jordan I hK hKfrontier hbox]
  have htranslate : (fun y => a + y) '' closedBall 0 r = closedBall a r := by
    simpa only [IsometryEquiv.addLeft_apply, add_zero] using (IsometryEquiv.addLeft a).image_closedBall 0 r
  have himage : (fun y => T a + fderiv ℝ T a (y + E y)) '' closedBall 0 r = T '' closedBall a r := by
    rw [← htranslate, image_image]
    exact image_congr fun y hy => (hnormalize y hy).symm
  obtain ⟨hlo, hhi⟩ := normalized_square_affine_volume_bounds E r hr η hη hzero hE (fderiv ℝ T a) (T a)
  rw [himage] at hlo hhi
  constructor
  · simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity :
      0 ≤ |(fderiv ℝ T a).det| * (1 - (η : ℝ)) ^ 2 * (2 * r) ^ 2)] using
      ENNReal.toReal_mono hK.measure_lt_top.ne hlo
  · simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity :
      0 ≤ |(fderiv ℝ T a).det| * (1 + (η : ℝ)) ^ 2 * (2 * r) ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi

end

end MathLibrary.Analysis
