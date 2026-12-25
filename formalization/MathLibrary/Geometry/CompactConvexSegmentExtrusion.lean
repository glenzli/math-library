import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace MathLibrary.Geometry

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Pointwise

noncomputable section

section Coordinate

variable {E : Type*}

private def axisSlice (K : Set (ℝ × E)) (y : E) : Set ℝ := (fun x : ℝ => (x, y)) ⁻¹' K

private def closedAxisSegment (E : Type*) [Zero E] (r : ℝ) : Set (ℝ × E) :=
  Set.Icc 0 r ×ˢ {0}

private theorem axis_slice_nonempty_iff (K : Set (ℝ × E)) (y : E) :
    (axisSlice K y).Nonempty ↔ y ∈ Prod.snd '' K := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, y), hx, rfl⟩
  · rintro ⟨⟨x, z⟩, h, rfl⟩
    exact ⟨x, h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem closed_axis_segment_eq {r : ℝ} (hr : 0 ≤ r) :
    closedAxisSegment E r = segment ℝ (0 : ℝ × E) (r, 0) := by
  rcases eq_or_lt_of_le hr with hz | hp
  · subst r
    change Set.Icc 0 0 ×ˢ ({0} : Set E) = segment ℝ (0 : ℝ × E) 0
    rw [segment_same, Set.Icc_self]
    exact Set.singleton_prod_singleton
  rw [segment_eq_image ℝ]
  ext p
  constructor
  · rintro ⟨hx, hy⟩
    have hy0 : p.2 = 0 := Set.mem_singleton_iff.mp hy
    refine ⟨p.1 / r, ⟨div_nonneg hx.1 hr, (div_le_one₀ hp).2 hx.2⟩, ?_⟩
    apply Prod.ext
    · change (1 - p.1 / r) * 0 + (p.1 / r) * r = p.1
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hp.ne']
    · change (1 - p.1 / r) • (0 : E) + (p.1 / r) • (0 : E) = p.2
      simp [hy0]
  · rintro ⟨t, ht, rfl⟩
    change (0 ≤ (1 - t) * 0 + t * r ∧ (1 - t) * 0 + t * r ≤ r) ∧
      (1 - t) • (0 : E) + t • (0 : E) = 0
    have ht' : t * r ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hr
    simp [mul_nonneg ht.1 hr, ht']

omit [NormedSpace ℝ E] in
private theorem axis_slice_compact {K : Set (ℝ × E)} (hK : IsCompact K) (y : E) :
    IsCompact (axisSlice K y) := by
  have hh : axisSlice K y = Prod.fst '' (K ∩ {p | p.2 = y}) := by
    ext a
    constructor
    · intro ha
      exact ⟨(a, y), ⟨ha, rfl⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      change z = y at hz
      subst z
      exact hx
  rw [hh]
  exact (hK.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

private theorem axis_slice_convex {K : Set (ℝ × E)} (hK : Convex ℝ K) (y : E) :
    Convex ℝ (axisSlice K y) := by
  intro a ha b hb s t hs ht hsum
  have h := hK ha hb hs ht hsum
  change ((s • a + t • b, y) : ℝ × E) ∈ K
  have eq : s • (a, y) + t • (b, y) = (s • a + t • b, y) := by
    apply Prod.ext
    · rfl
    · change s • y + t • y = y
      rw [← add_smul, hsum, one_smul]
  exact eq ▸ h

private theorem compact_convex_real_interval {S : Set ℝ} (hS : IsCompact S) (hc : Convex ℝ S)
    (hn : S.Nonempty) : ∃ (a b : ℝ), a ≤ b ∧ S = Set.Icc a b := by
  obtain ⟨a, ha, hal⟩ := hS.exists_isLeast hn
  obtain ⟨b, hb, hbu⟩ := hS.exists_isGreatest hn
  refine ⟨a, b, hal hb, Set.Subset.antisymm (fun x hx => ⟨hal hx, hbu hx⟩) ?_⟩
  exact hc.ordConnected.out ha hb

private theorem sum_right_interval {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    Set.Icc a b + Set.Icc 0 r = Set.Icc a (b + r) := by
  ext x
  constructor
  · rintro ⟨z, hz, t, ht, rfl⟩
    exact ⟨by linarith only [hz.1, ht.1], add_le_add hz.2 ht.2⟩
  · intro hx
    have hz : min x b ∈ Set.Icc a b := ⟨le_min hx.1 hab, min_le_right _ _⟩
    have ht : x - min x b ∈ Set.Icc 0 r := by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      by_cases h : x ≤ b
      · simpa [min_eq_left h] using hr
      · rw [min_eq_right (le_of_not_ge h)]
        linarith only [hx.2]
    exact Set.mem_add.mpr ⟨min x b, hz, x - min x b, ht, by ring⟩

omit [NormedSpace ℝ E] in
private theorem axis_slice_sum (K : Set (ℝ × E)) (r : ℝ) (y : E) :
    axisSlice (K + closedAxisSegment E r) y = axisSlice K y + Set.Icc 0 r := by
  ext x
  constructor
  · rintro ⟨⟨a, u⟩, ha, ⟨b, v⟩, ⟨hb, hv⟩, h⟩
    have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
    subst v
    have hu : u = y := by simpa using congrArg Prod.snd h
    subst u
    exact Set.mem_add.mpr ⟨a, ha, b, hb, congrArg Prod.fst h⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Set.mem_add.mpr ⟨(a, y), ha, (b, 0), ⟨hb, rfl⟩, Prod.ext rfl (add_zero _)⟩

private theorem axis_slice_volume (K : Set (ℝ × E)) (hK : IsCompact K) (hc : Convex ℝ K)
    {r : ℝ} (hr : 0 ≤ r) (y : E) :
    volume (axisSlice (K + closedAxisSegment E r) y) =
      volume (axisSlice K y) + (Prod.snd '' K).indicator (fun _ => ENNReal.ofReal r) y := by
  classical
  rw [axis_slice_sum]
  by_cases hy : y ∈ Prod.snd '' K
  · obtain ⟨a, b, hab, h⟩ := compact_convex_real_interval (axis_slice_compact hK y)
      (axis_slice_convex hc y) ((axis_slice_nonempty_iff K y).2 hy)
    rw [h, sum_right_interval hab hr, Set.indicator_of_mem hy, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hab) hr]
    congr 1
    ring
  · have he : axisSlice K y = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt (axis_slice_nonempty_iff K y).1 hy)
    simp [he, Set.indicator_of_notMem hy]

variable [MeasurableSpace E] [BorelSpace E]

/-- Adding a coordinate segment increases the volume by its length times the
volume of the projected set, also when some or all of the old slices are singletons. -/
theorem compact_convex_coordinate_extrusion (μ : Measure E) [SigmaFinite μ] (K : Set (ℝ × E))
    (hK : IsCompact K) (hc : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    (volume.prod μ) (K + segment ℝ (0 : ℝ × E) (r, 0)) =
      (volume.prod μ) K + ENNReal.ofReal r * μ (Prod.snd '' K) := by
  classical
  rw [← closed_axis_segment_eq hr]
  have hSeg : IsCompact (closedAxisSegment E r) := isCompact_Icc.prod isCompact_singleton
  have hmeas : MeasurableSet (K + closedAxisSegment E r) := (hK.add hSeg).measurableSet
  have hproj : MeasurableSet (Prod.snd '' K) := (hK.image continuous_snd).measurableSet
  have hf : Measurable (fun y : E => volume (axisSlice K y)) :=
    measurable_measure_prodMk_right hK.measurableSet
  rw [Measure.prod_apply_symm hmeas, Measure.prod_apply_symm hK.measurableSet]
  change (∫⁻ y, volume (axisSlice (K + closedAxisSegment E r) y) ∂μ) =
    (∫⁻ y, volume (axisSlice K y) ∂μ) + ENNReal.ofReal r * μ (Prod.snd '' K)
  simp_rw [axis_slice_volume K hK hc hr]
  rw [lintegral_add_left hf, lintegral_indicator hproj, setLIntegral_const]

end Coordinate

section Direction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def unitLineIsometry (v : E) (hv : v ≠ 0) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v) := by
  let K := ℝ ∙ v
  let u := ‖v‖⁻¹ • v
  let k : ℝ →ₗᵢ[ℝ] K :=
    { toLinearMap := (LinearMap.toSpanSingleton ℝ E u).codRestrict K (fun a =>
        K.smul_mem a (K.smul_mem _ (Submodule.mem_span_singleton_self v)))
      norm_map' := fun a => by
        change ‖a • (‖v‖⁻¹ • v)‖ = ‖a‖
        rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs ‖v‖,
          abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one] }
  apply LinearIsometryEquiv.ofSurjective k
  intro x
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  refine ⟨a * ‖v‖, Subtype.ext ?_⟩
  change (a * ‖v‖) • (‖v‖⁻¹ • v) = x.val
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one, ha]

private theorem unit_line_isometry_norm_vector (v : E) (hv : v ≠ 0) :
    unitLineIsometry v hv ‖v‖ = ⟨v, Submodule.mem_span_singleton_self v⟩ := by
  apply Subtype.ext
  change ‖v‖ • (‖v‖⁻¹ • v) = v
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

variable [FiniteDimensional ℝ E]

private abbrev PerpEuclidean (v : E) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ))

private def standardPerpFrame (v : E) : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] PerpEuclidean v :=
  (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).repr

/-- The orthogonal projection expressed in coordinates of an orthonormal basis. -/
def directionalOrthogonalProjection (v x : E) : PerpEuclidean v :=
  standardPerpFrame v ((ℝ ∙ v)ᗮ.orthogonalProjection x)

theorem directional_projection_dimension (v : E) (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ + 1 = Module.finrank ℝ E := by
  have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv, add_comm] at h
  exact h

/-- Compact sets in the orthogonal complement have the same volume in every
orthonormal coordinate frame. -/
theorem directional_perp_volume_in_frame {ι : Type*} [Fintype ι]
    (v : E) (b : OrthonormalBasis ι ℝ (ℝ ∙ v)ᗮ) (S : Set (ℝ ∙ v)ᗮ) (hS : IsCompact S) :
    volume (b.repr '' S) = volume (standardPerpFrame v '' S) := by
  let e := (standardPerpFrame v).symm.trans b.repr
  have hm : MeasurableSet (b.repr '' S) := (hS.image b.repr.continuous).measurableSet
  have heq : e '' (standardPerpFrame v '' S) = b.repr '' S := by
    rw [Set.image_image]
    congr 1
    funext x
    exact congrArg b.repr ((standardPerpFrame v).symm_apply_apply x)
  rw [← e.measurePreserving.measure_preimage (hm.nullMeasurableSet), ← heq,
    Set.preimage_image_eq _ e.injective]

omit [FiniteDimensional ℝ E] in
theorem perpendicular_projection_closed_ball (v : E) (r : ℝ) :
    (ℝ ∙ v)ᗮ.orthogonalProjection '' Metric.closedBall (0 : E) r =
      Metric.closedBall (0 : (ℝ ∙ v)ᗮ) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply Metric.mem_closedBall.mpr
    change dist (((ℝ ∙ v)ᗮ.orthogonalProjection x : (ℝ ∙ v)ᗮ) : E) 0 ≤ r
    rw [dist_zero_right]
    exact ((ℝ ∙ v)ᗮ.norm_orthogonalProjection_apply_le x).trans
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  · intro hy
    have hd : dist y.val 0 ≤ r := Metric.mem_closedBall.mp hy
    exact ⟨y.val, Metric.mem_closedBall.mpr hd, Submodule.orthogonalProjection_mem_subspace_eq_self y⟩

omit [FiniteDimensional ℝ E] in
/-- Projection of a zonotope rounded by a ball gives the zonotope of the
projected generators rounded by the corresponding ball in the subspace. -/
theorem perpendicular_projection_rounded_zonotope {ι : Type*} [Fintype ι] (v : E)
    (generators : ι → E) (r : ℝ) :
    (ℝ ∙ v)ᗮ.orthogonalProjection ''
        ((∑ i, segment ℝ 0 (generators i)) + r • Metric.closedBall (0 : E) 1) =
      (∑ i, segment ℝ 0 ((ℝ ∙ v)ᗮ.orthogonalProjection (generators i))) +
        r • Metric.closedBall (0 : (ℝ ∙ v)ᗮ) 1 := by
  classical
  let p := (ℝ ∙ v)ᗮ.orthogonalProjection.toLinearMap
  have hSum (s : Finset ι) : p '' (∑ i ∈ s, segment ℝ 0 (generators i)) =
      ∑ i ∈ s, segment ℝ 0 (p (generators i)) := by
    induction s using Finset.induction_on with
    | empty => simp [← Set.singleton_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Set.image_add p, ih]
      congr 1
      have hs := image_segment ℝ p.toAffineMap (0 : E) (generators i)
      change p '' segment ℝ 0 (generators i) = segment ℝ (p 0) (p (generators i)) at hs
      rw [map_zero] at hs
      exact hs
  change p '' ((∑ i, segment ℝ 0 (generators i)) + r • Metric.closedBall (0 : E) 1) = _
  have hE : r • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) ‖r‖ := smul_unitClosedBall r
  have hH : r • Metric.closedBall (0 : (ℝ ∙ v)ᗮ) 1 =
      Metric.closedBall (0 : (ℝ ∙ v)ᗮ) ‖r‖ := smul_unitClosedBall r
  rw [Set.image_add p, hSum, hE, hH]
  change _ + (ℝ ∙ v)ᗮ.orthogonalProjection '' Metric.closedBall (0 : E) ‖r‖ = _
  rw [perpendicular_projection_closed_ball]
  rfl

private def directionalHilbertCoordinates (v : E) (hv : v ≠ 0) :
    E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × PerpEuclidean v) :=
  (ℝ ∙ v).orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdCongr 2
    (unitLineIsometry v hv).symm (standardPerpFrame v))

private def directionalLinearCoordinates (v : E) (hv : v ≠ 0) : E ≃ₗ[ℝ] ℝ × PerpEuclidean v :=
  (directionalHilbertCoordinates v hv).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)

private theorem directional_linear_coordinates_apply (v : E) (hv : v ≠ 0) (x : E) :
    directionalLinearCoordinates v hv x =
      ((unitLineIsometry v hv).symm ((ℝ ∙ v).orthogonalProjection x), directionalOrthogonalProjection v x) := by
  unfold directionalLinearCoordinates directionalHilbertCoordinates
  rw [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.trans_apply,
    Submodule.orthogonalDecomposition_apply]
  rfl

private theorem directional_linear_coordinates_direction (v : E) (hv : v ≠ 0) :
    directionalLinearCoordinates v hv v = (‖v‖, 0) := by
  have hm : v ∈ ℝ ∙ v := Submodule.mem_span_singleton_self v
  have hK : (ℝ ∙ v).orthogonalProjection v = ⟨v, hm⟩ :=
    Submodule.orthogonalProjection_mem_subspace_eq_self ⟨v, hm⟩
  rw [directional_linear_coordinates_apply, hK, ← unit_line_isometry_norm_vector v hv,
    LinearIsometryEquiv.symm_apply_apply, directionalOrthogonalProjection,
    Submodule.orthogonalProjection_orthogonalComplement_singleton_eq_zero, map_zero]

variable [MeasurableSpace E] [BorelSpace E]

private def directionalMeasurableCoordinates (v : E) (hv : v ≠ 0) : E ≃ᵐ ℝ × PerpEuclidean v :=
  (directionalHilbertCoordinates v hv).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

private theorem directional_measurable_preserves_volume (v : E) (hv : v ≠ 0) :
    MeasurePreserving (directionalMeasurableCoordinates v hv) :=
  (WithLp.volume_preserving_ofLp ℝ (PerpEuclidean v)).comp (directionalHilbertCoordinates v hv).measurePreserving

private theorem directional_volume_image (v : E) (hv : v ≠ 0) {S : Set E} (hS : MeasurableSet S) :
    volume (directionalLinearCoordinates v hv '' S) = volume S := by
  let e := directionalMeasurableCoordinates v hv
  change volume (e '' S) = volume S
  have hi : MeasurableSet (e '' S) := e.measurableSet_image.mpr hS
  rw [← (directional_measurable_preserves_volume v hv).measure_preimage hi.nullMeasurableSet,
    Set.preimage_image_eq _ e.injective]

/-- The volume gained by extrusion in any nonzero direction is the length
times the Lebesgue volume of the true orthogonal projection. -/
theorem compact_convex_segment_extrusion (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (v : E) (hv : v ≠ 0) :
    volume (K + segment ℝ 0 v) =
      volume K + ENNReal.ofReal ‖v‖ * volume (directionalOrthogonalProjection v '' K) := by
  let e := directionalLinearCoordinates v hv
  have hseg : IsCompact (segment ℝ (0 : E) v) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hs : MeasurableSet (K + segment ℝ 0 v) := (hK.add hseg).measurableSet
  have hK' : IsCompact (e '' K) := hK.image e.continuous_of_finiteDimensional
  have hc' : Convex ℝ (e '' K) := hc.linear_image e.toLinearMap
  have he : e '' segment ℝ 0 v = segment ℝ 0 (‖v‖, 0) := by
    change e.toLinearMap.toAffineMap '' segment ℝ 0 v = segment ℝ 0 (‖v‖, 0)
    rw [image_segment]
    change segment ℝ (e 0) (e v) = _
    rw [map_zero, directional_linear_coordinates_direction]
  have hproj : Prod.snd '' (e '' K) = directionalOrthogonalProjection v '' K := by
    rw [Set.image_image]
    congr 1
    funext x
    exact congrArg Prod.snd (directional_linear_coordinates_apply v hv x)
  calc
    volume (K + segment ℝ 0 v) = volume (e '' (K + segment ℝ 0 v)) := (directional_volume_image v hv hs).symm
    _ = volume (e '' K + segment ℝ 0 (‖v‖, 0)) := by rw [Set.image_add e, he]
    _ = volume (e '' K) + ENNReal.ofReal ‖v‖ * volume (Prod.snd '' (e '' K)) :=
      compact_convex_coordinate_extrusion volume (e '' K) hK' hc' (norm_nonneg v)
    _ = _ := by rw [directional_volume_image v hv hK.measurableSet, hproj]

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension one a nonempty projected set is a point of zero-dimensional volume one. -/
theorem directional_projection_volume_dim_one (v : E) (hv : v ≠ 0) (hDim : Module.finrank ℝ E = 1)
    {K : Set E} (hne : K.Nonempty) : volume (directionalOrthogonalProjection v '' K) = 1 := by
  have hzero : Module.finrank ℝ (ℝ ∙ v)ᗮ = 0 := by
    have eq := directional_projection_dimension v hv
    omega
  letI : IsEmpty (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ)) := ⟨fun i => by
    have hi := i.isLt
    omega⟩
  have hmem : (0 : PerpEuclidean v) ∈ directionalOrthogonalProjection v '' K := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    ext i
    exact isEmptyElim i
  rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem hmem]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compact_convex_segment_extrusion_zero (K : Set E) :
    K + segment ℝ (0 : E) 0 = K := by
  rw [segment_same, Set.singleton_zero, add_zero]

end Direction

section Zonotope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski sum of the segments from zero to the listed vectors. -/
def zonotopeOfGenerators : List E → Set E
  | [] => 0
  | v :: vs => segment ℝ 0 v + zonotopeOfGenerators vs

theorem zonotopeOfGenerators_eq_sum (vs : List E) :
    zonotopeOfGenerators vs = ∑ i : Fin vs.length, segment ℝ 0 (vs.get i) := by
  induction vs with
  | nil =>
    exact (Fin.sum_univ_zero (fun i : Fin 0 => segment ℝ (0 : E) (([] : List E).get i))).symm
  | cons v vs ih =>
    change zonotopeOfGenerators (v :: vs) =
      ∑ i : Fin (vs.length + 1), segment ℝ 0 ((v :: vs).get i)
    rw [Fin.sum_univ_succ]
    change segment ℝ 0 v + zonotopeOfGenerators vs = segment ℝ 0 v +
      ∑ i : Fin vs.length, segment ℝ 0 (vs.get i)
    rw [ih]

theorem zero_mem_zonotopeOfGenerators (vs : List E) : (0 : E) ∈ zonotopeOfGenerators vs := by
  induction vs with
  | nil => rw [zonotopeOfGenerators, ← Set.singleton_zero]; exact Set.mem_singleton 0
  | cons v vs ih =>
    simpa only [zonotopeOfGenerators, zero_add] using
      Set.add_mem_add (left_mem_segment ℝ (0 : E) v) ih

theorem zonotope_compact_convex (vs : List E) :
    IsCompact (zonotopeOfGenerators vs) ∧ Convex ℝ (zonotopeOfGenerators vs) := by
  induction vs with
  | nil =>
    rw [zonotopeOfGenerators, ← Set.singleton_zero]
    exact ⟨isCompact_singleton, convex_singleton _⟩
  | cons v vs ih =>
    have hs : IsCompact (segment ℝ (0 : E) v) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact ⟨hs.add ih.1, (convex_segment (𝕜 := ℝ) (0 : E) v).add ih.2⟩

private theorem zonotope_image_linear {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : E →ₗ[ℝ] F) (vs : List E) : p '' zonotopeOfGenerators vs = zonotopeOfGenerators (vs.map p) := by
  induction vs with
  | nil => simp [zonotopeOfGenerators, ← Set.singleton_zero]
  | cons v vs ih =>
    change p '' (segment ℝ 0 v + zonotopeOfGenerators vs) =
      segment ℝ 0 (p v) + zonotopeOfGenerators (vs.map p)
    rw [Set.image_add p, ih]
    congr 1
    have h := image_segment ℝ p.toAffineMap (0 : E) v
    change p '' segment ℝ 0 v = segment ℝ (p 0) (p v) at h
    simpa only [map_zero] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem projected_zonotope_ball (v : E) (vs : List E) (r : ℝ) :
    directionalOrthogonalProjection v '' (zonotopeOfGenerators vs + r • Metric.closedBall 0 1) =
      zonotopeOfGenerators (vs.map (directionalOrthogonalProjection v)) +
        r • Metric.closedBall (0 : PerpEuclidean v) 1 := by
  let p := (standardPerpFrame v).toLinearMap.comp (ℝ ∙ v)ᗮ.orthogonalProjection.toLinearMap
  change p '' (zonotopeOfGenerators vs + r • Metric.closedBall 0 1) =
    zonotopeOfGenerators (vs.map p) + r • Metric.closedBall (0 : PerpEuclidean v) 1
  have hE : r • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) ‖r‖ := smul_unitClosedBall r
  have hF : r • Metric.closedBall (0 : PerpEuclidean v) 1 =
      Metric.closedBall (0 : PerpEuclidean v) ‖r‖ := smul_unitClosedBall r
  rw [Set.image_add p, zonotope_image_linear, hE, hF]
  congr 1
  change (fun x : E => (standardPerpFrame v) ((ℝ ∙ v)ᗮ.orthogonalProjection x)) ''
    Metric.closedBall (0 : E) ‖r‖ = _
  rw [← Set.image_image (⇑(standardPerpFrame v)) (⇑((ℝ ∙ v)ᗮ.orthogonalProjection)),
    perpendicular_projection_closed_ball]
  simpa only [map_zero] using (standardPerpFrame v).image_closedBall (0 : (ℝ ∙ v)ᗮ) ‖r‖

/-- The actual rounded volume recursion after appending a nonzero generator.
The second summand is measured in the true orthogonal complement. -/
theorem rounded_zonotope_cons_volume (vs : List E) (v : E) (hv : v ≠ 0) (r : ℝ) :
    volume (zonotopeOfGenerators (v :: vs) + r • Metric.closedBall 0 1) =
      volume (zonotopeOfGenerators vs + r • Metric.closedBall 0 1) + ENNReal.ofReal ‖v‖ *
        volume (zonotopeOfGenerators (vs.map (directionalOrthogonalProjection v)) +
          r • Metric.closedBall (0 : PerpEuclidean v) 1) := by
  have hbody : zonotopeOfGenerators (v :: vs) + r • Metric.closedBall 0 1 =
      (zonotopeOfGenerators vs + r • Metric.closedBall 0 1) + segment ℝ 0 v := by
    change (segment ℝ 0 v + zonotopeOfGenerators vs) + r • Metric.closedBall 0 1 = _
    rw [add_comm (segment ℝ (0 : E) v) (zonotopeOfGenerators vs), add_assoc,
      add_comm (segment ℝ (0 : E) v) (r • Metric.closedBall (0 : E) 1), ← add_assoc]
  have hc : IsCompact (r • Metric.closedBall (0 : E) 1) := by
    rw [smul_unitClosedBall]
    exact isCompact_closedBall _ _
  have hvx : Convex ℝ (r • Metric.closedBall (0 : E) 1) := by
    rw [smul_unitClosedBall]
    exact convex_closedBall _ _
  rw [hbody, compact_convex_segment_extrusion _ ((zonotope_compact_convex vs).1.add hc)
    ((zonotope_compact_convex vs).2.add hvx) v hv, projected_zonotope_ball]

end Zonotope

end
end MathLibrary.Geometry
