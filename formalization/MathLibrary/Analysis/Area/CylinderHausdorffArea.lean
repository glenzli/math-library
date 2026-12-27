import MathLibrary.Analysis.Area.CylinderParameterization
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.Analysis.CylinderHausdorffArea

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Real Topology

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

private theorem patch_lipschitz_bounds {f : Plane → Space} {A : Plane →L[ℝ] Space}
    {s : Set Plane} {δ : ℝ≥0} (hδ : (δ : ℝ) ≤ 1 / 2)
    (hA : ∀ x, ‖A x‖ = ‖x‖) (hf : ApproximatesLinearOn f A s δ) :
    LipschitzWith (1 + 2 * δ) (s.restrict f) ∧
      AntilipschitzWith (1 + 2 * δ) (s.restrict f) := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x) (f y) ≤ (↑(1 + 2 * δ : ℝ≥0) : ℝ) * dist (x : Plane) y
    simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat]
    have hError := hf x x.prop y y.prop
    have hTri := norm_add_le (f x - f y - A ((x : Plane) - y)) (A ((x : Plane) - y))
    rw [sub_add_cancel, hA] at hTri
    nlinarith only [hTri, hError, mul_nonneg δ.coe_nonneg (norm_nonneg ((x : Plane) - y))]
  · apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist (x : Plane) y ≤ (↑(1 + 2 * δ : ℝ≥0) : ℝ) * dist (f x) (f y)
    simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat]
    have hError := hf x x.prop y y.prop
    have hTri := norm_sub_le (f x - f y) (f x - f y - A ((x : Plane) - y))
    rw [sub_sub_cancel, hA] at hTri
    have hBound : (1 - (δ : ℝ)) * ‖(x : Plane) - y‖ ≤ ‖f x - f y‖ := by linarith
    have hConst : (1 : ℝ) ≤ (1 + 2 * (δ : ℝ)) * (1 - (δ : ℝ)) := by
      have hProd := mul_nonneg δ.coe_nonneg (show 0 ≤ 1 - 2 * (δ : ℝ) by linarith)
      nlinarith only [hProd]
    calc
      ‖(x : Plane) - y‖ = 1 * ‖(x : Plane) - y‖ := (one_mul _).symm
      _ ≤ ((1 + 2 * (δ : ℝ)) * (1 - (δ : ℝ))) * ‖(x : Plane) - y‖ :=
        mul_le_mul_of_nonneg_right hConst (norm_nonneg _)
      _ = (1 + 2 * (δ : ℝ)) * ((1 - (δ : ℝ)) * ‖(x : Plane) - y‖) := mul_assoc _ _ _
      _ ≤ (1 + 2 * (δ : ℝ)) * ‖f x - f y‖ :=
        mul_le_mul_of_nonneg_left hBound (by positivity)

private theorem patch_measure_bounds {f : Plane → Space} {A : Plane →L[ℝ] Space}
    {s : Set Plane} {δ : ℝ≥0} (hδ : (δ : ℝ) ≤ 1 / 2)
    (hA : ∀ x, ‖A x‖ = ‖x‖) (hf : ApproximatesLinearOn f A s δ) :
    μH[2] (f '' s) ≤ (↑(1 + 2 * δ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) * μH[2] s ∧
      μH[2] s ≤ (↑(1 + 2 * δ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) * μH[2] (f '' s) := by
  obtain ⟨hLip, hAnti⟩ := patch_lipschitz_bounds hδ hA hf
  have hSourceImage : ((↑) : s → Plane) '' univ = s := by
    rw [image_univ, Subtype.range_coe_subtype]
    rfl
  have hSource : (μH[2] : Measure s) univ = μH[2] s := by
    have hIso : Isometry ((↑) : s → Plane) := isometry_subtype_coe
    calc
      _ = μH[2] (((↑) : s → Plane) '' univ) :=
        (hIso.hausdorffMeasure_image (d := 2) (Or.inl (by norm_num)) univ).symm
      _ = _ := by rw [hSourceImage]
  have hTarget : (s.restrict f) '' univ = f '' s := by
    calc
      _ = f '' (((↑) : s → Plane) '' univ) := by rw [image_image]; rfl
      _ = _ := by rw [hSourceImage]
  have hUp := hLip.hausdorffMeasure_image_le (d := 2) (by norm_num) univ
  have hLow := hAnti.le_hausdorffMeasure_image (d := 2) (by norm_num) univ
  rw [hSource, hTarget] at hUp hLow
  have hExponent : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  exact ⟨by simpa only [hExponent, ENNReal.rpow_natCast] using hUp,
    by simpa only [hExponent, ENNReal.rpow_natCast] using hLow⟩

private theorem image_measure_bounds {f : Plane → Space} {D : Plane → Plane →L[ℝ] Space}
    {s : Set Plane} (hs : MeasurableSet s) (hInj : InjOn f s)
    (hD : ∀ x ∈ s, HasFDerivAt f (D x) x) (hNorm : ∀ x ∈ s, ∀ y, ‖D x y‖ = ‖y‖)
    {δ : ℝ≥0} (hδPos : δ ≠ 0) (hδ : (δ : ℝ) ≤ 1 / 2) :
    μH[2] (f '' s) ≤ (↑(1 + 2 * δ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) * μH[2] s ∧
      μH[2] s ≤ (↑(1 + 2 * δ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) * μH[2] (f '' s) := by
  by_cases hNonempty : s.Nonempty
  · obtain ⟨t, A, hDisjoint, ht, hCover, hApprox, hRepresented⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s D
        (fun x hx => (hD x hx).hasFDerivWithinAt) (fun _ => δ) (fun _ => hδPos)
    let pieces (n : ℕ) := s ∩ t n
    have hMeasurable (n : ℕ) : MeasurableSet (pieces n) := hs.inter (ht n)
    have hMeasurableImage (n : ℕ) : MeasurableSet (f '' pieces n) :=
      (hMeasurable n).image_of_continuousOn_injOn (hApprox n).continuousOn
        (hInj.mono inter_subset_left)
    have hPieces : (⋃ n, pieces n) = s := by
      rw [show (⋃ n, pieces n) = s ∩ ⋃ n, t n from (inter_iUnion _ _).symm]
      exact inter_eq_left.mpr hCover
    have hPiecesDisjoint : Pairwise (Disjoint on pieces) :=
      fun _ _ hij => (hDisjoint hij).mono inter_subset_right inter_subset_right
    have hImageDisjoint : Pairwise (Disjoint on fun n => f '' pieces n) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      have hxy := hInj hx.1 hy.1 hEq.symm
      subst y
      exact (Set.disjoint_left.mp (hPiecesDisjoint hij)) hx hy
    have hS : (μH[2] : Measure Plane) s = ∑' n, μH[2] (pieces n) := by
      rw [← hPieces, measure_iUnion hPiecesDisjoint hMeasurable]
    have hF : (μH[2] : Measure Space) (f '' s) = ∑' n, μH[2] (f '' pieces n) := by
      rw [← hPieces, image_iUnion, measure_iUnion hImageDisjoint hMeasurableImage]
    have hPatch (n : ℕ) := patch_measure_bounds hδ
      (show ∀ y, ‖A n y‖ = ‖y‖ by
        obtain ⟨x, hx, hEq⟩ := hRepresented hNonempty n
        rw [hEq]
        exact hNorm x hx) (hApprox n)
    constructor
    · rw [hF, hS, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (hPatch n).1
    · rw [hF, hS, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (hPatch n).2
  · rw [not_nonempty_iff_eq_empty.mp hNonempty, image_empty, measure_empty, measure_empty, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

private theorem image_measure_eq {f : Plane → Space} {D : Plane → Plane →L[ℝ] Space}
    {s : Set Plane} (hs : MeasurableSet s) (hInj : InjOn f s)
    (hD : ∀ x ∈ s, HasFDerivAt f (D x) x) (hNorm : ∀ x ∈ s, ∀ y, ‖D x y‖ = ‖y‖) :
    μHE[2] (f '' s) = μHE[2] s := by
  let δ (n : ℕ) : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)⁻¹
  have hδPos (n : ℕ) : δ n ≠ 0 := by
    dsimp [δ]
    positivity
  have hδ (n : ℕ) : (δ n : ℝ) ≤ 1 / 2 := by
    change ((↑(n + 2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) ≤ (1 / 2 : ℝ)
    push_cast
    rw [one_div]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    norm_num
  have hδTendsto : Tendsto (fun n : ℕ => (δ n : ℝ≥0∞)) atTop (𝓝 0) := by
    have hEq (n : ℕ) : (δ n : ℝ≥0∞) = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
      simp [δ]
    simpa only [Function.comp_apply, hEq] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
  have hFactor : Tendsto (fun n : ℕ => (↑(1 + 2 * δ n : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ)) atTop (𝓝 1) := by
    have hMul := ENNReal.Tendsto.const_mul (a := 2) hδTendsto (Or.inr (by norm_num))
    have hAdd := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add hMul
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one, ENNReal.coe_ofNat,
      mul_zero, add_zero, one_pow] using ENNReal.Tendsto.pow (n := 2) hAdd
  have hBounds (n : ℕ) := image_measure_bounds hs hInj hD hNorm (hδPos n) (hδ n)
  have hUp : μH[2] (f '' s) ≤ μH[2] s := by
    have hLimit := ENNReal.Tendsto.mul_const (b := μH[2] s) hFactor (Or.inl one_ne_zero)
    rw [one_mul] at hLimit
    exact ge_of_tendsto' hLimit (fun n => (hBounds n).1)
  have hDown : μH[2] s ≤ μH[2] (f '' s) := by
    have hLimit := ENNReal.Tendsto.mul_const (b := μH[2] (f '' s)) hFactor (Or.inl one_ne_zero)
    rw [one_mul] at hLimit
    exact ge_of_tendsto' hLimit (fun n => (hBounds n).2)
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Nat.cast_ofNat]
  rw [le_antisymm hUp hDown]

open MathLibrary.Analysis.CylinderParameterization

private def unscaledCoordinates (p : Plane) : ℝ × ℝ := (p 0, p 1)

/-- The flat parameter rectangle has width equal to one circumference. -/
def arcDomain (R H : ℝ) : Set Plane :=
  unscaledCoordinates ⁻¹' (Ioo 0 (2 * π * R) ×ˢ Ioo 0 H)

private def scaledCoordinates (R : ℝ) : Plane →L[ℝ] (ℝ × ℝ) :=
  (R⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).prod
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1)

private theorem scaledCoordinates_apply (R : ℝ) (p : Plane) :
    scaledCoordinates R p = (p 0 / R, p 1) := by
  simp [scaledCoordinates, div_eq_mul_inv, mul_comm]

/-- The same surface parametrization using arc length as its first coordinate. -/
def arcParameterization (R : ℝ) (p : Plane) : Space :=
  cylinder R (scaledCoordinates R p)

private def arcDifferential (R : ℝ) (p : Plane) : Plane →L[ℝ] Space :=
  (differential R (p 0 / R)).comp (scaledCoordinates R)

private theorem hasFDerivAt_arcParameterization (R : ℝ) (p : Plane) :
    HasFDerivAt (arcParameterization R) (arcDifferential R p) p := by
  have h := ((hasStrictFDerivAt_cylinder R (scaledCoordinates R p)).hasFDerivAt).comp p
    (scaledCoordinates R).hasFDerivAt
  simpa only [arcParameterization, arcDifferential, Function.comp_apply, scaledCoordinates_apply]
    using h

private theorem arcDifferential_preserves_norm {R : ℝ} (hR : R ≠ 0) (p y : Plane) :
    ‖arcDifferential R p y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hCos : y 0 / R * (R * Real.cos (p 0 / R)) = y 0 * Real.cos (p 0 / R) := by
    field_simp [hR]
  have hSin : y 0 / R * (-(R * Real.sin (p 0 / R))) = -(y 0 * Real.sin (p 0 / R)) := by
    field_simp [hR]
  rw [arcDifferential, ContinuousLinearMap.comp_apply, differential_apply, scaledCoordinates_apply]
  change ‖point (y 0 / R * (-(R * Real.sin (p 0 / R))))
      (y 0 / R * (R * Real.cos (p 0 / R))) (y 1)‖ ^ 2 = ‖y‖ ^ 2
  rw [hSin, hCos, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    EuclideanSpace.real_norm_sq_eq y, Fin.sum_univ_two]
  change (-(y 0 * Real.sin (p 0 / R))) ^ 2 + (y 0 * Real.cos (p 0 / R)) ^ 2 +
      (y 1) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2
  calc
    _ = (y 0) ^ 2 * (Real.sin (p 0 / R) ^ 2 + Real.cos (p 0 / R) ^ 2) + (y 1) ^ 2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem scaledCoordinates_mem_angleDomain {R H : ℝ} (hR : 0 < R)
    {p : Plane} (hp : p ∈ arcDomain R H) : scaledCoordinates R p ∈ angleDomain H := by
  change p 0 ∈ Ioo 0 (2 * π * R) ∧ p 1 ∈ Ioo 0 H at hp
  rw [scaledCoordinates_apply]
  exact ⟨⟨div_pos hp.1.1 hR, (div_lt_iff₀ hR).mpr hp.1.2⟩, hp.2⟩

private theorem arcParameterization_injOn {R H : ℝ} (hR : 0 < R) :
    InjOn (arcParameterization R) (arcDomain R H) := by
  intro p hp q hq hEq
  have hCoords := injOn_single_turn hR.ne'
    (scaledCoordinates_mem_angleDomain hR hp) (scaledCoordinates_mem_angleDomain hR hq) hEq
  rw [scaledCoordinates_apply, scaledCoordinates_apply] at hCoords
  have hX := congrArg (Prod.fst : ℝ × ℝ → ℝ) hCoords
  have hY := congrArg (Prod.snd : ℝ × ℝ → ℝ) hCoords
  have hFirst : p 0 = q 0 := by
    change p 0 / R = q 0 / R at hX
    rwa [div_left_inj' hR.ne'] at hX
  ext i
  fin_cases i
  · exact hFirst
  · exact hY

private theorem arcParameterization_image {R H : ℝ} (hR : 0 < R) :
    arcParameterization R '' arcDomain R H = cylinder R '' angleDomain H := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨scaledCoordinates R p, scaledCoordinates_mem_angleDomain hR hp, rfl⟩
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    let p : Plane := WithLp.toLp 2 ![u * R, v]
    have hp : p ∈ arcDomain R H :=
      ⟨⟨mul_pos hu.1 hR, mul_lt_mul_of_pos_right hu.2 hR⟩, hv⟩
    have hCoords : scaledCoordinates R p = (u, v) := by
      rw [scaledCoordinates_apply]
      change (u * R / R, v) = (u, v)
      rw [mul_div_cancel_right₀ u hR.ne']
    exact ⟨p, hp, by rw [arcParameterization, hCoords]⟩

private theorem measurableSet_arcDomain (R H : ℝ) : MeasurableSet (arcDomain R H) := by
  have hContinuous : Continuous unscaledCoordinates :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).continuous.prodMk
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous
  exact (measurableSet_Ioo.prod measurableSet_Ioo).preimage hContinuous.measurable

private theorem volume_arcDomain {R H : ℝ} (hH : 0 < H) :
    volume (arcDomain R H) = ENNReal.ofReal (2 * π * R * H) := by
  have hMap : MeasurePreserving unscaledCoordinates (volume : Measure Plane)
      (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
  rw [arcDomain, hMap.measure_preimage ((measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
    ENNReal.ofReal_mul' hH.le]

/-- The normalized two-dimensional Hausdorff area of the open-sided cylinder is `2πRH`.

Math Workspace anchor: h-bb37e9fbb6cfcef6
-/
theorem lateral_area {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    μHE[2] (lateralSurface R H) = ENNReal.ofReal (2 * π * R * H) := by
  have hArea := image_measure_eq (measurableSet_arcDomain R H) (arcParameterization_injOn hR)
    (fun p _ => hasFDerivAt_arcParameterization R p)
    (fun p _ => arcDifferential_preserves_norm hR.ne' p)
  rw [arcParameterization_image hR, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    volume_arcDomain hH] at hArea
  rw [lateral_eq_union]
  have hUnion : μHE[2] (cylinder R '' angleDomain H ∪ seam R H) =
      μHE[2] (cylinder R '' angleDomain H) := by
    apply le_antisymm
    · calc
        _ ≤ μHE[2] (cylinder R '' angleDomain H) + μHE[2] (seam R H) := measure_union_le _ _
        _ = _ := by rw [seam_area_zero, add_zero]
    · exact measure_mono subset_union_left
  exact hUnion.trans hArea

/-- Both sides of the area formula agree for the original twice-around parametrization.

Math Workspace anchor: h-bb37e9fbb6cfcef6
-/
theorem area_formula_cylinder {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    ENNReal.ofReal (∫ p in doubleDomain H, gramFactor R p) =
      ∫⁻ q in lateralSurface R H, (parameterFiber R H q).encard.toENNReal ∂μHE[2] := by
  rw [integral_gramFactor hR hH, lintegral_multiplicity hR, lateral_area hR hH,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  ring

end
end MathLibrary.Analysis.CylinderHausdorffArea
