import MathLibrary.Analysis.AreaFormula.AreaExceptionalSets
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Equiv

namespace MathLibrary.GeometricMeasureTheory

open Function MathLibrary.Analysis MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Interior differentiability points with actual nonzero speed. The two endpoints are exceptional. -/
def curveNonzeroSpeedPoints {n : ℕ} (γ : ℝ → 𝔼[n]) (a b : ℝ) : Set ℝ :=
  {x ∈ Ioo a b | DifferentiableAt ℝ γ x ∧ deriv γ x ≠ 0}

private noncomputable abbrev realParameterCoordinate := euclideanLineCoordinate.symm

private theorem realFderiv_injective_iff {n : ℕ} (γ : ℝ → 𝔼[n]) (x : ℝ) :
    Function.Injective (fderiv ℝ γ x) ↔ deriv γ x ≠ 0 := by
  constructor
  · intro h hZero
    have hEqual : fderiv ℝ γ x (1 : ℝ) = fderiv ℝ γ x 0 := by
      simp only [fderiv_eq_smul_deriv, hZero, smul_zero]
    exact one_ne_zero (h hEqual)
  · intro h s t hEqual
    have hScaled : s • deriv γ x = t • deriv γ x := by
      simpa only [fderiv_eq_smul_deriv] using hEqual
    have hSub : (s - t) • deriv γ x = 0 := by rw [sub_smul, hScaled, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right h)

private theorem fullRank_coordinate_eq {n : ℕ} (γ : ℝ → 𝔼[n]) (a b : ℝ) :
    fullRankDifferentiabilitySet (γ ∘ realParameterCoordinate.symm)
      (realParameterCoordinate.symm ⁻¹' Ioo a b) = realParameterCoordinate.symm ⁻¹' curveNonzeroSpeedPoints γ a b := by
  let e := euclideanLineCoordinate.toContinuousLinearEquiv
  ext p
  change (realParameterCoordinate.symm p ∈ Ioo a b ∧ DifferentiableAt ℝ (γ ∘ e) p ∧
      Function.Injective (fderiv ℝ (γ ∘ e) p)) ↔
    (realParameterCoordinate.symm p ∈ Ioo a b ∧ DifferentiableAt ℝ γ (e p) ∧ deriv γ (e p) ≠ 0)
  have hFderiv : fderiv ℝ (γ ∘ e) p = (fderiv ℝ γ (e p)).comp e.toContinuousLinearMap :=
    fderiv_comp_euclideanLineCoordinate γ p
  rw [e.comp_right_differentiableAt_iff, hFderiv, ← realFderiv_injective_iff]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro h x y hxy
    have hEq : (fderiv ℝ γ (e p)).comp e.toContinuousLinearMap (e.symm x) =
        (fderiv ℝ γ (e p)).comp e.toContinuousLinearMap (e.symm y) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using hxy
    exact e.symm.injective (h hEq)
  · intro h
    exact h.comp e.injective

/-- The actual regular speed set of the curve is Borel. -/
theorem measurableSet_curveNonzeroSpeedPoints {n : ℕ} (γ : ℝ → 𝔼[n]) (a b : ℝ) :
    MeasurableSet (curveNonzeroSpeedPoints γ a b) :=
  measurableSet_Ioo.inter ((measurableSet_of_differentiableAt ℝ γ).inter
    ((measurable_deriv γ) (measurableSet_singleton 0).compl))

/-- The true Hausdorff measure of the image of the exceptional set is zero, including both endpoints.

Math Workspace anchor: h-ee0ed4ccd66186d8
-/
theorem hausdorffMeasure_lipschitzCurve_bad_image {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {K : ℝ≥0}
    (hLip : LipschitzOnWith K γ (Icc a b)) :
    μH[1] (γ '' (Icc a b \ curveNonzeroSpeedPoints γ a b)) = 0 := by
  let W := realParameterCoordinate.symm ⁻¹' Ioo a b
  let f := γ ∘ realParameterCoordinate.symm
  have hW : IsOpen W := isOpen_Ioo.preimage realParameterCoordinate.symm.continuous
  have hf : LipschitzOnWith K f W := by
    simpa only [mul_one] using (hLip.mono Ioo_subset_Icc_self).comp
      realParameterCoordinate.symm.isometry.lipschitz.lipschitzOnWith (mapsTo_preimage _ _)
  have hNull := euclideanHausdorffMeasure_image_diff_full_rank_eq_zero hW hf (s := W) Subset.rfl
  rw [show fullRankDifferentiabilitySet f W = realParameterCoordinate.symm ⁻¹' curveNonzeroSpeedPoints γ a b
      from fullRank_coordinate_eq γ a b] at hNull
  have hImage : f '' (W \ realParameterCoordinate.symm ⁻¹' curveNonzeroSpeedPoints γ a b) =
      γ '' (Ioo a b \ curveNonzeroSpeedPoints γ a b) := by
    change (γ ∘ realParameterCoordinate.symm) ''
      (realParameterCoordinate.symm ⁻¹' Ioo a b \ realParameterCoordinate.symm ⁻¹' curveNonzeroSpeedPoints γ a b) = _
    rw [← preimage_diff, image_comp, image_preimage_eq _ realParameterCoordinate.symm.surjective]
  have hInterior : μH[1] (γ '' (Ioo a b \ curveNonzeroSpeedPoints γ a b)) = 0 := by
    rwa [hImage, ← normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
      normalizedHausdorffMeasure_one_eq_hausdorffMeasure] at hNull
  haveI : NoAtoms (μH[1] : Measure 𝔼[n]) := Measure.noAtoms_hausdorff _ zero_lt_one
  have hEndpoints : μH[1] (γ '' ({a} ∪ {b})) = 0 := by
    rw [image_union, image_singleton, image_singleton]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hSubset : Icc a b \ curveNonzeroSpeedPoints γ a b ⊆
      (Ioo a b \ curveNonzeroSpeedPoints γ a b) ∪ ({a} ∪ {b}) := by
    intro x hx
    rcases hx.1.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    rcases hx.1.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨⟨h, h'⟩, hx.2⟩
  apply measure_mono_null (image_mono hSubset)
  rw [image_union]
  exact measure_union_null hInterior hEndpoints

private theorem relative_chord_distance_bounds {n : ℕ} {u v : 𝔼[n]} (h : ‖u - v‖ ≤ ‖v‖ / 3) :
    (2 / 3) * ‖v‖ ≤ ‖u‖ ∧ ‖u‖ ≤ (4 / 3) * ‖v‖ := by
  have hLeft : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le u (u - v)
  have hRight : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u - v) v
  constructor <;> linarith

/-- The nonzero-speed points are partitioned into pairwise disjoint Borel sets with genuine two-sided Lipschitz bounds.

Math Workspace anchor: h-ee0ed4ccd66186d8
-/
theorem lipschitzCurve_exists_borel_bilipschitz_pieces {n : ℕ} (γ : ℝ → 𝔼[n]) (a b : ℝ) :
    ∃ B : ℕ → Set ℝ,
      (⋃ i, B i) = curveNonzeroSpeedPoints γ a b ∧ Pairwise (Disjoint on B) ∧ (∀ i, MeasurableSet (B i)) ∧
      ∀ i, ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ⦃s t⦄, s ∈ B i → t ∈ B i →
        c * dist s t ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ C * dist s t := by
  let W := realParameterCoordinate.symm ⁻¹' Ioo a b
  let f := γ ∘ realParameterCoordinate.symm
  have hW : MeasurableSet W := (isOpen_Ioo.preimage realParameterCoordinate.symm.continuous).measurableSet
  obtain ⟨P, A, hP, hDisjoint, hCover, hApprox⟩ :=
    exists_near_linear_borel_partition (f := f) hW (ε := 1 / 3) (by norm_num) (by norm_num)
  let B (i : ℕ) := realParameterCoordinate ⁻¹' P i
  have hCoverB : (⋃ i, B i) = curveNonzeroSpeedPoints γ a b := by
    change (⋃ i, realParameterCoordinate ⁻¹' P i) = _
    rw [← preimage_iUnion, hCover, show fullRankDifferentiabilitySet f W =
      realParameterCoordinate.symm ⁻¹' curveNonzeroSpeedPoints γ a b from fullRank_coordinate_eq γ a b]
    ext x
    simp only [mem_preimage, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨B, hCoverB, ?_, fun i => (hP i).preimage realParameterCoordinate.continuous.measurable, ?_⟩
  · intro i j hij
    exact (hDisjoint hij).preimage realParameterCoordinate
  · intro i
    by_cases hNonempty : (B i).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hNonempty
      obtain ⟨hA, hChord, _⟩ := hApprox i ⟨realParameterCoordinate t₀, ht₀⟩
      let v := A i (realParameterCoordinate 1)
      have hv : 0 < ‖v‖ := by
        apply norm_pos_iff.mpr
        intro hZero
        have hEq : A i (realParameterCoordinate 1) = A i (realParameterCoordinate 0) := by
          simpa only [v, map_zero] using hZero
        exact one_ne_zero (realParameterCoordinate.injective (hA hEq))
      have hLinear (u : ℝ) : A i (realParameterCoordinate u) = u • v := by
        calc
          _ = A i (realParameterCoordinate (u • (1 : ℝ))) := by rw [smul_eq_mul, mul_one]
          _ = _ := by rw [map_smul, map_smul]
      have hNorm (s t : ℝ) : ‖A i (realParameterCoordinate s - realParameterCoordinate t)‖ = ‖v‖ * dist s t := by
        rw [← map_sub, hLinear, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
      refine ⟨(2 / 3) * ‖v‖, (4 / 3) * ‖v‖, by positivity, by linarith [norm_nonneg v], ?_⟩
      intro s t hs ht
      have hBound := hChord (realParameterCoordinate t) ht (realParameterCoordinate s) hs
      have hRel : ‖γ s - γ t - A i (realParameterCoordinate s - realParameterCoordinate t)‖ ≤
          ‖A i (realParameterCoordinate s - realParameterCoordinate t)‖ / 3 := by
        have hCoeff : ((1 / 3 : ℝ≥0) : ℝ) = (1 : ℝ) / 3 := by norm_num
        simp only [f, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, hCoeff] at hBound
        calc
          _ ≤ (1 / 3 : ℝ) * ‖A i (realParameterCoordinate s - realParameterCoordinate t)‖ := hBound
          _ = _ := by ring
      obtain ⟨hLower, hUpper⟩ := relative_chord_distance_bounds hRel
      rw [hNorm] at hLower hUpper
      rw [dist_eq_norm (γ s) (γ t)]
      simpa only [mul_assoc] using And.intro hLower hUpper
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ _ hs _ => (hNonempty ⟨_, hs⟩).elim⟩

end MathLibrary.GeometricMeasureTheory
