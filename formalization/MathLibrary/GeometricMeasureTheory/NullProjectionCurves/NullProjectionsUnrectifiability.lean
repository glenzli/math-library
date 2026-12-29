import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity
import Mathlib.Analysis.Calculus.Rademacher

/-! # Products of two Lebesgue-null sets and Lipschitz curves -/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Line" => Space[1]
local notation "Plane" => Space[2]

private theorem line_gram_lintegral_eq_zero_iff {n : ℕ}
    {f : Line → Space[n]} {K : ℝ≥0} (hf : LipschitzWith K f)
    {S : Set Line} (hS : MeasurableSet S) :
    (∫⁻ x in S, ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) = 0 ↔
      (μHE[1] : Measure Space[n]) (f '' S) = 0 := by
  obtain ⟨hMeas, hArea⟩ := lipschitz_area_formula_unweighted
    (by decide : 0 < (1 : ℕ)) isOpen_univ hf.lipschitzOnWith (subset_univ S) hS
  have hFiber (y : Space[n]) :
      ({x ∈ S | f x = y}).encard.toENNReal = 0 ↔ y ∉ f '' S := by
    rw [← ENat.toENNReal_zero, ENat.toENNReal_inj, Set.encard_eq_zero]
    constructor
    · rintro h ⟨x, hx, hxy⟩
      have hm : x ∈ {x ∈ S | f x = y} := ⟨hx, hxy⟩
      rw [h] at hm
      exact hm
    · intro h
      exact Set.eq_empty_iff_forall_notMem.2 fun _ hx => h ⟨_, hx.1, hx.2⟩
  rw [hArea, lintegral_eq_zero_iff' hMeas]
  change (∀ᵐ y ∂(μHE[1] : Measure Space[n]),
    ({x ∈ S | f x = y}).encard.toENNReal = 0) ↔ _
  simp_rw [hFiber]
  exact compl_mem_ae_iff

/-- The paired proof on the Euclidean parameter line. Each coordinate
area formula forces the corresponding derivative to vanish almost
everywhere over the Borel hull of the parameter preimage. The vector
area formula then gives the null image.

Math Workspace anchor: h-9db8230bc86dceee
-/
theorem euclidean_line_null_product_inter_range
    {A B : Set ℝ} (hA : (volume : Measure ℝ) A = 0) (hB : (volume : Measure ℝ) B = 0)
    {f : Line → Plane} {K : ℝ≥0} (hf : LipschitzWith K f) :
    (μHE[1] : Measure Plane) ({p | p 0 ∈ A ∧ p 1 ∈ B} ∩ range f) = 0 := by
  let N (i : Fin 2) := toMeasurable (volume : Measure ℝ) (if i = 0 then A else B)
  have hNMeas (i : Fin 2) : MeasurableSet (N i) := measurableSet_toMeasurable _ _
  have hNZero (i : Fin 2) : (volume : Measure ℝ) (N i) = 0 := by
    by_cases hi : i = 0 <;> simp [N, hi, measure_toMeasurable, hA, hB]
  let D : Set Plane := ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' N i
  have hD : MeasurableSet D :=
    MeasurableSet.iInter fun i => (hNMeas i).preimage (EuclideanSpace.proj i).continuous.measurable
  let S : Set Line := f ⁻¹' D
  have hS : MeasurableSet S := hD.preimage hf.continuous.measurable
  let L (i : Fin 2) : Plane →L[ℝ] Line :=
    euclideanLineCoordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (EuclideanSpace.proj i)
  have hLineVolume : (μHE[1] : Measure Line) = volume :=
    (normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure 1).symm.trans
      (normalizedHausdorffMeasure_eq_volume 1)
  have hEach (i : Fin 2) :
      ∀ᵐ x ∂(volume : Measure Line).restrict S,
        ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ ((L i) ∘ f) x)) = 0 := by
    have hTarget : (μHE[1] : Measure Line) (euclideanLineCoordinate ⁻¹' N i) = 0 := by
      rw [hLineVolume, euclideanLineCoordinate.measurePreserving.measure_preimage
        (hNMeas i).nullMeasurableSet]
      exact hNZero i
    have hImage : ((L i) ∘ f) '' S ⊆ euclideanLineCoordinate ⁻¹' N i := by
      rintro _ ⟨x, hx, rfl⟩
      have hxCoord := mem_iInter.1 hx i
      change euclideanLineCoordinate (euclideanLineCoordinate.symm (f x i)) ∈ N i
      rw [euclideanLineCoordinate.apply_symm_apply]
      exact hxCoord
    have hNull : (μHE[1] : Measure Line) (((L i) ∘ f) '' S) = 0 :=
      measure_mono_null hImage hTarget
    have hLip : LipschitzWith (‖L i‖₊ * K) ((L i) ∘ f) := (L i).lipschitz.comp hf
    have hInt := (line_gram_lintegral_eq_zero_iff hLip hS).2 hNull
    exact (lintegral_eq_zero_iff
      (measurable_ofReal_rectangular_gram_jacobian_fderiv ((L i) ∘ f))).1 hInt
  have hAll := ae_all_iff.2 hEach
  have hJac :
      (fun x => ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) =ᵐ[
        (volume : Measure Line).restrict S] 0 := by
    filter_upwards [hAll, ae_restrict_of_ae (hf.ae_differentiableAt (μ := (volume : Measure Line)))]
      with x hx hDiff
    have hVector : (fderiv ℝ f x) (EuclideanSpace.single 0 1) = 0 := by
      ext i
      change (fderiv ℝ f x) (EuclideanSpace.single 0 1) i = 0
      have hNorm : ‖(fderiv ℝ ((L i) ∘ f) x) (EuclideanSpace.single 0 1)‖ = 0 := by
        have hOfReal := hx i
        rw [rectangular_gram_jacobian_euclidean_line, ENNReal.ofReal_eq_zero] at hOfReal
        exact le_antisymm hOfReal (norm_nonneg _)
      have hZero := norm_eq_zero.mp hNorm
      have hDerivative : fderiv ℝ ((L i) ∘ f) x = (L i).comp (fderiv ℝ f x) :=
        ((L i).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
      rw [hDerivative, ContinuousLinearMap.comp_apply] at hZero
      apply euclideanLineCoordinate.symm.injective
      rw [map_zero]
      exact hZero
    simp [rectangular_gram_jacobian_euclidean_line, hVector]
  have hIntegral :
      (∫⁻ x in S, ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) = 0 := by
    rw [lintegral_congr_ae hJac]
    exact lintegral_zero
  have hNull : (μHE[1] : Measure Plane) (f '' S) = 0 :=
    (line_gram_lintegral_eq_zero_iff hf hS).1 hIntegral
  refine measure_mono_null ?_ hNull
  rintro p ⟨hp, ⟨x, rfl⟩⟩
  refine ⟨x, mem_iInter.2 ?_, rfl⟩
  intro i
  change f x i ∈ N i
  fin_cases i
  · simpa [N] using (subset_toMeasurable (volume : Measure ℝ) A hp.1)
  · simpa [N] using (subset_toMeasurable (volume : Measure ℝ) B hp.2)

/-- The Cartesian product of arbitrary Lebesgue-null real sets meets the image
of every Lipschitz curve in zero one-dimensional Hausdorff measure. The
parameter set can be any subset of the real line.

Math Workspace anchor: h-100164734c50b955
-/
theorem hausdorffMeasure_one_null_product_inter_lipschitzOn_image
    {A B T : Set ℝ} (hA : (volume : Measure ℝ) A = 0) (hB : (volume : Measure ℝ) B = 0)
    {γ : ℝ → Plane} {K : ℝ≥0} (hγ : LipschitzOnWith K γ T) :
    (Measure.hausdorffMeasure 1 : Measure Plane) ({p | p 0 ∈ A ∧ p 1 ∈ B} ∩ γ '' T) = 0 := by
  obtain ⟨g, hg, hEq⟩ := hγ.extend_finite_dimension
  have hNull := euclidean_line_null_product_inter_range hA hB
    (hg.comp euclideanLineCoordinate.isometry.lipschitz)
  rw [← normalizedHausdorffMeasure_one_eq_hausdorffMeasure,
    normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  refine measure_mono_null ?_ hNull
  rintro p ⟨hp, ⟨t, ht, rfl⟩⟩
  refine ⟨hp, euclideanLineCoordinate.symm t, ?_⟩
  change g (euclideanLineCoordinate (euclideanLineCoordinate.symm t)) = γ t
  rw [euclideanLineCoordinate.apply_symm_apply]
  exact (hEq ht).symm

/-- The same conclusion for a curve defined directly on its parameter subtype. -/
theorem hausdorffMeasure_one_null_product_inter_lipschitz_curve
    {A B T : Set ℝ} (hA : (volume : Measure ℝ) A = 0) (hB : (volume : Measure ℝ) B = 0)
    {γ : T → Plane} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    (Measure.hausdorffMeasure 1 : Measure Plane) ({p | p 0 ∈ A ∧ p 1 ∈ B} ∩ range γ) = 0 := by
  classical
  let g (t : ℝ) : Plane := if h : t ∈ T then γ ⟨t, h⟩ else 0
  have hg : LipschitzOnWith K g T := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [g, dif_pos hx, dif_pos hy] using hγ.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hImage : g '' T = range γ := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by simp [g, ht]⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ht, by simp [g, ht]⟩
  rw [← hImage]
  exact hausdorffMeasure_one_null_product_inter_lipschitzOn_image hA hB hg

end MathLibrary.GeometricMeasureTheory
