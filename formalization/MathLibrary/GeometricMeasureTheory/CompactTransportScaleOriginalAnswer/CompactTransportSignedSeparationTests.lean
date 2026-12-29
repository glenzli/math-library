import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportMeasureFlatDuality
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSignedCurrentMass
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmoothFlatLower
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Near-optimal tests from separated compact parts of a signed measure -/

open BoundedContinuousFunction Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K]

/-- For two nonempty disjoint compact sets, the positive mutual distance is
attained. The distance-to-set test with the scale determined by that distance
takes the two prescribed signs. -/
theorem exists_compact_jordan_distance_test (P N : Set K)
    (hP : IsCompact P) (hN : IsCompact N) (hDisjoint : Disjoint P N)
    (hPne : P.Nonempty) (hNne : N.Nonempty) :
    ∃ δ > 0, (∃ x ∈ P, ∃ y ∈ N, dist x y = δ) ∧ (∀ x ∈ P, ∀ y ∈ N, δ ≤ dist x y) ∧
      let g (x : K) := max (-1) (1 - 2 * infDist x P / δ)
      LipschitzWith (Real.toNNReal (2 / δ)) g ∧ (∀ x, |g x| ≤ 1) ∧
        EqOn g (fun _ => 1) P ∧ EqOn g (fun _ => -1) N := by
  obtain ⟨z, hz, hMin⟩ := (hP.prod hN).exists_isMinOn (hPne.prod hNne)
    (continuous_fst.dist continuous_snd : Continuous (fun z : K × K => dist z.1 z.2)).continuousOn
  let δ := dist z.1 z.2
  have hδ : 0 < δ := dist_pos.mpr fun h =>
    Set.disjoint_left.mp hDisjoint hz.1 (h.symm ▸ hz.2)
  have hDistance (x : K) (hx : x ∈ P) (y : K) (hy : y ∈ N) : δ ≤ dist x y :=
    hMin (show (x, y) ∈ P ×ˢ N from ⟨hx, hy⟩)
  let L := Real.toNNReal (2 / δ)
  have hL : (L : ℝ) = 2 / δ := Real.coe_toNNReal _ (div_nonneg (by norm_num) hδ.le)
  let f (x : K) := 1 - (L : ℝ) * infDist x P
  let g (x : K) := max (-1) (f x)
  have hFormula : g = fun x => max (-1) (1 - 2 * infDist x P / δ) := by
    funext x
    change max (-1) (1 - (L : ℝ) * infDist x P) = _
    rw [hL]
    congr 1
    ring
  have hLip : LipschitzWith L f := by
    apply LipschitzWith.of_le_add_mul L
    intro x y
    have h := (lipschitz_infDist_pt P).le_add_mul y x
    simp only [NNReal.coe_one, one_mul, dist_comm y x] at h
    have hScaled := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg L)
    rw [mul_add] at hScaled
    dsimp [f]
    linarith
  have hG : LipschitzWith L g ∧ (∀ x, |g x| ≤ 1) ∧
      EqOn g (fun _ => 1) P ∧ EqOn g (fun _ => -1) N := by
    refine ⟨hLip.const_max (-1), ?_, ?_, ?_⟩
    · intro x
      change |max (-1) (1 - (L : ℝ) * infDist x P)| ≤ 1
      refine abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
      exact sub_le_self _ (mul_nonneg (NNReal.coe_nonneg L) infDist_nonneg)
    · intro x hx
      change max (-1) (1 - (L : ℝ) * infDist x P) = 1
      rw [infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right (by norm_num)]
    · intro y hy
      have hInf : δ ≤ infDist y P := (le_infDist hPne).mpr fun x hx => by
        rw [dist_comm y x]
        exact hDistance x hx y hy
      have hSlope : (L : ℝ) * δ = 2 := by rw [hL, div_mul_cancel₀ _ hδ.ne']
      have hScaled := mul_le_mul_of_nonneg_left hInf (NNReal.coe_nonneg L)
      rw [hSlope] at hScaled
      change max (-1) (1 - (L : ℝ) * infDist y P) = -1
      exact max_eq_left (by linarith)
  refine ⟨δ, hδ, ⟨z.1, hz.1, z.2, hz.2, rfl⟩, hDistance, ?_⟩
  simpa only [hFormula] using hG

private theorem exists_bounded_lipschitz_separating_compacts (P N : Set K)
    (hP : IsCompact P) (hN : IsCompact N) (hDisjoint : Disjoint P N) :
    ∃ (L : ℝ≥0) (g : K → ℝ), LipschitzWith L g ∧ (∀ x, |g x| ≤ 1) ∧
      EqOn g (fun _ => 1) P ∧ EqOn g (fun _ => -1) N := by
  by_cases hPne : P.Nonempty
  · by_cases hNne : N.Nonempty
    · obtain ⟨δ, _, _, _, hTest⟩ :=
        exists_compact_jordan_distance_test P N hP hN hDisjoint hPne hNne
      exact ⟨_, fun x => max (-1) (1 - 2 * infDist x P / δ), hTest⟩
    · have hEmpty : N = ∅ := not_nonempty_iff_eq_empty.mp hNne
      exact ⟨0, fun _ => 1, LipschitzWith.const _, by simp, fun _ _ => rfl, by simp [hEmpty]⟩
  · have hEmpty : P = ∅ := not_nonempty_iff_eq_empty.mp hPne
    exact ⟨0, fun _ => -1, LipschitzWith.const _, by simp, by simp [hEmpty], fun _ _ => rfl⟩

section CompactMeasures

variable [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

private theorem exists_compact_subset_small_compl (μ : Measure K) [IsFiniteMeasure μ]
    {A : Set K} (hA : MeasurableSet A) (hNull : μ Aᶜ = 0) {η : ℝ} (hη : 0 < η) :
    ∃ C ⊆ A, IsCompact C ∧ μ.real Cᶜ < η := by
  obtain ⟨C, hCA, hC, hMiss⟩ := hA.exists_isCompact_diff_lt (μ := μ)
    (measure_ne_top μ A) (ENNReal.ofReal_pos.mpr hη).ne'
  have hPart : Cᶜ = (A \ C) ∪ Aᶜ := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ A
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    · rintro (hx | hx)
      · exact hx.2
      · exact fun hy => hx (hCA hy)
  have hOmitted : μ Cᶜ < ENNReal.ofReal η := by
    rw [hPart]
    refine (measure_union_le _ _).trans_lt ?_
    rwa [hNull, add_zero]
  have hReal :=
    (ENNReal.toReal_lt_toReal (measure_ne_top μ Cᶜ) ENNReal.ofReal_ne_top).mpr hOmitted
  exact ⟨C, hCA, hC, by simpa only [Measure.real, ENNReal.toReal_ofReal hη.le] using hReal⟩

/-- The positive and negative Jordan measures have disjoint compact
approximations with independently small omitted real masses. -/
theorem exists_compact_jordan_parts_small_remainders (σ : SignedMeasure K)
    {η : ℝ} (hη : 0 < η) :
    ∃ P N : Set K, IsCompact P ∧ IsCompact N ∧ Disjoint P N ∧
      σ.toJordanDecomposition.posPart.real Pᶜ < η ∧
      σ.toJordanDecomposition.negPart.real Nᶜ < η := by
  obtain ⟨A, hA, hPzero, hNzero⟩ := σ.toJordanDecomposition.mutuallySingular
  obtain ⟨P, hPA, hP, hPmiss⟩ := exists_compact_subset_small_compl
    σ.toJordanDecomposition.posPart hA.compl (by simpa only [compl_compl] using hPzero) hη
  obtain ⟨N, hNA, hN, hNmiss⟩ := exists_compact_subset_small_compl
    σ.toJordanDecomposition.negPart hA hNzero hη
  exact ⟨P, N, hP, hN, Set.disjoint_left.mpr fun _ hx hy => hPA hx (hNA hy), hPmiss, hNmiss⟩

omit [MetricSpace K] [BorelSpace K] [CompactSpace K] in
private theorem real_mass_sub_twice_compl_le_integral (μ : Measure K) [IsFiniteMeasure μ]
    {A : Set K} (hA : MeasurableSet A) {f : K → ℝ} (hf : Integrable f μ)
    (hLower : ∀ x, -1 ≤ f x) (hOne : EqOn f (fun _ => 1) A) :
    μ.real univ - 2 * μ.real Aᶜ ≤ ∫ x, f x ∂μ := by
  have hGood : (∫ x in A, f x ∂μ) = μ.real A :=
    (setIntegral_congr_fun hA hOne).trans (by simp)
  have hBad : -μ.real Aᶜ ≤ ∫ x in Aᶜ, f x ∂μ := by
    calc
      _ = (∫ _ in Aᶜ, (-1 : ℝ) ∂μ) := by simp
      _ ≤ _ := setIntegral_mono_on (integrable_const (-1 : ℝ)).integrableOn
        hf.integrableOn hA.compl (fun x _ => hLower x)
  rw [← integral_add_compl hA hf, hGood]
  linarith [measureReal_add_measureReal_compl (μ := μ) hA]

/-- The test from the separated compact approximations loses at most
twice the omitted mass of each Jordan part. -/
theorem exists_compact_signed_jordan_separation_test (σ : SignedMeasure K)
    {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℝ≥0) (f : K →ᵇ ℝ), f ∈ partialTransportTests K L ∧
      σ.totalVariation.real univ - 4 * η < bvSignedTestIntegral σ f := by
  obtain ⟨P, N, hP, hN, hDisjoint, hPmiss, hNmiss⟩ :=
    exists_compact_jordan_parts_small_remainders σ hη
  obtain ⟨L, g, hg, hBound, hSignP, hSignN⟩ :=
    exists_bounded_lipschitz_separating_compacts P N hP hN hDisjoint
  let f := mkOfCompact (⟨g, hg.continuous⟩ : C(K, ℝ))
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  have hPositive : μ.real univ - 2 * μ.real Pᶜ ≤ ∫ x, f x ∂μ :=
    real_mass_sub_twice_compl_le_integral μ hP.isClosed.measurableSet (f.integrable μ)
      (fun x => (abs_le.mp (hBound x)).1) hSignP
  have hNegative : ν.real univ - 2 * ν.real Nᶜ ≤ -(∫ x, f x ∂ν) := by
    rw [← integral_neg]
    apply real_mass_sub_twice_compl_le_integral ν hN.isClosed.measurableSet (f.integrable ν).neg
    · intro x
      have hx := (abs_le.mp (hBound x)).2
      change -1 ≤ -g x
      linarith
    · intro x hx
      change -g x = 1
      rw [hSignN hx, neg_neg]
  have hMass : σ.totalVariation.real univ = μ.real univ + ν.real univ := by
    change (μ + ν).real univ = _
    exact measureReal_add_apply
  refine ⟨L, f, ⟨hBound, hg⟩, ?_⟩
  rw [hMass]
  change μ.real univ + ν.real univ - 4 * η < (∫ x, f x ∂μ) - (∫ x, f x ∂ν)
  linarith

end CompactMeasures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

private theorem ofReal_jordan_test_le_flat_norm (hs : IsCompact s) (σ : SignedMeasure s)
    {L : ℝ≥0} (hL : 0 < L) {f : s →ᵇ ℝ} (hf : f ∈ partialTransportTests s L) :
    ENNReal.ofReal (bvSignedTestIntegral σ f) ≤
      euclideanScaledFlatNorm L (compactTransportSignedMeasureCurrent σ) := by
  let μ : FiniteMeasure s := ⟨σ.toJordanDecomposition.posPart, inferInstance⟩
  let ν : FiniteMeasure s := ⟨σ.toJordanDecomposition.negPart, inferInstance⟩
  obtain ⟨g, hg, hBound, hAgree⟩ := exists_bounded_lipschitz_extension hf.2 hf.1
  obtain ⟨_, _, _, _, _, _, _, _, hFlat, _, _, _, hMax, _⟩ :=
    compact_measure_flat_partial_transport_duality hs μ ν hL
  have hReading :
      ((∫ x : s, g x ∂μ.toMeasure) - ∫ x : s, g x ∂ν.toMeasure) =
        bvSignedTestIntegral σ f := by
    unfold bvSignedTestIntegral
    exact congrArg₂ (· - ·)
      (integral_congr_ae (Eventually.of_forall hAgree))
      (integral_congr_ae (Eventually.of_forall hAgree))
  have hLe := hMax g hg hBound
  rw [hReading] at hLe
  change _ ≤ euclideanScaledFlatNorm L
    (compactTransportMeasureCurrent μ.toMeasure - compactTransportMeasureCurrent ν.toMeasure)
  rw [hFlat]
  exact ENNReal.ofReal_le_ofReal hLe

/-- The large-scale conclusion from the original solution follows by
using the same separated Jordan test at every sufficiently large scale.

-/
theorem tendsto_compact_transport_signed_flat_atTop_original_answer (hs : IsCompact s)
    (σ : SignedMeasure s) :
    Tendsto (fun scale : ℝ => euclideanScaledFlatNorm scale (compactTransportSignedMeasureCurrent σ))
      atTop (𝓝 (σ.totalVariation univ)) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  letI : IsFiniteMeasure σ.totalVariation := by
    unfold SignedMeasure.totalVariation
    infer_instance
  have hMass := euclidean_current_mass_signed_measure hs σ
  have hCurrentFinite : IsCompactFiniteEuclideanCurrent (compactTransportSignedMeasureCurrent σ) :=
    compact_transport_measure_current_sub_isCompactFinite
      σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart hs
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have haFinite : a ≠ ∞ := ne_top_of_lt ha
    have hGap := (ENNReal.toReal_lt_toReal haFinite (measure_ne_top σ.totalVariation univ)).mpr ha
    let η := ((σ.totalVariation univ).toReal - a.toReal) / 8
    have hη : 0 < η := by
      dsimp [η]
      linarith
    obtain ⟨L, f, hf, hReading⟩ := exists_compact_signed_jordan_separation_test σ hη
    have hBetter : a.toReal < bvSignedTestIntegral σ f := by
      change (σ.totalVariation univ).toReal - 4 * η < bvSignedTestIntegral σ f at hReading
      dsimp [η] at hReading
      linarith
    have hLowerValue : a < ENNReal.ofReal (bvSignedTestIntegral σ f) := by
      rw [← ENNReal.ofReal_toReal haFinite]
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hBetter, ENNReal.toReal_nonneg.trans_lt hBetter⟩
    filter_upwards [eventually_ge_atTop (max (L : ℝ) 1)] with scale hscale
    have hPositive : 0 < scale := one_pos.trans_le ((le_max_right _ _).trans hscale)
    let L' := Real.toNNReal scale
    have hL' : (L' : ℝ) = scale := Real.coe_toNNReal _ hPositive.le
    have hPos' : 0 < L' := Real.toNNReal_pos.mpr hPositive
    have hLe : L ≤ L' := NNReal.coe_le_coe.mp (hL'.symm ▸ (le_max_left _ _).trans hscale)
    have hf' : f ∈ partialTransportTests s L' := ⟨hf.1, hf.2.weaken hLe⟩
    exact hLowerValue.trans_le
      (by simpa only [hL'] using ofReal_jordan_test_le_flat_norm hs σ hPos' hf')
  · intro a ha
    exact Eventually.of_forall fun scale =>
      ((euclidean_scaled_flat_norm_le_mass hCurrentFinite scale).trans_eq hMass).trans_lt ha

end MathLibrary.GeometricMeasureTheory
