import MathLibrary.GeometricMeasureTheory.OscillatingTernaryBoxDimensions.RestrictedTernaryCoverNumbers
import MathLibrary.GeometricMeasureTheory.OscillatingTernaryBoxDimensions.OscillatingTernaryBlocks
import MathLibrary.GeometricMeasureTheory.GeometricScales.BoxGeometricScales
import MathLibrary.GeometricMeasureTheory.LipschitzBoxDimensions.LipschitzBoxCover

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric Bornology
open scoped Topology

/-- The real set given by the odd free blocks of ternary positions.

Math Workspace anchor: h-f9b136a38aa9340b
-/
def oscillatingTernarySet : Set ℝ := restrictedTernarySet oscillatingTernaryFreePositions

/-- The set membership condition with every even-indexed block fixed to zero,
written as the original convergent ternary digit series.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem mem_oscillatingTernarySet_iff {x : ℝ} :
    x ∈ oscillatingTernarySet ↔
      ∃ a : ℕ → Fin 3, (∀ j, a j = 0 ∨ a j = 2) ∧
        (∀ k, Even k → ∀ j, j + 1 ∈ oscillatingTernaryBlock k → a j = 0) ∧
        x = ∑' j, ((a j : ℕ) : ℝ) / (3 : ℝ)^(j + 1) := by
  rw [oscillatingTernarySet, mem_restrictedTernarySet_iff]
  constructor
  · rintro ⟨a, hDigits, hFixed, hValue⟩
    refine ⟨a, hDigits, fun k hk j hj => hFixed j ?_, hValue⟩
    rw [mem_oscillatingTernaryFreePositions_iff_odd hj]
    exact Nat.not_odd_iff_even.2 hk
  · rintro ⟨a, hDigits, hFixed, hValue⟩
    refine ⟨a, hDigits, fun j hj => ?_, hValue⟩
    obtain ⟨k, hk, _⟩ := existsUnique_oscillatingTernaryBlock (Nat.succ_pos j)
    exact hFixed k (Nat.not_odd_iff_even.1 (fun h => hj
      ((mem_oscillatingTernaryFreePositions_iff_odd hk).2 h))) j hk

/-- At every construction scale, `N` equals `2 ^ h`, where `h` counts the
actual free positions up to that level.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_diameterCoveringNumber_level (n : ℕ) :
    diameterCoveringNumber (geometricBoxScale 3 n) oscillatingTernarySet =
      2 ^ restrictedBinaryPositionCount oscillatingTernaryFreePositions n :=
  restrictedTernary_diameterCoveringNumber_level _ _

private theorem oscillatingTernary_sampledExponent (n : ℕ) :
    sampledCoveringExponent 3 (fun r => diameterCoveringNumber r oscillatingTernarySet) n =
      Real.log 2 / Real.log 3 * restrictedBinaryPositionRatio oscillatingTernaryFreePositions n := by
  rw [sampledCoveringExponent, oscillatingTernary_diameterCoveringNumber_level,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, restrictedBinaryPositionRatio]
  ring

/-- The sampled logarithmic ratio is exactly the free-position proportion times
`log 2 / log 3` at every positive ternary level.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_boxCoveringExponent_at_level (n : ℕ) :
    boxCoveringExponent oscillatingTernarySet (geometricBoxScale 3 n) =
      Real.log 2 / Real.log 3 * restrictedBinaryPositionRatio oscillatingTernaryFreePositions n :=
  (sampledCoveringExponent_at_scale 3 (fun r => diameterCoveringNumber r oscillatingTernarySet) n).symm.trans
    (oscillatingTernary_sampledExponent n)

/-- Only looking at even endpoint scales gives exponent zero. The odd endpoint
scales realize the positive upper limiting exponent.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_endpoint_exponents :
    Tendsto (fun k : ℕ => boxCoveringExponent oscillatingTernarySet
      (geometricBoxScale 3 (oscillatingTernaryEndpoint (2*k)))) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => boxCoveringExponent oscillatingTernarySet
      (geometricBoxScale 3 (oscillatingTernaryEndpoint (2*k+1)))) atTop
      (𝓝 (Real.log 2 / Real.log 3)) := by
  have hConst : Tendsto (fun _ : ℕ => Real.log 2 / Real.log 3) atTop (𝓝 (Real.log 2 / Real.log 3)) :=
    tendsto_const_nhds
  constructor
  · simpa only [oscillatingTernary_boxCoveringExponent_at_level, mul_zero] using
      hConst.mul oscillatingTernary_endpoint_positionRatios.1
  · simpa only [oscillatingTernary_boxCoveringExponent_at_level, mul_one] using
      hConst.mul oscillatingTernary_endpoint_positionRatios.2

private def ternaryIsometricEuclideanLine : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun _ : Fin 1 => x)
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply WithLp.ofLp_injective
        funext i
        exact congrArg (fun j => x j) (Subsingleton.elim 0 i) }
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq, Fintype.sum_unique]
    exact Real.sqrt_sq dist_nonneg

private theorem diameterCount_ternaryEuclideanLine_eq {E : Set ℝ} (hE : IsBounded E) (hne : E.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    diameterCoveringNumber r (ternaryIsometricEuclideanLine '' E) = diameterCoveringNumber r E := by
  let e := ternaryIsometricEuclideanLine
  have hTB := hE.isCompact_closure.totallyBounded.subset subset_closure
  have hTImage := (e.isometry.lipschitz.isBounded_image hE).isCompact_closure.totallyBounded.subset subset_closure
  have hIsom : ∀ x ∈ E, ∀ y ∈ E, dist (e x) (e y) ≤ 1 * dist x y := by
    intro x _ y _
    rw [one_mul, e.isometry.dist_eq]
  have hIsomInv : ∀ x ∈ e '' E, ∀ y ∈ e '' E, dist (e.symm x) (e.symm y) ≤ 1 * dist x y := by
    intro x _ y _
    rw [one_mul, e.symm.isometry.dist_eq]
  have hForward := diameterCoveringNumber_image_le_of_lipschitzOn e hTB hne zero_le_one hr hIsom
  have hBack := diameterCoveringNumber_image_le_of_lipschitzOn e.symm hTImage (hne.image e)
    zero_le_one hr hIsomInv
  rw [one_mul] at hForward hBack
  have hSymm : e.symm '' (e '' E) = E := e.toEquiv.symm_image_image E
  rw [hSymm] at hBack
  exact le_antisymm hForward hBack

private theorem real_boxDimensions_eq_geometric_diameterCount {E : Set ℝ} (hE : IsBounded E)
    (hne : E.Nonempty) {a : ℝ} (ha : 1 < a) :
    lowerBoxDimension E = liminf (sampledCoveringExponent a (fun r => diameterCoveringNumber r E)) atTop ∧
    upperBoxDimension E = limsup (sampledCoveringExponent a (fun r => diameterCoveringNumber r E)) atTop := by
  let e := ternaryIsometricEuclideanLine
  have hImage := euclidean_boxDimensions_eq_geometric_diameterCount (by decide : 0 < 1) ha
    (e.isometry.lipschitz.isBounded_image hE) (hne.image e)
  have hFull : boxCoveringExponent (e '' E) =ᶠ[boxScaleFilter] boxCoveringExponent E := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r ∈ Ioo (0 : ℝ) 1 at hr
    rw [boxCoveringExponent, boxCoveringExponent, diameterCount_ternaryEuclideanLine_eq hE hne hr.1]
  have hSampled : (sampledCoveringExponent a fun r => diameterCoveringNumber r (e '' E)) =
      (sampledCoveringExponent a fun r => diameterCoveringNumber r E) := by
    funext n
    have hScale : 0 < geometricBoxScale a n := by
      unfold geometricBoxScale
      have hAPos := zero_lt_one.trans ha
      positivity
    rw [sampledCoveringExponent, sampledCoveringExponent, diameterCount_ternaryEuclideanLine_eq hE hne hScale]
  rw [lowerBoxDimension, upperBoxDimension, liminf_congr hFull, limsup_congr hFull, hSampled] at hImage
  exact hImage

private theorem oscillatingTernary_sampled_lower_upper :
    liminf (sampledCoveringExponent 3 (fun r => diameterCoveringNumber r oscillatingTernarySet)) atTop = 0 ∧
    limsup (sampledCoveringExponent 3 (fun r => diameterCoveringNumber r oscillatingTernarySet)) atTop =
      Real.log 2 / Real.log 3 := by
  let c := Real.log 2 / Real.log 3
  let u := sampledCoveringExponent 3 (fun r => diameterCoveringNumber r oscillatingTernarySet)
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hLo : ∀ᶠ n in atTop, 0 ≤ u n := Eventually.of_forall fun n => by
    rw [show u n = _ from oscillatingTernary_sampledExponent n]
    exact mul_nonneg hc (restrictedBinaryPositionRatio_nonneg _ _)
  have hHi : ∀ᶠ n in atTop, u n ≤ c := Eventually.of_forall fun n => by
    rw [show u n = _ from oscillatingTernary_sampledExponent n]
    exact mul_le_of_le_one_right hc (restrictedBinaryPositionRatio_le_one _ _)
  have hBelow := isBoundedUnder_of_eventually_ge hLo
  have hAbove := isBoundedUnder_of_eventually_le hHi
  let vEven := fun k : ℕ => oscillatingTernaryEndpoint (2*k)
  let vOdd := fun k : ℕ => oscillatingTernaryEndpoint (2*k+1)
  have hEven : Tendsto (u ∘ vEven) atTop (𝓝 0) :=
    oscillatingTernary_endpoint_exponents.1.congr fun k =>
      (sampledCoveringExponent_at_scale 3 (fun r => diameterCoveringNumber r oscillatingTernarySet) (vEven k)).symm
  have hOdd : Tendsto (u ∘ vOdd) atTop (𝓝 c) :=
    oscillatingTernary_endpoint_exponents.2.congr fun k =>
      (sampledCoveringExponent_at_scale 3 (fun r => diameterCoveringNumber r oscillatingTernarySet) (vOdd k)).symm
  have hEvenHi : ∀ᶠ n in map vEven atTop, u n ≤ c :=
    hHi.filter_mono tendsto_oscillatingTernary_evenEndpoint
  have hOddLo : ∀ᶠ n in map vOdd atTop, 0 ≤ u n :=
    hLo.filter_mono tendsto_oscillatingTernary_oddEndpoint
  have hEvenBound := isBoundedUnder_of_eventually_le hEvenHi
  have hOddBound := isBoundedUnder_of_eventually_ge hOddLo
  refine ⟨le_antisymm ?_ (le_liminf_of_le hAbove.isCoboundedUnder_ge hLo),
    le_antisymm (limsup_le_of_le hBelow.isCoboundedUnder_le hHi) ?_⟩
  · rw [← hEven.liminf_eq, liminf_comp]
    exact liminf_le_liminf_of_le tendsto_oscillatingTernary_evenEndpoint hBelow hEvenBound.isCoboundedUnder_ge
  · change c ≤ limsup u atTop
    rw [← hOdd.limsup_eq, limsup_comp]
    exact limsup_le_limsup_of_le tendsto_oscillatingTernary_oddEndpoint hOddBound.isCoboundedUnder_le hAbove

/-- The genuine lower and upper box dimensions, taken over all positive real
scales tending to zero, of the prescribed alternating ternary set.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem oscillatingTernary_boxDimensions :
    lowerBoxDimension oscillatingTernarySet = 0 ∧
    upperBoxDimension oscillatingTernarySet = Real.log 2 / Real.log 3 := by
  obtain ⟨hZero, hUnit⟩ := restrictedTernarySet_zero_mem_subset_unit oscillatingTernaryFreePositions
  have hB : IsBounded oscillatingTernarySet := (isBounded_Icc (0 : ℝ) 1).subset hUnit
  obtain ⟨hLo, hHi⟩ := real_boxDimensions_eq_geometric_diameterCount hB ⟨0, hZero⟩
    (show (1 : ℝ) < 3 by norm_num)
  exact ⟨hLo.trans oscillatingTernary_sampled_lower_upper.1, hHi.trans oscillatingTernary_sampled_lower_upper.2⟩

end MathLibrary.GeometricMeasureTheory
