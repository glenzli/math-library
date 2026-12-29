import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableIntervalCover
import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceGeometry
import MathLibrary.GeometricMeasureTheory.LipschitzCurvePieces.LipschitzCurveDecomposition
import MathLibrary.GeometricMeasureTheory.RectifiableOffPiece.RectifiableOffPieceDensity

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H₁" => Measure.hausdorffMeasure 1

/-- A countable partition up to a null set of the original rectifiable set.
Each piece retains its actual Borel parameter subset, derivative and chord
bounds, and the actual images are pairwise disjoint.

Math Workspace anchor: h-05a9a0a60e91de23
-/
structure RectifiableCurvePartition {n : ℕ} (E : Set 𝔼[n]) where
  curve : ℕ → ℝ → 𝔼[n]
  left : ℕ → ℝ
  right : ℕ → ℝ
  domain : ℕ → Set ℝ
  piece : ∀ i, BilipschitzCurvePiece (curve i) (left i) (right i) (domain i)
  domain_subset_open : ∀ i, domain i ⊆ Ioo (left i) (right i)
  subset_rectifiable : ∀ i, curve i '' domain i ⊆ E
  pairwise_disjoint : Pairwise (Disjoint on fun i => curve i '' domain i)
  complement_null : H₁ (E \ ⋃ i, curve i '' domain i) = 0

namespace RectifiableCurvePartition

variable {n : ℕ} {E : Set 𝔼[n]} (P : RectifiableCurvePartition E)

/-- The actual ambient image of the retained Borel time subset. -/
def image (i : ℕ) : Set 𝔼[n] := P.curve i '' P.domain i

theorem image_measurableSet (i : ℕ) : MeasurableSet (P.image i) := (P.piece i).image_measurableSet

end RectifiableCurvePartition

/-- The initial Lipschitz interval images can be refined into pairwise
disjoint Borel images contained in the original set, still covering it up to
zero Hausdorff length. Pulling the actual disjointization back to each
parameter domain preserves the regularity needed for the local theorem.

Math Workspace anchor: h-05a9a0a60e91de23
-/
theorem rectifiable_has_disjoint_curve_partition {n : ℕ} {E : Set 𝔼[n]} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E) : Nonempty (RectifiableCurvePartition E) := by
  classical
  obtain ⟨γ, K, a, b, hCurves, hNull⟩ := (countableIntervalCurveCover_iff_rectifiable E).mpr hRect
  choose B hCover _ hBor hBounds using fun j =>
    lipschitzCurve_exists_borel_bilipschitz_pieces (γ j) (a j) (b j)
  choose c _ hc _ hDist using hBounds
  let curve (i : ℕ) := γ (Nat.unpair i).1
  let left (i : ℕ) := a (Nat.unpair i).1
  let right (i : ℕ) := b (Nat.unpair i).1
  let domain (i : ℕ) := B (Nat.unpair i).1 (Nat.unpair i).2
  have hSubset (i : ℕ) : domain i ⊆ curveNonzeroSpeedPoints (curve i) (left i) (right i) := by
    change B (Nat.unpair i).1 (Nat.unpair i).2 ⊆ curveNonzeroSpeedPoints _ _ _
    rw [← hCover (Nat.unpair i).1]
    exact subset_iUnion (B (Nat.unpair i).1) (Nat.unpair i).2
  have P (i : ℕ) : BilipschitzCurvePiece (curve i) (left i) (right i) (domain i) := by
    exact {
      ordered := (hCurves (Nat.unpair i).1).1
      subset_interval := fun _ hx => Ioo_subset_Icc_self (hSubset i hx).1
      measurableSet := hBor (Nat.unpair i).1 (Nat.unpair i).2
      upper := K (Nat.unpair i).1
      lipschitz := (hCurves (Nat.unpair i).1).2.lipschitzOnWith
      lower := c (Nat.unpair i).1 (Nat.unpair i).2
      lower_pos := hc (Nat.unpair i).1 (Nat.unpair i).2
      lower_bound := fun _ _ hs ht => (hDist (Nat.unpair i).1 (Nat.unpair i).2 hs ht).1
      differentiable := fun _ ht _ => (hSubset i ht).2.1
      speed_ne_zero := fun _ ht _ => (hSubset i ht).2.2
    }
  let J (i : ℕ) := E ∩ curve i '' domain i
  let G := disjointed J
  let D (i : ℕ) := domain i ∩ curve i ⁻¹' G i
  have hG : ∀ i, MeasurableSet (G i) :=
    MeasurableSet.disjointed (fun i => hE.inter (P i).image_measurableSet)
  have hGJ (i : ℕ) : G i ⊆ J i := disjointed_subset J i
  have hD (i : ℕ) : MeasurableSet (D i) := by
    let g : domain i → 𝔼[n] := (domain i).restrict (curve i)
    have hg : Measurable g := ((P i).lipschitz.continuousOn.mono (P i).subset_interval).restrict.measurable
    have hDImage : (Subtype.val : domain i → ℝ) '' (g ⁻¹' G i) = D i := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.property, hs⟩
      · rintro ⟨ht, hImage⟩
        exact ⟨⟨t, ht⟩, hImage, rfl⟩
    rw [← hDImage]
    exact (MeasurableEmbedding.subtype_coe (P i).measurableSet).measurableSet_image' (hg (hG i))
  have hImage (i : ℕ) : curve i '' D i = G i := by
    change curve i '' (domain i ∩ curve i ⁻¹' G i) = G i
    rw [image_inter_preimage, inter_eq_right.mpr ((hGJ i).trans inter_subset_right)]
  let Bad (j : ℕ) := γ j '' (Icc (a j) (b j) \ curveNonzeroSpeedPoints (γ j) (a j) (b j))
  have hBad : H₁ (⋃ j, Bad j) = 0 :=
    measure_iUnion_null (fun j => hausdorffMeasure_lipschitzCurve_bad_image (hCurves j).2.lipschitzOnWith)
  refine ⟨{
    curve := curve
    left := left
    right := right
    domain := D
    piece := fun i => {
      (P i) with
      subset_interval := inter_subset_left.trans (P i).subset_interval
      measurableSet := hD i
      lower_bound := fun _ _ hs ht => (P i).lower_bound hs.1 ht.1
      differentiable := fun _ ht hInterior => (P i).differentiable ht.1 hInterior
      speed_ne_zero := fun _ ht hInterior => (P i).speed_ne_zero ht.1 hInterior
    }
    domain_subset_open := fun i _ hx => (hSubset i hx.1).1
    subset_rectifiable := fun i => by rw [hImage]; exact (hGJ i).trans inter_subset_left
    pairwise_disjoint := by simp_rw [hImage]; exact disjoint_disjointed J
    complement_null := ?_
  }⟩
  simp_rw [hImage]
  rw [iUnion_disjointed]
  apply measure_mono_null _ (measure_union_null hNull hBad)
  rintro x ⟨hxE, hNotJ⟩
  by_cases hx : x ∈ ⋃ j, γ j '' Icc (a j) (b j)
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    by_cases hGood : t ∈ curveNonzeroSpeedPoints (γ j) (a j) (b j)
    · rw [← hCover j] at hGood
      obtain ⟨i, hi⟩ := mem_iUnion.mp hGood
      exact (hNotJ (mem_iUnion.mpr ⟨Nat.pair j i, hxE, by
        simpa only [curve, domain, Nat.unpair_pair] using mem_image_of_mem (γ j) hi⟩)).elim
    · exact Or.inr (mem_iUnion.mpr ⟨j, ⟨t, ⟨ht, hGood⟩, rfl⟩⟩)
  · exact Or.inl ⟨hxE, hx⟩

namespace RectifiableCurvePartition

variable {n : ℕ} {E : Set 𝔼[n]} (P : RectifiableCurvePartition E)

/-- Each retained piece sees the original set's remaining Hausdorff length
as negligible in small open balls. The measure here is the actual
restriction to the difference of the original set and the retained image.

Math Workspace anchor: h-05a9a0a60e91de23
-/
theorem ae_off_piece_ball_real_div [IsLocallyFiniteMeasure ((H₁ : Measure 𝔼[n]).restrict E)] (i : ℕ) :
    ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict (P.image i)),
      Tendsto (fun r : ℝ => ((H₁ : Measure 𝔼[n]).restrict (E \ P.image i)).real (ball x r) / r)
        (𝓝[>] 0) (𝓝 0) := by
  let A := P.domain i
  let G := P.image i
  let f := A.restrict (P.curve i)
  let ν := (H₁ : Measure 𝔼[n]).restrict (E \ G)
  have hG : MeasurableSet G := P.image_measurableSet i
  have hνEq : ν = ((H₁ : Measure 𝔼[n]).restrict E).restrict Gᶜ := by
    rw [Measure.restrict_restrict hG.compl, inter_comm Gᶜ E]
    rfl
  letI : IsLocallyFiniteMeasure ν := by rw [hνEq]; infer_instance
  have hRange : range f = G := range_restrict _ _
  have hZero : ν (range f) = 0 := by
    rw [hRange, Measure.restrict_apply hG, show G ∩ (E \ G) = ∅ by ext x; simp, measure_empty]
  have hLip : LipschitzWith (P.piece i).upper f :=
    ((P.piece i).lipschitz.mono (P.piece i).subset_interval).to_restrict
  let k : ℝ≥0 := ⟨((P.piece i).lower)⁻¹, inv_nonneg.mpr (P.piece i).lower_pos.le⟩
  have hAnti : AntilipschitzWith k f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change dist x.val y.val ≤ ((P.piece i).lower)⁻¹ * dist (P.curve i x.val) (P.curve i y.val)
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (P.piece i).lower_pos).2 (by
      simpa only [mul_comm] using (P.piece i).lower_bound x.property y.property)
  have hBounded : Bornology.IsBounded A := isCompact_Icc.isBounded.subset (P.piece i).subset_interval
  have hOff := ae_tendsto_off_rectifiable_piece_ball_real_div (P.piece i).measurableSet hBounded
    hLip hAnti ν hZero
  rwa [hRange] at hOff

end RectifiableCurvePartition

end MathLibrary.GeometricMeasureTheory
