import MathLibrary.GeometricMeasureTheory.Polyline.PolygonalVariation
import MathLibrary.GeometricMeasureTheory.LipschitzSegments.FiniteSegmentUnions
import Mathlib.Geometry.Euclidean.Volume.Measure

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "A" => (WithLp.toLp 2 ![(0 : ℝ), 0] : Plane)
local notation "B" => (WithLp.toLp 2 ![(3 : ℝ), 0] : Plane)
local notation "C" => (WithLp.toLp 2 ![(3 : ℝ), 2] : Plane)
local notation "D" => (WithLp.toLp 2 ![(3 : ℝ), 1] : Plane)

private def firstAffine : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap A B
private def secondAffine : ℝ →ᵃ[ℝ] Plane :=
  (AffineMap.lineMap B C).comp (AffineMap.lineMap (-1 : ℝ) 0)
private def thirdAffine : ℝ →ᵃ[ℝ] Plane :=
  (AffineMap.lineMap C D).comp (AffineMap.lineMap (-2 : ℝ) (-1))

private theorem secondAffine_apply (t : ℝ) : secondAffine t = AffineMap.lineMap B C (t - 1) := by
  change AffineMap.lineMap B C (AffineMap.lineMap (-1 : ℝ) 0 t) = _
  congr 1
  rw [AffineMap.lineMap_apply_ring']
  ring

private theorem thirdAffine_apply (t : ℝ) : thirdAffine t = AffineMap.lineMap C D (t - 2) := by
  change AffineMap.lineMap C D (AffineMap.lineMap (-2 : ℝ) (-1) t) = _
  congr 1
  rw [AffineMap.lineMap_apply_ring']
  ring

/-- The piecewise affine path through the four specified Euclidean points.

Math Workspace anchor: h-c1405cebf9ccfe89
-/
def foldbackPolyline (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then firstAffine t else if t ≤ 2 then secondAffine t else thirdAffine t

private theorem first_piece : EqOn foldbackPolyline firstAffine (Icc 0 1) := by
  intro t ht
  simp only [foldbackPolyline, if_pos ht.2]

private theorem second_piece : EqOn foldbackPolyline secondAffine (Icc 1 2) := by
  intro t ht
  by_cases h : t ≤ 1
  · have heq : t = 1 := le_antisymm h ht.1
    subst t
    simp only [foldbackPolyline, if_pos h, firstAffine, secondAffine_apply]
    norm_num
  · simp only [foldbackPolyline, if_neg h, if_pos ht.2]

private theorem third_piece : EqOn foldbackPolyline thirdAffine (Icc 2 3) := by
  intro t ht
  have h₁ : ¬ t ≤ 1 := by linarith [ht.1]
  by_cases h₂ : t ≤ 2
  · have heq : t = 2 := le_antisymm h₂ ht.1
    subst t
    simp only [foldbackPolyline, if_neg h₁, if_pos h₂, secondAffine_apply, thirdAffine_apply]
    norm_num
  · simp only [foldbackPolyline, if_neg h₁, if_neg h₂]

/-- The four vertices occur at times zero, one, two, and three.

Math Workspace anchor: h-c1405cebf9ccfe89
-/
theorem foldbackPolyline_nodes :
    foldbackPolyline 0 = A ∧ foldbackPolyline 1 = B ∧
      foldbackPolyline 2 = C ∧ foldbackPolyline 3 = D := by
  constructor
  · norm_num [foldbackPolyline, firstAffine]
  constructor
  · norm_num [foldbackPolyline, firstAffine]
  constructor
  · simp only [foldbackPolyline, if_neg (show ¬ (2 : ℝ) ≤ 1 by norm_num),
      if_pos (show (2 : ℝ) ≤ 2 by norm_num), secondAffine_apply]
    norm_num
  · simp only [foldbackPolyline, if_neg (show ¬ (3 : ℝ) ≤ 1 by norm_num),
      if_neg (show ¬ (3 : ℝ) ≤ 2 by norm_num), thirdAffine_apply]
    norm_num

private theorem continuousOn_foldbackPolyline : ContinuousOn foldbackPolyline (Icc 0 3) := by
  have h₀ : Continuous firstAffine := AffineMap.lineMap_continuous
  have h₁ : Continuous secondAffine := AffineMap.lineMap_continuous.comp AffineMap.lineMap_continuous
  have h₂ : Continuous thirdAffine := AffineMap.lineMap_continuous.comp AffineMap.lineMap_continuous
  have c₀ : ContinuousOn foldbackPolyline (Icc 0 1) := h₀.continuousOn.congr first_piece
  have c₁ : ContinuousOn foldbackPolyline (Icc 1 2) := h₁.continuousOn.congr second_piece
  have c₂ : ContinuousOn foldbackPolyline (Icc 2 3) := h₂.continuousOn.congr third_piece
  have c₀₁ : ContinuousOn foldbackPolyline (Icc 0 2) := by
    have h := c₀.union_of_isClosed c₁ isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)] at h
  have h := c₀₁.union_of_isClosed c₂ isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num)] at h

private theorem image_eq_segment_of_affine {u v : ℝ} {F : ℝ →ᵃ[ℝ] Plane}
    (huv : u ≤ v) (h : EqOn foldbackPolyline F (Icc u v)) :
    foldbackPolyline '' Icc u v = segment ℝ (foldbackPolyline u) (foldbackPolyline v) := by
  rw [h.image_eq, ← segment_eq_Icc huv, image_segment,
    ← h (left_mem_Icc.mpr huv), ← h (right_mem_Icc.mpr huv)]

private theorem images_first_two_segments :
    foldbackPolyline '' Icc 0 2 = segment ℝ A B ∪ segment ℝ B C := by
  obtain ⟨h₀, h₁, h₂, _⟩ := foldbackPolyline_nodes
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num),
    image_union, image_eq_segment_of_affine (by norm_num) first_piece,
    image_eq_segment_of_affine (by norm_num) second_piece, h₀, h₁, h₂]

private theorem third_segment_subset_second : segment ℝ C D ⊆ segment ℝ B C := by
  apply (convex_segment (𝕜 := ℝ) B C).segment_subset (right_mem_segment ℝ B C)
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [PiLp.add_apply, PiLp.smul_apply]

private theorem full_and_truncated_images_equal :
    foldbackPolyline '' Icc 0 3 = foldbackPolyline '' Icc 0 2 := by
  obtain ⟨_, _, h₂, h₃⟩ := foldbackPolyline_nodes
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num),
    image_union, image_eq_segment_of_affine (by norm_num) third_piece, h₂, h₃, images_first_two_segments]
  exact union_eq_left.mpr (third_segment_subset_second.trans subset_union_right)

private theorem coordinate_eq_of_mem_segment {p q x : Plane}
    (hx : x ∈ segment ℝ p q) (i : Fin 2) (hc : p i = q i) :
    x i = p i := by
  obtain ⟨α, β, _, _, hab, rfl⟩ := hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hc, ← add_mul, hab, one_mul]

private theorem first_two_segments_intersection : segment ℝ A B ∩ segment ℝ B C = ({B} : Set Plane) := by
  ext z
  constructor
  · intro hz
    apply mem_singleton_iff.mpr
    apply PiLp.ext
    intro i
    fin_cases i
    · exact coordinate_eq_of_mem_segment hz.2 0 (by norm_num)
    · exact coordinate_eq_of_mem_segment hz.1 1 (by norm_num)
  · rintro ⟨⟩
    exact ⟨right_mem_segment ℝ A B, left_mem_segment ℝ B C⟩

private theorem ab_distance : edist A B = (3 : ℝ≥0∞) := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

private theorem bc_distance : edist B C = (2 : ℝ≥0∞) := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

private theorem cd_distance : edist C D = (1 : ℝ≥0∞) := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

private theorem truncated_image_measure : μH[1] (foldbackPolyline '' Icc 0 2) = 5 := by
  let P : Fin 2 → Plane := ![A, B]
  let Q : Fin 2 → Plane := ![B, C]
  have hPair : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)), i ≠ j →
      (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change (segment ℝ A B ∩ segment ℝ B C).Subsingleton
      rw [first_two_segments_intersection]
      exact Set.subsingleton_singleton
    · change (segment ℝ B C ∩ segment ℝ A B).Subsingleton
      rw [inter_comm, first_two_segments_intersection]
      exact Set.subsingleton_singleton
    · exact (hij rfl).elim
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), segment ℝ (P i) (Q i)) =
      segment ℝ A B ∪ segment ℝ B C := by
    ext z
    simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have h := hausdorffMeasure_biUnion_segments Finset.univ P Q hPair
  rw [hU, Fin.sum_univ_two] at h
  change μH[1] (segment ℝ A B ∪ segment ℝ B C) = edist A B + edist B C at h
  rw [images_first_two_segments, h, ab_distance, bc_distance]
  norm_num

private theorem affine_piece_at (i : ℕ) (hi : i < 3) :
    ∃ F : ℝ →ᵃ[ℝ] Plane, EqOn foldbackPolyline F (Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact ⟨firstAffine, by simpa [Nat.cast_add] using first_piece⟩
  · exact ⟨secondAffine, by simpa [Nat.cast_add] using second_piece⟩
  · exact ⟨thirdAffine, third_piece⟩

private theorem variation_at_node (n : ℕ) (hn : n ≤ 3) :
    eVariationOn foldbackPolyline (Icc (0 : ℝ) n) =
      ∑ i ∈ Finset.range n, edist (foldbackPolyline ((i + 1 : ℕ) : ℝ)) (foldbackPolyline (i : ℝ)) := by
  have hmono : StrictMono (fun i : ℕ => (i : ℝ)) := by
    intro i j hij
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hij
  have h := eVariationOn_Icc_eq_sum_of_piecewise_affine foldbackPolyline
    (hmono.strictMonoOn (Iic n)) (fun i hi => affine_piece_at i ((Finset.mem_range.mp hi).trans_le hn))
  simpa only [Nat.cast_zero] using h

/-- The full and truncated paths have the same length-five trajectory. The full
path's parameter variation is six, and the variation through time two is five.

Math Workspace anchor: h-c1405cebf9ccfe89
-/
theorem foldbackPolyline_length_and_image :
    ContinuousOn foldbackPolyline (Icc 0 3) ∧
    eVariationOn foldbackPolyline (Icc 0 3) = 6 ∧
    eVariationOn foldbackPolyline (Icc 0 2) = 5 ∧
    foldbackPolyline '' Icc 0 3 = foldbackPolyline '' Icc 0 2 ∧
    μH[1] (foldbackPolyline '' Icc 0 3) = 5 ∧ μH[1] (foldbackPolyline '' Icc 0 2) = 5 := by
  refine ⟨continuousOn_foldbackPolyline, ?_, ?_, full_and_truncated_images_equal, ?_,
    truncated_image_measure⟩
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := foldbackPolyline_nodes
    have h := variation_at_node 3 (by decide)
    norm_num [Finset.sum_range_succ, h₀, h₁, h₂, h₃, edist_comm B A, edist_comm C B, edist_comm D C,
      ab_distance, bc_distance, cd_distance] at h
    exact h
  · obtain ⟨h₀,h₁,h₂,_⟩ := foldbackPolyline_nodes
    have h := variation_at_node 2 (by decide)
    norm_num [Finset.sum_range_succ, h₀, h₁, h₂, edist_comm B A, edist_comm C B,
      ab_distance, bc_distance] at h
    exact h
  · rw [full_and_truncated_images_equal]
    exact truncated_image_measure

end

end MathLibrary.GeometricMeasureTheory
