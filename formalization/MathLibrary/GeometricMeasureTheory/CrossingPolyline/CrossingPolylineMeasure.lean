import MathLibrary.GeometricMeasureTheory.CrossingPolyline.CrossingPolylinePath
import MathLibrary.GeometricMeasureTheory.LipschitzSegments.FiniteSegmentUnions

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "A" => crossingPolylineNode 0
local notation "B" => crossingPolylineNode 1
local notation "C" => crossingPolylineNode 2
local notation "D" => crossingPolylineNode 3
local notation "O" => crossingPolylineNode 4

private theorem ab_on_diagonal {z : Plane} (hz : z ∈ segment ℝ A B) : z 1 = z 0 := by
  obtain ⟨a,b,_,_,_,rfl⟩ := hz
  rfl

private theorem bc_on_horizontal {z : Plane} (hz : z ∈ segment ℝ B C) : z 1 = 1 := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hz
  simpa [PiLp.add_apply, PiLp.smul_apply, crossingPolylineNode] using hab

private theorem cd_on_antidiagonal {z : Plane} (hz : z ∈ segment ℝ C D) : z 1 = -z 0 := by
  obtain ⟨a,b,_,_,_,rfl⟩ := hz
  norm_num [PiLp.add_apply, PiLp.smul_apply, crossingPolylineNode]
  ring

/-- The origin is an interior point of each of the two crossing legs.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_origin_mem_openSegments : O ∈ openSegment ℝ A B ∧ O ∈ openSegment ℝ C D := by
  constructor <;> refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
    apply PiLp.ext <;> intro i <;> fin_cases i <;> norm_num [PiLp.add_apply, PiLp.smul_apply, crossingPolylineNode]

/-- The two usual junctions and the interior crossing are exactly the pairwise intersections.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_segment_intersections :
    segment ℝ A B ∩ segment ℝ B C = ({B} : Set Plane) ∧
    segment ℝ B C ∩ segment ℝ C D = ({C} : Set Plane) ∧
    segment ℝ A B ∩ segment ℝ C D = ({O} : Set Plane) := by
  constructor
  · ext z
    constructor
    · intro hz
      have h₁ := ab_on_diagonal hz.1
      have h₂ := bc_on_horizontal hz.2
      apply mem_singleton_iff.mpr
      apply PiLp.ext
      intro i
      fin_cases i
      · change z 0 = 1
        linarith only [h₁, h₂]
      · exact h₂
    · rintro ⟨⟩
      exact ⟨right_mem_segment ℝ A B, left_mem_segment ℝ B C⟩
  constructor
  · ext z
    constructor
    · intro hz
      have h₁ := bc_on_horizontal hz.1
      have h₂ := cd_on_antidiagonal hz.2
      apply mem_singleton_iff.mpr
      apply PiLp.ext
      intro i
      fin_cases i
      · change z 0 = -1
        linarith only [h₁, h₂]
      · exact h₁
    · rintro ⟨⟩
      exact ⟨right_mem_segment ℝ B C, left_mem_segment ℝ C D⟩
  · ext z
    constructor
    · intro hz
      have h₁ := ab_on_diagonal hz.1
      have h₂ := cd_on_antidiagonal hz.2
      apply mem_singleton_iff.mpr
      apply PiLp.ext
      intro i
      fin_cases i
      · change z 0 = 0
        linarith only [h₁, h₂]
      · change z 1 = 0
        linarith only [h₁, h₂]
    · rintro ⟨⟩
      exact ⟨openSegment_subset_segment ℝ A B crossingPolyline_origin_mem_openSegments.1,
        openSegment_subset_segment ℝ C D crossingPolyline_origin_mem_openSegments.2⟩

/-- The final leg retraces part of the third segment already in the curve's image.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_final_segment_subset : segment ℝ D O ⊆ segment ℝ C D :=
  (convex_segment (𝕜 := ℝ) C D).segment_subset (right_mem_segment ℝ C D)
    (openSegment_subset_segment ℝ C D crossingPolyline_origin_mem_openSegments.2)

/-- The whole trace equals the union of the first three genuine Euclidean segments.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem crossingPolyline_trace :
    crossingPolyline '' Icc 0 4 = (segment ℝ A B ∪ segment ℝ B C) ∪ segment ℝ C D := by
  have h₀ : crossingPolyline '' Icc 0 1 = segment ℝ A B := by
    simpa using crossingPolyline_image_node_interval 0 (by omega)
  have h₁ : crossingPolyline '' Icc 1 2 = segment ℝ B C := by
    simpa using crossingPolyline_image_node_interval 1 (by omega)
  have h₂ : crossingPolyline '' Icc 2 3 = segment ℝ C D := by
    simpa using crossingPolyline_image_node_interval 2 (by omega)
  have h₃ : crossingPolyline '' Icc 3 4 = segment ℝ D O := by
    simpa using crossingPolyline_image_node_interval 3 (by omega)
  have hcover : ((Icc (0 : ℝ) 1 ∪ Icc 1 2) ∪ Icc 2 3) ∪ Icc 3 4 = Icc 0 4 := by
    rw [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num),
      Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num),
      Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 3 by norm_num) (show (3 : ℝ) ≤ 4 by norm_num)]
  rw [← hcover, image_union, image_union, image_union, h₀, h₁, h₂, h₃]
  exact union_eq_left.mpr (crossingPolyline_final_segment_subset.trans subset_union_right)

private theorem sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 4*2 by norm_num, Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num)]
  norm_num [Real.sqrt_eq_iff_eq_sq]

private theorem ab_edist : edist A B = ENNReal.ofReal (2 * Real.sqrt 2) := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [crossingPolylineNode, Real.dist_eq, sqrt_eight]

private theorem bc_edist : edist B C = ENNReal.ofReal 2 := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [crossingPolylineNode, Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

private theorem cd_edist : edist C D = ENNReal.ofReal (2 * Real.sqrt 2) := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [crossingPolylineNode, Real.dist_eq, sqrt_eight]

private theorem do_edist : edist D O = ENNReal.ofReal (Real.sqrt 2) := by
  rw [edist_dist, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  norm_num [crossingPolylineNode, Real.dist_eq]

/-- Crossings of single points do not change the total Hausdorff length of the three distinct legs.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem hausdorffMeasure_crossingPolyline :
    μH[1] (crossingPolyline '' Icc 0 4) = ENNReal.ofReal (4 * Real.sqrt 2 + 2) := by
  let P : Fin 3 → Plane := ![A, B, C]
  let Q : Fin 3 → Plane := ![B, C, D]
  obtain ⟨h01, h12, h02⟩ := crossingPolyline_segment_intersections
  have hPair : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)), i ≠ j →
      (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change (segment ℝ A B ∩ segment ℝ B C).Subsingleton
      simpa only [h01] using (Set.subsingleton_singleton : ({B} : Set Plane).Subsingleton)
    · change (segment ℝ A B ∩ segment ℝ C D).Subsingleton
      simpa only [h02] using (Set.subsingleton_singleton : ({O} : Set Plane).Subsingleton)
    · change (segment ℝ B C ∩ segment ℝ A B).Subsingleton
      rw [inter_comm, h01]
      exact Set.subsingleton_singleton
    · exact (hij rfl).elim
    · change (segment ℝ B C ∩ segment ℝ C D).Subsingleton
      simpa only [h12] using (Set.subsingleton_singleton : ({C} : Set Plane).Subsingleton)
    · change (segment ℝ C D ∩ segment ℝ A B).Subsingleton
      rw [inter_comm, h02]
      exact Set.subsingleton_singleton
    · change (segment ℝ C D ∩ segment ℝ B C).Subsingleton
      rw [inter_comm, h12]
      exact Set.subsingleton_singleton
    · exact (hij rfl).elim
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 3)), segment ℝ (P i) (Q i)) =
      (segment ℝ A B ∪ segment ℝ B C) ∪ segment ℝ C D := by
    ext z
    simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have h := hausdorffMeasure_biUnion_segments Finset.univ P Q hPair
  rw [hU, Fin.sum_univ_three] at h
  change μH[1] ((segment ℝ A B ∪ segment ℝ B C) ∪ segment ℝ C D) =
    edist A B + edist B C + edist C D at h
  rw [crossingPolyline_trace, h, ab_edist, bc_edist, cd_edist,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Real.sqrt 2) zero_le_two,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Real.sqrt 2 + 2) (by positivity : 0 ≤ 2 * Real.sqrt 2)]
  congr 1
  ring

/-- The true parameter variation counts the last leg in addition to the three crossed legs.

Math Workspace anchor: h-79b5ac53e5b8c9f0
-/
theorem eVariationOn_crossingPolyline :
    eVariationOn crossingPolyline (Icc 0 4) = ENNReal.ofReal (5 * Real.sqrt 2 + 2) := by
  rw [eVariationOn_crossingPolyline_eq_node_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  rw [edist_comm B A, edist_comm C B, edist_comm D C, edist_comm O D,
    ab_edist, bc_edist, cd_edist, do_edist,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Real.sqrt 2) zero_le_two,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Real.sqrt 2 + 2) (by positivity : 0 ≤ 2 * Real.sqrt 2),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Real.sqrt 2 + 2 + 2 * Real.sqrt 2) (Real.sqrt_nonneg _)]
  congr 1
  ring

end

end MathLibrary.GeometricMeasureTheory
