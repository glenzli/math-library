import MathLibrary.AffineProjectiveGeometry.AffineCombinationFibers
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MathLibrary.AffineProjectiveGeometry.TriangleCoordinates

open AffineCombinationFibers (Plane)
open AffineSubspace
open scoped BigOperators

noncomputable section

/-- Every noncollinear triple in the real plane gives an affine basis. -/
def triangleBasis (p : Fin 3 → Plane) (hp : ¬Collinear ℝ (Set.range p)) : AffineBasis (Fin 3) ℝ Plane := by
  have hi : AffineIndependent ℝ p := (affineIndependent_iff_not_collinear (k := ℝ)).mpr hp
  refine ⟨p, hi, (hi.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr ?_⟩
  norm_num [Plane, Module.finrank_prod]

section Levels

variable (b : AffineBasis (Fin 3) ℝ Plane)

/-- A point with second coefficient `t` and third coefficient `s`. -/
def levelPoint (t s : ℝ) : Plane := b 0 + s • (b 2 - b 0) + t • (b 1 - b 0)

/-- The line with base point `p₀ + s • (p₂ - p₀)` and direction `ℝ ∙ (p₁ - p₀)`. -/
def levelLine (s : ℝ) : AffineSubspace ℝ Plane :=
  mk' (b 0 + s • (b 2 - b 0)) (ℝ ∙ (b 1 - b 0))

private theorem coords_sum_of_three (w : Fin 3 → ℝ) (hw : w 0 + w 1 + w 2 = 1) (i : Fin 3) :
    b.coord i (w 0 • b 0 + w 1 • b 1 + w 2 • b 2) = w i := by
  have hw' : (∑ j, w j) = 1 := by simpa only [Fin.sum_univ_three] using hw
  have hc := Finset.affineCombination_eq_linear_combination Finset.univ b w hw'
  rw [Fin.sum_univ_three] at hc
  rw [← hc]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw'

/-- The explicit parameter point has the entire barycentric coordinate family `(1-t-s,t,s)`. -/
theorem levelPoint_coords (t s : ℝ) (i : Fin 3) : b.coord i (levelPoint b t s) = ![1 - t - s, t, s] i := by
  have h : levelPoint b t s = (1 - t - s) • b 0 + t • b 1 + s • b 2 := by
    ext <;> simp [levelPoint, smul_eq_mul] <;> ring
  rw [h]
  exact coords_sum_of_three b ![1 - t - s, t, s] (by change 1 - t - s + t + s = 1; ring) i

private theorem eq_levelPoint_of_coord {x : Plane} {s : ℝ} (hx : b.coord 2 x = s) :
    x = levelPoint b (b.coord 1 x) s := by
  have hsum := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at hsum
  symm
  apply b.ext_elem
  intro i
  rw [levelPoint_coords]
  fin_cases i
  · change 1 - b.coord 1 x - s = b.coord 0 x
    linarith
  · rfl
  · exact hx.symm

/-- Math Workspace anchor: h-23d0b7a6d62550de. Fixing the third barycentric coordinate
cuts out the stated affine line. -/
theorem mem_levelLine_iff (s : ℝ) (x : Plane) : x ∈ levelLine b s ↔ b.coord 2 x = s := by
  rw [levelLine, mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have hx : x = levelPoint b t s := by
      rw [levelPoint, add_comm _ (t • (b 1 - b 0)), ht, vsub_eq_sub, sub_add_cancel]
    rw [hx, levelPoint_coords]
    rfl
  · intro hx
    have he := eq_levelPoint_of_coord b hx
    refine ⟨b.coord 1 x, ?_⟩
    conv_rhs => rw [he]
    change _ = (b 0 + s • (b 2 - b 0) + b.coord 1 x • (b 1 - b 0)) - (b 0 + s • (b 2 - b 0))
    rw [add_comm _ (b.coord 1 x • (b 1 - b 0)), add_sub_cancel_right]

/-- Every level line is one-dimensional. -/
theorem levelLine_finrank (s : ℝ) : Module.finrank ℝ (levelLine b s).direction = 1 := by
  rw [levelLine, direction_mk']
  exact finrank_span_singleton (sub_ne_zero.mpr fun h => (by decide : (1 : Fin 3) ≠ 0) (b.ind.injective h))

/-- At level zero the line is the line through the first two vertices. -/
theorem levelLine_zero : levelLine b 0 = line[ℝ, b 0, b 1] := by
  have h := mk'_eq (left_mem_affineSpan_pair ℝ (b 0) (b 1))
  rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub] at h
  simpa only [levelLine, zero_smul, add_zero] using h

/-- Every line parallel to the base edge is represented at a unique level. -/
theorem existsUnique_levelLine (L : AffineSubspace ℝ Plane) (hL : (L : Set Plane).Nonempty)
    (hdir : L.direction = (line[ℝ, b 0, b 1]).direction) : ∃! s, L = levelLine b s := by
  obtain ⟨x, hx⟩ := hL
  let s := b.coord 2 x
  have hx' : x ∈ levelLine b s := (mem_levelLine_iff b s x).mpr rfl
  refine ⟨s, (eq_iff_direction_eq_of_mem hx hx').mpr ?_, fun t ht => ?_⟩
  · rw [hdir, ← levelLine_zero b, levelLine, levelLine, direction_mk', direction_mk']
  · exact ((mem_levelLine_iff b t x).mp (ht ▸ hx)).symm

private theorem lineMap_base_eq_levelPoint (t : ℝ) : AffineMap.lineMap (b 0) (b 1) t = levelPoint b t 0 := by
  rw [AffineMap.lineMap_apply_module', levelPoint, zero_smul, add_zero, add_comm]

/-- The base segment is exactly the zero level with the second coordinate between zero and one. -/
theorem mem_base_segment_iff (x : Plane) :
    x ∈ segment ℝ (b 0) (b 1) ↔ b.coord 2 x = 0 ∧ b.coord 1 x ∈ Set.Icc 0 1 := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [lineMap_base_eq_levelPoint b t, levelPoint_coords, levelPoint_coords]
    exact ⟨rfl, ht⟩
  · rintro ⟨hx, ht⟩
    exact ⟨b.coord 1 x, ht, (lineMap_base_eq_levelPoint b _).trans (eq_levelPoint_of_coord b hx).symm⟩

end Levels

section Medians

variable (b : AffineBasis (Fin 3) ℝ Plane)

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

private theorem indices_distinct (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by
  fin_cases i <;> decide

private theorem index_cases (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- The midpoint of the edge opposite a vertex. -/
def oppositeMidpoint (i : Fin 3) : Plane := midpoint ℝ (b (i + 1)) (b (i + 2))

/-- The line through a vertex and the opposite midpoint. -/
def medianLine (i : Fin 3) : AffineSubspace ℝ Plane := line[ℝ, b i, oppositeMidpoint b i]

/-- The centroid of the three vertices. -/
abbrev center : Plane := Finset.univ.centroid ℝ b

private theorem coord_median_point (i j : Fin 3) (t : ℝ) :
    b.coord j (AffineMap.lineMap (b i) (oppositeMidpoint b i) t) =
      (1 - t) * (if j = i then 1 else 0) +
        t * (((if j = i + 1 then 1 else 0) + (if j = i + 2 then 1 else 0)) / 2) := by
  rw [(b.coord j).apply_lineMap, AffineMap.lineMap_apply_ring, oppositeMidpoint,
    AffineMap.map_midpoint, midpoint_eq_smul_add, b.coord_apply, b.coord_apply, b.coord_apply]
  simp [invOf_eq_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem coord_median_self (i : Fin 3) (t : ℝ) :
    b.coord i (AffineMap.lineMap (b i) (oppositeMidpoint b i) t) = 1 - t := by
  obtain ⟨h₁, h₂, _⟩ := indices_distinct i
  rw [coord_median_point, if_pos rfl, if_neg h₁, if_neg h₂]
  ring

private theorem coord_median_next (i : Fin 3) (t : ℝ) :
    b.coord (i + 1) (AffineMap.lineMap (b i) (oppositeMidpoint b i) t) = t / 2 := by
  obtain ⟨h₁, _, h⟩ := indices_distinct i
  rw [coord_median_point, if_neg h₁.symm, if_pos rfl, if_neg h]
  ring

private theorem coord_median_last (i : Fin 3) (t : ℝ) :
    b.coord (i + 2) (AffineMap.lineMap (b i) (oppositeMidpoint b i) t) = t / 2 := by
  obtain ⟨_, h₂, h⟩ := indices_distinct i
  rw [coord_median_point, if_neg h₂.symm, if_neg h.symm, if_pos rfl]
  ring

/-- The opposite midpoint is distinct from the vertex. -/
theorem oppositeMidpoint_ne_vertex (i : Fin 3) : oppositeMidpoint b i ≠ b i := by
  intro h
  have hc := coord_median_self b i 1
  rw [AffineMap.lineMap_apply_one, h, b.coord_apply_eq] at hc
  norm_num at hc

private theorem sum_coords_cyclic (x : Plane) (i : Fin 3) :
    b.coord i x + b.coord (i + 1) x + b.coord (i + 2) x = 1 := by
  have h := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at h
  fin_cases i
  · exact h
  · change b.coord 1 x + b.coord 2 x + b.coord 0 x = 1
    linarith
  · change b.coord 2 x + b.coord 0 x + b.coord 1 x = 1
    linarith

/-- The equation of each median is equality of the two opposite barycentric coordinates. -/
theorem mem_median_iff (i : Fin 3) (x : Plane) :
    x ∈ medianLine b i ↔ b.coord (i + 1) x = b.coord (i + 2) x := by
  rw [medianLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [coord_median_next, coord_median_last]
  · intro h
    have hs := sum_coords_cyclic b x i
    let t := 2 * b.coord (i + 1) x
    refine ⟨t, b.ext_elem fun j => ?_⟩
    rcases index_cases i j with rfl | rfl | rfl
    · rw [coord_median_self]
      dsimp [t]
      linarith
    · rw [coord_median_next]
      dsimp [t]
      ring
    · rw [coord_median_last, ← h]
      dsimp [t]
      ring

/-- All three barycentric coordinates of the centroid are `1/3`. -/
theorem center_coord (i : Fin 3) : b.coord i (center b) = 1 / 3 := by
  rw [center, Finset.centroid_def, b.coord_apply_combination_of_mem (Finset.mem_univ i)]
  · norm_num [Finset.centroidWeights_eq_const, Fintype.card_fin]
  · exact Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ (by simp)

/-- In vector coordinates the centroid is the average of the three vertices. -/
theorem center_eq_average : center b = (1 / 3 : ℝ) • (b 0 + b 1 + b 2) := by
  simpa only [Fin.sum_univ_three, center_coord, smul_add] using
    (b.linear_combination_coord_eq_self (center b)).symm

/-- Math Workspace anchor: h-1abb12a2bd373c05. The three median lines meet only at the centroid. -/
theorem unique_median_intersection : ∃! x : Plane, ∀ i, x ∈ medianLine b i := by
  refine ⟨center b, fun i => (mem_median_iff b i _).mpr (by rw [center_coord, center_coord]), ?_⟩
  intro x hx
  have h₀ := (mem_median_iff b 0 x).mp (hx 0)
  have h₁ := (mem_median_iff b 1 x).mp (hx 1)
  change b.coord 1 x = b.coord 2 x at h₀
  change b.coord 2 x = b.coord 0 x at h₁
  have hs := sum_coords_cyclic b x 0
  change b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 at hs
  apply b.ext_elem
  intro i
  rw [center_coord]
  fin_cases i
  · change b.coord 0 x = 1 / 3
    linarith
  · change b.coord 1 x = 1 / 3
    linarith
  · change b.coord 2 x = 1 / 3
    linarith

/-- The centroid appears at the unique parameter `2/3` measured from each vertex along its median. -/
theorem center_median_parameter (i : Fin 3) (t : ℝ) :
    AffineMap.lineMap (b i) (oppositeMidpoint b i) t = center b ↔ t = 2 / 3 := by
  constructor
  · intro h
    have he := congrArg (b.coord (i + 1)) h
    rw [coord_median_next, center_coord] at he
    linarith
  · rintro rfl
    apply b.ext_elem
    intro j
    rw [center_coord]
    rcases index_cases i j with rfl | rfl | rfl
    · rw [coord_median_self]
      norm_num
    · rw [coord_median_next]
      norm_num
    · rw [coord_median_last]
      norm_num

/-- In particular the centroid is inside each closed median segment. -/
theorem center_mem_median_segment (i : Fin 3) : center b ∈ segment ℝ (b i) (oppositeMidpoint b i) := by
  rw [segment_eq_image_lineMap]
  exact ⟨2 / 3, by norm_num, (center_median_parameter b i _).mpr rfl⟩

end Medians

end

end MathLibrary.AffineProjectiveGeometry.TriangleCoordinates
