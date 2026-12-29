import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Tetrahedral realization of an actual Euclidean sphere -/

open Metric Set
open scoped BigOperators

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A genuine flat face spanned by the selected tetrahedral vertices. -/
def tetrahedronFace (b : AffineBasis (Fin 4) ℝ E3) (s : Finset (Fin 4)) : Set E3 :=
  convexHull ℝ (b '' (s : Set (Fin 4)))

/-- The triangular face opposite the indicated vertex. -/
def tetrahedronFacet (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) : Set E3 :=
  tetrahedronFace b (Finset.univ.erase i)

/-- A point in the tetrahedron belongs to the selected face exactly when
its barycentric weights at all omitted vertices are zero. -/
theorem tetrahedronFace_eq_barycentric (b : AffineBasis (Fin 4) ℝ E3) (s : Finset (Fin 4)) :
    tetrahedronFace b s =
      convexHull ℝ (range b) ∩ {x | ∀ i ∉ s, b.coord i x = 0} := by
  ext x
  constructor
  · intro hx
    refine ⟨convexHull_mono (fun _ h => ?_) hx, ?_⟩
    · obtain ⟨i, _, rfl⟩ := h
      exact mem_range_self i
    · intro i hi
      have hz : b '' (s : Set (Fin 4)) ⊆ b.coord i ⁻¹' ({0} : Set ℝ) := by
        rintro _ ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
        change b.coord i (b j) ∈ ({0} : Set ℝ)
        rw [b.coord_apply_ne hij]
        exact mem_singleton 0
      have hzConvex := (convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage (b.coord i)
      exact mem_singleton_iff.1 (convexHull_min hz hzConvex hx)
  · rintro ⟨hx, hz⟩
    have hNonneg : ∀ i, 0 ≤ b.coord i x :=
      (congrArg (fun S : Set E3 => x ∈ S) b.convexHull_eq_nonneg_coord).mp hx
    have hSum : ∑ i ∈ s, b.coord i x = 1 := by
      calc
        _ = ∑ i, b.coord i x := Finset.sum_subset s.subset_univ (fun i _ hi => hz i hi)
        _ = 1 := b.sum_coord_apply_eq_one x
    have hWeighted : ∑ i ∈ s, b.coord i x • b i = x := by
      calc
        _ = ∑ i, b.coord i x • b i := by
          refine Finset.sum_subset s.subset_univ (fun i _ hi => ?_)
          rw [hz i hi, zero_smul]
        _ = x := b.linear_combination_coord_eq_self x
    have hMass : s.centerMass (fun i => b.coord i x) b ∈ convexHull ℝ (b '' (s : Set (Fin 4))) :=
      s.centerMass_mem_convexHull (fun i _ => hNonneg i) (by rw [hSum]; exact zero_lt_one)
        (fun i hi => ⟨i, hi, rfl⟩)
    rw [s.centerMass_eq_of_sum_1 _ hSum, hWeighted] at hMass
    exact hMass

theorem tetrahedronFace_inter (b : AffineBasis (Fin 4) ℝ E3) (s t : Finset (Fin 4)) :
    tetrahedronFace b (s ∩ t) = tetrahedronFace b s ∩ tetrahedronFace b t := by
  ext x
  simp only [tetrahedronFace_eq_barycentric, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun i hi => h i (fun hst => hi (Finset.mem_inter.mp hst).1)⟩,
      ⟨hx, fun i hi => h i (fun hst => hi (Finset.mem_inter.mp hst).2)⟩⟩
  · rintro ⟨⟨hx, hs⟩, ⟨_, ht⟩⟩
    refine ⟨hx, fun i hi => ?_⟩
    by_cases hin : i ∈ s
    · exact ht i (fun hit => hi (Finset.mem_inter.mpr ⟨hin, hit⟩))
    · exact hs i hin

theorem tetrahedronFacet_eq_zero_coord (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    tetrahedronFacet b i = convexHull ℝ (range b) ∩ {x | b.coord i x = 0} := by
  rw [tetrahedronFacet, tetrahedronFace_eq_barycentric]
  ext x
  simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
  exact and_congr_right fun _ => ⟨fun h => h i rfl, fun h j hj => hj.symm ▸ h⟩

theorem tetrahedronFacet_eq_erase_vertices (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    tetrahedronFacet b i =
      convexHull ℝ ((Finset.univ.image b).erase (b i) : Set E3) := by
  classical
  apply congrArg (convexHull ℝ)
  ext x
  change x ∈ b '' (↑(Finset.univ.erase i) : Set (Fin 4)) ↔
    x ∈ ((Finset.univ.image b).erase (b i) : Set E3)
  simp only [mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨fun he => hj (b.ind.injective he), ⟨j, rfl⟩⟩
  · rintro ⟨hx, ⟨j, rfl⟩⟩
    exact ⟨j, fun hji => hx (congrArg b hji), rfl⟩

/-- The boundary consists exactly of points with nonnegative barycentric
weights and at least one zero weight. -/
theorem tetrahedron_frontier_eq_barycentric (b : AffineBasis (Fin 4) ℝ E3) :
    frontier (convexHull ℝ (range b)) =
      {x | (∀ i, 0 ≤ b.coord i x) ∧ ∃ i, b.coord i x = 0} := by
  rw [frontier, ((finite_range b).isClosed_convexHull ℝ).closure_eq,
    b.interior_convexHull, b.convexHull_eq_nonneg_coord]
  ext x
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    by_contra hn
    apply hnot
    intro i
    exact lt_of_le_of_ne (hx i) (fun hi => hn ⟨i, hi.symm⟩)
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, fun hInt => (ne_of_gt (hInt i)) hi⟩

/-- The four true flat facets cover the entire tetrahedral boundary. -/
theorem tetrahedron_frontier_eq_iUnion_facets (b : AffineBasis (Fin 4) ℝ E3) :
    frontier (convexHull ℝ (range b)) = ⋃ i, tetrahedronFacet b i := by
  rw [tetrahedron_frontier_eq_barycentric]
  ext x
  simp only [mem_setOf_eq, mem_iUnion, tetrahedronFacet_eq_zero_coord, mem_inter_iff,
    b.convexHull_eq_nonneg_coord]
  exact ⟨fun ⟨h, i, hi⟩ => ⟨i, h, hi⟩, fun ⟨i, h, hi⟩ => ⟨h, i, hi⟩⟩

/-- A homeomorphism of real Euclidean three-space takes the tetrahedral
boundary to the sphere at any prescribed center and positive radius. -/
theorem tetrahedron_frontier_ambient_homeomorph_sphere (b : AffineBasis (Fin 4) ℝ E3)
    (center : E3) {R : ℝ} (hR : 0 < R) :
    ∃ e : E3 ≃ₜ E3, e '' frontier (convexHull ℝ (range b)) = sphere center R := by
  have hCompact := (finite_range b).isCompact_convexHull ℝ
  have hInterior : (interior (convexHull ℝ (range b))).Nonempty :=
    ⟨_, b.centroid_mem_interior_convexHull⟩
  have hBallInterior : (interior (ball center R)).Nonempty := by
    rw [isOpen_ball.interior_eq]
    exact ⟨center, mem_ball_self hR⟩
  obtain ⟨e, -, -, he⟩ := exists_homeomorph_image_eq (convex_convexHull ℝ _) hInterior
    (NormedSpace.isVonNBounded_of_isBounded ℝ hCompact.isBounded)
    (convex_ball center R) hBallInterior
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball)
  exact ⟨e, he.trans (frontier_ball center hR.ne')⟩

/-- The tetrahedral boundary realizes the positive-radius Euclidean
sphere as a homeomorphic subspace. -/
theorem tetrahedron_frontier_homeomorph_sphere (b : AffineBasis (Fin 4) ℝ E3)
    (center : E3) {R : ℝ} (hR : 0 < R) :
    Nonempty (↥(frontier (convexHull ℝ (range b))) ≃ₜ ↥(sphere center R)) := by
  obtain ⟨e, he⟩ := tetrahedron_frontier_ambient_homeomorph_sphere b center hR
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

end MathLibrary.GeometricMeasureTheory
