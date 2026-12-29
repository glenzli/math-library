import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset

/-! # A genuine simplicial complex on the boundary of a tetrahedron -/

open Finset Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The four actual vertices obtained from an affine basis. -/
def tetrahedralVertices (b : AffineBasis (Fin 4) ℝ Space) : Finset Space := by
  classical
  exact Finset.univ.image b

theorem coe_tetrahedralVertices (b : AffineBasis (Fin 4) ℝ Space) :
    (tetrahedralVertices b : Set Space) = range b := by
  classical
  simp [tetrahedralVertices]

theorem tetrahedralVertices_card (b : AffineBasis (Fin 4) ℝ Space) : (tetrahedralVertices b).card = 4 := by
  classical
  rw [tetrahedralVertices, Finset.card_image_of_injective _ b.ind.injective,
    Finset.card_univ, Fintype.card_fin]

private theorem tetrahedralVertices_independent (b : AffineBasis (Fin 4) ℝ Space) :
    AffineIndependent ℝ ((↑) : tetrahedralVertices b → Space) :=
  b.ind.range.mono (coe_tetrahedralVertices b).subset

/-- Nonempty proper subsets of the tetrahedral vertices form an actual
geometric simplicial complex, with intersections given by common vertices. -/
def tetrahedralBoundaryComplex (b : AffineBasis (Fin 4) ℝ Space) :
    Geometry.SimplicialComplex ℝ Space := by
  classical
  refine Geometry.SimplicialComplex.ofErase {s | s ⊂ tetrahedralVertices b} ?_ ?_ ?_
  · intro s hs
    exact (tetrahedralVertices_independent b).mono (Finset.coe_subset.mpr hs.1)
  · intro s t hts hs
    exact Finset.ssubset_of_subset_of_ssubset hts hs
  · intro s hs t ht
    have h : s ∪ t ⊆ tetrahedralVertices b := Finset.union_subset hs.1 ht.1
    have hInd : AffineIndependent ℝ ((↑) : (s ∪ t : Finset Space) → Space) :=
      (tetrahedralVertices_independent b).mono (Finset.coe_subset.mpr h)
    exact hInd.convexHull_inter'.symm.le

theorem mem_tetrahedralBoundaryComplex_faces (b : AffineBasis (Fin 4) ℝ Space) (s : Finset Space) :
    s ∈ (tetrahedralBoundaryComplex b).faces ↔ s.Nonempty ∧ s ⊂ tetrahedralVertices b := by
  change (s ⊂ tetrahedralVertices b ∧ s ∉ ({∅} : Set (Finset Space))) ↔ _
  simp only [Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty, and_comm]

/-- The geometric realization consists of the convex hulls of all nonempty
proper subfaces, with no ambient tetrahedron added. -/
theorem tetrahedralBoundaryComplex_space (b : AffineBasis (Fin 4) ℝ Space) :
    (tetrahedralBoundaryComplex b).space =
      ⋃ (s : Finset Space) (_ : s.Nonempty) (_ : s ⊂ tetrahedralVertices b), convexHull ℝ (s : Set Space) := by
  ext y
  rw [Geometry.SimplicialComplex.mem_space_iff]
  simp only [mem_iUnion, mem_tetrahedralBoundaryComplex_faces, exists_prop, and_assoc]

/-- The same geometric realization as the union of the four closed facets. -/
theorem tetrahedralBoundaryComplex_space_eq_union_facets (b : AffineBasis (Fin 4) ℝ Space) :
    (tetrahedralBoundaryComplex b).space =
      ⋃ i : Fin 4, convexHull ℝ ((tetrahedralVertices b).erase (b i) : Set Space) := by
  classical
  ext y
  rw [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨v, hv, hSub⟩ := Finset.ssubset_iff_exists_subset_erase.mp
      ((mem_tetrahedralBoundaryComplex_faces b s).mp hs).2
    obtain ⟨i, rfl⟩ := (coe_tetrahedralVertices b).subset hv
    exact ⟨i, convexHull_mono (Finset.coe_subset.mpr hSub) hy⟩
  · rintro ⟨i, hi⟩
    have hv : b i ∈ tetrahedralVertices b := (coe_tetrahedralVertices b).symm.subset (mem_range_self i)
    have hCard : ((tetrahedralVertices b).erase (b i)).card = 3 := by
      rw [Finset.card_erase_of_mem hv, tetrahedralVertices_card]
    have hNe := Finset.card_pos.mp (by rw [hCard]; decide)
    exact ⟨_, (mem_tetrahedralBoundaryComplex_faces b _).mpr ⟨hNe, Finset.erase_ssubset hv⟩, hi⟩

/-- The finite collection of genuine `d`-dimensional faces of this complex. -/
def tetrahedralBoundaryFaces (b : AffineBasis (Fin 4) ℝ Space) (d : ℕ) : Finset (Finset Space) := by
  classical
  exact ((tetrahedralVertices b).powersetCard (d + 1)).filter
    (fun s => s ∈ (tetrahedralBoundaryComplex b).faces)

theorem mem_tetrahedralBoundaryFaces (b : AffineBasis (Fin 4) ℝ Space) (d : ℕ) (s : Finset Space) :
    s ∈ tetrahedralBoundaryFaces b d ↔ s ∈ (tetrahedralBoundaryComplex b).faces ∧ s.card = d + 1 := by
  classical
  simp only [tetrahedralBoundaryFaces, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, hs⟩
    exact ⟨hs, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨⟨((mem_tetrahedralBoundaryComplex_faces b s).mp hs).2.1, hc⟩, hs⟩

theorem tetrahedralBoundaryFaces_card (b : AffineBasis (Fin 4) ℝ Space) (d : ℕ) (hd : d < 3) :
    (tetrahedralBoundaryFaces b d).card = Nat.choose 4 (d + 1) := by
  have h : tetrahedralBoundaryFaces b d = (tetrahedralVertices b).powersetCard (d + 1) := by
    classical
    unfold tetrahedralBoundaryFaces
    refine Finset.filter_true_of_mem ?_
    intro s hs
    obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hs
    have hNe : s ≠ tetrahedralVertices b := by
      intro hEq
      rw [hEq, tetrahedralVertices_card] at hCard
      omega
    exact (mem_tetrahedralBoundaryComplex_faces b s).mpr
      ⟨Finset.card_pos.mp (by rw [hCard]; omega), Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩⟩
  rw [h, Finset.card_powersetCard, tetrahedralVertices_card]

theorem tetrahedralBoundaryFaces_eq_empty_of_three_le
    (b : AffineBasis (Fin 4) ℝ Space) (d : ℕ) (hd : 3 ≤ d) : tetrahedralBoundaryFaces b d = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hFace, hCard⟩ := (mem_tetrahedralBoundaryFaces b d s).mp hs
  have hLt := Finset.card_lt_card ((mem_tetrahedralBoundaryComplex_faces b s).mp hFace).2
  rw [hCard, tetrahedralVertices_card] at hLt
  omega

theorem tetrahedralBoundary_face_counts (b : AffineBasis (Fin 4) ℝ Space) :
    (tetrahedralBoundaryFaces b 0).card = 4 ∧ (tetrahedralBoundaryFaces b 1).card = 6 ∧
      (tetrahedralBoundaryFaces b 2).card = 4 := by
  rw [tetrahedralBoundaryFaces_card b 0 (by decide), tetrahedralBoundaryFaces_card b 1 (by decide),
    tetrahedralBoundaryFaces_card b 2 (by decide)]
  decide

/-- The alternating face count of this actual finite boundary complex. -/
def tetrahedralBoundaryEulerCount (b : AffineBasis (Fin 4) ℝ Space) : ℤ :=
  ((tetrahedralBoundaryFaces b 0).card : ℤ) - (tetrahedralBoundaryFaces b 1).card +
    (tetrahedralBoundaryFaces b 2).card

theorem tetrahedralBoundary_euler_count (b : AffineBasis (Fin 4) ℝ Space) :
    tetrahedralBoundaryEulerCount b = 2 := by
  obtain ⟨h0, h1, h2⟩ := tetrahedralBoundary_face_counts b
  norm_num [tetrahedralBoundaryEulerCount, h0, h1, h2]

end MathLibrary.GeometricMeasureTheory
