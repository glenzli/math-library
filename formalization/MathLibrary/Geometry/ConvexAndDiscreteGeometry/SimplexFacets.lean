import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Order.CompleteLattice.Finset

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

noncomputable section

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/--
The simplex facet opposite the given vertex is the convex hull of all the other vertices.
Math Workspace anchor: h-d3d105dbe9db4434
-/
def simplexFacet (v : ι → E) (i : ι) : Set E := convexHull ℝ (v '' ({i} : Set ι)ᶜ)

/--
For an affine simplex, the indicated hull is the hull of Mathlib's opposite-face simplex.
Math Workspace anchor: h-d3d105dbe9db4434
-/
theorem simplexFacet_eq_faceOpposite {d : ℕ} [NeZero d] (S : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    simplexFacet S.points i = convexHull ℝ (range (S.faceOpposite i).points) := by
  simp [simplexFacet]

private theorem simplex_convexHull_image_inter [Fintype ι] {v : ι → E}
    (hv : AffineIndependent ℝ v) (A B : Set ι) :
    convexHull ℝ (v '' (A ∩ B)) = convexHull ℝ (v '' A) ∩ convexHull ℝ (v '' B) := by
  classical
  let T := (Set.finite_range v).toFinset
  let U := ((Set.toFinite A).image v).toFinset
  let V := ((Set.toFinite B).image v).toFinset
  have hT : (↑T : Set E) = range v := Set.Finite.coe_toFinset _
  have hU : (↑U : Set E) = v '' A := Set.Finite.coe_toFinset _
  have hV : (↑V : Set E) = v '' B := Set.Finite.coe_toFinset _
  have hTind : AffineIndependent ℝ ((↑) : T → E) := by
    change AffineIndependent ℝ ((↑) : (↑T : Set E) → E)
    rw [hT]
    exact hv.range
  have hUT : U ⊆ T := by
    rw [← Finset.coe_subset, hU, hT]
    exact image_subset_range _ _
  have hVT : V ⊆ T := by
    rw [← Finset.coe_subset, hV, hT]
    exact image_subset_range _ _
  calc
    convexHull ℝ (v '' (A ∩ B)) = convexHull ℝ (↑(U ∩ V) : Set E) := by
      rw [image_inter hv.injective, Finset.coe_inter, hU, hV]
    _ = convexHull ℝ (↑U : Set E) ∩ convexHull ℝ (↑V : Set E) :=
      by simpa only [Finset.coe_inter] using hTind.convexHull_inter hUT hVT
    _ = _ := by rw [hU, hV]

private theorem simplexFacets_finset_inter [Fintype ι] {v : ι → E}
    (hv : AffineIndependent ℝ v) (s : Finset ι) :
    convexHull ℝ (v '' (↑s : Set ι)ᶜ) =
      convexHull ℝ (range v) ∩ ⋂ i ∈ s, simplexFacet v i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s _ ih =>
      have hSet : (↑(insert i s) : Set ι)ᶜ = (↑s : Set ι)ᶜ ∩ ({i} : Set ι)ᶜ := by
        ext j
        simp [not_or, and_comm]
      rw [hSet, simplex_convexHull_image_inter hv, ih, Finset.set_biInter_insert]
      rw [inter_assoc, inter_comm (⋂ j ∈ s, simplexFacet v j)]
      rfl

/--
The full intersection of the opposite facets of a nonempty simplex is empty.
Math Workspace anchor: h-d3d105dbe9db4434
-/
theorem simplexFacets_inter_empty [Fintype ι] [Nonempty ι] {v : ι → E} (hv : AffineIndependent ℝ v) :
    (⋂ i, simplexFacet v i) = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hHull : x ∈ convexHull ℝ (range v) :=
    convexHull_mono (image_subset_range _ _) (mem_iInter.mp hx (Classical.arbitrary ι))
  have hAll : x ∈ convexHull ℝ (range v) ∩ ⋂ i ∈ (Finset.univ : Finset ι), simplexFacet v i :=
    ⟨hHull, mem_iInter₂.mpr fun i _ => mem_iInter.mp hx i⟩
  rw [← simplexFacets_finset_inter hv] at hAll
  simp at hAll

/--
Every remaining facet contains an omitted facet's opposite vertex.
Math Workspace anchor: h-d3d105dbe9db4434
-/
theorem simplexFacet_vertex_mem (v : ι → E) {i j : ι} (hij : i ≠ j) : v i ∈ simplexFacet v j :=
  subset_convexHull ℝ _ ⟨i, hij, rfl⟩

/--
Deleting any nonempty collection of facets leaves a family with a common point.
Math Workspace anchor: h-d3d105dbe9db4434
-/
theorem simplexFacets_proper_inter_nonempty (v : ι → E) {s : Set ι} (hs : s ≠ univ) :
    (⋂ i ∈ s, simplexFacet v i).Nonempty := by
  have hex : ∃ i, i ∉ s := by
    by_contra! h
    exact hs (eq_univ_iff_forall.mpr h)
  obtain ⟨i, hi⟩ := hex
  exact ⟨v i, mem_iInter₂.mpr fun j hj => simplexFacet_vertex_mem v fun hij => hi (hij.symm ▸ hj)⟩

/--
Every facet is compact and convex in the real Euclidean space, even though all the
facets of the simplex together have empty intersection.
Math Workspace anchor: h-d3d105dbe9db4434
-/
theorem simplexFacet_compact_convex {d : ℕ} [Finite ι] (v : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : IsCompact (simplexFacet v i) ∧ Convex ℝ (simplexFacet v i) :=
  ⟨((Set.toFinite ({i} : Set ι)ᶜ).image v).isCompact_convexHull ℝ, convex_convexHull _ _⟩

/--
The d + 1 opposite facets of a Euclidean d-simplex are compact and convex.
Their full intersection is empty, and every proper subfamily intersects.
Math Workspace anchor: h-d3d105dbe9db4434
-/
theorem simplex_opposite_facets_helly_sharp {d : ℕ} [NeZero d]
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    let F (i : Fin (d + 1)) := convexHull ℝ (range (S.faceOpposite i).points)
    (∀ i, IsCompact (F i) ∧ Convex ℝ (F i)) ∧ (⋂ i, F i) = ∅ ∧
      ∀ t : Set (Fin (d + 1)), t ≠ univ → (⋂ i ∈ t, F i).Nonempty := by
  dsimp only
  simp_rw [← simplexFacet_eq_faceOpposite]
  exact ⟨simplexFacet_compact_convex S.points, simplexFacets_inter_empty S.independent,
    fun _ ht => simplexFacets_proper_inter_nonempty S.points ht⟩

/--
The linear subspace spanned by the first r coordinate axes.
Math Workspace anchor: h-0998a08b13b3c925
-/
def initialCoordinateSubspace {r d : ℕ} (hrd : r ≤ d) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (range fun i : Fin r => EuclideanSpace.single (Fin.castLE hrd i) (1 : ℝ))

/--
The origin followed by the first r coordinate basis vectors in Euclidean dimension d.
Math Workspace anchor: h-0998a08b13b3c925
-/
def initialSimplexVertices {r d : ℕ} (hrd : r ≤ d) : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 fun i => EuclideanSpace.single (Fin.castLE hrd i) 1

private theorem initial_coordinate_independent {r d : ℕ} (hrd : r ≤ d) :
    LinearIndependent ℝ (fun i : Fin r => EuclideanSpace.single (Fin.castLE hrd i) (1 : ℝ)) := by
  simpa only [OrthonormalBasis.coe_toBasis, Function.comp_def, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp
      (Fin.castLE hrd) (Fin.castLE_injective hrd)

/--
The origin and the first r coordinate vectors are affinely independent.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem initialSimplex_affineIndependent {r d : ℕ} (hrd : r ≤ d) :
    AffineIndependent ℝ (initialSimplexVertices hrd) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin (r + 1))]
  apply (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (r + 1)))).mp
  simpa only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
    initialSimplexVertices, Fin.cases_zero, Fin.cases_succ, vsub_eq_sub, sub_zero] using
    initial_coordinate_independent hrd

/--
The first r axes contain a compact convex family of r + 1 opposite facets whose
intersection is empty, while every proper subfamily intersects.
Math Workspace anchor: h-0998a08b13b3c925
-/
theorem initialSimplex_facets_sharp {r d : ℕ} (hrd : r ≤ d) :
    let S := initialCoordinateSubspace hrd
    let F := simplexFacet (initialSimplexVertices hrd)
    Module.finrank ℝ S = r ∧
      (∀ i, F i ⊆ S ∧ IsCompact (F i) ∧ Convex ℝ (F i)) ∧
      (⋂ i, F i) = ∅ ∧ ∀ t : Set (Fin (r + 1)), t ≠ univ → (⋂ i ∈ t, F i).Nonempty := by
  let S := initialCoordinateSubspace hrd
  let v := initialSimplexVertices hrd
  have hS : Module.finrank ℝ S = r := by
    simpa only [S, initialCoordinateSubspace, Fintype.card_fin] using
      finrank_span_eq_card (initial_coordinate_independent hrd)
  have hIn (i : Fin (r + 1)) : v i ∈ S := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact S.zero_mem
    · exact Submodule.subset_span (mem_range_self j)
  have hsubset (i : Fin (r + 1)) : simplexFacet v i ⊆ S :=
    convexHull_min (fun _ ⟨j, _, hj⟩ => hj ▸ hIn j) S.convex
  exact ⟨hS, fun i => ⟨hsubset i, simplexFacet_compact_convex v i⟩,
    simplexFacets_inter_empty (initialSimplex_affineIndependent hrd),
    fun _ ht => simplexFacets_proper_inter_nonempty v ht⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
