import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SimplexHalfspaceDepth
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem affineCombination_mem_hull_image_iff {v : ι → E}
    (hind : AffineIndependent ℝ v) {bary : ι → ℝ} (hbary : ∀ i, 0 ≤ bary i)
    (hsum : ∑ i, bary i = 1) (s : Set ι) :
    Finset.univ.affineCombination ℝ v bary ∈ convexHull ℝ (v '' s) ↔
      ∀ i, 0 < bary i → i ∈ s := by
  classical
  constructor
  · intro hx i hi
    by_contra hin
    exact hi.ne' (hind.eq_zero_of_affineCombination_mem_affineSpan hsum
      (convexHull_subset_affineSpan (v '' s) hx) (Finset.mem_univ i) hin)
  · intro hs
    let t := Finset.univ.filter (· ∈ s)
    have ht {i : ι} : i ∈ t ↔ i ∈ s := by simp [t]
    have hindicator : (t : Set ι).indicator bary = bary := by
      funext i
      by_cases hi : i ∈ s
      · exact Set.indicator_of_mem (show i ∈ (t : Set ι) from ht.mpr hi) _
      · have hz : bary i = 0 := le_antisymm (le_of_not_gt fun hp => hi (hs i hp)) (hbary i)
        exact (Set.indicator_of_notMem (show i ∉ (t : Set ι) from fun hit => hi (ht.mp hit)) _).trans hz.symm
    have htsum : ∑ i ∈ t, bary i = 1 := by
      simpa only [hindicator, hsum] using
        (Finset.sum_indicator_subset bary (Finset.subset_univ t)).symm
    have hcomb : t.affineCombination ℝ v bary = Finset.univ.affineCombination ℝ v bary := by
      simpa only [hindicator] using Finset.affineCombination_indicator_subset bary v (Finset.subset_univ t)
    rw [← hcomb, affineCombination_eq_centerMass htsum]
    refine t.centerMass_mem_convexHull (fun i _ => hbary i) (htsum.symm ▸ zero_lt_one) ?_
    intro i hi
    exact ⟨i, ht.mp hi, rfl⟩

private theorem exists_convex_coordinates {v : ι → E} {x : E}
    (hx : x ∈ convexHull ℝ (range v)) :
    ∃ bary : ι → ℝ, (∀ i, 0 ≤ bary i) ∧ (∑ i, bary i) = 1 ∧
      Finset.univ.affineCombination ℝ v bary = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨t, w, hw, hsum, hcomb⟩ := hx
  refine ⟨(t : Set ι).indicator w, ?_, ?_, ?_⟩
  · intro i
    exact Set.indicator_nonneg (fun _ hi => hw _ hi) _
  · exact (Finset.sum_indicator_subset w (Finset.subset_univ t)).trans hsum
  · exact (Finset.affineCombination_indicator_subset w v (Finset.subset_univ t)).symm.trans hcomb

namespace WeightedPointFamily

variable (μ : WeightedPointFamily ι E) [Nontrivial E]

/--
In a one-vertex simplex the vertex has depth one.
Math Workspace anchor: h-e045180a3f8bbc96
-/
theorem weighted_single_vertex_depth [Subsingleton ι] (i : ι) :
    μ.halfspaceDepth (μ.point i) = 1 := by
  classical
  obtain ⟨a, b, _, hb, hdepth⟩ := (μ.halfspaceDepth_isLeast (μ.point i)).1
  have hu : μ.indicesIn (upperHalfspace a b) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j => μ.mem_indicesIn.mpr ?_
    rw [Subsingleton.elim j i]
    exact hb
  rw [hdepth, massOf, hu, μ.indexWeight_univ]

variable [ProperSpace E]

/--
For a weighted simplex, a positive depth region is the convex hull of the
vertices whose individual weights are at least the threshold.
Math Workspace anchor: h-e045180a3f8bbc96
-/
theorem weighted_simplex_depthRegion_eq (hind : AffineIndependent ℝ μ.point)
    {r : ℝ} (hr : 0 < r) :
    μ.depthRegion r = convexHull ℝ (μ.point '' {i | r ≤ μ.weight i}) := by
  classical
  by_cases hr₁ : r ≤ 1
  · rw [μ.depthRegion_eq_iInter_convexHull hr₁]
    ext x
    constructor
    · intro hx
      have huniv : 1 - r < μ.indexWeight Finset.univ := by
        rw [μ.indexWeight_univ]
        linarith
      have hxfull : x ∈ convexHull ℝ (range μ.point) := by
        simpa only [Finset.coe_univ, Set.image_univ] using
          mem_iInter.mp (mem_iInter.mp hx Finset.univ) huniv
      obtain ⟨bary, hbary, hsum, hcomb⟩ := exists_convex_coordinates hxfull
      rw [← hcomb] at hx ⊢
      refine (affineCombination_mem_hull_image_iff hind hbary hsum _).mpr fun i hi => ?_
      change r ≤ μ.weight i
      by_contra! hlt
      have hsingle : μ.indexWeight ({i} : Finset ι) = μ.weight i := by simp [indexWeight]
      have hheavy : 1 - r < μ.indexWeight (({i} : Finset ι)ᶜ) := by
        linarith [μ.indexWeight_compl_add ({i} : Finset ι)]
      have hxi := mem_iInter.mp (mem_iInter.mp hx (({i} : Finset ι)ᶜ)) hheavy
      have hmem := (affineCombination_mem_hull_image_iff hind hbary hsum _).mp hxi i hi
      exact Finset.mem_compl.mp hmem (Finset.mem_singleton_self i)
    · intro hx
      refine mem_iInter.mpr fun s => mem_iInter.mpr fun hs => ?_
      have hsubset : {i | r ≤ μ.weight i} ⊆ (s : Set ι) := by
        intro i hi
        change r ≤ μ.weight i at hi
        by_contra his
        have hcomp := Finset.mem_compl.mpr (show i ∉ s from his)
        have hmono := μ.indexWeight_mono (Finset.singleton_subset_iff.mpr hcomp)
        have hsingle : μ.indexWeight ({i} : Finset ι) = μ.weight i := by simp [indexWeight]
        linarith [μ.indexWeight_compl_add s]
      exact convexHull_mono (Set.image_mono hsubset) hx
  · have hgt : 1 < r := lt_of_not_ge hr₁
    have hnone : {i | r ≤ μ.weight i} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have hweight : μ.weight i ≤ 1 := by
        simpa only [indexWeight, Finset.sum_singleton] using
          (μ.indexWeight_mono (Finset.subset_univ ({i} : Finset ι))).trans_eq μ.indexWeight_univ
      exact ((show r ≤ μ.weight i from hi).trans hweight).not_gt hgt
    rw [hnone, Set.image_empty, convexHull_empty]
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨a, _, hmass⟩ := μ.depth_attained_at_boundary x
    have hle : μ.massOf (upperHalfspace a ⟪a, x⟫) ≤ 1 :=
      (μ.indexWeight_mono (Finset.subset_univ _)).trans_eq μ.indexWeight_univ
    have hx' : r ≤ μ.halfspaceDepth x := hx
    exact (hx'.trans (hmass.trans_le hle)).not_gt hgt

/--
At a point specified by nonnegative barycentric coordinates summing to one,
the depth is the least vertex weight among the positive coordinates.
Math Workspace anchor: h-e045180a3f8bbc96
-/
theorem weighted_simplex_depth_eq_min (hind : AffineIndependent ℝ μ.point)
    (hpositive : ∀ i, 0 < μ.weight i) {bary : ι → ℝ} (hbary : ∀ i, 0 ≤ bary i)
    (hsum : ∑ i, bary i = 1) :
    IsLeast (μ.weight '' {i | 0 < bary i})
      (μ.halfspaceDepth (Finset.univ.affineCombination ℝ μ.point bary)) := by
  classical
  let x := Finset.univ.affineCombination ℝ μ.point bary
  let t := Finset.univ.filter fun i => 0 < bary i
  have hpos : ∃ i, 0 < bary i := by
    by_contra! h
    have hnonpos : (∑ i, bary i) ≤ 0 := Finset.sum_nonpos fun i _ => h i
    rw [hsum] at hnonpos
    norm_num at hnonpos
  obtain ⟨j, hj⟩ := hpos
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image μ.weight
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hibary : 0 < bary i := (Finset.mem_filter.mp hi).2
  have htest {r : ℝ} (hr : 0 < r) :
      r ≤ μ.halfspaceDepth x ↔ ∀ k, 0 < bary k → r ≤ μ.weight k := by
    change x ∈ μ.depthRegion r ↔ _
    rw [μ.weighted_simplex_depthRegion_eq hind hr]
    exact affineCombination_mem_hull_image_iff hind hbary hsum _
  have hlower : μ.weight i ≤ μ.halfspaceDepth x :=
    (htest (hpositive i)).mpr fun k hk =>
      hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hupper : μ.halfspaceDepth x ≤ μ.weight i :=
    (htest ((hpositive i).trans_le hlower)).mp le_rfl i hibary
  change IsLeast (μ.weight '' {j | 0 < bary j}) (μ.halfspaceDepth x)
  rw [le_antisymm hupper hlower]
  refine ⟨⟨i, hibary, rfl⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)

end WeightedPointFamily

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/--
The triangle and its positive vertex weights in Exercise 7.1.
Math Workspace anchor: h-e045180a3f8bbc96
-/
def weightedDepthTriangle : WeightedPointFamily (Fin 3) Plane where
  point := ![planePoint 0 0, planePoint 2 0, planePoint 0 2]
  weight := ![1 / 2, 1 / 3, 1 / 6]
  weight_nonneg := by
    intro i
    fin_cases i <;> norm_num
  weight_sum := by
    rw [Fin.sum_univ_three]
    change (1 / 2 : ℝ) + 1 / 3 + 1 / 6 = 1
    norm_num

private theorem weightedDepthTriangle_independent : AffineIndependent ℝ weightedDepthTriangle.point := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ]
  intro u v hu hv h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu,
    Finset.affineCombination_eq_linear_combination _ _ _ hv] at h
  simp only [Fin.sum_univ_three] at h hu hv
  have h₁ : u 1 = v 1 := by
    have hcoord := congrArg (fun x : Plane => x 0) h
    change u 0 * 0 + u 1 * 2 + u 2 * 0 = v 0 * 0 + v 1 * 2 + v 2 * 0 at hcoord
    linarith
  have h₂ : u 2 = v 2 := by
    have hcoord := congrArg (fun x : Plane => x 1) h
    change u 0 * 0 + u 1 * 0 + u 2 * 2 = v 0 * 0 + v 1 * 0 + v 2 * 2 at hcoord
    linarith
  have h₀ : u 0 = v 0 := by linarith
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/--
The example has zero depth outside the triangle. Its four specified positive
depth regions are the whole triangle, the first edge, the first vertex, and
the empty set.
Math Workspace anchor: h-e045180a3f8bbc96
-/
theorem weighted_triangle_depth_regions :
    (∀ x ∉ convexHull ℝ (range weightedDepthTriangle.point), weightedDepthTriangle.halfspaceDepth x = 0) ∧
    weightedDepthTriangle.depthRegion (1 / 6) =
      convexHull ℝ ({planePoint 0 0, planePoint 2 0, planePoint 0 2} : Set Plane) ∧
    weightedDepthTriangle.depthRegion (1 / 3) = segment ℝ (planePoint 0 0) (planePoint 2 0) ∧
    weightedDepthTriangle.depthRegion (2 / 5) = {planePoint 0 0} ∧
    weightedDepthTriangle.depthRegion (2 / 3) = ∅ := by
  have h₁ : {i : Fin 3 | 1 / 6 ≤ weightedDepthTriangle.weight i} = univ := by
    ext i
    fin_cases i <;> norm_num [weightedDepthTriangle]
  have h₂ : {i : Fin 3 | 1 / 3 ≤ weightedDepthTriangle.weight i} = {0, 1} := by
    ext i
    fin_cases i <;> norm_num [weightedDepthTriangle]
  have h₃ : {i : Fin 3 | 2 / 5 ≤ weightedDepthTriangle.weight i} = {0} := by
    ext i
    fin_cases i <;> norm_num [weightedDepthTriangle]
  have h₄ : {i : Fin 3 | 2 / 3 ≤ weightedDepthTriangle.weight i} = ∅ := by
    ext i
    fin_cases i <;> norm_num [weightedDepthTriangle]
  have hregion {r : ℝ} (hr : 0 < r) := weightedDepthTriangle.weighted_simplex_depthRegion_eq
    weightedDepthTriangle_independent hr
  refine ⟨fun _ hx => (weightedDepthTriangle.halfspaceDepth_zero_off_convexHull hx).1, ?_, ?_, ?_, ?_⟩
  · rw [hregion (by norm_num), h₁, Set.image_univ]
    refine congrArg (convexHull ℝ) ?_
    ext x
    simp only [weightedDepthTriangle, Matrix.range_cons, Matrix.range_empty,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  · rw [hregion (by norm_num), h₂, Set.image_pair, convexHull_pair]
    rfl
  · rw [hregion (by norm_num), h₃, Set.image_singleton, convexHull_singleton]
    rfl
  · rw [hregion (by norm_num), h₄, Set.image_empty, convexHull_empty]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
