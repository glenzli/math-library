import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepthRegion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_inner_representative [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) :
    ∃ a : E, ∀ y, ⟪a, y⟫ = f y := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨∑ i, f (b i) • b i, fun y => ?_⟩
  calc
    _ = ∑ i, ⟪b i, y⟫ * f (b i) := by
      simp only [sum_inner, real_inner_smul_left, mul_comm]
    _ = f (∑ i, ⟪b i, y⟫ • b i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = f y := by rw [b.sum_repr' y]

/--
A positive barycentric coordinate at a point of a full simplex gives a closed
halfspace through that point containing precisely the corresponding vertex.
Math Workspace anchor: h-7eb8b5da7753b748
-/
theorem barycentric_halfspace_single_vertex [FiniteDimensional ℝ E] [Nontrivial ι]
    (b : AffineBasis ι ℝ E) {x : E} (hx : x ∈ convexHull ℝ (range b))
    (i : ι) (hi : 0 < b.coord i x) :
    ∃ a : E, a ≠ 0 ∧
      upperHalfspace a ⟪a, x⟫ = {y | b.coord i x ≤ b.coord i y} ∧
      ∀ j, b j ∈ upperHalfspace a ⟪a, x⟫ ↔ j = i := by
  have hnonneg : ∀ j, 0 ≤ b.coord j x := by
    rwa [b.convexHull_eq_nonneg_coord] at hx
  have hle : b.coord i x ≤ 1 := by
    calc
      b.coord i x ≤ ∑ j, b.coord j x :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      _ = 1 := b.sum_coord_apply_eq_one x
  let φ := b.coord i
  obtain ⟨a, hlin⟩ := exists_inner_representative φ.linear
  have hdiff (y z : E) : ⟪a, y⟫ - ⟪a, z⟫ = b.coord i y - b.coord i z := by
    rw [← inner_sub_right, hlin]
    exact φ.linearMap_vsub y z
  have ha : a ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    intro ha0
    have heq : (0 : ℝ) = 1 := by
      simpa only [ha0, inner_zero_left, sub_self, b.coord_apply_eq, b.coord_apply_ne hj.symm,
        sub_zero] using hdiff (b i) (b j)
    norm_num at heq
  have hH : upperHalfspace a ⟪a, x⟫ = {y | b.coord i x ≤ b.coord i y} := by
    ext y
    change ⟪a, x⟫ ≤ ⟪a, y⟫ ↔ b.coord i x ≤ b.coord i y
    constructor <;> intro h <;> linarith [hdiff y x]
  refine ⟨a, ha, hH, fun j => ?_⟩
  rw [hH]
  change b.coord i x ≤ b.coord i (b j) ↔ j = i
  by_cases hj : j = i
  · subst j
    rw [b.coord_apply_eq]
    exact ⟨fun _ => rfl, fun _ => hle⟩
  · rw [b.coord_apply_ne (fun hij => hj hij.symm)]
    exact iff_of_false hi.not_ge hj

namespace WeightedPointFamily

variable (μ : WeightedPointFamily ι E) [Nontrivial E]

/--
A point outside the hull has depth zero, witnessed by a closed halfspace
through it disjoint from the entire hull.
Math Workspace anchor: h-7eb8b5da7753b748
-/
theorem halfspaceDepth_zero_off_convexHull [ProperSpace E] [Nonempty ι]
    {x : E} (hx : x ∉ convexHull ℝ (range μ.point)) :
    μ.halfspaceDepth x = 0 ∧
      ∃ a : E, a ≠ 0 ∧ Disjoint (upperHalfspace a ⟪a, x⟫) (convexHull ℝ (range μ.point)) := by
  let C := convexHull ℝ (range μ.point)
  have hne : C.Nonempty := (range_nonempty μ.point).mono (subset_convexHull ℝ _)
  have hclosed : IsClosed C := ((Set.finite_range μ.point).isCompact_convexHull ℝ).isClosed
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  let p := convexProjection hne hclosed hconv x
  let d := ‖x - p‖
  let a := d⁻¹ • (x - p)
  obtain ⟨hd, _, hsupport, hgap, _⟩ := projection_unit_normal hne hclosed hconv hx
  change 0 < d at hd
  change SupportsAt C p a ⟪a, p⟫ at hsupport
  change ⟪a, p⟫ = ⟪a, x⟫ - d at hgap
  have hsep : Disjoint (upperHalfspace a ⟪a, x⟫) C := by
    refine Set.disjoint_left.mpr fun y hy hyC => ?_
    have hy₀ : ⟪a, x⟫ ≤ ⟪a, y⟫ := hy
    linarith [hsupport.2.2.2 y hyC]
  have hempty : μ.indicesIn (upperHalfspace a ⟪a, x⟫) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (hsep.notMem_of_mem_left (μ.mem_indicesIn.mp hi))
      (subset_convexHull ℝ _ (mem_range_self i))
  have hmass : μ.massOf (upperHalfspace a ⟪a, x⟫) = 0 := by
    rw [massOf, hempty, indexWeight, Finset.sum_empty]
  refine ⟨le_antisymm ?_ ?_, a, hsupport.2.1, hsep⟩
  · have hmin := (μ.halfspaceDepth_isLeast x).2
      (show μ.massOf (upperHalfspace a ⟪a, x⟫) ∈ μ.depthMasses x from
        ⟨a, ⟪a, x⟫, hsupport.2.1, le_rfl, rfl⟩)
    exact hmin.trans_eq hmass
  · obtain ⟨v, _, hv⟩ := μ.depth_attained_at_boundary x
    rw [hv]
    exact Finset.sum_nonneg fun i _ => μ.weight_nonneg i

variable [FiniteDimensional ℝ E] [Nontrivial ι]

/--
Every point of a full simplex with equal vertex weights has depth equal to
the common vertex weight.
Math Workspace anchor: h-7eb8b5da7753b748
-/
theorem uniform_simplex_depth_of_mem (hind : AffineIndependent ℝ μ.point)
    (hcard : Fintype.card ι = Module.finrank ℝ E + 1)
    (hw : ∀ i, μ.weight i = 1 / (Fintype.card ι : ℝ))
    {x : E} (hx : x ∈ convexHull ℝ (range μ.point)) :
    μ.halfspaceDepth x = 1 / (Fintype.card ι : ℝ) := by
  classical
  let b : AffineBasis ι ℝ E :=
    ⟨μ.point, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩
  have hpos : ∃ i, 0 < b.coord i x := by
    by_contra! h
    have hsum : (∑ i, b.coord i x) ≤ 0 := Finset.sum_nonpos fun i _ => h i
    rw [b.sum_coord_apply_eq_one x] at hsum
    norm_num at hsum
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨a, ha, _, hverts⟩ := barycentric_halfspace_single_vertex b hx i hi
  have hindices : μ.indicesIn (upperHalfspace a ⟪a, x⟫) = {i} := by
    ext j
    rw [μ.mem_indicesIn, Finset.mem_singleton]
    exact hverts j
  have hmass : μ.massOf (upperHalfspace a ⟪a, x⟫) = 1 / (Fintype.card ι : ℝ) := by
    rw [massOf, hindices, indexWeight, Finset.sum_singleton, hw]
  have hupper : μ.halfspaceDepth x ≤ 1 / (Fintype.card ι : ℝ) :=
    ((μ.halfspaceDepth_isLeast x).2
      (show μ.massOf (upperHalfspace a ⟪a, x⟫) ∈ μ.depthMasses x from
        ⟨a, ⟪a, x⟫, ha, le_rfl, rfl⟩)).trans_eq hmass
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr inferInstance
  have hregion : μ.depthRegion (1 / (Fintype.card ι : ℝ)) =
      ⋂ (s : Finset ι) (_ : s.card = Fintype.card ι), convexHull ℝ (μ.point '' (s : Set ι)) := by
    simpa only [Nat.cast_one, Nat.sub_add_cancel hn] using
      μ.uniform_depthRegion_eq_iInter_card hw (k := 1) (by decide) hn
  have hlower : x ∈ μ.depthRegion (1 / (Fintype.card ι : ℝ)) := by
    rw [hregion]
    refine mem_iInter.mpr fun s => mem_iInter.mpr fun hs => ?_
    rw [(Finset.card_eq_iff_eq_univ s).mp hs, Finset.coe_univ, Set.image_univ]
    exact hx
  exact le_antisymm hupper hlower

/--
The maximum halfspace depth of an equally weighted full simplex is its
single-vertex weight. In dimension d the number of vertices is d plus one.
Math Workspace anchor: h-7eb8b5da7753b748
-/
theorem uniform_simplex_max_depth (hind : AffineIndependent ℝ μ.point)
    (hcard : Fintype.card ι = Module.finrank ℝ E + 1)
    (hw : ∀ i, μ.weight i = 1 / (Fintype.card ι : ℝ)) :
    IsGreatest (range μ.halfspaceDepth) (1 / (Fintype.card ι : ℝ)) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  refine ⟨⟨μ.point i, μ.uniform_simplex_depth_of_mem hind hcard hw
    (subset_convexHull ℝ _ (mem_range_self i))⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ convexHull ℝ (range μ.point)
  · exact (μ.uniform_simplex_depth_of_mem hind hcard hw hx).le
  · rw [(μ.halfspaceDepth_zero_off_convexHull hx).1]
    positivity

end WeightedPointFamily

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
