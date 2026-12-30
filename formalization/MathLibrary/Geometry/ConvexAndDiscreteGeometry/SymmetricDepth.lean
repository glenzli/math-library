import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepthRegion
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SeparationExamples

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace WeightedPointFamily

variable {ι E : Type*} [Fintype ι] (μ : WeightedPointFamily ι E)

/--
The total weight at each position is invariant under reflection in p.
Math Workspace anchor: h-9b832ec77cb8f126
-/
def CentrallySymmetric [NormedAddCommGroup E] (p : E) : Prop :=
  ∀ x : E, μ.massOf {x} = μ.massOf {p + p - x}

private theorem massOf_eq_sum_singletons (H : Set E) (s : Finset E)
    (hs : (s : Set E) ⊆ H) (hmap : ∀ i ∈ μ.indicesIn H, μ.point i ∈ s) :
    μ.massOf H = ∑ y ∈ s, μ.massOf {y} := by
  classical
  calc
    μ.massOf H = ∑ y ∈ s, ∑ i ∈ (μ.indicesIn H).filter (fun i => μ.point i = y), μ.weight i :=
      (Finset.sum_fiberwise_of_maps_to hmap μ.weight).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold massOf indexWeight
      congr 1
      ext i
      simp only [Finset.mem_filter, μ.mem_indicesIn, Set.mem_singleton_iff]
      exact ⟨And.right, fun hi => ⟨hi.symm ▸ hs hy, hi⟩⟩

variable [NormedAddCommGroup E]

/--
Positionwise central symmetry preserves the mass of every set under reflection.
Math Workspace anchor: h-9b832ec77cb8f126
-/
theorem massOf_reflection {p : E} (h : μ.CentrallySymmetric p) (H : Set E) :
    μ.massOf H = μ.massOf {x | p + p - x ∈ H} := by
  classical
  let r := fun x : E => p + p - x
  have hr : Function.Involutive r := by intro x; dsimp [r]; abel
  let K := r ⁻¹' H
  let s := ((Finset.univ.image μ.point) ∪ (Finset.univ.image (r ∘ μ.point))).filter (· ∈ H)
  let t := s.image r
  have hs : (s : Set E) ⊆ H := fun _ hx => (Finset.mem_filter.mp hx).2
  have ht : (t : Set E) ⊆ K := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    change r (r y) ∈ H
    rw [hr]
    exact hs hy
  have hmH : ∀ i ∈ μ.indicesIn H, μ.point i ∈ s := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image_of_mem μ.point (Finset.mem_univ i)), μ.mem_indicesIn.mp hi⟩
  have hmK : ∀ i ∈ μ.indicesIn K, μ.point i ∈ t := by
    intro i hi
    refine Finset.mem_image.mpr ⟨r (μ.point i), ?_, hr _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem (r ∘ μ.point) (Finset.mem_univ i)), μ.mem_indicesIn.mp hi⟩
  change μ.massOf H = μ.massOf K
  rw [μ.massOf_eq_sum_singletons H s hs hmH, μ.massOf_eq_sum_singletons K t ht hmK]
  change ∑ y ∈ s, μ.massOf {y} = ∑ y ∈ s.image r, μ.massOf {y}
  rw [Finset.sum_image hr.injective.injOn]
  exact Finset.sum_congr rfl fun y _ => h y

/--
The center of a centrally symmetric finite weighted family has depth at least one half.
Math Workspace anchor: h-9b832ec77cb8f126
-/
theorem half_le_depth_of_centrallySymmetric [InnerProductSpace ℝ E] [Nontrivial E]
    {p : E} (h : μ.CentrallySymmetric p) : (1 / 2 : ℝ) ≤ μ.halfspaceDepth p := by
  classical
  obtain ⟨a, b, _, hb, hdepth⟩ := (μ.halfspaceDepth_isLeast p).1
  let H := upperHalfspace a b
  let K : Set E := {x | p + p - x ∈ H}
  have hcover : H ∪ K = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · right
      change ¬ b ≤ ⟪a, x⟫ at hx
      change b ≤ ⟪a, p + p - x⟫
      rw [inner_sub_right, inner_add_right]
      linarith [lt_of_not_ge hx]
  have hsub : (μ.indicesIn H)ᶜ ⊆ μ.indicesIn K := by
    intro i hi
    have hiH : ¬ μ.point i ∈ H := fun hiH =>
      (Finset.mem_compl.mp hi) (μ.mem_indicesIn.mpr hiH)
    have hiHK : μ.point i ∈ H ∪ K := hcover ▸ mem_univ _
    exact μ.mem_indicesIn.mpr (hiHK.resolve_left hiH)
  have hle := μ.indexWeight_mono hsub
  have htotal := μ.indexWeight_compl_add (μ.indicesIn H)
  have heq := μ.massOf_reflection h H
  change μ.indexWeight (μ.indicesIn H)ᶜ ≤ μ.massOf K at hle
  change μ.indexWeight (μ.indicesIn H)ᶜ + μ.massOf H = 1 at htotal
  change μ.massOf H = μ.massOf K at heq
  change μ.halfspaceDepth p = μ.massOf H at hdepth
  linarith

end WeightedPointFamily

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/--
The four corners of the square whose coordinates are independently ±1.
Math Workspace anchor: h-9b832ec77cb8f126
-/
def depthSquareCorner : Fin 4 → Plane :=
  ![planePoint 1 1, planePoint 1 (-1), planePoint (-1) 1, planePoint (-1) (-1)]

/--
The square corners each have weight one quarter.
Math Workspace anchor: h-9b832ec77cb8f126
-/
def depthSquare : WeightedPointFamily (Fin 4) Plane where
  point := depthSquareCorner
  weight := fun _ => 1 / 4
  weight_nonneg := fun _ => by norm_num
  weight_sum := by norm_num [Fin.sum_univ_four]

private theorem depthSquareCorner_rev (i : Fin 4) :
    depthSquareCorner i.rev = -depthSquareCorner i := by
  apply PiLp.ext
  intro k
  fin_cases i <;> fin_cases k <;> norm_num [depthSquareCorner, planePoint, Fin.rev]

/--
Opposite corners give central symmetry of the weighted square at the origin.
Math Workspace anchor: h-9b832ec77cb8f126
-/
theorem depthSquare_centrallySymmetric : depthSquare.CentrallySymmetric (0 : Plane) := by
  intro x
  simp only [zero_add, zero_sub]
  unfold WeightedPointFamily.massOf WeightedPointFamily.indexWeight
  refine Finset.sum_equiv Fin.revPerm ?_ (fun _ _ => rfl)
  intro i
  simp [WeightedPointFamily.mem_indicesIn, depthSquare, depthSquareCorner_rev]

private theorem depthSquare_right_indices :
    depthSquare.indicesIn (upperHalfspace (planePoint 1 0) 0) = ({0, 1} : Finset (Fin 4)) := by
  ext i
  rw [depthSquare.mem_indicesIn]
  fin_cases i <;> norm_num [upperHalfspace, depthSquare, depthSquareCorner, inner_planePoint]

/--
The closed right halfplane gives the exact upper bound on the depth of the center.
Math Workspace anchor: h-9b832ec77cb8f126
-/
theorem depthSquare_center_depth : depthSquare.halfspaceDepth (0 : Plane) = 1 / 2 := by
  apply le_antisymm ?_ (depthSquare.half_le_depth_of_centrallySymmetric depthSquare_centrallySymmetric)
  let a := planePoint 1 0
  have ha : a ≠ 0 := by
    intro h
    have h₀ := congrArg (fun x : Plane => x 0) h
    norm_num [a, planePoint] at h₀
  have hm : depthSquare.massOf (upperHalfspace a 0) = 1 / 2 := by
    change depthSquare.indexWeight (depthSquare.indicesIn (upperHalfspace (planePoint 1 0) 0)) = _
    rw [depthSquare_right_indices]
    change (∑ _ ∈ ({0, 1} : Finset (Fin 4)), (1 / 4 : ℝ)) = _
    rw [Finset.sum_const, show ({0, 1} : Finset (Fin 4)).card = 2 by decide]
    norm_num
  exact ((depthSquare.halfspaceDepth_isLeast 0).2 ⟨a, 0, ha, by simp, rfl⟩).trans_eq hm

/--
Intersecting the four three-corner hulls gives exactly the center of the square.
Math Workspace anchor: h-9b832ec77cb8f126
-/
theorem depthSquare_half_region : depthSquare.depthRegion (1 / 2) = ({0} : Set Plane) := by
  classical
  ext x
  constructor
  · intro hx
    have hregion : depthSquare.depthRegion (1 / 2) =
        ⋂ (s : Finset (Fin 4)) (_ : s.card = 3), convexHull ℝ (depthSquare.point '' (s : Set (Fin 4))) := by
      simpa [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
        depthSquare.uniform_depthRegion_eq_iInter_card (k := 2)
          (fun _ => by norm_num [depthSquare]) (by decide) (by decide)
    rw [hregion] at hx
    have hside (i : Fin 4) : ⟪depthSquareCorner i, x⟫ ≤ 0 := by
      let s := ({i} : Finset (Fin 4))ᶜ
      have hs : s.card = 3 := by simp [s, Finset.card_compl]
      have hxHull := mem_iInter.mp (mem_iInter.mp hx s) hs
      let C : Set Plane := {y | ⟪depthSquareCorner i, y⟫ ≤ 0}
      have hconv : Convex ℝ C :=
        (convex_Iic (0 : ℝ)).affine_preimage (innerSL ℝ (depthSquareCorner i)).toLinearMap.toAffineMap
      have hsub : depthSquare.point '' (s : Set (Fin 4)) ⊆ C := by
        rintro _ ⟨j, hj, rfl⟩
        have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr h)
        change ⟪depthSquareCorner i, depthSquareCorner j⟫ ≤ 0
        fin_cases i <;> fin_cases j <;>
          first | exact (hji rfl).elim | norm_num [depthSquareCorner, inner_planePoint]
      exact convexHull_min hsub hconv hxHull
    have h₀ : x 0 + x 1 ≤ 0 := by
      simpa [depthSquareCorner, inner_plane_coordinates] using hside 0
    have h₁ : x 0 - x 1 ≤ 0 := by
      simpa [depthSquareCorner, inner_plane_coordinates, sub_eq_add_neg] using hside 1
    have h₂ : -x 0 + x 1 ≤ 0 := by
      simpa [depthSquareCorner, inner_plane_coordinates] using hside 2
    have h₃ : -x 0 - x 1 ≤ 0 := by
      simpa [depthSquareCorner, inner_plane_coordinates, sub_eq_add_neg] using hside 3
    apply Set.mem_singleton_iff.mpr
    apply PiLp.ext
    intro i
    fin_cases i
    · change x 0 = 0
      linarith
    · change x 1 = 0
      linarith
  · rintro (rfl : x = 0)
    change (1 / 2 : ℝ) ≤ depthSquare.halfspaceDepth 0
    rw [depthSquare_center_depth]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
