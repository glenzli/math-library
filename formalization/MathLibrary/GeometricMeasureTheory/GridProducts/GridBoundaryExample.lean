import MathLibrary.GeometricMeasureTheory.GridProducts.AlignedGridProducts

namespace MathLibrary.GeometricMeasureTheory

open Set

/-- Real-coordinate subsets placed on the one-dimensional Euclidean grid. -/
def realGridSet (S : Set ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  (fun x : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => x)) '' S

/-- Math Workspace anchor: h-3a154f1fe07c7b74
-/
theorem gridCoverCount_realGridSet {r : ℝ} (hr : 0 < r) (S : Set ℝ) :
    gridCoverCount r (realGridSet S) = ((fun x : ℝ => ⌊x/r⌋) '' S).ncard := by
  unfold gridCoverCount realGridSet
  rw [occupiedGridIndices_eq_image hr]
  let embed (z : ℤ) (_ : Fin 1) := z
  have hEmbed : Function.Injective embed := fun _ _ h => congrFun h 0
  have hImg : halfOpenGridIndex r '' ((fun x : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => x)) '' S) =
      embed '' ((fun x : ℝ => ⌊x/r⌋) '' S) := by
    simp only [Set.image_image]
    rfl
  rw [hImg,Set.ncard_image_of_injective _ hEmbed]

noncomputable def gridBoundaryHalfIndex (x : ℝ) : ℤ := ⌊x/(1/2 : ℝ)⌋

private theorem gridBoundaryHalfIndex_image_Ioc :
    gridBoundaryHalfIndex '' Ioc (-(1/2) : ℝ) (1/2) = ({-1,0,1} : Set ℤ) := by
  ext k
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hLower : (-1 : ℤ) ≤ gridBoundaryHalfIndex x := Int.le_floor.mpr (by
      norm_num
      linarith only [hx.1])
    have hUpper : gridBoundaryHalfIndex x < 2 := Int.floor_lt.mpr (by
      norm_num
      linarith only [hx.2])
    have h : gridBoundaryHalfIndex x = -1 ∨ gridBoundaryHalfIndex x = 0 ∨ gridBoundaryHalfIndex x = 1 := by omega
    simpa only [mem_insert_iff,mem_singleton_iff] using h
  · intro hk
    simp only [mem_insert_iff,mem_singleton_iff] at hk
    rcases hk with rfl|rfl|rfl
    · refine ⟨-(1/4),by norm_num,?_⟩
      norm_num [gridBoundaryHalfIndex]
    · refine ⟨0,by norm_num,?_⟩
      norm_num [gridBoundaryHalfIndex]
    · refine ⟨1/2,by norm_num,?_⟩
      norm_num [gridBoundaryHalfIndex]

private theorem gridBoundaryHalfIndex_image_Ioo :
    gridBoundaryHalfIndex '' Ioo (-(1/2) : ℝ) (1/2) = ({-1,0} : Set ℤ) := by
  ext k
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hLower : (-1 : ℤ) ≤ gridBoundaryHalfIndex x := Int.le_floor.mpr (by
      norm_num
      linarith only [hx.1])
    have hUpper : gridBoundaryHalfIndex x < 1 := Int.floor_lt.mpr (by
      norm_num
      linarith only [hx.2])
    have h : gridBoundaryHalfIndex x = -1 ∨ gridBoundaryHalfIndex x = 0 := by omega
    simpa only [mem_insert_iff,mem_singleton_iff] using h
  · intro hk
    simp only [mem_insert_iff,mem_singleton_iff] at hk
    rcases hk with rfl|rfl
    · refine ⟨-(1/4),by norm_num,?_⟩
      norm_num [gridBoundaryHalfIndex]
    · refine ⟨0,by norm_num,?_⟩
      norm_num [gridBoundaryHalfIndex]

private theorem gridBoundaryHalfIndex_image_Ico :
    gridBoundaryHalfIndex '' Ico (1/2 : ℝ) 1 = ({1} : Set ℤ) := by
  ext k
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hEq : gridBoundaryHalfIndex x = 1 := Int.floor_eq_iff.mpr (by
      constructor
      · norm_num
        linarith only [hx.1]
      · norm_num
        linarith only [hx.2])
    exact hEq
  · rintro rfl
    exact ⟨1/2,by norm_num,by norm_num [gridBoundaryHalfIndex]⟩

def gridBoundaryFactorA : Set ℝ := Ioc (-(1/2) : ℝ) (1/2) ∪ {1}
def gridBoundaryFactorB : Set ℝ := {0} ∪ Ico (1/2 : ℝ) 1
def gridBoundaryTrimmedA : Set ℝ := gridBoundaryFactorA \ ({1/2} : Set ℝ)

private theorem gridBoundaryTrimmedA_eq : gridBoundaryTrimmedA = Ioo (-(1/2) : ℝ) (1/2) ∪ {1} := by
  ext x
  simp only [gridBoundaryTrimmedA,gridBoundaryFactorA,mem_diff,mem_union,mem_Ioc,mem_Ioo,mem_singleton_iff]
  constructor
  · rintro ⟨hx,hne⟩
    rcases hx with hx|hOne
    · exact Or.inl ⟨hx.1,lt_of_le_of_ne hx.2 hne⟩
    · exact Or.inr hOne
  · rintro (hx|rfl)
    · exact ⟨Or.inl ⟨hx.1,hx.2.le⟩,hx.2.ne⟩
    · exact ⟨Or.inr rfl,by norm_num⟩

/-- The three actual one-dimensional index sets, with the upper boundaries
owned by the next half-open interval.

Math Workspace anchor: h-3a154f1fe07c7b74
-/
theorem boundaryExample_halfScale_indices :
    gridBoundaryHalfIndex '' gridBoundaryFactorA = ({-1,0,1,2} : Set ℤ) ∧
      gridBoundaryHalfIndex '' gridBoundaryFactorB = ({0,1} : Set ℤ) ∧
      gridBoundaryHalfIndex '' gridBoundaryTrimmedA = ({-1,0,2} : Set ℤ) := by
  have h0 : gridBoundaryHalfIndex 0 = 0 := by norm_num [gridBoundaryHalfIndex]
  have h1 : gridBoundaryHalfIndex 1 = 2 := by norm_num [gridBoundaryHalfIndex]
  refine ⟨?_,?_,?_⟩
  · rw [gridBoundaryFactorA,image_union,image_singleton,gridBoundaryHalfIndex_image_Ioc,h1]
    ext k
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    aesop
  · rw [gridBoundaryFactorB,image_union,image_singleton,gridBoundaryHalfIndex_image_Ico,h0]
    rfl
  · rw [gridBoundaryTrimmedA_eq,image_union,image_singleton,gridBoundaryHalfIndex_image_Ioo,h1]
    ext k
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    aesop

/-- The original aligned grid count is eight, and removing precisely the
stated point lowers it to six.

Math Workspace anchor: h-3a154f1fe07c7b74
-/
theorem boundaryExample_halfScale_product_counts :
    gridCoverCount (1/2) (alignedEuclideanProduct (realGridSet gridBoundaryFactorA) (realGridSet gridBoundaryFactorB)) = 8 ∧
      gridCoverCount (1/2) (alignedEuclideanProduct (realGridSet gridBoundaryTrimmedA) (realGridSet gridBoundaryFactorB)) = 6 := by
  have hr : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨hA,hB,hTrim⟩ := boundaryExample_halfScale_indices
  have hCount (S : Set ℝ) : gridCoverCount (1/2) (realGridSet S) = (gridBoundaryHalfIndex '' S).ncard :=
    gridCoverCount_realGridSet hr S
  have ha : ({-1,0,1,2} : Set ℤ).ncard = 4 := by norm_num
  have hb : ({0,1} : Set ℤ).ncard = 2 := by norm_num
  have hc : ({-1,0,2} : Set ℤ).ncard = 3 := by norm_num
  simp only [gridCoverCount_alignedEuclideanProduct hr,hCount,hA,hB,hTrim,ha,hb,hc]
  decide

end MathLibrary.GeometricMeasureTheory
