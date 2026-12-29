import MathLibrary.GeometricMeasureTheory.TripleBoxProducts.TripleBoxConvergence
import MathLibrary.GeometricMeasureTheory.TripleBoxProducts.CyclicBlockResidues
import MathLibrary.GeometricMeasureTheory.OscillatingGridProduct.OscillatingBinaryGridProduct

/-!
# Three cyclic families of restricted binary digits
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

/-- The digit positions of the blocks assigned to the given factor. -/
def tripleBinaryPositions (i : Fin 3) : Set ℕ :=
  rapidBinaryBlockPositions (tripleBinaryBlockSelects i)

/-- The three actual real digit sets in the cyclic construction.

Math Workspace anchor: h-01162e24196d6d94
-/
def tripleBinaryFactor (i : Fin 3) : Set ℝ :=
  restrictedBinarySet (tripleBinaryPositions i)

abbrev tripleBinaryGridFactor (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 1)) :=
  realGridSet (tripleBinaryFactor i)

theorem tripleBinaryPositions_compl_infinite (i : Fin 3) :
    (Ioi 0 \ tripleBinaryPositions i).Infinite := by
  rw [tripleBinaryPositions, ← rapidBinaryBlockPositions_compl_positive]
  exact rapidBinaryBlockPositions_infinite_of_frequently (frequently_not_tripleBinaryBlockSelects i)

theorem tripleBinaryPositions_disjoint {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (tripleBinaryPositions i) (tripleBinaryPositions j) :=
  rapidBinaryBlockPositions_disjoint_of_disjoint (fun _ hi hj =>
    tripleBinaryBlockSelects_disjoint hij hi hj)

theorem tripleBinaryPositions_union :
    (tripleBinaryPositions 0 ∪ tripleBinaryPositions 1) ∪ tripleBinaryPositions 2 = Ioi 0 := by
  ext x
  constructor
  · rintro ((h | h) | h) <;> exact rapidBinaryBlockPositions_subset_positive _ h
  · intro hx
    obtain ⟨j, hj⟩ := exists_rapidBinaryBlock_of_pos hx
    rcases tripleBinaryBlockSelects_covers j with h₀ | h₁ | h₂
    · exact Or.inl (Or.inl ⟨j, h₀, hj⟩)
    · exact Or.inl (Or.inr ⟨j, h₁, hj⟩)
    · exact Or.inr ⟨j, h₂, hj⟩

/-- Each actual factor is a nonempty compact subset of the real line.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem tripleBinaryFactor_nonempty_compact (i : Fin 3) :
    (tripleBinaryFactor i).Nonempty ∧ IsCompact (tripleBinaryFactor i) :=
  ⟨(restrictedBinarySet_nonempty_subset_Ico (tripleBinaryPositions_compl_infinite i)).1,
    isCompact_restrictedBinarySet _⟩

private theorem tripleBinaryGridFactor_nonempty (i : Fin 3) : (tripleBinaryGridFactor i).Nonempty :=
  (tripleBinaryFactor_nonempty_compact i).1.image _

private theorem tripleBinaryGridFactor_isBounded (i : Fin 3) : IsBounded (tripleBinaryGridFactor i) := by
  have hContinuous : Continuous (fun x : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => x)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)
  exact ((tripleBinaryFactor_nonempty_compact i).2.image hContinuous).isBounded

/-- The exact sampled exponent of a factor is its own digit-position density. -/
theorem tripleBinaryFactor_sampledExponent (i : Fin 3) (k : ℕ) :
    sampledCoveringExponent 2 (fun r => gridCoverCount r (tripleBinaryGridFactor i)) k =
      restrictedBinaryPositionRatio (tripleBinaryPositions i) k :=
  restrictedBinaryGrid_sampledExponent (tripleBinaryPositions_compl_infinite i) k

/-- At every dyadic scale the pair exponent counts the union of the actual
positions assigned to the two distinct factors.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem tripleBinaryPair_sampledExponent {i j : Fin 3} (hij : i ≠ j) (k : ℕ) :
    sampledCoveringExponent 2 (fun r => gridCoverCount r
      (alignedEuclideanProduct (tripleBinaryGridFactor i) (tripleBinaryGridFactor j))) k =
      restrictedBinaryPositionRatio
        (rapidBinaryBlockPositions (fun l => tripleBinaryBlockSelects i l ∨ tripleBinaryBlockSelects j l)) k := by
  have hScale : 0 < geometricBoxScale 2 k := pow_pos (by norm_num : 0 < (2 : ℝ)⁻¹) _
  calc
    _ = sampledCoveringExponent 2 (fun r => gridCoverCount r (tripleBinaryGridFactor i)) k +
        sampledCoveringExponent 2 (fun r => gridCoverCount r (tripleBinaryGridFactor j)) k := by
      simpa only [sampledCoveringExponent_at_scale, gridCoveringExponent] using
        gridCoveringExponent_alignedEuclideanProduct hScale (tripleBinaryGridFactor_isBounded i)
          (tripleBinaryGridFactor_isBounded j) (tripleBinaryGridFactor_nonempty i)
          (tripleBinaryGridFactor_nonempty j)
    _ = _ := by
      rw [tripleBinaryFactor_sampledExponent, tripleBinaryFactor_sampledExponent, rapidBinaryBlockPositions_or]
      change restrictedBinaryPositionRatio (tripleBinaryPositions i) k +
        restrictedBinaryPositionRatio (tripleBinaryPositions j) k =
        restrictedBinaryPositionRatio (tripleBinaryPositions i ∪ tripleBinaryPositions j) k
      simp only [restrictedBinaryPositionRatio,
        restrictedBinaryPositionCount_union_of_disjoint (tripleBinaryPositions_disjoint hij),
        Nat.cast_add, add_div]

private theorem tripleBinaryPositionCount_sum (k : ℕ) :
    restrictedBinaryPositionCount (tripleBinaryPositions 0) k +
      restrictedBinaryPositionCount (tripleBinaryPositions 1) k +
      restrictedBinaryPositionCount (tripleBinaryPositions 2) k = k := by
  have hUnionDisjoint : Disjoint (tripleBinaryPositions 0 ∪ tripleBinaryPositions 1)
      (tripleBinaryPositions 2) := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) h₂
    · exact Set.disjoint_left.1 (tripleBinaryPositions_disjoint (by decide : (0 : Fin 3) ≠ 2)) hx h₂
    · exact Set.disjoint_left.1 (tripleBinaryPositions_disjoint (by decide : (1 : Fin 3) ≠ 2)) hx h₂
  rw [← restrictedBinaryPositionCount_union_of_disjoint
      (tripleBinaryPositions_disjoint (by decide : (0 : Fin 3) ≠ 1)),
    ← restrictedBinaryPositionCount_union_of_disjoint hUnionDisjoint,
    tripleBinaryPositions_union, restrictedBinaryPositionCount,
    inter_eq_right.2 (show Icc 1 k ⊆ Ioi 0 from fun _ h => h.1),
    Set.ncard_Icc_nat, Nat.add_sub_cancel]

/-- Every positive binary position is counted once in the triple product. -/
theorem tripleBinaryTriple_sampledExponent {k : ℕ} (hk : 0 < k) :
    sampledCoveringExponent 2 (fun r => gridCoverCount r
      (alignedTripleEuclideanProduct (tripleBinaryGridFactor 0) (tripleBinaryGridFactor 1)
        (tripleBinaryGridFactor 2))) k = 1 := by
  have hScale : 0 < geometricBoxScale 2 k := pow_pos (by norm_num : 0 < (2 : ℝ)⁻¹) _
  have hSum :
      sampledCoveringExponent 2 (fun r => gridCoverCount r
        (alignedTripleEuclideanProduct (tripleBinaryGridFactor 0) (tripleBinaryGridFactor 1)
          (tripleBinaryGridFactor 2))) k =
      sampledCoveringExponent 2 (fun r => gridCoverCount r (tripleBinaryGridFactor 0)) k +
        sampledCoveringExponent 2 (fun r => gridCoverCount r (tripleBinaryGridFactor 1)) k +
        sampledCoveringExponent 2 (fun r => gridCoverCount r (tripleBinaryGridFactor 2)) k := by
    simpa only [sampledCoveringExponent_at_scale, gridCoveringExponent] using
      gridCoveringExponent_alignedTripleEuclideanProduct hScale (tripleBinaryGridFactor_isBounded 0)
        (tripleBinaryGridFactor_isBounded 1) (tripleBinaryGridFactor_isBounded 2)
        (tripleBinaryGridFactor_nonempty 0) (tripleBinaryGridFactor_nonempty 1)
        (tripleBinaryGridFactor_nonempty 2)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [hSum, tripleBinaryFactor_sampledExponent, tripleBinaryFactor_sampledExponent,
    tripleBinaryFactor_sampledExponent]
  simp only [restrictedBinaryPositionRatio, ← add_div, ← Nat.cast_add,
    tripleBinaryPositionCount_sum, div_self hkR]

/-- Each individual factor has lower box dimension zero and upper box
dimension one on the full scale filter.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem tripleBinaryFactor_boxDimensions (i : Fin 3) :
    lowerBoxDimension (tripleBinaryGridFactor i) = 0 ∧ upperBoxDimension (tripleBinaryGridFactor i) = 1 := by
  obtain ⟨hLo, hHi⟩ := euclidean_boxDimensions_eq_geometric_gridCount (a := 2)
    (by decide : 0 < (1 : ℕ)) (by norm_num) (tripleBinaryGridFactor_isBounded i)
    (tripleBinaryGridFactor_nonempty i)
  rw [hLo, hHi, funext (tripleBinaryFactor_sampledExponent i)]
  simpa only [one_mul] using rapidBinary_density_limits (tripleBinaryBlockSelects i)
    (frequently_tripleBinaryBlockSelects i) (frequently_not_tripleBinaryBlockSelects i)
    (c := 1) zero_le_one

/-- The original real-line factors themselves have lower dimension zero
and upper dimension one, via the exact isometric grid identification.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem tripleBinaryRealFactor_boxDimensions (i : Fin 3) :
    lowerBoxDimension (tripleBinaryFactor i) = 0 ∧ upperBoxDimension (tripleBinaryFactor i) = 1 := by
  obtain ⟨hne, hCompact⟩ := tripleBinaryFactor_nonempty_compact i
  obtain ⟨hLo, hHi⟩ := realGridSet_boxDimensions_eq_of_isCompact hCompact hne
  exact ⟨hLo.symm.trans (tripleBinaryFactor_boxDimensions i).1,
    hHi.symm.trans (tripleBinaryFactor_boxDimensions i).2⟩

/-- Every two-factor product has lower box dimension zero and upper box
dimension one on the full scale filter.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem tripleBinaryPair_boxDimensions {i j : Fin 3} (hij : i ≠ j) :
    lowerBoxDimension (alignedEuclideanProduct (tripleBinaryGridFactor i) (tripleBinaryGridFactor j)) = 0 ∧
      upperBoxDimension (alignedEuclideanProduct (tripleBinaryGridFactor i) (tripleBinaryGridFactor j)) = 1 := by
  have hB := alignedEuclideanProduct_isBounded (tripleBinaryGridFactor_isBounded i)
    (tripleBinaryGridFactor_isBounded j)
  have hne := alignedEuclideanProduct_nonempty (tripleBinaryGridFactor_nonempty i)
    (tripleBinaryGridFactor_nonempty j)
  obtain ⟨hLo, hHi⟩ := euclidean_boxDimensions_eq_geometric_gridCount (a := 2)
    (by decide : 0 < (1 + 1 : ℕ)) (by norm_num) hB hne
  rw [hLo, hHi, funext (tripleBinaryPair_sampledExponent hij)]
  simpa only [one_mul] using
    rapidBinary_density_limits (fun l => tripleBinaryBlockSelects i l ∨ tripleBinaryBlockSelects j l)
      ((frequently_tripleBinaryBlockSelects i).mono fun _ h => Or.inl h)
      (frequently_not_tripleBinaryBlockSelects_pair i j) (c := 1) zero_le_one

/-- The three-factor product has actual box dimension one.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem tripleBinaryTriple_hasBoxDimension :
    HasBoxDimension (alignedTripleEuclideanProduct (tripleBinaryGridFactor 0) (tripleBinaryGridFactor 1)
      (tripleBinaryGridFactor 2)) 1 := by
  let E := alignedTripleEuclideanProduct (tripleBinaryGridFactor 0) (tripleBinaryGridFactor 1)
    (tripleBinaryGridFactor 2)
  have hB : IsBounded E := alignedEuclideanProduct_isBounded
    (alignedEuclideanProduct_isBounded (tripleBinaryGridFactor_isBounded 0)
      (tripleBinaryGridFactor_isBounded 1)) (tripleBinaryGridFactor_isBounded 2)
  have hne : E.Nonempty := alignedEuclideanProduct_nonempty
    (alignedEuclideanProduct_nonempty (tripleBinaryGridFactor_nonempty 0)
      (tripleBinaryGridFactor_nonempty 1)) (tripleBinaryGridFactor_nonempty 2)
  obtain ⟨hLo, hHi⟩ := euclidean_boxDimensions_eq_geometric_gridCount (a := 2)
    (by decide : 0 < (1 + 1 + 1 : ℕ)) (by norm_num) hB hne
  have hEq : sampledCoveringExponent 2 (fun r => gridCoverCount r E) =ᶠ[atTop] fun _ : ℕ => (1 : ℝ) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hk => tripleBinaryTriple_sampledExponent hk
  have hT : Tendsto (sampledCoveringExponent 2 fun r => gridCoverCount r E) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' hEq.symm
  exact ⟨hLo.trans hT.liminf_eq, hHi.trans hT.limsup_eq⟩

end MathLibrary.GeometricMeasureTheory
