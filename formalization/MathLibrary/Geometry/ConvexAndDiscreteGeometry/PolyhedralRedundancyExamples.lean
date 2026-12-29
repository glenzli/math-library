import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralDirections
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.RedundantConstraints
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingFaces
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem planePoint_from_coords (p : Plane) : planePoint (p 0) (p 1) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planePoint]

private theorem inner_plane_coordinates (q p : Plane) : ⟪q, p⟫ = q 0 * p 0 + q 1 * p 1 := by
  calc
    _ = ⟪planePoint (q 0) (q 1), planePoint (p 0) (p 1)⟫ := by rw [planePoint_from_coords, planePoint_from_coords]
    _ = _ := inner_planePoint _ _ _ _

/--
The ordered normals in the four-row triangle table, with row indices starting at zero.
Math Workspace anchor: h-38e107f94c608169
-/
def triangleTestNormals : Fin 4 → Plane :=
  ![planePoint (-1) 0, planePoint 0 (-1), planePoint 1 1, planePoint 1 0]

/--
The right-hand sides of the four-row triangle table.
Math Workspace anchor: h-38e107f94c608169
-/
def triangleTestBounds : Fin 4 → ℝ := ![0, 0, 2, 2]

private theorem mem_triangleTest {J : Finset (Fin 4)} {p : Plane} :
    p ∈ polyhedron J triangleTestNormals triangleTestBounds ↔
      (0 ∈ J → 0 ≤ p 0) ∧ (1 ∈ J → 0 ≤ p 1) ∧ (2 ∈ J → p 0 + p 1 ≤ 2) ∧ (3 ∈ J → p 0 ≤ 2) := by
  simp [mem_polyhedron, Fin.forall_fin_succ, triangleTestNormals, triangleTestBounds,
    inner_plane_coordinates, planePoint]

/--
The three specified points each violate just one of the first three rows of the triangle table.
Math Workspace anchor: h-38e107f94c608169
-/
theorem triangleTest_witnesses (i : Fin 4) (hi : i ≠ 3) :
    let p := (![planePoint (-1) 0, planePoint 1 (-1), planePoint 2 1, planePoint 0 0] : Fin 4 → Plane) i
    p ∈ polyhedron (Finset.univ.erase i) triangleTestNormals triangleTestBounds ∧
      triangleTestBounds i < ⟪triangleTestNormals i, p⟫ := by
  dsimp only
  fin_cases i <;> try exact (hi rfl).elim
  all_goals
    constructor
    · rw [mem_triangleTest]
      norm_num [planePoint, Finset.mem_erase, Fin.ext_iff]
    · norm_num [triangleTestNormals, triangleTestBounds, inner_plane_coordinates, planePoint]

/--
Only the fourth row can be deleted from the triangle table while preserving the feasible set.
Math Workspace anchor: h-38e107f94c608169
-/
theorem triangleTest_redundant_iff (i : Fin 4) :
    IsRedundantRow Finset.univ triangleTestNormals triangleTestBounds i ↔ i = 3 := by
  constructor
  · intro hr
    by_contra hne
    obtain ⟨hx, hv⟩ := triangleTest_witnesses i hne
    exact not_redundantRow_of_witness (Finset.mem_univ _) hx hv hr
  · rintro rfl
    apply (redundantRow_iff_after_erasing (Finset.mem_univ _)).mpr
    intro p hp
    have h := mem_triangleTest.mp hp
    have hy := h.2.1 (by decide)
    have hsum := h.2.2.1 (by decide)
    change ⟪planePoint 1 0, p⟫ ≤ 2
    simp only [inner_plane_coordinates]
    have he : (planePoint 1 0) 0 * p 0 + (planePoint 1 0) 1 * p 1 = p 0 := by simp [planePoint]
    rw [he]
    linarith

/--
After deleting the redundant row, the remaining active normals at `(2,0)` are independent
and span the plane. The erased row was active with normal equal to their sum.
The point is a vertex both before and after deletion.
Math Workspace anchor: h-38e107f94c608169
-/
theorem triangleTest_vertex_after_erasing :
    let J := (Finset.univ : Finset (Fin 4)).erase 3
    let p := planePoint 2 0
    activeRows J triangleTestNormals triangleTestBounds p = {1, 2} ∧
      LinearIndependent ℝ (![planePoint 0 (-1), planePoint 1 1] : Fin 2 → Plane) ∧
      (3 : Fin 4) ∈ activeRows Finset.univ triangleTestNormals triangleTestBounds p ∧
      triangleTestNormals 3 = triangleTestNormals 1 + triangleTestNormals 2 ∧
      p ∈ (polyhedron J triangleTestNormals triangleTestBounds).extremePoints ℝ ∧
      p ∈ (polyhedron Finset.univ triangleTestNormals triangleTestBounds).extremePoints ℝ := by
  let J := (Finset.univ : Finset (Fin 4)).erase 3
  let p := planePoint 2 0
  have hp : p ∈ polyhedron J triangleTestNormals triangleTestBounds := by
    norm_num [mem_triangleTest, p, planePoint]
  have hactive : activeRows J triangleTestNormals triangleTestBounds p = {1, 2} := by
    ext i
    fin_cases i <;> norm_num [mem_activeRows, J, p, triangleTestNormals, triangleTestBounds,
      inner_plane_coordinates, planePoint, Finset.mem_erase] <;> decide
  have hind : LinearIndependent ℝ (![planePoint 0 (-1), planePoint 1 1] : Fin 2 → Plane) := by
    apply linearIndependent_fin2.mpr
    refine ⟨planePoint_ne_zero (by norm_num), ?_⟩
    intro r he
    change r • planePoint 1 1 = planePoint 0 (-1) at he
    have hx := congrArg (fun p : Plane => p 0) he
    have hy := congrArg (fun p : Plane => p 1) he
    norm_num [planePoint] at hx hy
    linarith
  let W := activeNormalSpan J triangleTestNormals triangleTestBounds p
  have hspan : W = ⊤ := by
    have h₁ : triangleTestNormals 1 ∈ W := Submodule.subset_span ⟨1, by rw [hactive]; decide, rfl⟩
    have h₂ : triangleTestNormals 2 ∈ W := Submodule.subset_span ⟨2, by rw [hactive]; decide, rfl⟩
    apply top_unique
    intro z _
    have he : (z 0 - z 1) • triangleTestNormals 1 + z 0 • triangleTestNormals 2 = z := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [triangleTestNormals, planePoint]
    rw [← he]
    exact W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ h₂)
  have hv := (mem_extremePoints_iff_activeNormalSpan_eq_top hp).mpr hspan
  have hsame : polyhedron J triangleTestNormals triangleTestBounds =
      polyhedron Finset.univ triangleTestNormals triangleTestBounds :=
    (triangleTest_redundant_iff 3).mpr rfl
  have hfourth : (3 : Fin 4) ∈ activeRows Finset.univ triangleTestNormals triangleTestBounds p := by
    refine mem_activeRows.mpr ⟨Finset.mem_univ _, ?_⟩
    change ⟪planePoint 1 0, planePoint 2 0⟫ = 2
    norm_num [inner_planePoint]
  have hadd : triangleTestNormals 3 = triangleTestNormals 1 + triangleTestNormals 2 := by
    change planePoint 1 0 = planePoint 0 (-1) + planePoint 1 1
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [planePoint]
  exact ⟨hactive, hind, hfourth, hadd, hv, hsame ▸ hv⟩

/--
The normals of the six rows of exercise 3.2, in the printed order.
Math Workspace anchor: h-6a30a9e7334ea384
-/
def sixRowNormals : Fin 6 → Plane :=
  ![planePoint (-1) 0, planePoint 0 (-1), planePoint 1 1, planePoint 2 2, planePoint 1 0, planePoint 1 1]

/--
The right-hand sides of the six rows of exercise 3.2.
Math Workspace anchor: h-6a30a9e7334ea384
-/
def sixRowBounds : Fin 6 → ℝ := ![0, 0, 1, 2, 1, 2]

private theorem mem_sixRows {J : Finset (Fin 6)} {p : Plane} :
    p ∈ polyhedron J sixRowNormals sixRowBounds ↔
      (0 ∈ J → 0 ≤ p 0) ∧ (1 ∈ J → 0 ≤ p 1) ∧ (2 ∈ J → p 0 + p 1 ≤ 1) ∧
      (3 ∈ J → 2 * p 0 + 2 * p 1 ≤ 2) ∧ (4 ∈ J → p 0 ≤ 1) ∧ (5 ∈ J → p 0 + p 1 ≤ 2) := by
  simp [mem_polyhedron, Fin.forall_fin_succ, sixRowNormals, sixRowBounds, inner_plane_coordinates, planePoint]

private theorem mem_sixRows_full {p : Plane} :
    p ∈ polyhedron Finset.univ sixRowNormals sixRowBounds ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 := by
  simp only [mem_sixRows, Finset.mem_univ, true_implies]
  constructor
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hx, hy, hs⟩
    exact ⟨hx, hy, hs, by linarith, by linarith, by linarith⟩

/--
The printed subtables `{1,2,3}` and `{1,2,4}` each have the same feasible set as the six-row table.
The `Fin 6` row indices start at zero.
Math Workspace anchor: h-6a30a9e7334ea384
-/
theorem sixRows_subtable_equivalence :
    polyhedron ({0, 1, 2} : Finset (Fin 6)) sixRowNormals sixRowBounds =
      polyhedron Finset.univ sixRowNormals sixRowBounds ∧
    polyhedron ({0, 1, 3} : Finset (Fin 6)) sixRowNormals sixRowBounds =
      polyhedron Finset.univ sixRowNormals sixRowBounds := by
  constructor
  · refine subset_antisymm ?_ (polyhedron_subset_of_rows_subset (Finset.subset_univ _))
    intro p hp
    have h := mem_sixRows.mp hp
    exact mem_sixRows_full.mpr ⟨h.1 (by decide), h.2.1 (by decide), h.2.2.1 (by decide)⟩
  · refine subset_antisymm ?_ (polyhedron_subset_of_rows_subset (Finset.subset_univ _))
    intro p hp
    have h := mem_sixRows.mp hp
    have hsum := h.2.2.2.1 (by decide)
    exact mem_sixRows_full.mpr ⟨h.1 (by decide), h.2.1 (by decide), by linarith⟩

/--
The points `(-1,0)` and `(0,-1)` violate only the first and second rows, respectively.
Math Workspace anchor: h-6a30a9e7334ea384
-/
theorem sixRows_coordinate_witnesses {i : Fin 6} (hi : i ∈ ({0, 1} : Finset (Fin 6))) :
    let p := if i = 0 then planePoint (-1) 0 else planePoint 0 (-1)
    p ∈ polyhedron (Finset.univ.erase i) sixRowNormals sixRowBounds ∧ sixRowBounds i < ⟪sixRowNormals i, p⟫ := by
  rcases Finset.mem_insert.mp hi with rfl | hi
  · constructor
    · rw [mem_sixRows]
      norm_num [planePoint, Finset.mem_erase, Fin.ext_iff]
    · norm_num [sixRowNormals, sixRowBounds, inner_plane_coordinates, planePoint]
  · obtain rfl := Finset.mem_singleton.mp hi
    constructor
    · rw [mem_sixRows]
      norm_num [planePoint, Finset.mem_erase, Fin.ext_iff]
    · norm_num [sixRowNormals, sixRowBounds, inner_plane_coordinates, planePoint]

/--
Precisely the printed rows 3 through 6 are individually redundant in the full table.
Math Workspace anchor: h-6a30a9e7334ea384
-/
theorem sixRows_redundant_iff (i : Fin 6) :
    IsRedundantRow Finset.univ sixRowNormals sixRowBounds i ↔ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by
  have hnr (j : Fin 6) (hj : j ∈ ({0, 1} : Finset (Fin 6))) :
      ¬ IsRedundantRow Finset.univ sixRowNormals sixRowBounds j := by
    obtain ⟨hx, hbad⟩ := sixRows_coordinate_witnesses hj
    exact not_redundantRow_of_witness (Finset.mem_univ _) hx hbad
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    fin_cases i <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (hnr 0 (by decide)) (by decide)
  · exact iff_of_false (hnr 1 (by decide)) (by decide)
  · exact iff_of_true (redundantRow_of_subtable_eq (by decide) sixRows_subtable_equivalence.2) (by decide)
  · exact iff_of_true (redundantRow_of_subtable_eq (by decide) sixRows_subtable_equivalence.1) (by decide)
  · exact iff_of_true (redundantRow_of_subtable_eq (by decide) sixRows_subtable_equivalence.1) (by decide)
  · exact iff_of_true (redundantRow_of_subtable_eq (by decide) sixRows_subtable_equivalence.1) (by decide)

/--
The point `(0,2)` becomes feasible after removing the individually redundant rows together, and
already becomes feasible when just the two equivalent sloping rows are removed.
Math Workspace anchor: h-6a30a9e7334ea384
-/
theorem sixRows_simultaneous_deletion_witness :
    let p := planePoint 0 2
    p ∈ polyhedron ((Finset.univ : Finset (Fin 6)) \ {2, 3, 4, 5}) sixRowNormals sixRowBounds ∧
      p ∈ polyhedron ((Finset.univ : Finset (Fin 6)) \ {2, 3}) sixRowNormals sixRowBounds ∧
      p ∉ polyhedron Finset.univ sixRowNormals sixRowBounds := by
  dsimp only
  rw [show (Finset.univ : Finset (Fin 6)) \ {2, 3, 4, 5} = {0, 1} by decide,
    show (Finset.univ : Finset (Fin 6)) \ {2, 3} = {0, 1, 4, 5} by decide]
  norm_num [mem_sixRows, mem_sixRows_full, planePoint, Fin.ext_iff]

private theorem sixRows_minimal_subtable {J : Finset (Fin 6)}
    (hJ : J = {0, 1, 2} ∨ J = {0, 1, 3}) (i : Fin 6) (hi : i ∈ J) :
    ¬ IsRedundantRow J sixRowNormals sixRowBounds i := by
  have hcases : i ∈ ({0, 1} : Finset (Fin 6)) ∨ (J.erase i = {0, 1} ∧ (i = 2 ∨ i = 3)) := by
    rcases hJ with rfl | rfl
    · exact (show ∀ j : Fin 6, j ∈ ({0, 1, 2} : Finset (Fin 6)) →
          j ∈ ({0, 1} : Finset (Fin 6)) ∨
            (({0, 1, 2} : Finset (Fin 6)).erase j = {0, 1} ∧ (j = 2 ∨ j = 3)) by decide) i hi
    · exact (show ∀ j : Fin 6, j ∈ ({0, 1, 3} : Finset (Fin 6)) →
          j ∈ ({0, 1} : Finset (Fin 6)) ∨
            (({0, 1, 3} : Finset (Fin 6)).erase j = {0, 1} ∧ (j = 2 ∨ j = 3)) by decide) i hi
  rcases hcases with hcoord | ⟨hJ', hslope⟩
  · obtain ⟨hx, hbad⟩ := sixRows_coordinate_witnesses hcoord
    have hsub : J.erase i ⊆ (Finset.univ : Finset (Fin 6)).erase i := fun _ hj =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    exact not_redundantRow_of_witness hi (polyhedron_subset_of_rows_subset hsub hx) hbad
  · have hx : planePoint 0 2 ∈ polyhedron (J.erase i) sixRowNormals sixRowBounds := by
      rw [hJ', ← show (Finset.univ : Finset (Fin 6)) \ {2, 3, 4, 5} = {0, 1} by decide]
      exact sixRows_simultaneous_deletion_witness.1
    apply not_redundantRow_of_witness hi hx
    rcases hslope with rfl | rfl
    · change (1 : ℝ) < ⟪planePoint 1 1, planePoint 0 2⟫
      norm_num [inner_planePoint]
    · change (2 : ℝ) < ⟪planePoint 2 2, planePoint 0 2⟫
      norm_num [inner_planePoint]

/--
The two distinct equivalent subtables both cease to be equivalent if any further row is removed.
Math Workspace anchor: h-6a30a9e7334ea384
-/
theorem sixRows_irredundant_subtables :
    let J : Finset (Fin 6) := {0, 1, 2}
    let K : Finset (Fin 6) := {0, 1, 3}
    let P := polyhedron Finset.univ sixRowNormals sixRowBounds
    J ≠ K ∧ polyhedron J sixRowNormals sixRowBounds = P ∧ polyhedron K sixRowNormals sixRowBounds = P ∧
      (∀ i ∈ J, ¬ IsRedundantRow J sixRowNormals sixRowBounds i) ∧
      (∀ i ∈ K, ¬ IsRedundantRow K sixRowNormals sixRowBounds i) :=
  ⟨by decide, sixRows_subtable_equivalence.1, sixRows_subtable_equivalence.2,
    sixRows_minimal_subtable (Or.inl rfl), sixRows_minimal_subtable (Or.inr rfl)⟩

/--
The four row normals in the parameterized exercise.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
def parameterRowsNormals : Fin 4 → Plane :=
  ![planePoint (-1) 0, planePoint 0 (-1), planePoint 2 1, planePoint 1 1]

/--
The fourth right-hand side is the parameter in exercise 3.3.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
def parameterRowsBounds (τ : ℝ) : Fin 4 → ℝ := ![0, 0, 2, τ]

/--
The parameterized feasible set is the polyhedron with all four rows imposed.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
def parametricPolyhedron (τ : ℝ) : Set Plane :=
  polyhedron Finset.univ parameterRowsNormals (parameterRowsBounds τ)

private theorem mem_parameterRows {J : Finset (Fin 4)} {τ : ℝ} {p : Plane} :
    p ∈ polyhedron J parameterRowsNormals (parameterRowsBounds τ) ↔
      (0 ∈ J → 0 ≤ p 0) ∧ (1 ∈ J → 0 ≤ p 1) ∧ (2 ∈ J → 2 * p 0 + p 1 ≤ 2) ∧
        (3 ∈ J → p 0 + p 1 ≤ τ) := by
  simp [mem_polyhedron, Fin.forall_fin_succ, parameterRowsNormals, parameterRowsBounds,
    inner_plane_coordinates, planePoint]

/--
Membership in the parameterized feasible set gives precisely the four printed coordinate bounds.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem mem_parametricPolyhedron {τ : ℝ} {p : Plane} :
    p ∈ parametricPolyhedron τ ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 2 * p 0 + p 1 ≤ 2 ∧ p 0 + p 1 ≤ τ := by
  simp only [parametricPolyhedron, mem_parameterRows, Finset.mem_univ, true_implies]

private theorem mem_parameterBase {τ : ℝ} {p : Plane} :
    p ∈ polyhedron (Finset.univ.erase 3) parameterRowsNormals (parameterRowsBounds τ) ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 2 * p 0 + p 1 ≤ 2 := by
  rw [mem_parameterRows]
  norm_num [Finset.mem_erase, Fin.ext_iff]

/--
After deleting the fourth row, the upper bound on the sum is two, attained at `(0,2)`.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parameterBase_supportValue (τ : ℝ) :
    innerSupportValue (polyhedron (Finset.univ.erase 3) parameterRowsNormals (parameterRowsBounds τ))
      (planePoint 1 1) = ((2 : ℝ) : EReal) := by
  unfold innerSupportValue
  apply supportValue_eq_of_isGreatest
  refine ⟨⟨planePoint 0 2, mem_parameterBase.mpr (by norm_num [planePoint]), ?_⟩, ?_⟩
  · change ⟪planePoint 1 1, planePoint 0 2⟫ = 2
    norm_num [inner_planePoint]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hx, _, hsum⟩ := mem_parameterBase.mp hp
    change ⟪planePoint 1 1, p⟫ ≤ 2
    simp [inner_plane_coordinates, planePoint]
    linarith

/--
The fourth row is redundant precisely for levels at least two.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parameterRow_redundant_iff (τ : ℝ) :
    IsRedundantRow Finset.univ parameterRowsNormals (parameterRowsBounds τ) 3 ↔ 2 ≤ τ := by
  rw [redundantRow_iff_supportValue_le (Finset.mem_univ _)]
  change innerSupportValue (polyhedron (Finset.univ.erase 3) parameterRowsNormals (parameterRowsBounds τ))
    (planePoint 1 1) ≤ (τ : EReal) ↔ _
  rw [parameterBase_supportValue, EReal.coe_le_coe_iff]

/--
The equality set for the parameter row, taken in its own feasible set.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
def parametricLevel (τ : ℝ) : Set Plane := supportFace (parametricPolyhedron τ) (planePoint 1 1) τ

private theorem mem_parametricLevel {τ : ℝ} {p : Plane} :
    p ∈ parametricLevel τ ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 2 * p 0 + p 1 ≤ 2 ∧ p 0 + p 1 = τ := by
  have hp : ⟪planePoint 1 1, p⟫ = p 0 + p 1 := by simp [inner_plane_coordinates, planePoint]
  rw [parametricLevel, mem_supportFace, mem_parametricPolyhedron, hp]
  exact ⟨fun ⟨⟨hx, hy, hb, _⟩, he⟩ => ⟨hx, hy, hb, he⟩,
    fun ⟨hx, hy, hb, he⟩ => ⟨⟨hx, hy, hb, he.le⟩, he⟩⟩

/--
The exact equality set is parameterized by the interval from zero to `min τ (2-τ)`.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parametricLevel_eq_image (τ : ℝ) :
    parametricLevel τ = (fun s : ℝ => planePoint s (τ - s)) '' Icc 0 (min τ (2 - τ)) := by
  ext p
  rw [mem_parametricLevel, mem_image]
  constructor
  · rintro ⟨hx, hy, hb, hlevel⟩
    refine ⟨p 0, ⟨hx, le_min (by linarith) (by linarith)⟩, ?_⟩
    have hpy : τ - p 0 = p 1 := by linarith
    exact (congrArg (planePoint (p 0)) hpy).trans (planePoint_from_coords p)
  · rintro ⟨s, ⟨hs, hmax⟩, rfl⟩
    have h₁ := hmax.trans (min_le_left τ (2 - τ))
    have h₂ := hmax.trans (min_le_right τ (2 - τ))
    have h : 0 ≤ s ∧ 0 ≤ τ - s ∧ 2 * s + (τ - s) ≤ 2 ∧ s + (τ - s) = τ :=
      ⟨hs, by linarith, by linarith, by ring⟩
    simpa [planePoint] using h

/--
For a negative parameter the entire feasible set is empty. Outside `[0,2]` the equality set is empty.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parametric_empty_cases (τ : ℝ) :
    (τ < 0 → parametricPolyhedron τ = ∅) ∧ (τ < 0 ∨ 2 < τ → parametricLevel τ = ∅) := by
  constructor
  · intro ht
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hx, hy, _, hb⟩ := mem_parametricPolyhedron.mp hp
    linarith
  · intro ht
    rw [parametricLevel_eq_image]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨s, ⟨hs, hb⟩, _⟩
    rcases ht with ht | ht
    · linarith [hb.trans (min_le_left τ (2 - τ))]
    · linarith [hb.trans (min_le_right τ (2 - τ))]

/--
At zero the equality set is the whole singleton feasible set. At two the equality set is `(0,2)`.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parametricLevel_endpoints :
    parametricLevel 0 = {planePoint 0 0} ∧ parametricLevel 2 = {planePoint 0 2} ∧
      parametricLevel 0 = parametricPolyhedron 0 := by
  have h0 : parametricLevel 0 = {planePoint 0 0} := by
    rw [parametricLevel_eq_image, show min (0 : ℝ) (2 - 0) = 0 by norm_num, Icc_self, image_singleton]
    simp
  have h2 : parametricLevel 2 = {planePoint 0 2} := by
    rw [parametricLevel_eq_image, show min (2 : ℝ) (2 - 2) = 0 by norm_num, Icc_self, image_singleton]
    simp
  refine ⟨h0, h2, ?_⟩
  rw [h0]
  refine subset_antisymm (singleton_subset_iff.mpr (mem_parametricPolyhedron.mpr (by norm_num [planePoint]))) ?_
  intro p hp
  obtain ⟨hx, hy, _, hb⟩ := mem_parametricPolyhedron.mp hp
  rw [mem_singleton_iff, ← planePoint_from_coords p, show p 0 = 0 by linarith, show p 1 = 0 by linarith]

private def diagonalParameter (τ : ℝ) : ℝ →ᵃ[ℝ] Plane :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (planePoint 1 (-1))).toAffineMap +
    AffineMap.const ℝ ℝ (planePoint 0 τ)

private theorem diagonalParameter_apply (τ s : ℝ) : diagonalParameter τ s = planePoint s (τ - s) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [diagonalParameter, planePoint]
  ring

/--
For parameters in `(0,2)`, the equality set is a segment with distinct specified endpoints.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parametricLevel_nondegenerate_segment {τ : ℝ} (ht : τ ∈ Ioo (0 : ℝ) 2) :
    let m := min τ (2 - τ)
    parametricLevel τ = segment ℝ (planePoint 0 τ) (planePoint m (τ - m)) ∧
      planePoint 0 τ ≠ planePoint m (τ - m) := by
  let m := min τ (2 - τ)
  have hm : 0 < m := lt_min ht.1 (sub_pos.mpr ht.2)
  refine ⟨?_, ?_⟩
  · rw [parametricLevel_eq_image, show (fun s : ℝ => planePoint s (τ - s)) = diagonalParameter τ by
      funext s; exact (diagonalParameter_apply τ s).symm]
    change diagonalParameter τ '' Icc 0 m = _
    rw [← segment_eq_Icc hm.le, image_segment, diagonalParameter_apply, diagonalParameter_apply, sub_zero]
  · intro he
    have hx := congrArg (fun p : Plane => p 0) he
    exact hm.ne (by simpa [planePoint] using hx)

/--
The parameter equality set is a proper exposed face exactly for the parameters in `(0,2]`.
Math Workspace anchor: h-aaa0375dcc9fb56e
-/
theorem parametricLevel_properExposed_iff (τ : ℝ) :
    IsProperExposedFace (parametricPolyhedron τ) (parametricLevel τ) ↔ 0 < τ ∧ τ ≤ 2 := by
  constructor
  · rintro ⟨hproper, a, b, hs, he⟩
    have hcontact : (parametricLevel τ).Nonempty := by
      rw [he]
      exact (isSupportingHyperplane_inner_iff.mp hs).2.2
    rw [parametricLevel_eq_image] at hcontact
    obtain ⟨_, s, ⟨hs0, hsmax⟩, _⟩ := hcontact
    have h0 := hs0.trans (hsmax.trans (min_le_left τ (2 - τ)))
    have h2 : τ ≤ 2 := by linarith [hsmax.trans (min_le_right τ (2 - τ))]
    refine ⟨lt_of_le_of_ne h0 ?_, h2⟩
    intro hzero
    subst τ
    exact hproper parametricLevel_endpoints.2.2
  · rintro ⟨h0, h2⟩
    have hside : parametricPolyhedron τ ⊆ innerHalfspace (planePoint 1 1) τ := by
      intro p hp
      change ⟪planePoint 1 1, p⟫ ≤ τ
      simpa [inner_plane_coordinates, planePoint] using (mem_parametricPolyhedron.mp hp).2.2.2
    have hcontact : (parametricLevel τ).Nonempty := by
      rw [parametricLevel_eq_image]
      exact ⟨planePoint 0 τ, 0, ⟨le_rfl, le_min h0.le (sub_nonneg.mpr h2)⟩, by simp⟩
    have hproper : parametricLevel τ ≠ parametricPolyhedron τ := by
      intro hwhole
      have hp : planePoint 0 0 ∈ parametricPolyhedron τ :=
        mem_parametricPolyhedron.mpr (by simpa [planePoint] using h0.le)
      have he := (mem_parametricLevel.mp (hwhole.symm ▸ hp)).2.2.2
      exact h0.ne (by simpa [planePoint] using he)
    exact (valid_level_properExposedFace (convex_polyhedron _ _ _) hside hcontact hproper).1

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
