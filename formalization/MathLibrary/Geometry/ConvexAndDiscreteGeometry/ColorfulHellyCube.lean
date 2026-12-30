import MathLibrary.Geometry.ConvexAndDiscreteGeometry.Polyhedra
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingFaces
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

/--
The unit cube in real Euclidean space.
Math Workspace anchor: h-a5b741b56c446e95
-/
def colorfulHellyUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/--
The two faces for color i fix its coordinate to zero or one.
Math Workspace anchor: h-a5b741b56c446e95
-/
def cubeOppositeFace {d : ℕ} (i : Fin d) (side : Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  colorfulHellyUnitCube d ∩ {x | x i = (side.toNat : ℝ)}

/--
The cube vertex selected by one side for each coordinate.
Math Workspace anchor: h-a5b741b56c446e95
-/
def cubeRainbowVertex {d : ℕ} (s : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => ((s i).toNat : ℝ)

private theorem bool_mem_unit_interval (b : Bool) : (b.toNat : ℝ) ∈ Icc (0 : ℝ) 1 := by
  cases b <;> norm_num

private theorem real_inner_single_left {d : ℕ} (i : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪EuclideanSpace.single i c, x⟫ = c * x i :=
  EuclideanSpace.inner_single_left (𝕜 := ℝ) i c x

private theorem colorfulHellyUnitCube_compact (d : ℕ) : IsCompact (colorfulHellyUnitCube d) := by
  let h := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hp : IsCompact (Set.pi univ fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have heq : colorfulHellyUnitCube d = h ⁻¹' Set.pi univ (fun _ => Icc (0 : ℝ) 1) := by
    ext x
    change (∀ i, x i ∈ Icc (0 : ℝ) 1) ↔ ∀ i ∈ (univ : Set (Fin d)), x i ∈ Icc (0 : ℝ) 1
    simp
  rw [heq]
  exact h.isCompact_preimage.mpr hp

/--
A coordinate face is a polyhedron with two rows per coordinate, using equal
lower and upper levels at the fixed coordinate.
Math Workspace anchor: h-a5b741b56c446e95
-/
theorem cubeOppositeFace_polyhedron {d : ℕ} (i : Fin d) (side : Bool) :
    ∃ (a : Fin d × Bool → EuclideanSpace ℝ (Fin d)) (b : Fin d × Bool → ℝ),
      cubeOppositeFace i side = polyhedron Finset.univ a b := by
  let lo (j : Fin d) : ℝ := if j = i then (side.toNat : ℝ) else 0
  let hi (j : Fin d) : ℝ := if j = i then (side.toNat : ℝ) else 1
  let a (row : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single row.1 (if row.2 then (1 : ℝ) else -1)
  let b (row : Fin d × Bool) : ℝ := if row.2 then hi row.1 else -(lo row.1)
  have hlo (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
      ⟪a (j, false), x⟫ ≤ b (j, false) ↔ lo j ≤ x j := by
    change ⟪EuclideanSpace.single j (-1 : ℝ), x⟫ ≤ -(lo j) ↔ lo j ≤ x j
    simp [real_inner_single_left]
  have hhi (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
      ⟪a (j, true), x⟫ ≤ b (j, true) ↔ x j ≤ hi j := by
    change ⟪EuclideanSpace.single j (1 : ℝ), x⟫ ≤ hi j ↔ x j ≤ hi j
    simp [real_inner_single_left]
  refine ⟨a, b, ?_⟩
  ext x
  rw [mem_polyhedron]
  simp only [Finset.mem_univ, true_implies]
  change ((∀ j, x j ∈ Icc (0 : ℝ) 1) ∧ x i = (side.toNat : ℝ)) ↔
    ∀ row, ⟪a row, x⟫ ≤ b row
  constructor
  · rintro ⟨hc, hside⟩ ⟨j, bit⟩
    cases bit
    · apply (hlo x j).mpr
      by_cases hj : j = i
      · subst j
        simpa [lo] using hside.ge
      · simpa [lo, hj] using (hc j).1
    · apply (hhi x j).mpr
      by_cases hj : j = i
      · subst j
        simpa [hi] using hside.le
      · simpa [hi, hj] using (hc j).2
  · intro h
    have hside : x i = (side.toNat : ℝ) := le_antisymm
      (by simpa [hi] using (hhi x i).mp (h (i, true)))
      (by simpa [lo] using (hlo x i).mp (h (i, false)))
    refine ⟨fun j => ?_, hside⟩
    by_cases hj : j = i
    · subst j
      rw [hside]
      exact bool_mem_unit_interval side
    · exact ⟨by simpa [lo, hj] using (hlo x j).mp (h (j, false)),
        by simpa [hi, hj] using (hhi x j).mp (h (j, true))⟩

/--
Each slice is the exposed face of the cube for the appropriate signed
coordinate normal.
Math Workspace anchor: h-a5b741b56c446e95
-/
theorem cubeOppositeFace_exposed {d : ℕ} (i : Fin d) (side : Bool) :
    IsExposed ℝ (colorfulHellyUnitCube d) (cubeOppositeFace i side) := by
  let a := EuclideanSpace.single i (if side then (1 : ℝ) else -1)
  have heq : cubeOppositeFace i side =
      supportFace (colorfulHellyUnitCube d) a (side.toNat : ℝ) := by
    ext x
    rw [mem_supportFace]
    change (x ∈ colorfulHellyUnitCube d ∧ x i = (side.toNat : ℝ)) ↔
      (x ∈ colorfulHellyUnitCube d ∧ ⟪a, x⟫ = (side.toNat : ℝ))
    cases side <;> simp [a, real_inner_single_left]
  rw [heq]
  apply supportFace_isExposed
  intro x hx
  change ⟪a, x⟫ ≤ (side.toNat : ℝ)
  cases side
  · simpa [a, real_inner_single_left] using (hx i).1
  · simpa [a, real_inner_single_left] using (hx i).2

/--
Both faces in every color are nonempty, compact, and convex.
Math Workspace anchor: h-a5b741b56c446e95
-/
theorem cubeOppositeFace_properties {d : ℕ} (i : Fin d) (side : Bool) :
    (cubeOppositeFace i side).Nonempty ∧ IsCompact (cubeOppositeFace i side) ∧
      Convex ℝ (cubeOppositeFace i side) := by
  obtain ⟨a, b, heq⟩ := cubeOppositeFace_polyhedron i side
  have hclosed : IsClosed (cubeOppositeFace i side) := by
    rw [heq]
    exact isClosed_polyhedron _ _ _
  refine ⟨⟨cubeRainbowVertex (fun _ => side), ⟨fun _ => bool_mem_unit_interval side, rfl⟩⟩,
    (colorfulHellyUnitCube_compact d).of_isClosed_subset hclosed inter_subset_left, ?_⟩
  rw [heq]
  exact convex_polyhedron _ _ _

/--
Every rainbow intersection is exactly the singleton corner with the chosen
coordinate values.
Math Workspace anchor: h-a5b741b56c446e95
-/
theorem cubeRainbow_intersection_eq_singleton {d : ℕ} (s : Fin d → Bool) :
    (⋂ i, cubeOppositeFace i (s i)) = {cubeRainbowVertex s} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    apply PiLp.ext
    intro i
    exact (mem_iInter.mp hx i).2
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mem_iInter.mpr fun i => ⟨fun j => bool_mem_unit_interval (s j), rfl⟩

/--
The two opposite faces of any single color have empty intersection.
Math Workspace anchor: h-a5b741b56c446e95
-/
theorem cubeOppositeFace_color_empty {d : ℕ} (i : Fin d) :
    (⋂ b : Bool, cubeOppositeFace i b) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hzero : x i = (false.toNat : ℝ) := (mem_iInter.mp hx false).2
  have hone : x i = (true.toNat : ℝ) := (mem_iInter.mp hx true).2
  norm_num at hzero hone
  linarith

/--
With only d colors, nonempty compact convex members can have every rainbow
intersection nonempty and every whole-color intersection empty.
Math Workspace anchor: h-a5b741b56c446e95
-/
theorem colorful_helly_d_sharp (d : ℕ) :
    ∃ F : Fin d → Bool → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i b, (F i b).Nonempty ∧ IsCompact (F i b) ∧ Convex ℝ (F i b)) ∧
      (∀ s : Fin d → Bool, (⋂ i, F i (s i)).Nonempty) ∧
      (∀ i, (⋂ b : Bool, F i b) = ∅) := by
  refine ⟨cubeOppositeFace, cubeOppositeFace_properties, ?_, cubeOppositeFace_color_empty⟩
  intro s
  rw [cubeRainbow_intersection_eq_singleton]
  exact singleton_nonempty _

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
