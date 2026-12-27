import MathLibrary.Topology.SimplicialCollapse.ElementaryCollapse
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A tetrahedral elementary collapse -/

namespace MathLibrary.Topology.SimplicialCollapse

open Finset Set
open scoped BigOperators

noncomputable section

private theorem linear_constant_on_affine_span {V : Type*} {s : Set (V → ℝ)}
    (f : (V → ℝ) →ₗ[ℝ] ℝ) {c : ℝ} (hf : ∀ x ∈ s, f x = c)
    {x : V → ℝ} (hx : x ∈ affineSpan ℝ s) : f x = c := by
  have h : affineSpan ℝ s ≤ AffineSubspace.comap f.toAffineMap (affineSpan ℝ {c}) :=
    affineSpan_le_of_subset_coe fun y hy => AffineSubspace.mem_comap.mpr
      (AffineSubspace.mem_affineSpan_singleton ℝ ℝ |>.mpr (hf y hy))
  exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mp
    (AffineSubspace.mem_comap.mp (h hx))

/-- Positivity on every vertex of a face puts a point in the interior relative to the affine
span of that face. -/
theorem mem_intrinsic_interior_face_simplex {V : Type*} [Fintype V]
    {s : Finset V} {x : V → ℝ} (hx : x ∈ face_simplex s) (hpos : ∀ w ∈ s, 0 < x w) :
    x ∈ intrinsicInterior ℝ (face_simplex s) := by
  let S := affineSpan ℝ (face_simplex s)
  let y : S := ⟨x, mem_affineSpan ℝ hx⟩
  let U : Set S := ⋂ w ∈ s, {z | 0 < z.val w}
  have hU : IsOpen U := isOpen_biInter_finset (fun w _ =>
    isOpen_lt continuous_const ((continuous_apply w).comp continuous_subtype_val))
  have hy : y ∈ U := by simpa [U, y] using hpos
  refine mem_intrinsicInterior.mpr ⟨y, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
  refine Filter.mem_of_superset (hU.mem_nhds hy) ?_
  intro z hz
  have hzpos : ∀ w ∈ s, 0 < z.val w := by simpa [U] using hz
  have houtside (w : V) (hw : w ∉ s) : z.val w = 0 :=
    linear_constant_on_affine_span (LinearMap.proj w) (fun a ha => ha.2 w hw) z.property
  have hsum : ∑ w, z.val w = 1 := by
    let total : (V → ℝ) →ₗ[ℝ] ℝ := ∑ w, LinearMap.proj w
    have htotal (a : V → ℝ) : total a = ∑ w, a w := by
      simp [total, LinearMap.sum_apply]
    exact (htotal z.val).symm.trans
      (linear_constant_on_affine_span total (fun a ha => (htotal a).trans ha.1.2) z.property)
  refine ⟨⟨fun w => ?_, hsum⟩, houtside⟩
  by_cases hw : w ∈ s
  · exact (hzpos w hw).le
  · exact (houtside w hw).ge

/-- The three vertices of the free face, in the order of the textbook coordinates. -/
def tetra_free_face : Finset (Fin 4) := {0, 1, 2}

theorem tetra_free_nonempty : tetra_free_face.Nonempty := by decide

/-- The specified triangle is a free face of the complex containing the full tetrahedron. -/
theorem tetrahedron_free_pair :
    FreePair (⊤ : PreAbstractSimplicialComplex (Fin 4)) Finset.univ tetra_free_face := by
  have huniv : (Finset.univ : Finset (Fin 4)) ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces :=
    Finset.univ_nonempty
  refine ⟨tetra_free_nonempty, by decide, by decide, ⟨huniv, ?_⟩, ?_⟩
  · intro s _ _
    exact Finset.subset_univ s
  · intro s hs _
    exact Finset.Subset.antisymm (Finset.subset_univ s)
      (hs.le_of_ge huniv (Finset.subset_univ s))

/-- The two tetrahedral trajectories and the face containing the endpoint.

Math Workspace anchor: h-c6cbc3e10044c2a0 自由三角面上的四面体轨迹。 -/
theorem tetrahedron_trajectory :
    let x : Fin 4 → ℝ := ![1 / 10, 3 / 10, 2 / 10, 4 / 10]
    let y : Fin 4 → ℝ := ![1 / 5, 1 / 5, 0, 3 / 5]
    x ∈ face_simplex Finset.univ ∧ y ∈ face_simplex ({0, 1, 3} : Finset (Fin 4)) ∧
      trajectory tetra_free_nonempty 3 (1 / 2) x = ![1 / 20, 1 / 4, 3 / 20, 11 / 20] ∧
      trajectory tetra_free_nonempty 3 1 x = ![0, 1 / 5, 1 / 10, 7 / 10] ∧
      trajectory tetra_free_nonempty 3 1 x ∈
        intrinsicInterior ℝ (face_simplex ({1, 2, 3} : Finset (Fin 4))) ∧
      ∀ t : unitInterval, trajectory tetra_free_nonempty 3 (t : ℝ) y = y := by
  dsimp only
  let x : Fin 4 → ℝ := ![1 / 10, 3 / 10, 2 / 10, 4 / 10]
  let y : Fin 4 → ℝ := ![1 / 5, 1 / 5, 0, 3 / 5]
  change x ∈ face_simplex Finset.univ ∧ y ∈ face_simplex ({0, 1, 3} : Finset (Fin 4)) ∧ _
  have hmin : face_min tetra_free_nonempty x = 1 / 10 := by
    apply le_antisymm
    · have h := Finset.inf'_le x (show (0 : Fin 4) ∈ tetra_free_face by decide)
      exact h
    · apply Finset.le_inf'
      intro w hw
      simp only [tetra_free_face, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> norm_num [x, Matrix.cons_val_two, Matrix.cons_val_three]
  have hv : (3 : Fin 4) ∉ tetra_free_face := by decide
  have hcoords (t : ℝ) : trajectory tetra_free_nonempty 3 t x =
      ![1 / 10 - t / 10, 3 / 10 - t / 10, 2 / 10 - t / 10, 4 / 10 + 3 * t / 10] := by
    funext w
    fin_cases w
    · rw [trajectory_apply_free tetra_free_nonempty hv (by decide), hmin]
      simp [x]
      ring
    · rw [trajectory_apply_free tetra_free_nonempty hv (by decide), hmin]
      simp [x]
      ring
    · rw [trajectory_apply_free tetra_free_nonempty hv (by decide), hmin]
      simp [x]
      ring
    · change trajectory tetra_free_nonempty 3 t x 3 = _
      rw [trajectory_apply_apex tetra_free_nonempty hv, hmin]
      have hcard : tetra_free_face.card = 3 := by decide
      rw [hcard]
      simp [x]
      ring
  have hx : x ∈ face_simplex Finset.univ := by
    refine ⟨⟨?_, ?_⟩, fun w hw => (hw (Finset.mem_univ w)).elim⟩
    · intro w
      fin_cases w <;> norm_num [x, Matrix.cons_val_two, Matrix.cons_val_three]
    · norm_num [x, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  have hy : y ∈ face_simplex ({0, 1, 3} : Finset (Fin 4)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro w
      fin_cases w <;> norm_num [y]
    · norm_num [y, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
    · intro w hw
      fin_cases w <;> simp_all [y]
  have hmid : trajectory tetra_free_nonempty 3 (1 / 2) x = ![1 / 20, 1 / 4, 3 / 20, 11 / 20] := by
    rw [hcoords]
    funext w
    fin_cases w <;> norm_num
  have hend : trajectory tetra_free_nonempty 3 1 x = ![0, 1 / 5, 1 / 10, 7 / 10] := by
    rw [hcoords]
    funext w
    fin_cases w <;> norm_num
  refine ⟨hx, hy, hmid, hend, ?_, ?_⟩
  · rw [hend]
    apply mem_intrinsic_interior_face_simplex
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro w
        fin_cases w <;> norm_num
      · norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
      · intro w hw
        fin_cases w <;> simp_all
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three]
  · intro t
    apply trajectory_of_face_min_eq_zero
    exact (face_min_eq_zero_iff tetra_free_nonempty hy.1.1).mpr ⟨2, by decide, by simp [y]⟩

end

end MathLibrary.Topology.SimplicialCollapse
