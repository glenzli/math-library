import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Submodule
open scoped Matrix

noncomputable section

/-- Homogeneous representatives of the first triangle and its center. -/
def rationalDesarguesFirst : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]

def rationalDesarguesCenter : Fin 3 → ℚ := ![0, 0, 1]

def rationalDesarguesParameters : Fin 3 → ℚ := ![1, 2, 4]

/-- Representatives after the three specified additions of the center. -/
def rationalDesarguesSecond (i : Fin 3) : Fin 3 → ℚ :=
  rationalDesarguesFirst i + rationalDesarguesParameters i • rationalDesarguesCenter

theorem rational_desargues_second_coordinates :
    rationalDesarguesSecond = ![![1, 0, 1], ![0, 1, 2], ![1, 1, 5]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalDesarguesSecond, rationalDesarguesFirst, rationalDesarguesParameters,
      rationalDesarguesCenter, Matrix.cons_val_two, smul_eq_mul]

/-- The edge-pair indexing lists `12`, `13`, and `23` in that order. -/
def rationalDesarguesEdge : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The coefficients of the common side representatives, in the prescribed scale. -/
def rationalDesarguesSideIntersection (i : Fin 3) : Fin 3 → ℚ :=
  let p := rationalDesarguesEdge i
  rationalDesarguesParameters p.2 • rationalDesarguesFirst p.1 -
    rationalDesarguesParameters p.1 • rationalDesarguesFirst p.2

theorem rational_desargues_intersection_coordinates :
    rationalDesarguesSideIntersection = ![![2, -1, 0], ![3, -1, -1], ![-2, 2, -2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalDesarguesSideIntersection, rationalDesarguesEdge,
      rationalDesarguesFirst, rationalDesarguesParameters, Matrix.cons_val_two, smul_eq_mul]

private def exampleSide (vertices : Fin 3 → Fin 3 → ℚ) (i : Fin 3) : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ {vertices (rationalDesarguesEdge i).1, vertices (rationalDesarguesEdge i).2}

/-- The displayed vector is nonzero and spans the full intersection of the two corresponding sides. -/
theorem rational_desargues_side_intersection (i : Fin 3) :
    rationalDesarguesSideIntersection i ≠ 0 ∧
      exampleSide rationalDesarguesFirst i ⊓ exampleSide rationalDesarguesSecond i =
        Submodule.span ℚ ({rationalDesarguesSideIntersection i} : Set (Fin 3 → ℚ)) := by
  constructor
  · intro h
    have h := congrFun h 0
    rw [rational_desargues_intersection_coordinates] at h
    fin_cases i <;> norm_num [Matrix.cons_val_two] at h
  · apply le_antisymm
    · intro u hu
      have ha := Submodule.mem_span_pair.mp hu.1
      have hb := Submodule.mem_span_pair.mp hu.2
      obtain ⟨a, b, ha⟩ := ha
      obtain ⟨c, d, hb⟩ := hb
      have ax := congrFun ha 0
      have ay := congrFun ha 1
      have az := congrFun ha 2
      have bx := congrFun hb 0
      have by₁ := congrFun hb 1
      have bz := congrFun hb 2
      rw [Submodule.mem_span_singleton, rational_desargues_intersection_coordinates]
      fin_cases i
      · use -u 1
        funext j
        norm_num [rationalDesarguesEdge, rationalDesarguesFirst, rational_desargues_second_coordinates,
          Matrix.cons_val_two, smul_eq_mul] at ax ay az bx by₁ bz
        fin_cases j <;> norm_num [Matrix.cons_val_two, smul_eq_mul]
        all_goals first | linarith | (change _ = u 2; linarith)
      · use -u 1
        funext j
        norm_num [rationalDesarguesEdge, rationalDesarguesFirst, rational_desargues_second_coordinates,
          Matrix.cons_val_two, smul_eq_mul] at ax ay az bx by₁ bz
        fin_cases j <;> norm_num [Matrix.cons_val_two, smul_eq_mul]
        all_goals first | linarith | (change _ = u 2; linarith)
      · use -u 0 / 2
        funext j
        norm_num [rationalDesarguesEdge, rationalDesarguesFirst, rational_desargues_second_coordinates,
          Matrix.cons_val_two, smul_eq_mul] at ax ay az bx by₁ bz
        fin_cases j <;> norm_num [Matrix.cons_val_two, smul_eq_mul]
        all_goals first | linarith | (change _ = u 2; linarith)
    · apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      constructor
      · apply Submodule.mem_span_pair.mpr
        exact ⟨rationalDesarguesParameters (rationalDesarguesEdge i).2,
          -rationalDesarguesParameters (rationalDesarguesEdge i).1, by
            simp [rationalDesarguesSideIntersection, sub_eq_add_neg, neg_smul]⟩
      · apply Submodule.mem_span_pair.mpr
        exact ⟨rationalDesarguesParameters (rationalDesarguesEdge i).2,
          -rationalDesarguesParameters (rationalDesarguesEdge i).1, by
            unfold rationalDesarguesSideIntersection rationalDesarguesSecond
            module⟩

def rationalDesarguesAxis (v : Fin 3 → ℚ) : ℚ := v 0 + 2 * v 1 + v 2

def rationalDesarguesMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; 1, 2, 2]

/-- The displayed matrix is `I + o λ` with `λ = (1,2,1)`. -/
theorem rational_desargues_matrix_rank_one :
    rationalDesarguesMatrix = 1 + Matrix.vecMulVec rationalDesarguesCenter ![1, 2, 1] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalDesarguesMatrix, rationalDesarguesCenter, Matrix.vecMulVec_apply,
      Matrix.one_apply, Matrix.cons_val_two, Fin.ext_iff]

theorem rational_desargues_matrix_det : rationalDesarguesMatrix.det = 2 := by
  norm_num [rationalDesarguesMatrix, Matrix.det_fin_three, Matrix.cons_val_two]

/-- The matrix defines a linear equivalence on homogeneous representatives. -/
def rationalDesarguesLinearEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  (Matrix.toLin' rationalDesarguesMatrix).equivOfDetNeZero (by
    rw [LinearMap.det_toLin', rational_desargues_matrix_det]
    norm_num)

theorem rational_desargues_maps_vertices (i : Fin 3) :
    rationalDesarguesMatrix.mulVec (rationalDesarguesFirst i) = rationalDesarguesSecond i := by
  rw [rational_desargues_second_coordinates]
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalDesarguesMatrix, rationalDesarguesFirst, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.cons_val_two]

theorem rational_desargues_axis_contains_intersections (i : Fin 3) :
    rationalDesarguesAxis (rationalDesarguesSideIntersection i) = 0 := by
  rw [rational_desargues_intersection_coordinates]
  fin_cases i <;> norm_num [rationalDesarguesAxis, Matrix.cons_val_two]

/-- The equation of the axis cuts out exactly the span of the first two intersection vectors. -/
theorem rational_desargues_axis_span (v : Fin 3 → ℚ) :
    rationalDesarguesAxis v = 0 ↔
      v ∈ Submodule.span ℚ ({rationalDesarguesSideIntersection 0,
        rationalDesarguesSideIntersection 1} : Set (Fin 3 → ℚ)) := by
  rw [Submodule.mem_span_pair, rational_desargues_intersection_coordinates]
  constructor
  · intro h
    unfold rationalDesarguesAxis at h
    refine ⟨-v 1 + v 2, -v 2, ?_⟩
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val_two, smul_eq_mul]
    all_goals first | linarith | (change _ = v 2; linarith)
  · rintro ⟨c, d, rfl⟩
    simp [rationalDesarguesAxis, Matrix.cons_val_two, smul_eq_mul]
    ring

/-- The collineation fixes every representative on the axis. -/
theorem rational_desargues_axis_fixed (v : Fin 3 → ℚ) (h : rationalDesarguesAxis v = 0) :
    rationalDesarguesMatrix.mulVec v = v := by
  funext j
  fin_cases j <;> norm_num [rationalDesarguesMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val_two]
  unfold rationalDesarguesAxis at h
  change _ = v 2
  linarith

/-- The center is outside the axis and its representative is sent to twice itself. -/
theorem rational_desargues_center_fixed_projectively :
    rationalDesarguesAxis rationalDesarguesCenter = 1 ∧
      rationalDesarguesMatrix.mulVec rationalDesarguesCenter = (2 : ℚ) • rationalDesarguesCenter := by
  constructor
  · norm_num [rationalDesarguesAxis, rationalDesarguesCenter, Matrix.cons_val_two]
  · funext j
    fin_cases j <;> norm_num [rationalDesarguesMatrix, rationalDesarguesCenter, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two, smul_eq_mul]

end
end MathLibrary.Geometry
