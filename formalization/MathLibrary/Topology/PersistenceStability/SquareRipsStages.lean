import MathLibrary.Topology.Rips.Filtration
import MathLibrary.Topology.PersistenceStability.SquareDistance
import MathLibrary.Topology.PersistenceStability.SquareCycleHomology
import Mathlib.Data.Fintype.Powerset

/-!
# The three relevant Rips stages of the square
-/

namespace MathLibrary.Topology.Persistence.Stability

open Finset

theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  have bound := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
  rwa [Real.sqrt_one] at bound

private theorem square_faces_without_diagonals (σ : Finset (Fin 4)) :
    (∀ i ∈ σ, ∀ j ∈ σ, ¬ squareOpposite i j) ↔
      σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {2, 3} ∨ σ ⊆ {0, 3} := by
  have all : ∀ σ : Finset (Fin 4),
      (∀ i ∈ σ, ∀ j ∈ σ, ¬ squareOpposite i j) ↔
        σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {2, 3} ∨ σ ⊆ {0, 3} := by decide
  exact all σ

private theorem opposite_ne {i j : Fin 4} (opposite : squareOpposite i j) : i ≠ j := by
  intro same
  subst j
  unfold squareOpposite at opposite
  omega

/-- Every face below the side length is at most a single vertex.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_rips_faces_before_side (c r : ℝ) (hc : 0 < c) (below : r < c)
    (σ : Finset (Fin 4)) (face : σ ∈ (Rips.rips (squareDist c) r).faces) :
    σ.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra different
  have entered := (Rips.mem_rips_faces.mp face).2 i hi j hj
  have sufficient : c ≤ squareDist c i j := by
    rw [squareDist, if_neg different]
    split
    · calc
        c = c * 1 := by simp
        _ ≤ c * Real.sqrt 2 := mul_le_mul_of_nonneg_left sqrt_two_gt_one.le hc.le
    · exact le_rfl
  exact below.not_ge (sufficient.trans entered)

/-- Between the side and the diagonal, the actual Rips complex is the four-edge cycle.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_rips_eq_cycle (c r : ℝ) (hc : 0 < c) (sides_entered : c ≤ r)
    (diagonals_later : r < c * Real.sqrt 2) :
    Rips.rips (squareDist c) r = squareCycle := by
  have faces (σ : Finset (Fin 4)) :
      σ ∈ (Rips.rips (squareDist c) r).faces ↔ σ ∈ squareCycle.faces := by
    rw [Rips.mem_rips_faces, mem_squareCycle_faces, ← square_faces_without_diagonals σ]
    apply and_congr_right
    intro _
    constructor
    · intro present i hi j hj opp
      have within := present i hi j hj
      rw [squareDist, if_neg (opposite_ne opp), if_pos opp] at within
      exact diagonals_later.not_ge within
    · intro no_diagonal i hi j hj
      by_cases same : i = j
      · rw [squareDist, if_pos same]
        exact hc.le.trans sides_entered
      · rw [squareDist, if_neg same, if_neg (no_diagonal i hi j hj)]
        exact sides_entered
  apply le_antisymm
  · intro σ hσ
    exact (faces σ).mp hσ
  · intro σ hσ
    exact (faces σ).mpr hσ

/-- At and after the diagonal threshold the Rips complex is the full simplex.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_rips_eq_full (c r : ℝ) (hc : 0 < c) (diagonal : c * Real.sqrt 2 ≤ r) :
    Rips.rips (squareDist c) r = ⊤ := by
  apply le_antisymm le_top _
  intro σ hσ
  have side : c ≤ c * Real.sqrt 2 := by
    simpa using mul_le_mul_of_nonneg_left sqrt_two_gt_one.le hc.le
  refine Rips.mem_rips_faces.mpr ⟨hσ, ?_⟩
  intro i _ j _
  by_cases same : i = j
  · rw [squareDist, if_pos same]
    exact hc.le.trans (side.trans diagonal)
  · rw [squareDist, if_neg same]
    split
    · exact diagonal
    · exact side.trans diagonal

end MathLibrary.Topology.Persistence.Stability
