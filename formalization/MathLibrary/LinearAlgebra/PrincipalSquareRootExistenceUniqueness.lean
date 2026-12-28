import MathLibrary.LinearAlgebra.DenmanBeaversConvergence
import MathLibrary.LinearAlgebra.RightHalfPlaneSylvester

namespace MathLibrary.LinearAlgebra

/-- A complex square matrix whose spectrum avoids the nonpositive real axis has a unique
square root whose spectrum lies in the open right half-plane.
Math Workspace anchor: h-31f477de73d19a23 -/
theorem principal_square_root_exists_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ)
    (hA : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0}) :
    ∃! S : Matrix ι ι ℂ, S ^ 2 = A ∧ ∀ z ∈ spectrum ℂ S, 0 < z.re := by
  have hAxis (z : ℂ) (hz : z ∈ spectrum ℂ A) (him : z.im = 0) : 0 < z.re := by
    by_contra! hre
    exact Set.disjoint_left.mp hA hz ⟨him, hre⟩
  obtain ⟨_, S, hSquare, hPositive, _, _⟩ :=
    denman_beavers_converges_principal_square_root A hAxis
  refine ⟨S, ⟨hSquare, hPositive⟩, ?_⟩
  rintro T ⟨hTSquare, hTPositive⟩
  have hSylvester : T * (T - S) + (T - S) * S = 0 := by
    calc
      _ = T ^ 2 - S ^ 2 := by noncomm_ring
      _ = 0 := by rw [hTSquare, hSquare, sub_self]
  exact sub_eq_zero.mp
    (sylvester_eq_zero_of_spectrum_re_pos T S (T - S) hTPositive hPositive hSylvester)

end MathLibrary.LinearAlgebra
