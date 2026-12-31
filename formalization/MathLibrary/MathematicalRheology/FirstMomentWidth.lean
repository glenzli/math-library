import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact Stieltjes width when mass and mean are given -/

namespace MathLibrary.MathematicalRheology

open Polynomial

/-- The first-moment Gauss and Lobatto rules give the exact rational width.

Math Workspace anchor: h-a5f72f9eafebb4e0
-/
theorem first_moment_stieltjes_width {a b c s : ℝ}
    (ha : 0 < a) (hac : a < c) (hcb : c < b) (hs : 0 < s) :
    let L := 1 / (s + c)
    let U := ((b - c) / (b - a)) / (s + a) + ((c - a) / (b - a)) / (s + b)
    U = (s + a + b - c) / ((s + a) * (s + b)) ∧
      U - L = (c - a) * (b - c) / ((s + a) * (s + b) * (s + c)) := by
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr (hac.trans hcb))
  have hsa : s + a ≠ 0 := ne_of_gt (add_pos hs ha)
  have hsb : s + b ≠ 0 := ne_of_gt (add_pos hs (ha.trans (hac.trans hcb)))
  have hsc : s + c ≠ 0 := ne_of_gt (add_pos hs (ha.trans hac))
  dsimp
  constructor
  · field_simp [hba, hsa, hsb]
    ring
  · field_simp [hba, hsa, hsb, hsc]
    ring

/-- The two integrands in (39.3) have a fixed sum of integrals. The moment
functional is linear on polynomials and its mass and mean are prescribed.

Math Workspace anchor: h-a5f72f9eafebb4e0
-/
theorem first_moment_width_numerator (moments : ℝ[X] →ₗ[ℝ] ℝ) (a b c : ℝ)
    (hMass : moments 1 = 1) (hMean : moments X = c) :
    moments ((X - C c) ^ 2) = moments (X ^ 2) - c ^ 2 ∧
    moments ((X - C a) * (C b - X)) = -moments (X ^ 2) + (a + b) * c - a * b ∧
    moments ((X - C c) ^ 2) + moments ((X - C a) * (C b - X)) = (c - a) * (b - c) := by
  have hGauss : (X - C c) ^ 2 = X ^ 2 - (2 * c) • X + c ^ 2 • (1 : ℝ[X]) := by
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, map_pow, map_ofNat, mul_one]
    ring
  have hLobatto : (X - C a) * (C b - X) = -(X ^ 2) + (a + b) • X - (a * b) • (1 : ℝ[X]) := by
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_add, map_mul, mul_one]
    ring
  have hG : moments ((X - C c) ^ 2) = moments (X ^ 2) - c ^ 2 := by
    simp only [hGauss, map_add, map_sub, map_smul, hMass, hMean, smul_eq_mul]
    ring
  have hL : moments ((X - C a) * (C b - X)) = -moments (X ^ 2) + (a + b) * c - a * b := by
    simp only [hLobatto, map_add, map_sub, map_neg, map_smul, hMass, hMean, smul_eq_mul, mul_one]
  refine ⟨hG, hL, ?_⟩
  rw [hG, hL]
  ring

end MathLibrary.MathematicalRheology
