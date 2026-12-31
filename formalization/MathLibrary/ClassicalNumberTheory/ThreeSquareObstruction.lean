import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory

private theorem square_residue_four (x : ℤ) : x^2 % 4 = x % 2 := by
  rw [pow_two,Int.mul_emod]
  have hr : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases hr with hr|hr|hr|hr <;> rw [hr] <;> omega

private theorem square_residue_eight (x : ℤ) :
    x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [pow_two,Int.mul_emod]
  have hr : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨
      x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr <;> rw [hr] <;> decide

/-- The three actual integer square residues cannot sum to seven modulo eight.
Math Workspace anchor: h-0f30ed8e732c659b -/
theorem three_square_mod_eight (x y z : ℤ) :
    (x^2+y^2+z^2)%8 ≠ 7 := by
  intro h
  have hsum : (x^2%8+y^2%8+z^2%8)%8=7 := by omega
  rcases square_residue_eight x with hx|hx|hx <;>
    rcases square_residue_eight y with hy|hy|hy <;>
    rcases square_residue_eight z with hz|hz|hz <;>
    rw [hx,hy,hz] at hsum <;> norm_num at hsum

/-- Divisibility of the sum of three integer squares by four forces each
coordinate even, exactly the descent premise in the source answer.
Math Workspace anchor: h-0f30ed8e732c659b -/
theorem three_squares_div_four_even (x y z : ℤ)
    (h : (x^2+y^2+z^2)%4=0) :
    x%2=0 ∧ y%2=0 ∧ z%2=0 := by
  have hsum : (x^2%4+y^2%4+z^2%4)%4=0 := by omega
  rw [square_residue_four,square_residue_four,square_residue_four] at hsum
  omega

/-- The entire necessary obstruction, by repeated integral division of all
three coordinates by two. This does not assert the converse theorem.
Math Workspace anchor: h-0f30ed8e732c659b -/
theorem three_square_obstruction (k m : ℕ) (x y z : ℤ) :
    x^2+y^2+z^2 ≠ (4:ℤ)^k*(8*(m:ℤ)+7) := by
  induction k generalizing x y z with
  | zero =>
      intro h
      simp only [pow_zero,one_mul] at h
      apply three_square_mod_eight x y z
      rw [h]
      omega
  | succ k ih =>
      intro h
      have hR : (4:ℤ)^(k+1)*(8*(m:ℤ)+7) =
          4*((4:ℤ)^k*(8*(m:ℤ)+7)) := by rw [pow_succ]; ring
      rw [hR] at h
      have hdiv : (x^2+y^2+z^2)%4=0 := by rw [h]; omega
      obtain ⟨hx,hy,hz⟩ := three_squares_div_four_even x y z hdiv
      have ex : x=2*(x/2) := by omega
      have ey : y=2*(y/2) := by omega
      have ez : z=2*(z/2) := by omega
      have sqx : x^2=4*(x/2)^2 := by
        calc
          x^2 = (2*(x/2))^2 := congrArg (fun t : ℤ => t^2) ex
          _ = _ := by ring
      have sqy : y^2=4*(y/2)^2 := by
        calc
          y^2 = (2*(y/2))^2 := congrArg (fun t : ℤ => t^2) ey
          _ = _ := by ring
      have sqz : z^2=4*(z/2)^2 := by
        calc
          z^2 = (2*(z/2))^2 := congrArg (fun t : ℤ => t^2) ez
          _ = _ := by ring
      apply ih (x/2) (y/2) (z/2)
      omega

end MathLibrary.ClassicalNumberTheory
