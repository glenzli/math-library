import MathLibrary.ClassicalNumberTheory.PellStabilizerThirteen
import Mathlib.Data.Int.ModEq

namespace MathLibrary.ClassicalNumberTheory

/-- For every integer, the actual square residue modulo four is zero
on even integers and one on odd integers, including negative inputs.
Math Workspace anchor: h-93cddad0e544b1c6 -/
theorem pell_square_mod_four (n : ℤ) :
    n^2%4 = if n%2=0 then 0 else 1 := by
  let k : ℤ := n/2
  by_cases h : n%2=0
  · have hn : n=2*k := by dsimp [k]; omega
    have hs : n^2=4*k^2 := by rw [hn]; ring
    have hm : n^2 ≡ 0 [ZMOD 4] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-(k^2),by rw [hs]; ring⟩
    rw [if_pos h]
    simpa [Int.ModEq] using hm
  · have hn : n=2*k+1 := by dsimp [k]; omega
    have hs : n^2=4*(k^2+k)+1 := by rw [hn]; ring
    have hm : n^2 ≡ 1 [ZMOD 4] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-(k^2+k),by rw [hs]; ring⟩
    rw [if_neg h]
    simpa [Int.ModEq] using hm

/-- Equal square residues modulo four force equal actual parity.
Math Workspace anchor: h-93cddad0e544b1c6 -/
theorem pell_equal_square_residue_parity {x y : ℤ}
    (h : x^2 ≡ y^2 [ZMOD 4]) : x ≡ y [ZMOD 2] := by
  change x%2=y%2
  have he := h.eq
  rw [pell_square_mod_four x,pell_square_mod_four y] at he
  by_cases hx : x%2=0
  · by_cases hy : y%2=0
    · exact hx.trans hy.symm
    · simp [hx,hy] at he
  · by_cases hy : y%2=0
    · simp [hx,hy] at he
    · omega

/-- The genuine discriminant is congruent to the square of its middle
coefficient modulo four.
Math Workspace anchor: h-93cddad0e544b1c6 -/
theorem pell_discriminant_mod_four (A B C : ℤ) :
    B^2-4*A*C ≡ B^2 [ZMOD 4] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨A*C,by ring⟩

/-- The two signed generalized Pell equations give the actual congruence
t squared congruent to D times u squared modulo four.
Math Workspace anchor: h-93cddad0e544b1c6 -/
theorem pell_equation_mod_four {D t u : ℤ}
    (h : t^2-D*u^2=4 ∨ t^2-D*u^2= -4) :
    t^2 ≡ D*u^2 [ZMOD 4] := by
  apply Int.modEq_iff_dvd.mpr
  rcases h with h | h
  · exact ⟨-1,by linarith only [h]⟩
  · exact ⟨1,by linarith only [h]⟩

/-- The source conclusion: the parity constraint t congruent to uB
modulo two follows automatically from either signed equation.
No primitivity assumption is needed for this elementary necessary
consequence, so the statement also covers all primitive forms.
Math Workspace anchor: h-93cddad0e544b1c6 -/
theorem pell_automatic_parity (A B C t u : ℤ)
    (h : t^2-(B^2-4*A*C)*u^2=4 ∨ t^2-(B^2-4*A*C)*u^2= -4) :
    t ≡ u*B [ZMOD 2] := by
  apply pell_equal_square_residue_parity
  rw [mul_comm u B,mul_pow]
  exact (pell_equation_mod_four h).trans ((pell_discriminant_mod_four A B C).mul_right (u^2))

/-- Consequently both integer half-numerators are even, so the actual
integer parameter matrix has its exact intended half entries and true
unimodular determinant of the corresponding sign.
Math Workspace anchor: h-93cddad0e544b1c6 -/
theorem pell_automatic_integral_matrix (A B C t u : ℤ)
    (h : t^2-(B^2-4*A*C)*u^2=4 ∨ t^2-(B^2-4*A*C)*u^2= -4) :
    (t-u*B)%2=0 ∧ (t+u*B)%2=0 ∧
    2*(pellStabilizerMatrix A B C t u 0 0)=t-u*B ∧
    2*(pellStabilizerMatrix A B C t u 1 1)=t+u*B ∧
    ((pellStabilizerMatrix A B C t u).det=1 ∨
      (pellStabilizerMatrix A B C t u).det= -1) := by
  have he := (pell_automatic_parity A B C t u h).eq
  have hm : (t-u*B)%2=0 := by omega
  have hp : (t+u*B)%2=0 := by omega
  have hmd : 2*((t-u*B)/2)=t-u*B := by omega
  have hpd : 2*((t+u*B)/2)=t+u*B := by omega
  refine ⟨hm,hp,?_,?_,?_⟩
  · exact hmd
  · exact hpd
  · have hd := pell_stabilizer_det_formula A B C t u hm
    rcases h with h | h
    · rw [h] at hd
      left
      omega
    · rw [h] at hd
      right
      omega

#check pell_square_mod_four
#print axioms pell_square_mod_four
#check pell_equal_square_residue_parity
#print axioms pell_equal_square_residue_parity
#check pell_discriminant_mod_four
#print axioms pell_discriminant_mod_four
#check pell_equation_mod_four
#print axioms pell_equation_mod_four
#check pell_automatic_parity
#print axioms pell_automatic_parity
#check pell_automatic_integral_matrix
#print axioms pell_automatic_integral_matrix

end MathLibrary.ClassicalNumberTheory
