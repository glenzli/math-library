import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open MeasureTheory Set
open scoped Matrix BigOperators

/-- The actual column matrix whose generators are (3,1) and (1,2).
Math Workspace anchor: h-cdf11f643b79131c -/
def criticalRectangleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3,1;1,2]

/-- The actual full integer-span lattice through the displayed matrix.
Math Workspace anchor: h-cdf11f643b79131c -/
def criticalRectangleLattice : Set (Fin 2 → ℝ) :=
  {u | ∃ m n : ℤ, u=criticalRectangleMatrix.mulVec ![(m:ℝ),(n:ℝ)]}

/-- The literal closed rectangle from the exercise.
Math Workspace anchor: h-cdf11f643b79131c -/
def criticalClosedRectangle : Set (Fin 2 → ℝ) :=
  Icc ![(-5/2:ℝ),-2] ![(5/2:ℝ),2]

/-- The literal open rectangle with both inequalities strict.
Math Workspace anchor: h-cdf11f643b79131c -/
def criticalOpenRectangle : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ (fun i => Ioo (![(-5/2:ℝ),-2] i) (![(5/2:ℝ),2] i))

/-- The actual determinant and absolute determinant five, and both actual
Lebesgue areas equal twenty, precisely the critical fourfold covolume.
Math Workspace anchor: h-cdf11f643b79131c -/
theorem critical_rectangle_areas :
    criticalRectangleMatrix.det=5 ∧ |criticalRectangleMatrix.det|=5 ∧
      (volume criticalClosedRectangle).toReal=4*|criticalRectangleMatrix.det| ∧
      (volume criticalOpenRectangle).toReal=4*|criticalRectangleMatrix.det| ∧
      (volume criticalClosedRectangle).toReal=20 ∧ (volume criticalOpenRectangle).toReal=20 := by
  have hd : criticalRectangleMatrix.det=5 := by
    norm_num [criticalRectangleMatrix,Matrix.det_fin_two_of]
  have ha : |criticalRectangleMatrix.det|=5 := by rw [hd]; norm_num
  have hle : (![( -5/2:ℝ),-2] : Fin 2→ℝ) ≤ ![(5/2:ℝ),2] := by
    intro i
    fin_cases i <;> norm_num
  have hc : (volume criticalClosedRectangle).toReal=20 := by
    rw [criticalClosedRectangle,Real.volume_Icc_pi_toReal hle,Fin.prod_univ_two]
    norm_num
  have ho : (volume criticalOpenRectangle).toReal=20 := by
    rw [criticalOpenRectangle,Real.volume_pi_Ioo_toReal hle,Fin.prod_univ_two]
    norm_num
  exact ⟨hd,ha,by rw [hc,ha]; norm_num,by rw [ho,ha]; norm_num,hc,ho⟩

/-- The actual difference of the basis generators is the nonzero point
(2,-1), satisfying both closed and strict open rectangle inequalities.
Math Workspace anchor: h-cdf11f643b79131c -/
theorem critical_rectangle_explicit_point :
    let u : Fin 2→ℝ := ![2,-1]
    criticalRectangleMatrix.mulVec ![(1:ℝ),-1]=u ∧
      u∈criticalRectangleLattice ∧ u≠0 ∧
      |u 0|=2 ∧ |u 1|=1 ∧
      u∈criticalClosedRectangle ∧ u∈criticalOpenRectangle := by
  dsimp only
  have huv : criticalRectangleMatrix.mulVec ![(1:ℝ),-1]=(![2,-1] : Fin 2→ℝ) := by
    funext i
    fin_cases i <;> norm_num [criticalRectangleMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  refine ⟨huv,⟨1,-1,by simpa using huv.symm⟩,?_,by norm_num,by norm_num,?_,?_⟩
  · intro h
    have hp := congrFun h (0:Fin 2)
    norm_num at hp
  · constructor <;> intro i <;> fin_cases i <;> norm_num [criticalClosedRectangle]
  · intro i _
    fin_cases i <;> norm_num [criticalOpenRectangle]

end MathLibrary.ClassicalNumberTheory
