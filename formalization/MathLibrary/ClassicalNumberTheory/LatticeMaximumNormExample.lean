import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open MeasureTheory Set
open scoped Matrix BigOperators

/-- Actual column-generator matrix in the example.
Math Workspace anchor: h-0b24182513cf7ba9 -/
def latticeExample23Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;0,3]

/-- Actual integer-span coordinates, viewed as real planar vectors.
Math Workspace anchor: h-0b24182513cf7ba9 -/
def latticeExample23Vector (m n : ℤ) : Fin 2 → ℝ :=
  ![2*(m:ℝ)+(n:ℝ),3*(n:ℝ)]

/-- All and only integer-coordinate lattice vectors from the source basis.
Math Workspace anchor: h-0b24182513cf7ba9 -/
def latticeExample23 : Set (Fin 2 → ℝ) :=
  {u | ∃ m n : ℤ, u=latticeExample23Vector m n}

/-- Actual maximum-coordinate norm, as in the textbook.
Math Workspace anchor: h-0b24182513cf7ba9 -/
def latticeExample23MaxNorm (u : Fin 2 → ℝ) : ℝ :=
  max |u 0| |u 1|

/-- The literal matrix acts as the displayed lattice coordinates. Its
determinant is six and hence the covolume (absolute determinant) is six.
Math Workspace anchor: h-0b24182513cf7ba9 -/
theorem lattice_example_23_covolume :
    (∀ m n : ℤ, latticeExample23Matrix.mulVec ![(m:ℝ),(n:ℝ)]=latticeExample23Vector m n) ∧
    latticeExample23Matrix.det=6 ∧ |latticeExample23Matrix.det|=6 := by
  refine ⟨?_,?_,?_⟩
  · intro m n
    funext i
    fin_cases i <;> norm_num [latticeExample23Matrix,latticeExample23Vector,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · norm_num [latticeExample23Matrix,Matrix.det_fin_two_of]
  · norm_num [latticeExample23Matrix,Matrix.det_fin_two_of]

/-- Every nonzero vector of the actual lattice has maximum-coordinate norm
at least two; the displayed integer vector (m,n)=(1,0) attains it.
Math Workspace anchor: h-0b24182513cf7ba9 -/
theorem lattice_example_23_minimum :
    (∀ u∈latticeExample23, u≠0 → 2≤latticeExample23MaxNorm u) ∧
    latticeExample23Vector 1 0∈latticeExample23 ∧
    latticeExample23Vector 1 0≠0 ∧ latticeExample23MaxNorm (latticeExample23Vector 1 0)=2 := by
  refine ⟨?_,⟨1,0,rfl⟩,?_,?_⟩
  · rintro u ⟨m,n,rfl⟩ hnz
    by_cases hn : n=0
    · subst n
      have hm : m≠0 := by
        intro h
        subst m
        apply hnz
        funext i
        fin_cases i <;> norm_num [latticeExample23Vector]
      have hmR : (m:ℝ)≤ -1 ∨ 1≤(m:ℝ) := by
        exact_mod_cast (show m≤-1 ∨ 1≤m by omega)
      unfold latticeExample23MaxNorm
      apply le_trans ?_ (le_max_left _ _)
      change 2≤|2*(m:ℝ)+(0:ℤ)|
      simp only [Int.cast_zero,add_zero]
      rcases hmR with h|h
      · linarith [neg_le_abs (2*(m:ℝ))]
      · linarith [le_abs_self (2*(m:ℝ))]
    · have hnR : (n:ℝ)≤ -1 ∨ 1≤(n:ℝ) := by
        exact_mod_cast (show n≤-1 ∨ 1≤n by omega)
      unfold latticeExample23MaxNorm
      apply le_trans ?_ (le_max_right _ _)
      change 2≤|3*(n:ℝ)|
      rcases hnR with h|h
      · linarith [neg_le_abs (3*(n:ℝ))]
      · linarith [le_abs_self (3*(n:ℝ))]
  · intro h
    have h' := congrFun h (0:Fin 2)
    norm_num [latticeExample23Vector] at h'
  · norm_num [latticeExample23MaxNorm,latticeExample23Vector]

/-- The literal closed square of critical area has half-side sqrt six.
The numerical volume bound is weaker than the exact minimum two, and an
actual nonzero lattice point belongs to this closed square.
Math Workspace anchor: h-0b24182513cf7ba9 -/
theorem lattice_example_23_closed_square :
    let R := Real.sqrt 6
    (volume (Icc (fun _ : Fin 2=> -R) (fun _=>R))).toReal=4*|latticeExample23Matrix.det| ∧
      2<R ∧
      ∃ u∈latticeExample23, u≠0 ∧ latticeExample23MaxNorm u≤R ∧
        u∈Icc (fun _ : Fin 2=> -R) (fun _=>R) := by
  dsimp only
  have hR : 0≤Real.sqrt 6 := Real.sqrt_nonneg _
  have hR2 : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  have hgt : 2<Real.sqrt 6 := by nlinarith
  refine ⟨?_,hgt,?_⟩
  · rw [Real.volume_Icc_pi_toReal (fun _=>by linarith : (fun _ : Fin 2=> -Real.sqrt 6)≤(fun _=>Real.sqrt 6)),
      Fin.prod_univ_two,lattice_example_23_covolume.2.2]
    nlinarith
  · obtain ⟨_,hmem,hne,hnorm⟩ := lattice_example_23_minimum
    refine ⟨latticeExample23Vector 1 0,hmem,hne,by rw [hnorm]; linarith,?_⟩
    constructor <;> intro i <;> fin_cases i <;> norm_num [latticeExample23Vector] <;> linarith

end MathLibrary.ClassicalNumberTheory
