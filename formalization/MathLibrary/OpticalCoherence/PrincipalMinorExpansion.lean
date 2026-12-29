import MathLibrary.OpticalCoherence.PSDTraceDeterminant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum

open Matrix Finset
open scoped Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
def principalMinor (K:Matrix ι ι ℂ) (A:Finset ι) : ℂ :=
  letI : Fintype {i:ι // i∈A} := Subtype.fintype _
  (Matrix.toSquareBlockProp K (fun i=>i∈A)).det

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
def principalDetPolynomial (K:Matrix ι ι ℂ) (t:ι→ℂ) : ℂ :=
  (1+K*Matrix.diagonal t).det

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
def principalRowWeighted (K:Matrix ι ι ℂ) (t:ι→ℂ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j=>t i*K j i)

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
def principalSelectedRows (K:Matrix ι ι ℂ) (t:ι→ℂ) (A:Finset ι) : Matrix ι ι ℂ :=
  A.piecewise (principalRowWeighted K t) (1:Matrix ι ι ℂ)

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_row_weighted_transpose (K:Matrix ι ι ℂ) (t:ι→ℂ) :
    principalRowWeighted K t=(K*Matrix.diagonal t)ᵀ := by
  ext i j
  simp [principalRowWeighted,Matrix.mul_diagonal,mul_comm]

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_selected_det (K:Matrix ι ι ℂ) (t:ι→ℂ) (A:Finset ι) :
    (principalSelectedRows K t A).det=principalMinor K A*(∏ i∈A,t i) := by
  letI : Fintype {i:ι // i∈A} := Subtype.fintype _
  let M:=principalSelectedRows K t A
  have hz:∀ i, i∉A→∀ j,j∈A→M i j=0 := by
    intro i hi j hj
    have hij:i≠j:=by intro hh;subst j;exact hi hj
    simp [M,principalSelectedRows,hi,hij]
  have hd:=Matrix.twoBlockTriangular_det M (fun i=>i∈A) hz
  have hA:Matrix.toSquareBlockProp M (fun i=>i∈A)=
      Matrix.of (fun (i j:{k:ι // k∈A})=>t i*K j i) := by
    ext i j
    change M i j=t i*K j i
    simp [M,principalSelectedRows,principalRowWeighted,i.2]
  have hAc:Matrix.toSquareBlockProp M (fun i=>i∉A)=1 := by
    ext i j
    change M i j=(1:Matrix {k // k∉A} {k // k∉A} ℂ) i j
    simp only [M,principalSelectedRows,Finset.piecewise,i.2,if_false,Matrix.one_apply]
    by_cases hij:i=j
    · subst j;simp
    · have hi':(i:ι)≠j:=fun h=>hij (Subtype.ext h)
      simp [hi',hij]
  rw [hA,hAc,Matrix.det_one,mul_one] at hd
  have hsub: Matrix.of (fun (i j:{k:ι // k∈A})=>t i*K j i) =
      Matrix.of (fun (i j:{k:ι // k∈A})=>t i*((Matrix.toSquareBlockProp K (fun k=>k∈A))ᵀ) i j) := rfl
  rw [hsub,Matrix.det_mul_column,Matrix.det_transpose] at hd
  change M.det=(∏ i:{k:ι // k∈A},t i)*principalMinor K A at hd
  rw [←Finset.prod_subtype A (fun _=>Iff.rfl) t] at hd
  rw [mul_comm] at hd
  exact hd

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_det_expand (K:Matrix ι ι ℂ) (t:ι→ℂ) :
    principalDetPolynomial K t=∑ A:Finset ι, principalMinor K A*(∏ i∈A,t i) := by
  have hAdd: (Matrix.detRowAlternating (n:=ι) (R:=ℂ)).toMultilinearMap
      (principalRowWeighted K t+(1:Matrix ι ι ℂ)) =
      ∑ A:Finset ι,(Matrix.detRowAlternating (n:=ι) (R:=ℂ)).toMultilinearMap
        (A.piecewise (principalRowWeighted K t) (1:Matrix ι ι ℂ)) :=
    MultilinearMap.map_add_univ _ _ _
  change (principalRowWeighted K t+1).det=∑ A:Finset ι,(principalSelectedRows K t A).det at hAdd
  calc
    _=(principalRowWeighted K t+1).det := by
      unfold principalDetPolynomial
      rw [←Matrix.det_transpose (1+K*Matrix.diagonal t),Matrix.transpose_add,Matrix.transpose_one,
        ←principal_row_weighted_transpose,add_comm]
    _=∑ A:Finset ι,(principalSelectedRows K t A).det:=hAdd
    _=_:=Finset.sum_congr rfl fun A _=>principal_selected_det K t A

end MathLibrary.OpticalCoherence
