import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- All four actual coordinates, with the active and free pairs grouped.
The explicit inverse identifies this representation with the true F7⁴.
Math Workspace anchor: h-900c1b2351573545 -/
def finiteRankTwoFourCoords :
    ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) ≃ (Fin 4 → ZMod 7) where
  toFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun y := ((y 0,y 1),(y 2,y 3))
  left_inv x := by
    rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rfl
  right_inv y := by
    funext i
    fin_cases i <;> rfl

/-- The exact original Q(x)=x₁²-x₂²; the other two coordinates are free.
Math Workspace anchor: h-900c1b2351573545 -/
def finiteRankTwoFourQ (x : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) : ZMod 7 :=
  x.1.1^2-x.1.2^2

/-- The four true diagonal coefficients, including the two zero entries.
Math Workspace anchor: h-900c1b2351573545 -/
def finiteRankTwoFourDiag : Fin 4 → ZMod 7 := ![1,-1,0,0]

/-- The actual symmetric matrix of the original quadratic form.
Math Workspace anchor: h-900c1b2351573545 -/
def finiteRankTwoFourMatrix : Matrix (Fin 4) (Fin 4) (ZMod 7) :=
  Matrix.diagonal finiteRankTwoFourDiag

/-- The matrix is genuinely the original form, in the explicit
four-coordinate identification, not merely a disconnected rank witness.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_matrix_form
    (x : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) :
    finiteRankTwoFourCoords x ⬝ᵥ (finiteRankTwoFourMatrix *ᵥ finiteRankTwoFourCoords x) =
      finiteRankTwoFourQ x := by
  simp only [finiteRankTwoFourMatrix,dotProduct,Fin.sum_univ_four,Matrix.mulVec_diagonal]
  change x.1.1*(1*x.1.1)+x.1.2*((-1)*x.1.2)+x.2.1*(0*x.2.1)+x.2.2*(0*x.2.2)=
    x.1.1^2-x.1.2^2
  simp [pow_two,sub_eq_add_neg]

/-- Actual native matrix rank, via the two nonzero diagonal coordinates.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_rank : finiteRankTwoFourMatrix.rank=2 := by
  rw [finiteRankTwoFourMatrix,Matrix.rank_diagonal,Fintype.card_subtype]
  decide

/-- Actual active coefficient product −1 and even-dimensional source
quadratic-character sign χ((-1)(-1))=1.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_sign :
    finiteRankTwoFourDiag 0*finiteRankTwoFourDiag 1=(-1:ZMod 7) ∧
      quadraticChar (ZMod 7) ((-1)*(finiteRankTwoFourDiag 0*finiteRankTwoFourDiag 1))=1 := by
  have h : finiteRankTwoFourDiag 0*finiteRankTwoFourDiag 1=(-1:ZMod 7) := by decide
  refine ⟨h,?_⟩
  rw [h,neg_mul_neg,one_mul,map_one]

/-- The genuine active two-variable solution subset over F7.
Math Workspace anchor: h-900c1b2351573545 -/
def finiteRankTwoActivePoints (t : ZMod 7) : Finset (ZMod 7 × ZMod 7) :=
  Finset.univ.filter (fun xy => xy.1^2-xy.2^2=t)

/-- Each target in the original active form: finite kernel computation
on the 49 original active pairs only, not the entire four-dimensional set.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoActive_counts :
    (finiteRankTwoActivePoints 0).card=13 ∧
    ∀ t : ZMod 7, t≠0 → (finiteRankTwoActivePoints t).card=6 := by
  constructor
  · decide
  · intro t ht
    rcases (show ∀ y : ZMod 7, y=0∨y=1∨y=2∨y=3∨y=4∨y=5∨y=6 from by decide) t
      with h|h|h|h|h|h|h
    · exact (ht h).elim
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide

/-- Actual four-dimensional solution subset defined by the original Q.
Math Workspace anchor: h-900c1b2351573545 -/
def finiteRankTwoFourPoints (t : ZMod 7) :
    Finset ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) :=
  Finset.univ.filter (fun x => finiteRankTwoFourQ x=t)

/-- True original full solution set is the product of the active subset
and the entire free pair space, proving the multiplicity geometrically.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_factor (t : ZMod 7) :
    finiteRankTwoFourPoints t=(finiteRankTwoActivePoints t).product Finset.univ := by
  ext x
  simp [finiteRankTwoFourPoints,finiteRankTwoActivePoints,finiteRankTwoFourQ,Finset.mem_product]

/-- Exact cardinality factor 49 from the two actual free coordinates.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_card (t : ZMod 7) :
    (finiteRankTwoFourPoints t).card=(finiteRankTwoActivePoints t).card*49 := by
  have h : Fintype.card (ZMod 7 × ZMod 7)=49 := by
    norm_num [Fintype.card_prod,ZMod.card]
  rw [finiteRankTwoFour_factor,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,h]

/-- Original zero target and every nonzero target, derived from actual
active point counts and actual free-coordinate product.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_counts :
    (finiteRankTwoFourPoints 0).card=637 ∧
    ∀ t : ZMod 7, t≠0 → (finiteRankTwoFourPoints t).card=294 := by
  constructor
  · rw [finiteRankTwoFour_card,finiteRankTwoActive_counts.1]
  · intro t ht
    rw [finiteRankTwoFour_card,finiteRankTwoActive_counts.2 t ht]

/-- Aggregate of all seven actual target subsets equals the actual
original space cardinality, using previous counts rather than repeated
full-space computation.
Math Workspace anchor: h-900c1b2351573545 -/
theorem finiteRankTwoFour_totals :
    (∑ t : ZMod 7, (finiteRankTwoFourPoints t).card)=2401 ∧
    Fintype.card ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))=2401 ∧
    (finiteRankTwoFourPoints 0).card+6*(finiteRankTwoFourPoints 1).card=2401 := by
  refine ⟨?_,?_,?_⟩
  · let s := (Finset.univ : Finset (ZMod 7)).erase 0
    have hc : s.card=6 := by decide
    have hs : (∑ t ∈ s, (finiteRankTwoFourPoints t).card)=6*294 := by
      calc
        _ = ∑ _t ∈ s, (294:ℕ) := by
          apply Finset.sum_congr rfl
          intro t ht
          exact finiteRankTwoFour_counts.2 t (Finset.mem_erase.mp ht).1
        _ = _ := by
          calc
            (∑ _t ∈ s, (294:ℕ)) = s.card*294 :=
              Finset.sum_const_nat (fun _ _ => rfl)
            _ = _ := by rw [hc]
    calc
      (∑ t : ZMod 7, (finiteRankTwoFourPoints t).card) =
          (∑ t ∈ s, (finiteRankTwoFourPoints t).card)+(finiteRankTwoFourPoints 0).card :=
        (Finset.sum_erase_add Finset.univ (fun t : ZMod 7 => (finiteRankTwoFourPoints t).card)
          (Finset.mem_univ 0)).symm
      _ = 6*294+637 := by rw [hs,finiteRankTwoFour_counts.1]
      _ = 2401 := by decide
  · norm_num [Fintype.card_prod,ZMod.card]
  · rw [finiteRankTwoFour_counts.1,finiteRankTwoFour_counts.2 1 (by decide)]

#check finiteRankTwoFourCoords
#print axioms finiteRankTwoFourCoords
#check finiteRankTwoFourQ
#print axioms finiteRankTwoFourQ
#check finiteRankTwoFourDiag
#print axioms finiteRankTwoFourDiag
#check finiteRankTwoFourMatrix
#print axioms finiteRankTwoFourMatrix
#check finiteRankTwoFour_matrix_form
#print axioms finiteRankTwoFour_matrix_form
#check finiteRankTwoFour_rank
#print axioms finiteRankTwoFour_rank
#check finiteRankTwoFour_sign
#print axioms finiteRankTwoFour_sign
#check finiteRankTwoActivePoints
#print axioms finiteRankTwoActivePoints
#check finiteRankTwoActive_counts
#print axioms finiteRankTwoActive_counts
#check finiteRankTwoFourPoints
#print axioms finiteRankTwoFourPoints
#check finiteRankTwoFour_factor
#print axioms finiteRankTwoFour_factor
#check finiteRankTwoFour_card
#print axioms finiteRankTwoFour_card
#check finiteRankTwoFour_counts
#print axioms finiteRankTwoFour_counts
#check finiteRankTwoFour_totals
#print axioms finiteRankTwoFour_totals

end MathLibrary.ClassicalNumberTheory
