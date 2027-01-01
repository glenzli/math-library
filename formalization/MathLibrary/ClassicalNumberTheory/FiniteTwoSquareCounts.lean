import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual finite set of solutions of x²+y²=t over the original
prime field, with neither coordinates nor target replaced by counts.
Math Workspace anchor: h-ad0139572397c187 -/
def finiteTwoSquarePoints (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy => xy.1^2+xy.2^2=t)

/-- Actual membership in the original solution set.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquarePoints_mem (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) (xy : ZMod p × ZMod p) :
    xy∈finiteTwoSquarePoints p t ↔ xy.1^2+xy.2^2=t := by
  simp [finiteTwoSquarePoints]

/-- Native quadratic character signs used by the paired source.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_chi_signs :
    quadraticChar (ZMod 3) (-1)= -1 ∧ quadraticChar (ZMod 5) (-1)=1 := by
  have hn : ¬IsSquare (-1:ZMod 3) := by
    rintro ⟨x,hx⟩
    exact (show ∀ z : ZMod 3, (-1:ZMod 3)≠z*z from by decide) x hx
  have hp : IsSquare (-1:ZMod 5) := ⟨2,by decide⟩
  exact ⟨quadraticChar_neg_one_iff_not_isSquare.mpr hn,
    (quadraticChar_one_iff_isSquare (by decide : (-1:ZMod 5)≠0)).mpr hp⟩

/-- Actual direct finite enumeration for every target in F3.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_counts3 :
    (finiteTwoSquarePoints 3 0).card=1 ∧
    (finiteTwoSquarePoints 3 1).card=4 ∧
    (finiteTwoSquarePoints 3 2).card=4 := by decide

/-- The actual two nonzero targets in F3 are both represented by four points.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_nonzero3 :
    ∀ t : ZMod 3, t≠0 → (finiteTwoSquarePoints 3 t).card=4 := by decide

/-- Actual direct finite enumeration at every target in F5.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_counts5 :
    (finiteTwoSquarePoints 5 0).card=9 ∧
    (finiteTwoSquarePoints 5 1).card=4 ∧
    (finiteTwoSquarePoints 5 2).card=4 ∧
    (finiteTwoSquarePoints 5 3).card=4 ∧
    (finiteTwoSquarePoints 5 4).card=4 := by decide

/-- All four actual nonzero targets in F5 have four points.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_nonzero5 :
    ∀ t : ZMod 5, t≠0 → (finiteTwoSquarePoints 5 t).card=4 := by decide

/-- The directly established F3 counts agree with the source's specialized
even-dimensional expressions using the genuine native character sign.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_formula3 :
    ((finiteTwoSquarePoints 3 0).card:ℤ)=3+(3-1)*quadraticChar (ZMod 3) (-1) ∧
    ∀ t : ZMod 3, t≠0 →
      ((finiteTwoSquarePoints 3 t).card:ℤ)=3-quadraticChar (ZMod 3) (-1) := by
  constructor
  · rw [finiteTwoSquare_counts3.1,finiteTwoSquare_chi_signs.1]
    norm_num
  · intro t ht
    rw [finiteTwoSquare_nonzero3 t ht,finiteTwoSquare_chi_signs.1]
    norm_num

/-- The directly established F5 counts agree with the corresponding
even-dimensional expressions using the actual native character sign.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_formula5 :
    ((finiteTwoSquarePoints 5 0).card:ℤ)=5+(5-1)*quadraticChar (ZMod 5) (-1) ∧
    ∀ t : ZMod 5, t≠0 →
      ((finiteTwoSquarePoints 5 t).card:ℤ)=5-quadraticChar (ZMod 5) (-1) := by
  constructor
  · rw [finiteTwoSquare_counts5.1,finiteTwoSquare_chi_signs.2]
    norm_num
  · intro t ht
    rw [finiteTwoSquare_nonzero5 t ht,finiteTwoSquare_chi_signs.2]
    norm_num

/-- The actual F3 zero set is precisely the origin, independently checked
as a set of original coordinate pairs.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_zero3 :
    finiteTwoSquarePoints 3 0={(0,0)} := by decide

/-- The two actual F5 zero lines, given parametrically by their original
coordinate pairs x=2y and x=−2y.
Math Workspace anchor: h-ad0139572397c187 -/
def finiteTwoSquare_linePlus5 : Finset (ZMod 5 × ZMod 5) :=
  (Finset.univ:Finset (ZMod 5)).image (fun y => (2*y,y))

/-- The second actual line x=−2y.
Math Workspace anchor: h-ad0139572397c187 -/
def finiteTwoSquare_lineMinus5 : Finset (ZMod 5 × ZMod 5) :=
  (Finset.univ:Finset (ZMod 5)).image (fun y => (-(2*y),y))

/-- The true zero equation is equivalent to one of these two line equations.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_zero5_equiv :
    ∀ x y : ZMod 5, x^2+y^2=0 ↔ x=2*y ∨ x= -(2*y) := by decide

/-- The line description is exact as finite sets, each line has five points,
and their actual intersection contains precisely the origin.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_zero5 :
    finiteTwoSquarePoints 5 0=finiteTwoSquare_linePlus5∪finiteTwoSquare_lineMinus5 ∧
    finiteTwoSquare_linePlus5.card=5 ∧ finiteTwoSquare_lineMinus5.card=5 ∧
    finiteTwoSquare_linePlus5∩finiteTwoSquare_lineMinus5={(0,0)} := by decide

/-- The two actual total finite counts across all targets equal the respective
entire original ambient products F3² and F5², giving nine and 25 points.
Math Workspace anchor: h-ad0139572397c187 -/
theorem finiteTwoSquare_totals :
    (∑ t : ZMod 3, (finiteTwoSquarePoints 3 t).card)=9 ∧
    Fintype.card (ZMod 3 × ZMod 3)=9 ∧
    (∑ t : ZMod 5, (finiteTwoSquarePoints 5 t).card)=25 ∧
    Fintype.card (ZMod 5 × ZMod 5)=25 := by decide

#check finiteTwoSquarePoints
#print axioms finiteTwoSquarePoints
#check finiteTwoSquarePoints_mem
#print axioms finiteTwoSquarePoints_mem
#check finiteTwoSquare_chi_signs
#print axioms finiteTwoSquare_chi_signs
#check finiteTwoSquare_counts3
#print axioms finiteTwoSquare_counts3
#check finiteTwoSquare_nonzero3
#print axioms finiteTwoSquare_nonzero3
#check finiteTwoSquare_counts5
#print axioms finiteTwoSquare_counts5
#check finiteTwoSquare_nonzero5
#print axioms finiteTwoSquare_nonzero5
#check finiteTwoSquare_formula3
#print axioms finiteTwoSquare_formula3
#check finiteTwoSquare_formula5
#print axioms finiteTwoSquare_formula5
#check finiteTwoSquare_zero3
#print axioms finiteTwoSquare_zero3
#check finiteTwoSquare_linePlus5
#print axioms finiteTwoSquare_linePlus5
#check finiteTwoSquare_lineMinus5
#print axioms finiteTwoSquare_lineMinus5
#check finiteTwoSquare_zero5_equiv
#print axioms finiteTwoSquare_zero5_equiv
#check finiteTwoSquare_zero5
#print axioms finiteTwoSquare_zero5
#check finiteTwoSquare_totals
#print axioms finiteTwoSquare_totals

end MathLibrary.ClassicalNumberTheory
