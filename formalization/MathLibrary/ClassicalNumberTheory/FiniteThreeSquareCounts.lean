import MathLibrary.ClassicalNumberTheory.FiniteTwoSquareCounts

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual set of original F5³ coordinate triples satisfying
x²+y²+z²=t, with no surrogate count substituted.
Math Workspace anchor: h-35885aae90c569be -/
def finiteThreeSquarePoints (t : ZMod 5) : Finset (ZMod 5 × ZMod 5 × ZMod 5) :=
  Finset.univ.filter (fun xyz => xyz.1^2+xyz.2.1^2+xyz.2.2^2=t)

/-- Exact actual membership in the original triple solution set.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquarePoints_mem (t : ZMod 5) (xyz : ZMod 5 × ZMod 5 × ZMod 5) :
    xyz∈finiteThreeSquarePoints t ↔ xyz.1^2+xyz.2.1^2+xyz.2.2^2=t := by
  simp [finiteThreeSquarePoints]

/-- For each target in F5, the true triple point count agrees with the
sum of actual prior two-square point counts over each last-coordinate fiber.
These are exact finite sets and kernel-checkable finite computations.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_fibers :
    ∀ t : ZMod 5, (finiteThreeSquarePoints t).card =
      ∑ z : ZMod 5, (finiteTwoSquarePoints 5 (t-z^2)).card := by decide

/-- Nonzero square versus nonsquare classification on the actual field.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_square_classes (t : ZMod 5) (ht : t≠0) :
    IsSquare t ↔ t=1∨t=4 := by
  rw [isSquare_iff_exists_sq]
  exact (show ∀ y : ZMod 5, y≠0 →
    ((∃ z : ZMod 5, y=z^2) ↔ y=1∨y=4) from by decide) t ht

/-- The complete native quadratic character values in the real source field.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_chi_values :
    quadraticChar (ZMod 5) 0=0 ∧ quadraticChar (ZMod 5) 1=1 ∧
    quadraticChar (ZMod 5) 2= -1 ∧ quadraticChar (ZMod 5) 3= -1 ∧
    quadraticChar (ZMod 5) 4=1 := by
  have h2 : ¬IsSquare (2:ZMod 5) := by
    intro h
    exact (show ¬((2:ZMod 5)=1∨(2:ZMod 5)=4) from by decide)
      ((finiteThreeSquare_square_classes 2 (by decide)).mp h)
  have h3 : ¬IsSquare (3:ZMod 5) := by
    intro h
    exact (show ¬((3:ZMod 5)=1∨(3:ZMod 5)=4) from by decide)
      ((finiteThreeSquare_square_classes 3 (by decide)).mp h)
  have h4 : IsSquare (4:ZMod 5) := ⟨2,by decide⟩
  exact ⟨(quadraticChar (ZMod 5)).map_zero,(quadraticChar (ZMod 5)).map_one,
    quadraticChar_neg_one_iff_not_isSquare.mpr h2,quadraticChar_neg_one_iff_not_isSquare.mpr h3,
    (quadraticChar_one_iff_isSquare (by decide : (4:ZMod 5)≠0)).mpr h4⟩

/-- The precise sign simplification used in the original paired answer,
from the prior exact native χ(-1)=1 and true multiplication law.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_chi_neg (t : ZMod 5) :
    quadraticChar (ZMod 5) (-t)=quadraticChar (ZMod 5) t := by
  calc
    _ = quadraticChar (ZMod 5) ((-1)*t) := by rw [neg_one_mul]
    _ = quadraticChar (ZMod 5) (-1)*quadraticChar (ZMod 5) t := map_mul _ _ _
    _ = _ := by rw [finiteTwoSquare_chi_signs.2,one_mul]

/-- All five exact actual finite target counts, directly kernel-enumerated.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_counts :
    (finiteThreeSquarePoints 0).card=25 ∧
    (finiteThreeSquarePoints 1).card=30 ∧
    (finiteThreeSquarePoints 2).card=20 ∧
    (finiteThreeSquarePoints 3).card=20 ∧
    (finiteThreeSquarePoints 4).card=30 := by decide

/-- The independently checked actual counts agree with the concrete
odd-dimensional source formula 25+5χ(-t), including the zero target.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_formula (t : ZMod 5) :
    ((finiteThreeSquarePoints t).card:ℤ)=25+5*quadraticChar (ZMod 5) (-t) := by
  rw [finiteThreeSquare_chi_neg t]
  rcases (show ∀ y : ZMod 5, y=0∨y=1∨y=2∨y=3∨y=4 from by decide) t with h|h|h|h|h
  · rw [h,finiteThreeSquare_counts.1,finiteThreeSquare_chi_values.1]
    norm_num
  · rw [h,finiteThreeSquare_counts.2.1,finiteThreeSquare_chi_values.2.1]
    norm_num
  · rw [h,finiteThreeSquare_counts.2.2.1,finiteThreeSquare_chi_values.2.2.1]
    norm_num
  · rw [h,finiteThreeSquare_counts.2.2.2.1,finiteThreeSquare_chi_values.2.2.2.1]
    norm_num
  · rw [h,finiteThreeSquare_counts.2.2.2.2,finiteThreeSquare_chi_values.2.2.2.2]
    norm_num

/-- For every actual nonzero target, the two square classes have their
source's distinct point counts, 30 versus 20.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_class_counts (t : ZMod 5) (ht : t≠0) :
    (IsSquare t → (finiteThreeSquarePoints t).card=30) ∧
    (¬IsSquare t → (finiteThreeSquarePoints t).card=20) := by
  constructor
  · intro hs
    rcases (finiteThreeSquare_square_classes t ht).mp hs with h|h
    · rw [h,finiteThreeSquare_counts.2.1]
    · rw [h,finiteThreeSquare_counts.2.2.2.2]
  · intro hs
    have hh : ¬(t=1∨t=4) := fun h => hs ((finiteThreeSquare_square_classes t ht).mpr h)
    have hh' := (show ∀ y : ZMod 5, y≠0 → ¬(y=1∨y=4) → y=2∨y=3 from by decide) t ht hh
    rcases hh' with h|h
    · rw [h,finiteThreeSquare_counts.2.2.1]
    · rw [h,finiteThreeSquare_counts.2.2.2.1]

/-- The actual zero point count, both nonzero square classes and both
nonsquare classes sum to 125, exactly the original ambient F5³ cardinality.
Math Workspace anchor: h-35885aae90c569be -/
theorem finiteThreeSquare_totals :
    (∑ t : ZMod 5, (finiteThreeSquarePoints t).card)=125 ∧
    Fintype.card (ZMod 5 × ZMod 5 × ZMod 5)=125 ∧
    (finiteThreeSquarePoints 0).card+2*(finiteThreeSquarePoints 1).card+
      2*(finiteThreeSquarePoints 2).card=125 := by
  refine ⟨?_,?_,?_⟩
  · have hu : (Finset.univ:Finset (ZMod 5))={0,1,2,3,4} := by decide
    simp only [hu,Finset.sum_insert (by decide : (0:ZMod 5)∉({1,2,3,4}:Finset (ZMod 5))),
      Finset.sum_insert (by decide : (1:ZMod 5)∉({2,3,4}:Finset (ZMod 5))),
      Finset.sum_insert (by decide : (2:ZMod 5)∉({3,4}:Finset (ZMod 5))),
      Finset.sum_insert (by decide : (3:ZMod 5)∉({4}:Finset (ZMod 5))),Finset.sum_singleton,
      finiteThreeSquare_counts.1,finiteThreeSquare_counts.2.1,finiteThreeSquare_counts.2.2.1,
      finiteThreeSquare_counts.2.2.2.1,finiteThreeSquare_counts.2.2.2.2]
    decide
  · norm_num [Fintype.card_prod,ZMod.card]
  · norm_num [finiteThreeSquare_counts.1,finiteThreeSquare_counts.2.1,finiteThreeSquare_counts.2.2.1]

#check finiteThreeSquarePoints
#print axioms finiteThreeSquarePoints
#check finiteThreeSquarePoints_mem
#print axioms finiteThreeSquarePoints_mem
#check finiteThreeSquare_fibers
#print axioms finiteThreeSquare_fibers
#check finiteThreeSquare_square_classes
#print axioms finiteThreeSquare_square_classes
#check finiteThreeSquare_chi_values
#print axioms finiteThreeSquare_chi_values
#check finiteThreeSquare_chi_neg
#print axioms finiteThreeSquare_chi_neg
#check finiteThreeSquare_counts
#print axioms finiteThreeSquare_counts
#check finiteThreeSquare_formula
#print axioms finiteThreeSquare_formula
#check finiteThreeSquare_class_counts
#print axioms finiteThreeSquare_class_counts
#check finiteThreeSquare_totals
#print axioms finiteThreeSquare_totals

end MathLibrary.ClassicalNumberTheory
