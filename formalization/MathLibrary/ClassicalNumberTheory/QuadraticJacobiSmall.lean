import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Data.Complex.Basic

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual summand of the native quadratic Jacobi sum, with zero
extension retained and genuine second input 1−x.
Math Workspace anchor: h-c557cd16d308848c -/
def quadraticJacobiTerm (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) : ℤ :=
  quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1-x)

/-- The source exceptional formula follows from the native Jacobi inverse
identity, since the actual quadratic character is inverse to itself.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_formula (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    jacobiSum (quadraticChar (ZMod p)) (quadraticChar (ZMod p)) =
      -quadraticChar (ZMod p) (-1) := by
  have hodd : ringChar (ZMod p)≠2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hinv := (quadraticChar_isQuadratic (ZMod p)).inv
  simpa only [hinv] using jacobiSum_nontrivial_inv (quadraticChar_ne_one hodd)

/-- The actual zero and one inputs have zero contribution (even the
zero-extended multiplicative character is not evaluated as one at zero).
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_endpoints (p : ℕ) [Fact (Nat.Prime p)] :
    quadraticJacobiTerm p 0=0 ∧ quadraticJacobiTerm p 1=0 := by
  simp [quadraticJacobiTerm]

/-- All actual remaining F5 terms, in precisely the original order 2,3,4.
Multiplicativity reduces to genuine field products and square witnesses.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_terms5 :
    quadraticJacobiTerm 5 2= -1 ∧ quadraticJacobiTerm 5 3=1 ∧
    quadraticJacobiTerm 5 4= -1 := by
  have h3 : ¬IsSquare (3:ZMod 5) := by
    rintro ⟨w,hw⟩
    exact (show ∀ z : ZMod 5, (3:ZMod 5)≠z*z from by decide) w hw
  have h4 : IsSquare (4:ZMod 5) := ⟨2,by decide⟩
  have c3 := quadraticChar_neg_one_iff_not_isSquare.mpr h3
  have c4 := (quadraticChar_one_iff_isSquare (by decide : (4:ZMod 5)≠0)).mpr h4
  have hprod : (2:ZMod 5)*(1-2)=3 ∧ (3:ZMod 5)*(1-3)=4 ∧ (4:ZMod 5)*(1-4)=3 := by decide
  refine ⟨?_,?_,?_⟩
  · rw [quadraticJacobiTerm,← map_mul,hprod.1,c3]
  · rw [quadraticJacobiTerm,← map_mul,hprod.2.1,c4]
  · rw [quadraticJacobiTerm,← map_mul,hprod.2.2,c3]

/-- All actual remaining F7 summands, in exact order 2,3,4,5,6.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_terms7 :
    quadraticJacobiTerm 7 2= -1 ∧ quadraticJacobiTerm 7 3=1 ∧
    quadraticJacobiTerm 7 4=1 ∧ quadraticJacobiTerm 7 5=1 ∧
    quadraticJacobiTerm 7 6= -1 := by
  have h5 : ¬IsSquare (5:ZMod 7) := by
    rintro ⟨w,hw⟩
    exact (show ∀ z : ZMod 7, (5:ZMod 7)≠z*z from by decide) w hw
  have h2 : IsSquare (2:ZMod 7) := ⟨3,by decide⟩
  have c5 := quadraticChar_neg_one_iff_not_isSquare.mpr h5
  have c2 := (quadraticChar_one_iff_isSquare (by decide : (2:ZMod 7)≠0)).mpr h2
  have hprod : (2:ZMod 7)*(1-2)=5 ∧ (3:ZMod 7)*(1-3)=1 ∧
      (4:ZMod 7)*(1-4)=2 ∧ (5:ZMod 7)*(1-5)=1 ∧ (6:ZMod 7)*(1-6)=5 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [quadraticJacobiTerm,← map_mul,hprod.1,c5]
  · rw [quadraticJacobiTerm,← map_mul,hprod.2.1,map_one]
  · rw [quadraticJacobiTerm,← map_mul,hprod.2.2.1,c2]
  · rw [quadraticJacobiTerm,← map_mul,hprod.2.2.2.1,map_one]
  · rw [quadraticJacobiTerm,← map_mul,hprod.2.2.2.2,c5]

/-- The actual native signs of −1 in the two fields as in the paired answer.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_signs :
    quadraticChar (ZMod 5) (-1)=1 ∧ quadraticChar (ZMod 7) (-1)= -1 := by
  have hs : IsSquare (-1:ZMod 5) := ⟨2,by decide⟩
  have hn : ¬IsSquare (-1:ZMod 7) := by
    rintro ⟨w,hw⟩
    exact (show ∀ z : ZMod 7, (-1:ZMod 7)≠z*z from by decide) w hw
  exact ⟨(quadraticChar_one_iff_isSquare (by decide : (-1:ZMod 5)≠0)).mpr hs,
    quadraticChar_neg_one_iff_not_isSquare.mpr hn⟩

/-- Exact original Jacobi values by the native exceptional identity.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_values :
    jacobiSum (quadraticChar (ZMod 5)) (quadraticChar (ZMod 5))= -1 ∧
    jacobiSum (quadraticChar (ZMod 7)) (quadraticChar (ZMod 7))=1 := by
  constructor
  · rw [quadraticJacobi_formula 5 (by decide),quadraticJacobi_signs.1]
  · rw [quadraticJacobi_formula 7 (by decide),quadraticJacobi_signs.2,neg_neg]

/-- Independently sum the three genuine F5 nonzero-input terms after
the exact endpoint removal; compare the native full Jacobi sum.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_direct5 :
    jacobiSum (quadraticChar (ZMod 5)) (quadraticChar (ZMod 5))= -1 := by
  rw [jacobiSum_eq_sum_sdiff]
  change (∑ x ∈ ((Finset.univ:Finset (ZMod 5)) \ {0,1}), quadraticJacobiTerm 5 x)= -1
  have h : ((Finset.univ:Finset (ZMod 5)) \ {0,1})={2,3,4} := by decide
  calc
    _ = (-1:ℤ)+(1+(-1)) := by
      simp only [h,Finset.sum_insert (by decide : (2:ZMod 5)∉({3,4}:Finset (ZMod 5))),
        Finset.sum_insert (by decide : (3:ZMod 5)∉({4}:Finset (ZMod 5))),Finset.sum_singleton,
        quadraticJacobi_terms5.1,quadraticJacobi_terms5.2.1,quadraticJacobi_terms5.2.2]
    _ = _ := by decide

/-- Independently sum the five genuine F7 remaining terms against the
actual native Jacobi sum, not merely the exceptional-result conclusion.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_direct7 :
    jacobiSum (quadraticChar (ZMod 7)) (quadraticChar (ZMod 7))=1 := by
  rw [jacobiSum_eq_sum_sdiff]
  change (∑ x ∈ ((Finset.univ:Finset (ZMod 7)) \ {0,1}), quadraticJacobiTerm 7 x)=1
  have h : ((Finset.univ:Finset (ZMod 7)) \ {0,1})={2,3,4,5,6} := by decide
  calc
    _ = (-1:ℤ)+(1+(1+(1+(-1)))) := by
      simp only [h,Finset.sum_insert (by decide : (2:ZMod 7)∉({3,4,5,6}:Finset (ZMod 7))),
        Finset.sum_insert (by decide : (3:ZMod 7)∉({4,5,6}:Finset (ZMod 7))),
        Finset.sum_insert (by decide : (4:ZMod 7)∉({5,6}:Finset (ZMod 7))),
        Finset.sum_insert (by decide : (5:ZMod 7)∉({6}:Finset (ZMod 7))),Finset.sum_singleton,
        quadraticJacobi_terms7.1,quadraticJacobi_terms7.2.1,quadraticJacobi_terms7.2.2.1,
        quadraticJacobi_terms7.2.2.2.1,quadraticJacobi_terms7.2.2.2.2]
    _ = _ := by decide

/-- Compatibility with the source's actual complex-valued quadratic
characters by the canonical integer-to-complex ring homomorphism.
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_complex_formula (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    jacobiSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
      ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) =
      -((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) (-1) := by
  rw [jacobiSum_ringHomComp,quadraticJacobi_formula p hp,MulChar.ringHomComp_apply,map_neg]

/-- Both actual complex-valued source results, independently linked to the
explicit integer-valued summations (quadratic values are real integers).
Math Workspace anchor: h-c557cd16d308848c -/
theorem quadraticJacobi_complex_values :
    jacobiSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ))
      ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ))=(-1:ℂ) ∧
    jacobiSum ((quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ))
      ((quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ))=1 := by
  constructor
  · rw [jacobiSum_ringHomComp,quadraticJacobi_direct5,map_neg,map_one]
  · rw [jacobiSum_ringHomComp,quadraticJacobi_direct7,map_one]

#check quadraticJacobiTerm
#print axioms quadraticJacobiTerm
#check quadraticJacobi_formula
#print axioms quadraticJacobi_formula
#check quadraticJacobi_endpoints
#print axioms quadraticJacobi_endpoints
#check quadraticJacobi_terms5
#print axioms quadraticJacobi_terms5
#check quadraticJacobi_terms7
#print axioms quadraticJacobi_terms7
#check quadraticJacobi_signs
#print axioms quadraticJacobi_signs
#check quadraticJacobi_values
#print axioms quadraticJacobi_values
#check quadraticJacobi_direct5
#print axioms quadraticJacobi_direct5
#check quadraticJacobi_direct7
#print axioms quadraticJacobi_direct7
#check quadraticJacobi_complex_formula
#print axioms quadraticJacobi_complex_formula
#check quadraticJacobi_complex_values
#print axioms quadraticJacobi_complex_values

end MathLibrary.ClassicalNumberTheory
