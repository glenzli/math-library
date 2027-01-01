import MathLibrary.ClassicalNumberTheory.CubicJacobiSeven
import MathLibrary.ClassicalNumberTheory.JacobiCharacterCorrelation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual original additive convolution on the full field of seven
elements, using exactly the source cubic character and its true conjugate.
Math Workspace anchor: h-31244b1b96d6031a -/
noncomputable def cubicJacobiConvolution (t : ZMod 7) : ℂ :=
  ∑ x : ZMod 7, cubicJacobiChar x*conj (cubicJacobiChar (t-x))

/-- The actual source character satisfies χ(−1)=χ(6)=1.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_negative_one : cubicJacobiChar (-1)=1 := by
  rw [show (-1:ZMod 7)=6 by decide,cubicJacobi_values.2.2.2.2.1]

/-- Its actual conjugate character is the previously verified square,
and the genuine product character is the trivial one.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_product_character :
    (∀ x : ZMod 7, (cubicJacobiChar^2) x=conj (cubicJacobiChar x)) ∧
      cubicJacobiChar*cubicJacobiChar^2=1 := by
  refine ⟨cubicJacobi_square_conj,?_⟩
  calc
    _ = cubicJacobiChar^3 := (pow_succ' cubicJacobiChar 2).symm
    _ = 1 := cubicJacobi_character_order.1

/-- Exact equality with the actual previous correlation: t−x=−(x−t)
and the genuine χ(−1)=1, so the sign factor really disappears.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_correlation (t : ZMod 7) :
    cubicJacobiConvolution t=jacobiCharacterCorrelation 7 cubicJacobiChar t := by
  unfold cubicJacobiConvolution jacobiCharacterCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  have hd : t-x=(-1)*(x-t) := by ring
  simp only [hd,map_mul,cubicConvolution_negative_one,one_mul]

/-- All true convolution targets, not a single example: zero gives six
and each nonzero target gives negative one.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_values :
    cubicJacobiConvolution 0=6 ∧
      ∀ t : ZMod 7, t≠0 → cubicJacobiConvolution t= -1 := by
  constructor
  · rw [cubicConvolution_correlation,jacobiCorrelation_zero 7 cubicJacobiChar]
    norm_num
  · intro t ht
    rw [cubicConvolution_correlation,
      jacobiCorrelation_nonzero 7 cubicJacobiChar cubicJacobi_character_order.2.1 t ht]

/-- The actual total over every field target is 6+6(−1)=0, by the exact
partition of the entire field into zero and the six nonzero targets.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_total : (∑ t : ZMod 7, cubicJacobiConvolution t)=0 := by
  let s := (Finset.univ : Finset (ZMod 7)).erase 0
  have hc : s.card=6 := by decide
  have hs : (∑ t ∈ s, cubicJacobiConvolution t)= -6 := by
    calc
      _ = ∑ _t ∈ s, (-1:ℂ) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact cubicConvolution_values.2 t (Finset.ne_of_mem_erase ht)
      _ = -6 := by rw [Finset.sum_const,nsmul_eq_mul,hc]; norm_num
  calc
    (∑ t : ZMod 7, cubicJacobiConvolution t) =
        (∑ t ∈ s, cubicJacobiConvolution t)+cubicJacobiConvolution 0 :=
      (Finset.sum_erase_add Finset.univ cubicJacobiConvolution
        (Finset.mem_univ (0:ZMod 7))).symm
    _ = 0 := by rw [hs,cubicConvolution_values.1]; norm_num

/-- The two actual factor-character sums vanish separately, by the
nontriviality of χ and its genuine square/conjugate character.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_factor_sums :
    (∑ x : ZMod 7, cubicJacobiChar x)=0 ∧
      (∑ y : ZMod 7, conj (cubicJacobiChar y))=0 := by
  constructor
  · exact MulChar.sum_eq_zero_of_ne_one cubicJacobi_character_order.2.1
  · simp_rw [←cubicJacobi_square_conj]
    exact MulChar.sum_eq_zero_of_ne_one cubicJacobi_character_order.2.2

/-- The original total of all convolution targets equals the genuine
product of the two original factor sums, both exactly zero.
Math Workspace anchor: h-31244b1b96d6031a -/
theorem cubicConvolution_total_product :
    (∑ t : ZMod 7, cubicJacobiConvolution t)=
      (∑ x : ZMod 7, cubicJacobiChar x)*(∑ y : ZMod 7, conj (cubicJacobiChar y)) := by
  rw [cubicConvolution_total,cubicConvolution_factor_sums.1,
    cubicConvolution_factor_sums.2,zero_mul]

#check cubicJacobiConvolution
#print axioms cubicJacobiConvolution
#check cubicConvolution_negative_one
#print axioms cubicConvolution_negative_one
#check cubicConvolution_product_character
#print axioms cubicConvolution_product_character
#check cubicConvolution_correlation
#print axioms cubicConvolution_correlation
#check cubicConvolution_values
#print axioms cubicConvolution_values
#check cubicConvolution_total
#print axioms cubicConvolution_total
#check cubicConvolution_factor_sums
#print axioms cubicConvolution_factor_sums
#check cubicConvolution_total_product
#print axioms cubicConvolution_total_product

end MathLibrary.ClassicalNumberTheory
