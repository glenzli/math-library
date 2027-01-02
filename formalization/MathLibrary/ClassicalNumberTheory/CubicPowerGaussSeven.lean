import MathLibrary.ClassicalNumberTheory.CubicJacobiSeven
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual primitive seventh root used by the standard additive
character of the original field.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
noncomputable def cubicPowerGaussZeta : ℂ := ZMod.stdAddChar (1:ZMod 7)

/-- Exact original exponential phase, not a formal root symbol.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_zeta_exp :
    cubicPowerGaussZeta=Complex.exp (2*Real.pi*I/7) := by
  unfold cubicPowerGaussZeta
  simpa only [Int.cast_one,mul_one] using (ZMod.stdAddChar_coe (N:=7) (1:ℤ))

/-- The true additive character sends negative one to the inverse of
that original root.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_negative_one :
    ZMod.stdAddChar (6:ZMod 7)=cubicPowerGaussZeta⁻¹ := by
  rw [show (6:ZMod 7)= -1 by decide,AddChar.map_neg_eq_inv,cubicPowerGaussZeta]

/-- Exact finite sum expansion over all seven elements of the original
field, not just over a sample.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_sum_expand (f : ZMod 7 → ℂ) :
    (∑ x : ZMod 7,f x)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have hu : (Finset.univ:Finset (ZMod 7))={0,1,2,3,4,5,6} := by decide
  rw [hu,Finset.sum_insert (by decide : (0:ZMod 7)∉({1,2,3,4,5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (1:ZMod 7)∉({2,3,4,5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (2:ZMod 7)∉({3,4,5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (3:ZMod 7)∉({4,5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (4:ZMod 7)∉({5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (5:ZMod 7)∉({6}:Finset (ZMod 7))),
    Finset.sum_singleton]
  ring

/-- Actual original cube fibers for every field value, explicitly
including the zero input and the negative-one target.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_cube_fibers (a : ZMod 7) :
    (Finset.univ.filter (fun x : ZMod 7 => x^3=a)).card =
      if a=0 then 1 else if a=1 ∨ a= -1 then 3 else 0 := by
  exact (show ∀ a : ZMod 7, (Finset.univ.filter (fun x : ZMod 7 => x^3=a)).card =
    if a=0 then 1 else if a=1 ∨ a= -1 then 3 else 0 from by decide) a

/-- Direct evaluation of the actual whole-field cubic exponential sum,
using the seven genuine cube values and the standard additive root.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_direct :
    (∑ x : ZMod 7,ZMod.stdAddChar (x^3))=1+3*(cubicPowerGaussZeta+cubicPowerGaussZeta⁻¹) := by
  rw [cubicPowerGauss_sum_expand]
  simp only [show (0:ZMod 7)^3=0 by decide,show (1:ZMod 7)^3=1 by decide,
    show (2:ZMod 7)^3=1 by decide,show (3:ZMod 7)^3=6 by decide,
    show (4:ZMod 7)^3=1 by decide,show (5:ZMod 7)^3=6 by decide,
    show (6:ZMod 7)^3=6 by decide,AddChar.map_zero_eq_one,cubicPowerGauss_negative_one,
    show ZMod.stdAddChar (1:ZMod 7)=cubicPowerGaussZeta from rfl]
  ring

/-- The two actual native cubic characters are nontrivial and distinct;
their third powers are the trivial character.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_char_pair :
    cubicJacobiChar^3=1 ∧ (cubicJacobiChar^2)^3=1 ∧
      cubicJacobiChar≠1 ∧ cubicJacobiChar^2≠1 ∧ cubicJacobiChar≠cubicJacobiChar^2 := by
  refine ⟨cubicJacobi_character_order.1,?_,cubicJacobi_character_order.2.1,
    cubicJacobi_character_order.2.2,?_⟩
  · rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,cubicJacobi_character_order.1,one_pow]
  · intro h
    have he : cubicJacobiChar=cubicJacobiChar*cubicJacobiChar := h.trans (pow_two _)
    have hmul : cubicJacobiChar*1=cubicJacobiChar*cubicJacobiChar := (mul_one _).trans he
    exact cubicJacobi_character_order.2.1 (mul_left_cancel hmul).symm

/-- The original pair of actual character values sums to zero at zero,
two on the nonzero cubes, and minus one on all four other values.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_pair_coefficients :
    (cubicJacobiChar 0+(cubicJacobiChar^2) 0=0) ∧
    (cubicJacobiChar 1+(cubicJacobiChar^2) 1=2) ∧
    (cubicJacobiChar 2+(cubicJacobiChar^2) 2= -1) ∧
    (cubicJacobiChar 3+(cubicJacobiChar^2) 3= -1) ∧
    (cubicJacobiChar 4+(cubicJacobiChar^2) 4= -1) ∧
    (cubicJacobiChar 5+(cubicJacobiChar^2) 5= -1) ∧
    (cubicJacobiChar 6+(cubicJacobiChar^2) 6=2) := by
  have hω4 : (cubicJacobiOmega^2)^2=cubicJacobiOmega := by
    rw [←pow_mul,show (2:ℕ)*2=4 by decide,pow_succ,cubicJacobiOmega_properties.1,one_mul]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0)]
  · rw [cubicJacobi_values.1]; norm_num
  · rw [cubicJacobi_values.2.1]; norm_num
  · rw [cubicJacobi_values.2.2.2.1,hω4]
    linear_combination cubicJacobiOmega_properties.2.1
  · rw [cubicJacobi_values.2.2.1]
    linear_combination cubicJacobiOmega_properties.2.1
  · rw [cubicJacobi_values.2.2.2.2.2.1]
    linear_combination cubicJacobiOmega_properties.2.1
  · rw [cubicJacobi_values.2.2.2.2.2.2,hω4]
    linear_combination cubicJacobiOmega_properties.2.1
  · rw [cubicJacobi_values.2.2.2.2.1]; norm_num

/-- Native additive orthogonality gives the sum of all seven standard
additive character values exactly zero.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_additive_zero :
    (∑ x : ZMod 7,ZMod.stdAddChar x)=0 := by
  have h := AddChar.sum_mulShift (ψ:=ZMod.stdAddChar (N:=7)) (1:ZMod 7) (ZMod.isPrimitive_stdAddChar 7)
  simpa only [mul_one,if_neg (by decide : (1:ZMod 7)≠0),Nat.cast_zero] using h

/-- Independently expand both native Gauss sums using the genuine pair
coefficients; the four other nonzero values cancel as in the answer.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_pair_expansion :
    gaussSum cubicJacobiChar ZMod.stdAddChar+
      gaussSum (cubicJacobiChar^2) ZMod.stdAddChar =
      1+3*(cubicPowerGaussZeta+cubicPowerGaussZeta⁻¹) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := cubicPowerGauss_pair_coefficients
  have hz := cubicPowerGauss_additive_zero
  rw [cubicPowerGauss_sum_expand,AddChar.map_zero_eq_one] at hz
  calc
    _ = ∑ x : ZMod 7,(cubicJacobiChar x+(cubicJacobiChar^2) x)*ZMod.stdAddChar x := by
      simp only [gaussSum,add_mul,Finset.sum_add_distrib]
    _ = 2*(ZMod.stdAddChar (1:ZMod 7)+ZMod.stdAddChar (6:ZMod 7))-
        (ZMod.stdAddChar (2:ZMod 7)+ZMod.stdAddChar (3:ZMod 7)+
          ZMod.stdAddChar (4:ZMod 7)+ZMod.stdAddChar (5:ZMod 7)) := by
      rw [cubicPowerGauss_sum_expand,h0,h1,h2,h3,h4,h5,h6]
      ring
    _ = _ := by
      rw [show ZMod.stdAddChar (1:ZMod 7)=cubicPowerGaussZeta from rfl,
        cubicPowerGauss_negative_one] at hz ⊢
      linear_combination -hz

/-- The exact original direct cubic sum equals the sum of the two
genuine nontrivial cubic Gauss sums, with the stated explicit value.
Math Workspace anchor: h-5af80e4fce32a2a0 -/
theorem cubicPowerGauss_ex43_1 :
    (∑ x : ZMod 7,ZMod.stdAddChar (x^3))=
      gaussSum cubicJacobiChar ZMod.stdAddChar+
        gaussSum (cubicJacobiChar^2) ZMod.stdAddChar ∧
    (∑ x : ZMod 7,ZMod.stdAddChar (x^3))=
      1+3*(cubicPowerGaussZeta+cubicPowerGaussZeta⁻¹) := by
  exact ⟨cubicPowerGauss_direct.trans cubicPowerGauss_pair_expansion.symm,
    cubicPowerGauss_direct⟩

#check cubicPowerGaussZeta
#print axioms cubicPowerGaussZeta
#check cubicPowerGauss_zeta_exp
#print axioms cubicPowerGauss_zeta_exp
#check cubicPowerGauss_negative_one
#print axioms cubicPowerGauss_negative_one
#check cubicPowerGauss_sum_expand
#print axioms cubicPowerGauss_sum_expand
#check cubicPowerGauss_cube_fibers
#print axioms cubicPowerGauss_cube_fibers
#check cubicPowerGauss_direct
#print axioms cubicPowerGauss_direct
#check cubicPowerGauss_char_pair
#print axioms cubicPowerGauss_char_pair
#check cubicPowerGauss_pair_coefficients
#print axioms cubicPowerGauss_pair_coefficients
#check cubicPowerGauss_additive_zero
#print axioms cubicPowerGauss_additive_zero
#check cubicPowerGauss_pair_expansion
#print axioms cubicPowerGauss_pair_expansion
#check cubicPowerGauss_ex43_1
#print axioms cubicPowerGauss_ex43_1

end MathLibrary.ClassicalNumberTheory
