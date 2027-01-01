import MathLibrary.ClassicalNumberTheory.FermatCubicSeven
import MathLibrary.ClassicalNumberTheory.CubicJacobiConvolutionSeven
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual root relation gives ω⁴=ω, not a replacement formal symbol.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_omega_four :
    (cubicJacobiOmega^2)^2=cubicJacobiOmega := by
  calc
    _ = cubicJacobiOmega^3*cubicJacobiOmega := by ring
    _ = _ := by rw [cubicJacobiOmega_properties.1,one_mul]

/-- All actual root cardinalities of the original cube map, expressed
by the genuine complex characters, including zero input. This verifies
the specialized source character expansion on the entire finite domain.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_root_expansion (u : ZMod 7) :
    ((fermatCurveRoots 7 3 u).card:ℂ)=
      1+cubicJacobiChar u+(cubicJacobiChar^2) u := by
  have hu : ∀ u : ZMod 7, u=0 ∨ u=1 ∨ u=3 ∨ u=2 ∨ u=6 ∨ u=4 ∨ u=5 := by decide
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0)]
  rcases hu u with h|h|h|h|h|h|h
  · subst u
    rw [show (fermatCurveRoots 7 3 0).card=1 by decide,cubicJacobi_values.1]
    norm_num
  · subst u
    rw [show (fermatCurveRoots 7 3 1).card=3 by decide,cubicJacobi_values.2.1]
    norm_num
  · subst u
    rw [show (fermatCurveRoots 7 3 3).card=0 by decide,cubicJacobi_values.2.2.1]
    linear_combination -cubicJacobiOmega_properties.2.1
  · subst u
    rw [show (fermatCurveRoots 7 3 2).card=0 by decide,cubicJacobi_values.2.2.2.1,
      fermatCubicJacobi_omega_four]
    linear_combination -cubicJacobiOmega_properties.2.1
  · subst u
    rw [show (fermatCurveRoots 7 3 6).card=3 by decide,cubicJacobi_values.2.2.2.2.1]
    norm_num
  · subst u
    rw [show (fermatCurveRoots 7 3 4).card=0 by decide,cubicJacobi_values.2.2.2.2.2.1]
    linear_combination -cubicJacobiOmega_properties.2.1
  · subst u
    rw [show (fermatCurveRoots 7 3 5).card=0 by decide,cubicJacobi_values.2.2.2.2.2.2,
      fermatCubicJacobi_omega_four]
    linear_combination -cubicJacobiOmega_properties.2.1

/-- Exact product properties of the two actual nontrivial characters:
the self-pairs have the other nontrivial product and the two mixed
pairs have the genuine zero-extended trivial product.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_products :
    cubicJacobiChar*cubicJacobiChar=cubicJacobiChar^2 ∧
    cubicJacobiChar^2*cubicJacobiChar^2=cubicJacobiChar ∧
    cubicJacobiChar*cubicJacobiChar^2=1 ∧
    cubicJacobiChar^2*cubicJacobiChar=1 := by
  refine ⟨(pow_two cubicJacobiChar).symm,?_,cubicConvolution_product_character.2,?_⟩
  · calc
      _ = cubicJacobiChar^4 := by rw [←pow_add]
      _ = cubicJacobiChar^3*cubicJacobiChar := by rw [pow_succ]
      _ = _ := by rw [cubicJacobi_character_order.1,one_mul]
  · rw [mul_comm,cubicConvolution_product_character.2]

/-- The actual finite convolution at a nonzero target is the native
Jacobi sum times the two actual character values, by the original
whole-field permutation u↦tu.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_rescale (α β : MulChar (ZMod 7) ℂ) (t : ZMod 7) (ht : t≠0) :
    (∑ u : ZMod 7, α u*β (t-u)) = α t*β t*jacobiSum α β := by
  calc
    _ = ∑ u : ZMod 7, α (t*u)*β (t-t*u) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x : ZMod 7 => α x*β (t-x))).symm
    _ = ∑ u : ZMod 7, (α t*β t)*(α u*β (1-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [show t-t*u=t*(1-u) by ring,map_mul,map_mul]
      ring
    _ = _ := by rw [jacobiSum,Finset.mul_sum]

/-- The two genuine mixed inverse-character convolutions at a nonzero
target both equal −1. The second follows by the native field involution
u↦t−u applied to the first actual convolution.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_mixed (t : ZMod 7) (ht : t≠0) :
    (∑ u : ZMod 7, cubicJacobiChar u*(cubicJacobiChar^2) (t-u))= -1 ∧
    (∑ u : ZMod 7, (cubicJacobiChar^2) u*cubicJacobiChar (t-u))= -1 := by
  have h : (∑ u : ZMod 7, cubicJacobiChar u*(cubicJacobiChar^2) (t-u))= -1 := by
    simp_rw [cubicJacobi_square_conj]
    exact cubicConvolution_values.2 t ht
  refine ⟨h,?_⟩
  calc
    _ = ∑ u : ZMod 7, (cubicJacobiChar^2) (t-u)*cubicJacobiChar (t-(t-u)) :=
      (Equiv.sum_comp (Equiv.subLeft t)
        (fun x : ZMod 7 => (cubicJacobiChar^2) x*cubicJacobiChar (t-x))).symm
    _ = _ := by simpa only [sub_sub_cancel,mul_comm] using h

/-- The actual two same-character convolutions, with the character
products reduced to the other source nontrivial character.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_same (t : ZMod 7) (ht : t≠0) :
    (∑ u : ZMod 7, cubicJacobiChar u*cubicJacobiChar (t-u)) =
      (cubicJacobiChar^2) t*jacobiSum cubicJacobiChar cubicJacobiChar ∧
    (∑ u : ZMod 7, (cubicJacobiChar^2) u*(cubicJacobiChar^2) (t-u)) =
      cubicJacobiChar t*jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2) := by
  constructor
  · rw [fermatCubicJacobi_rescale _ _ t ht,←MulChar.mul_apply,fermatCubicJacobi_products.1]
  · rw [fermatCubicJacobi_rescale _ _ t ht,←MulChar.mul_apply,fermatCubicJacobi_products.2.1]

/-- The complete actual affine cardinal follows by expanding the genuine
root-count convolution; the four linear character sums vanish, both
mixed inverse terms contribute −1, leaving exactly the same-character
Jacobi terms. This is the specialized source formula, not an assumed
general curve-count result.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_affine (t : ZMod 7) (ht : t≠0) :
    ((fermatCurveAffine 7 3 t).card:ℂ)=
      5+(cubicJacobiChar^2) t*jacobiSum cubicJacobiChar cubicJacobiChar+
      cubicJacobiChar t*jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2) := by
  let χ := cubicJacobiChar
  let ψ := cubicJacobiChar^2
  have hχ : (∑ u : ZMod 7, χ u)=0 := cubicConvolution_factor_sums.1
  have hψ : (∑ u : ZMod 7, ψ u)=0 :=
    MulChar.sum_eq_zero_of_ne_one cubicJacobi_character_order.2.2
  have hχs : (∑ u : ZMod 7, χ (t-u))=0 :=
    (Equiv.sum_comp (Equiv.subLeft t) χ).trans hχ
  have hψs : (∑ u : ZMod 7, ψ (t-u))=0 :=
    (Equiv.sum_comp (Equiv.subLeft t) ψ).trans hψ
  have ha : (∑ u : ZMod 7, χ u*χ (t-u))=ψ t*jacobiSum χ χ :=
    (fermatCubicJacobi_same t ht).1
  have hb : (∑ u : ZMod 7, ψ u*ψ (t-u))=χ t*jacobiSum ψ ψ :=
    (fermatCubicJacobi_same t ht).2
  have hmix1 : (∑ u : ZMod 7, χ u*ψ (t-u))= -1 :=
    (fermatCubicJacobi_mixed t ht).1
  have hmix2 : (∑ u : ZMod 7, ψ u*χ (t-u))= -1 :=
    (fermatCubicJacobi_mixed t ht).2
  rw [fermatCurve_affine_fibers,Nat.cast_sum]
  calc
    _ = ∑ u : ZMod 7, (1+χ u+ψ u)*(1+χ (t-u)+ψ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Nat.cast_mul,fermatCubicJacobi_root_expansion,fermatCubicJacobi_root_expansion]
    _ = ∑ u : ZMod 7,
        (1+χ u+ψ u+χ (t-u)+ψ (t-u)+χ u*χ (t-u)+χ u*ψ (t-u)+
          ψ u*χ (t-u)+ψ u*ψ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,hχ,hψ,hχs,hψs,ha,hb,hmix1,hmix2,
        Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,add_zero]
      change (7:ℂ)+ψ t*jacobiSum χ χ+ -1+ -1+χ t*jacobiSum ψ ψ =
        5+ψ t*jacobiSum χ χ+χ t*jacobiSum ψ ψ
      ring

/-- The actual projective quotient count has the infinity three added
back, cancelling the two mixed terms and shifting the main term to 8.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_projective (t : ZMod 7) (ht : t≠0) :
    (fermatCurveProjectiveCard 7 3 (by decide) t:ℂ)=
      8+(cubicJacobiChar^2) t*jacobiSum cubicJacobiChar cubicJacobiChar+
      cubicJacobiChar t*jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2) := by
  rw [fermatCurve_projective_chart_count,Nat.cast_add,fermatCubicJacobi_affine t ht,
    fermatCubic7_root_counts.2.2.2.1]
  ring

/-- The exact expression in the paired solution, obtained using the
accepted actual values of the two native Jacobi sums.
Math Workspace anchor: h-d7485d47e146821f -/
noncomputable def fermatCubicJacobiFormula (t : ZMod 7) : ℂ :=
  8+(cubicJacobiChar^2) t*(2+3*cubicJacobiOmega^2)+
    cubicJacobiChar t*(2+3*cubicJacobiOmega)

/-- This source expression really equals the actual original projective
quotient for every nonzero target of this field.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_formula_exact (t : ZMod 7) (ht : t≠0) :
    (fermatCurveProjectiveCard 7 3 (by decide) t:ℂ)=fermatCubicJacobiFormula t := by
  rw [fermatCubicJacobi_projective t ht,cubicJacobi_sums.1,cubicJacobi_sums.2,
    fermatCubicJacobiFormula]

/-- The two exact evaluations of the source character expression,
using the genuine primitive cube-root relations.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_formula_values :
    fermatCubicJacobiFormula 1=9 ∧ fermatCubicJacobiFormula 2=12 := by
  constructor
  · rw [fermatCubicJacobiFormula,MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),
      cubicJacobi_values.2.1]
    linear_combination 3*cubicJacobiOmega_properties.2.1
  · rw [fermatCubicJacobiFormula,MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),
      cubicJacobi_values.2.2.2.1,fermatCubicJacobi_omega_four]
    linear_combination 2*cubicJacobiOmega_properties.2.1+6*cubicJacobiOmega_properties.1

/-- The source Jacobi calculation yields the actual quotient counts
nine and twelve, and those agree exactly with the independently
verified direct finite root-fiber calculations of Exercise 40.2.
Math Workspace anchor: h-d7485d47e146821f -/
theorem fermatCubicJacobi_compare :
    (fermatCurveProjectiveCard 7 3 (by decide) 1:ℂ)=9 ∧
    (fermatCurveProjectiveCard 7 3 (by decide) 2:ℂ)=12 ∧
    fermatCurveProjectiveCard 7 3 (by decide) 1=9 ∧
    fermatCurveProjectiveCard 7 3 (by decide) 2=12 := by
  exact ⟨(fermatCubicJacobi_formula_exact 1 (by decide)).trans fermatCubicJacobi_formula_values.1,
    (fermatCubicJacobi_formula_exact 2 (by decide)).trans fermatCubicJacobi_formula_values.2,
    fermatCubic7_projective_counts.2.1,fermatCubic7_projective_counts.2.2⟩

#check fermatCubicJacobi_omega_four
#print axioms fermatCubicJacobi_omega_four
#check fermatCubicJacobi_root_expansion
#print axioms fermatCubicJacobi_root_expansion
#check fermatCubicJacobi_products
#print axioms fermatCubicJacobi_products
#check fermatCubicJacobi_rescale
#print axioms fermatCubicJacobi_rescale
#check fermatCubicJacobi_mixed
#print axioms fermatCubicJacobi_mixed
#check fermatCubicJacobi_same
#print axioms fermatCubicJacobi_same
#check fermatCubicJacobi_affine
#print axioms fermatCubicJacobi_affine
#check fermatCubicJacobi_projective
#print axioms fermatCubicJacobi_projective
#check fermatCubicJacobiFormula
#print axioms fermatCubicJacobiFormula
#check fermatCubicJacobi_formula_exact
#print axioms fermatCubicJacobi_formula_exact
#check fermatCubicJacobi_formula_values
#print axioms fermatCubicJacobi_formula_values
#check fermatCubicJacobi_compare
#print axioms fermatCubicJacobi_compare

end MathLibrary.ClassicalNumberTheory
