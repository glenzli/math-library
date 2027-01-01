import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Exactly the source complex omega = exp(2πi/3), not a formal
uninterpreted symbol.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
noncomputable def cubicJacobiOmega : ℂ := Complex.exp (2*Real.pi*I/3)

/-- Genuine primitive third root of unity in the complex numbers.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobiOmega_primitive : IsPrimitiveRoot cubicJacobiOmega 3 := by
  simpa only [cubicJacobiOmega,Nat.cast_ofNat] using
    (Complex.isPrimitiveRoot_exp 3 (by decide))

/-- Actual root relation, complex conjugation, and unit length.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobiOmega_properties :
    cubicJacobiOmega^3=1 ∧ cubicJacobiOmega^2+cubicJacobiOmega+1=0 ∧
      conj cubicJacobiOmega=cubicJacobiOmega^2 ∧ ‖cubicJacobiOmega‖=1 := by
  have hp := cubicJacobiOmega_primitive
  have h3 := hp.pow_eq_one
  have hn := hp.norm'_eq_one (by decide)
  have hm : (cubicJacobiOmega-1)*(cubicJacobiOmega^2+cubicJacobiOmega+1)=0 := by
    calc
      _ = cubicJacobiOmega^3-1 := by ring
      _ = _ := by rw [h3,sub_self]
  have hsum : cubicJacobiOmega^2+cubicJacobiOmega+1=0 :=
    (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hp.ne_one (by decide)))
  refine ⟨h3,hsum,?_,hn⟩
  apply mul_left_cancel₀ (a:=cubicJacobiOmega) (hp.ne_zero (by decide))
  calc
    _ = (1:ℂ) := by
      simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]
    _ = _ := by rw [←pow_succ',h3]

private def cubicJacobiIndex (x : ZMod 7) : ℕ :=
  if x=1∨x=6 then 0 else if x=3∨x=4 then 1 else 2

private theorem cubicJacobiIndex_mul :
    ∀ x y : ZMod 7, x≠0 → y≠0 →
      cubicJacobiIndex (x*y)=(cubicJacobiIndex x+cubicJacobiIndex y)%3 := by decide

private noncomputable def cubicJacobiValue (x : ZMod 7) : ℂ :=
  if x=0 then 0 else cubicJacobiOmega^cubicJacobiIndex x

/-- Actual native multiplicative character on the original F7, with
the zero extension and multiplicativity independently established.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
noncomputable def cubicJacobiChar : MulChar (ZMod 7) ℂ where
  toFun := cubicJacobiValue
  map_one' := by
    rw [cubicJacobiValue,if_neg (by decide : (1:ZMod 7)≠0),
      show cubicJacobiIndex 1=0 by decide,pow_zero]
  map_mul' := by
    intro x y
    by_cases hx : x=0
    · simp [cubicJacobiValue,hx]
    by_cases hy : y=0
    · simp [cubicJacobiValue,hy]
    unfold cubicJacobiValue
    rw [if_neg (mul_ne_zero hx hy),if_neg hx,if_neg hy,cubicJacobiIndex_mul x y hx hy,
      ← pow_eq_pow_mod _ cubicJacobiOmega_properties.1,pow_add]
  map_nonunit' := by
    intro x hx
    have hz : x=0 := by
      by_contra h
      exact hx (isUnit_iff_ne_zero.mpr h)
    simp [cubicJacobiValue,hz]

/-- The source generator's actual powers, and its full unit-group coverage.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_generator :
    (3:ZMod 7)^0=1 ∧ (3:ZMod 7)^1=3 ∧ (3:ZMod 7)^2=2 ∧
    (3:ZMod 7)^3=6 ∧ (3:ZMod 7)^4=4 ∧ (3:ZMod 7)^5=5 ∧
    (3:ZMod 7)^6=1 ∧
    (∀ x : ZMod 7, x≠0 → ∃ k : Fin 6, (3:ZMod 7)^(k:ℕ)=x) := by decide

/-- Complete source character table in generator-power order, including
the zero value. In particular actual χ(3)=omega.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_values :
    cubicJacobiChar 0=0 ∧ cubicJacobiChar 1=1 ∧ cubicJacobiChar 3=cubicJacobiOmega ∧
    cubicJacobiChar 2=cubicJacobiOmega^2 ∧ cubicJacobiChar 6=1 ∧
    cubicJacobiChar 4=cubicJacobiOmega ∧ cubicJacobiChar 5=cubicJacobiOmega^2 := by
  refine ⟨cubicJacobiChar.map_zero,cubicJacobiChar.map_one,?_,?_,?_,?_,?_⟩
  · change cubicJacobiValue 3=cubicJacobiOmega
    rw [cubicJacobiValue,if_neg (by decide : (3:ZMod 7)≠0),
      show cubicJacobiIndex 3=1 by decide,pow_one]
  · change cubicJacobiValue 2=cubicJacobiOmega^2
    rw [cubicJacobiValue,if_neg (by decide : (2:ZMod 7)≠0),
      show cubicJacobiIndex 2=2 by decide]
  · change cubicJacobiValue 6=1
    rw [cubicJacobiValue,if_neg (by decide : (6:ZMod 7)≠0),
      show cubicJacobiIndex 6=0 by decide,pow_zero]
  · change cubicJacobiValue 4=cubicJacobiOmega
    rw [cubicJacobiValue,if_neg (by decide : (4:ZMod 7)≠0),
      show cubicJacobiIndex 4=1 by decide,pow_one]
  · change cubicJacobiValue 5=cubicJacobiOmega^2
    rw [cubicJacobiValue,if_neg (by decide : (5:ZMod 7)≠0),
      show cubicJacobiIndex 5=2 by decide]

/-- The actual character has order three; both χ and χ² are nontrivial.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_character_order :
    cubicJacobiChar^3=1 ∧ cubicJacobiChar≠1 ∧ cubicJacobiChar^2≠1 := by
  refine ⟨?_,?_,?_⟩
  · ext x
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe]
    change (cubicJacobiValue (x:ZMod 7))^3=1
    rw [cubicJacobiValue,if_neg x.ne_zero,←pow_mul,Nat.mul_comm (cubicJacobiIndex (x:ZMod 7)) 3,
      pow_mul,cubicJacobiOmega_properties.1,one_pow]
  · intro h
    have he := congrArg (fun χ : MulChar (ZMod 7) ℂ => χ 3) h
    change cubicJacobiChar (3:ZMod 7)=(1:MulChar (ZMod 7) ℂ) 3 at he
    rw [cubicJacobi_values.2.2.1,MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (3:ZMod 7)≠0))] at he
    exact cubicJacobiOmega_primitive.ne_one (by decide) he
  · intro h
    have he := congrArg (fun χ : MulChar (ZMod 7) ℂ => χ 3) h
    change (cubicJacobiChar^2) (3:ZMod 7)=(1:MulChar (ZMod 7) ℂ) 3 at he
    rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),cubicJacobi_values.2.2.1,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (3:ZMod 7)≠0))] at he
    exact cubicJacobiOmega_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide) he

/-- For every actual input, the actual square character equals its
complex conjugate, including zero. This is not an independent choice of χ².
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_square_conj (x : ZMod 7) :
    (cubicJacobiChar^2) x=conj (cubicJacobiChar x) := by
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0)]
  by_cases hx : x=0
  · rw [hx,cubicJacobiChar.map_zero]
    simp
  change (cubicJacobiValue x)^2=conj (cubicJacobiValue x)
  rw [cubicJacobiValue,if_neg hx,map_pow,cubicJacobiOmega_properties.2.2.1]
  simp only [←pow_mul]
  rw [Nat.mul_comm]

/-- Actual Jacobi summand of a specified native character with itself.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
noncomputable def cubicJacobiTerm (χ : MulChar (ZMod 7) ℂ) (x : ZMod 7) : ℂ :=
  χ x*χ (1-x)

/-- True zero and one contributions for either character.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_endpoints (χ : MulChar (ZMod 7) ℂ) :
    cubicJacobiTerm χ 0=0 ∧ cubicJacobiTerm χ 1=0 := by
  constructor
  · rw [cubicJacobiTerm,χ.map_zero,zero_mul]
  · rw [cubicJacobiTerm,sub_self,χ.map_zero,mul_zero]

/-- All five nonzero-input terms of the original χ, precisely in source order.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_terms :
    cubicJacobiTerm cubicJacobiChar 2=cubicJacobiOmega^2 ∧
    cubicJacobiTerm cubicJacobiChar 3=1 ∧ cubicJacobiTerm cubicJacobiChar 4=cubicJacobiOmega^2 ∧
    cubicJacobiTerm cubicJacobiChar 5=1 ∧ cubicJacobiTerm cubicJacobiChar 6=cubicJacobiOmega^2 := by
  have hprod : (2:ZMod 7)*(1-2)=5 ∧ (3:ZMod 7)*(1-3)=1 ∧
      (4:ZMod 7)*(1-4)=2 ∧ (5:ZMod 7)*(1-5)=1 ∧ (6:ZMod 7)*(1-6)=5 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [cubicJacobiTerm,←map_mul,hprod.1,cubicJacobi_values.2.2.2.2.2.2]
  · rw [cubicJacobiTerm,←map_mul,hprod.2.1,map_one]
  · rw [cubicJacobiTerm,←map_mul,hprod.2.2.1,cubicJacobi_values.2.2.2.1]
  · rw [cubicJacobiTerm,←map_mul,hprod.2.2.2.1,map_one]
  · rw [cubicJacobiTerm,←map_mul,hprod.2.2.2.2,cubicJacobi_values.2.2.2.2.2.2]

/-- Exact pointwise conjugation of the two actual Jacobi summands.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_term_conj (x : ZMod 7) :
    cubicJacobiTerm (cubicJacobiChar^2) x=conj (cubicJacobiTerm cubicJacobiChar x) := by
  simp only [cubicJacobiTerm,cubicJacobi_square_conj,map_mul]

/-- The complete actual χ² contributions are the conjugates of the
original table, explicitly listing all five terms.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_squared_terms :
    cubicJacobiTerm (cubicJacobiChar^2) 2=cubicJacobiOmega ∧
    cubicJacobiTerm (cubicJacobiChar^2) 3=1 ∧ cubicJacobiTerm (cubicJacobiChar^2) 4=cubicJacobiOmega ∧
    cubicJacobiTerm (cubicJacobiChar^2) 5=1 ∧ cubicJacobiTerm (cubicJacobiChar^2) 6=cubicJacobiOmega := by
  have h : conj (cubicJacobiOmega^2)=cubicJacobiOmega := by
    rw [←cubicJacobiOmega_properties.2.2.1]
    simp
  simp only [cubicJacobi_term_conj,cubicJacobi_terms.1,cubicJacobi_terms.2.1,
    cubicJacobi_terms.2.2.1,cubicJacobi_terms.2.2.2.1,cubicJacobi_terms.2.2.2.2,h,map_one,
    and_self]

/-- The actual native full Jacobi sum equals the explicit five remaining
terms, by exact finite set equality and actual endpoint removal.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_sum_terms (χ : MulChar (ZMod 7) ℂ) :
    jacobiSum χ χ=cubicJacobiTerm χ 2+(cubicJacobiTerm χ 3+
      (cubicJacobiTerm χ 4+(cubicJacobiTerm χ 5+cubicJacobiTerm χ 6))) := by
  rw [jacobiSum_eq_sum_sdiff]
  change (∑ x ∈ ((Finset.univ:Finset (ZMod 7)) \ {0,1}), cubicJacobiTerm χ x)=_
  have h : ((Finset.univ:Finset (ZMod 7)) \ {0,1})={2,3,4,5,6} := by decide
  simp only [h,Finset.sum_insert (by decide : (2:ZMod 7)∉({3,4,5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (3:ZMod 7)∉({4,5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (4:ZMod 7)∉({5,6}:Finset (ZMod 7))),
    Finset.sum_insert (by decide : (5:ZMod 7)∉({6}:Finset (ZMod 7))),Finset.sum_singleton]

/-- Independent actual finite sums for the original and squared characters.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_sums :
    jacobiSum cubicJacobiChar cubicJacobiChar=2+3*cubicJacobiOmega^2 ∧
    jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)=2+3*cubicJacobiOmega := by
  constructor
  · rw [cubicJacobi_sum_terms,cubicJacobi_terms.1,cubicJacobi_terms.2.1,cubicJacobi_terms.2.2.1,
      cubicJacobi_terms.2.2.2.1,cubicJacobi_terms.2.2.2.2]
    ring
  · rw [cubicJacobi_sum_terms,cubicJacobi_squared_terms.1,cubicJacobi_squared_terms.2.1,
      cubicJacobi_squared_terms.2.2.1,cubicJacobi_squared_terms.2.2.2.1,cubicJacobi_squared_terms.2.2.2.2]
    ring

/-- The actual entire native sums are conjugate, proved by pointwise
conjugation under the finite sum.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_sum_conj :
    jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)=
      conj (jacobiSum cubicJacobiChar cubicJacobiChar) := by
  unfold jacobiSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [cubicJacobi_square_conj,map_mul]

/-- The product of the two actual sums equals seven, by the original
complex root relations, hence the original squared norm is seven.
Math Workspace anchor: h-9b2f3485f613e6b3 -/
theorem cubicJacobi_product :
    jacobiSum cubicJacobiChar cubicJacobiChar *
      jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)=7 ∧
    ‖jacobiSum cubicJacobiChar cubicJacobiChar‖^2=7 := by
  have hp : jacobiSum cubicJacobiChar cubicJacobiChar *
      jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)=7 := by
    rw [cubicJacobi_sums.1,cubicJacobi_sums.2]
    linear_combination 6*cubicJacobiOmega_properties.2.1+9*cubicJacobiOmega_properties.1
  refine ⟨hp,?_⟩
  rw [cubicJacobi_sum_conj,Complex.mul_conj] at hp
  have hs : Complex.normSq (jacobiSum cubicJacobiChar cubicJacobiChar)=7 := by exact_mod_cast hp
  rw [←Complex.normSq_eq_norm_sq,hs]

#check cubicJacobiOmega
#print axioms cubicJacobiOmega
#check cubicJacobiOmega_primitive
#print axioms cubicJacobiOmega_primitive
#check cubicJacobiOmega_properties
#print axioms cubicJacobiOmega_properties
#check cubicJacobiChar
#print axioms cubicJacobiChar
#check cubicJacobi_generator
#print axioms cubicJacobi_generator
#check cubicJacobi_values
#print axioms cubicJacobi_values
#check cubicJacobi_character_order
#print axioms cubicJacobi_character_order
#check cubicJacobi_square_conj
#print axioms cubicJacobi_square_conj
#check cubicJacobiTerm
#print axioms cubicJacobiTerm
#check cubicJacobi_endpoints
#print axioms cubicJacobi_endpoints
#check cubicJacobi_terms
#print axioms cubicJacobi_terms
#check cubicJacobi_term_conj
#print axioms cubicJacobi_term_conj
#check cubicJacobi_squared_terms
#print axioms cubicJacobi_squared_terms
#check cubicJacobi_sum_terms
#print axioms cubicJacobi_sum_terms
#check cubicJacobi_sums
#print axioms cubicJacobi_sums
#check cubicJacobi_sum_conj
#print axioms cubicJacobi_sum_conj
#check cubicJacobi_product
#print axioms cubicJacobi_product

end MathLibrary.ClassicalNumberTheory
