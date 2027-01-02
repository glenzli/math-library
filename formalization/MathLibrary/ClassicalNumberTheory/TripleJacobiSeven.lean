import MathLibrary.ClassicalNumberTheory.DiagonalProjectiveCubicSurface
import MathLibrary.ClassicalNumberTheory.GaussTrivialCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exercise43.5: the actual three-variable Jacobi sum in F₇, including
the exceptional zero-sum slice and the erroneous trivial-denominator
value. Only the specified textbook finite-field case is asserted. -/

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Actual ordered triples of elements of the source prime field.
Math Workspace anchor: h-e041cfbec72d845c -/
abbrev TripleJacobiVector := ZMod 7 × ZMod 7 × ZMod 7

/-- Genuine set of triples whose actual coordinate sum equals t.
Math Workspace anchor: h-e041cfbec72d845c -/
def tripleJacobiSlice (t : ZMod 7) : Finset TripleJacobiVector :=
  Finset.univ.filter (fun v => v.1+v.2.1+v.2.2=t)

/-- Actual product of the three native character values.
Math Workspace anchor: h-e041cfbec72d845c -/
noncomputable def tripleJacobiWeight (χ : MulChar (ZMod 7) ℂ) (v : TripleJacobiVector) :
    ℂ := χ v.1*χ v.2.1*χ v.2.2

/-- The actual constrained sum C(t), including the zero-sum slice.
Math Workspace anchor: h-e041cfbec72d845c -/
noncomputable def tripleJacobiC (χ : MulChar (ZMod 7) ℂ) (t : ZMod 7) : ℂ :=
  ∑ v ∈ tripleJacobiSlice t,tripleJacobiWeight χ v

/-- The literal ternary Jacobi sum of the source is C(1).
Math Workspace anchor: h-e041cfbec72d845c -/
noncomputable def tripleJacobiJ (χ : MulChar (ZMod 7) ℂ) : ℂ := tripleJacobiC χ 1

/-- The third field value is uniquely determined by the two chosen
coordinates. The reindexing is a genuine finite bijection onto the
original constrained triple set.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_double (χ : MulChar (ZMod 7) ℂ) (t : ZMod 7) :
    tripleJacobiC χ t=∑ x : ZMod 7,∑ y : ZMod 7,χ x*χ y*χ (t-x-y) := by
  unfold tripleJacobiC
  rw [←Fintype.sum_prod_type' (fun x y : ZMod 7 => χ x*χ y*χ (t-x-y))]
  symm
  apply Finset.sum_nbij (fun v : ZMod 7 × ZMod 7 => (v.1,v.2,t-v.1-v.2))
  · intro v _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    ring
  · intro a _ b _ h
    have h1 : a.1=b.1 := congrArg (fun q : TripleJacobiVector => q.1) h
    have h2 : a.2=b.2 := congrArg (fun q : TripleJacobiVector => q.2.1) h
    exact Prod.ext h1 h2
  · intro v hv
    obtain ⟨_,ht⟩ := Finset.mem_filter.mp hv
    refine ⟨(v.1,v.2.1),Finset.mem_univ _,?_⟩
    change (v.1,(v.2.1,t-v.1-v.2.1))=v
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change t-v.1-v.2.1=v.2.2
        rw [←ht]
        ring
  · intro v _
    rfl

/-- An actual cubic native character has cube one and is nontrivial;
the source assumption is exactly order three.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_character (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    χ^3=1 ∧ χ≠1 := by
  refine ⟨(diagonalCubic_power_one_iff χ hχ 3).mpr dvd_rfl,?_⟩
  intro h
  rw [h,orderOf_one] at hχ
  omega

/-- The exact scaling law for each of the six nonzero field elements:
because the total character is trivial, all nonzero slices equal J.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_nonzero (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3)
    (t : ZMod 7) (ht : t≠0) : tripleJacobiC χ t=tripleJacobiJ χ := by
  have h3 := diagonalCubic_char_value_cube χ hχ t ht
  rw [tripleJacobi_double χ t,tripleJacobiJ,tripleJacobi_double χ 1]
  calc
    _ = ∑ x : ZMod 7,∑ y : ZMod 7,χ (t*x)*χ y*χ (t-t*x-y) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ t ht)
        (fun x : ZMod 7 => ∑ y : ZMod 7,χ x*χ y*χ (t-x-y))).symm
    _ = ∑ x : ZMod 7,∑ y : ZMod 7,χ (t*x)*χ (t*y)*χ (t-t*x-t*y) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Equiv.mulLeft₀ t ht)
        (fun y : ZMod 7 => χ (t*x)*χ y*χ (t-t*x-y))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [show t-t*x-t*y=t*(1-x-y) by ring,map_mul,map_mul,map_mul]
      calc
        _ = (χ t)^3*(χ x*χ y*χ (1-x-y)) := by ring
        _ = _ := by rw [h3,one_mul]

/-- Actual product of three full finite sums is the sum over all ordered
triples. This algebraic reindexing works for both the bare and additive
weighted character factors used below.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_product_sum (f : ZMod 7 → ℂ) :
    (∑ v : TripleJacobiVector,f v.1*f v.2.1*f v.2.2)=(∑ x,f x)^3 := by
  have hp :
      (∑ u : ZMod 7×ZMod 7,f u.1*f u.2)=(∑ x,f x)*(∑ y,f y) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  calc
    _ = ∑ v : TripleJacobiVector,f v.1*(f v.2.1*f v.2.2) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = (∑ x,f x)*(∑ u : ZMod 7×ZMod 7,f u.1*f u.2) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    _ = _ := by rw [hp]; ring

/-- The actual total of all seven constrained slices vanishes for the
nontrivial character: partition the genuine triple domain by its sum.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_total_zero (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    (∑ t : ZMod 7,tripleJacobiC χ t)=0 := by
  unfold tripleJacobiC tripleJacobiSlice
  rw [Finset.sum_fiberwise Finset.univ (fun v : TripleJacobiVector => v.1+v.2.1+v.2.2)]
  simp only [tripleJacobiWeight]
  rw [tripleJacobi_product_sum,MulChar.sum_eq_zero_of_ne_one (tripleJacobi_character χ hχ).2]
  norm_num

/-- The total over the six actual nonzero values is precisely six J.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_nonzero_total (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    (∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0,tripleJacobiC χ t)=
      6*tripleJacobiJ χ := by
  calc
    _ = ∑ _t ∈ (Finset.univ : Finset (ZMod 7)).erase 0,tripleJacobiJ χ := by
      apply Finset.sum_congr rfl
      intro t ht
      exact tripleJacobi_nonzero χ hχ t (Finset.mem_erase.mp ht).1
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,show ((Finset.univ : Finset (ZMod 7)).erase 0).card=6 by decide]
      norm_num

/-- The actual zero-sum slice is −6J. It cannot be dropped in the
trivial-total-character case.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_zero_slice (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    tripleJacobiC χ 0= -6*tripleJacobiJ χ := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (ZMod 7))
    (tripleJacobiC χ) (Finset.mem_univ 0)
  rw [tripleJacobi_total_zero χ hχ,tripleJacobi_nonzero_total χ hχ] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

/-- Actual Gauss cube is the additive transform of all seven genuine
constrained character sums, not merely the nonzero ones.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_gauss_transform (χ : MulChar (ZMod 7) ℂ) :
    (gaussSum χ ZMod.stdAddChar)^3=
      ∑ t : ZMod 7,tripleJacobiC χ t*ZMod.stdAddChar t := by
  let total : TripleJacobiVector→ZMod 7 := fun v => v.1+v.2.1+v.2.2
  unfold gaussSum
  rw [←tripleJacobi_product_sum]
  calc
    _ = ∑ v : TripleJacobiVector,tripleJacobiWeight χ v*ZMod.stdAddChar (total v) := by
      apply Finset.sum_congr rfl
      intro v _
      unfold tripleJacobiWeight total
      rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
      ring
    _ = ∑ t : ZMod 7,∑ v ∈ tripleJacobiSlice t,
        tripleJacobiWeight χ v*ZMod.stdAddChar (total v) :=
      (Finset.sum_fiberwise Finset.univ total
        (fun v => tripleJacobiWeight χ v*ZMod.stdAddChar (total v))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      unfold tripleJacobiC
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      have he : total v=t := (Finset.mem_filter.mp hv).2
      rw [he]

/-- The nonzero part of that actual transform equals −J: the genuine
trivial-character Gauss sum equals the sum of additive values off zero
and is exactly negative one (established in the earlier exercise).
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_nonzero_transform (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    (∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0,tripleJacobiC χ t*ZMod.stdAddChar t)=
      -tripleJacobiJ χ := by
  calc
    _ = ∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0,tripleJacobiJ χ*ZMod.stdAddChar t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [tripleJacobi_nonzero χ hχ t (Finset.mem_erase.mp ht).1]
    _ = tripleJacobiJ χ*(∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0,ZMod.stdAddChar t) := by
      rw [Finset.mul_sum]
    _ = _ := by rw [←gaussTrivialTau_erase 7,gaussTrivialTau_value,mul_neg,mul_one]

/-- Exact exceptional source identity: the actual Gauss cube equals
−7J, hence the ternary Jacobi sum is −τ³/7. The separate contributions
from zero and nonzero slices are −6J and −J.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_exceptional (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    tripleJacobiJ χ= -(gaussSum χ ZMod.stdAddChar)^3/7 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (ZMod 7))
    (fun t => tripleJacobiC χ t*ZMod.stdAddChar t) (Finset.mem_univ 0)
  change tripleJacobiC χ 0*ZMod.stdAddChar (0:ZMod 7)+
    (∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0,tripleJacobiC χ t*ZMod.stdAddChar t)=
      ∑ t : ZMod 7,tripleJacobiC χ t*ZMod.stdAddChar t at h
  rw [AddChar.map_zero_eq_one,mul_one,tripleJacobi_zero_slice χ hχ,
    tripleJacobi_nonzero_transform χ hχ,←tripleJacobi_gauss_transform χ] at h
  rw [←h]
  ring

/-- Actual nontrivial Gauss modulus √7, and actual ternary Jacobi norm
√7, derived from the exceptional identity rather than the false
nontrivial-product denominator.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_norm (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    ‖gaussSum χ ZMod.stdAddChar‖=Real.sqrt 7 ∧ ‖tripleJacobiJ χ‖=Real.sqrt 7 := by
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖=Real.sqrt 7 := by
    simpa only [Nat.cast_ofNat] using
      diagonalCubic_gauss_norm 7 χ (tripleJacobi_character χ hχ).2
  refine ⟨hτ,?_⟩
  rw [tripleJacobi_exceptional χ hχ,norm_div,norm_neg,Complex.norm_pow,hτ,
    show ‖(7:ℂ)‖=(7:ℝ) by norm_num]
  have hs : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
  calc
    _ = ((Real.sqrt 7)^2*Real.sqrt 7)/7 := by ring
    _ = _ := by rw [hs]; ring

/-- The actual zero slice is genuinely nonzero, rather than merely a
potential correction. This is the exact reason the normal denominator
rule does not apply.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_zero_nonzero (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    tripleJacobiC χ 0≠0 := by
  rw [tripleJacobi_zero_slice χ hχ]
  apply mul_ne_zero (by norm_num)
  intro h
  have hn := (tripleJacobi_norm χ hχ).2
  rw [h,norm_zero] at hn
  exact (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<7)).ne' hn.symm

/-- The expression obtained by misusing the nontrivial-product formula
uses the actual trivial Gauss denominator −1 and has norm 7√7, not √7.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_wrong_denominator (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    gaussSum (χ^3) ZMod.stdAddChar= -1 ∧
    ‖(gaussSum χ ZMod.stdAddChar)^3/gaussSum (χ^3) ZMod.stdAddChar‖=7*Real.sqrt 7 ∧
    (gaussSum χ ZMod.stdAddChar)^3/gaussSum (χ^3) ZMod.stdAddChar≠tripleJacobiJ χ := by
  have hd : gaussSum (χ^3) ZMod.stdAddChar= -1 := by
    rw [(tripleJacobi_character χ hχ).1]
    exact gaussTrivialTau_value 7
  have hn : ‖(gaussSum χ ZMod.stdAddChar)^3/gaussSum (χ^3) ZMod.stdAddChar‖=
      7*Real.sqrt 7 := by
    rw [hd,norm_div,norm_neg,norm_one,div_one,Complex.norm_pow,(tripleJacobi_norm χ hχ).1]
    have hs : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
    rw [pow_succ,hs]
  refine ⟨hd,hn,?_⟩
  intro he
  rw [he,(tripleJacobi_norm χ hχ).2] at hn
  have hpos : 0<Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- Complete original Exercise43.5: the native cubic character premise,
actual exceptional ternary Jacobi value and norm, genuine nonzero zero
slice, and actual invalid denominator with its different modulus.
Math Workspace anchor: h-e041cfbec72d845c -/
theorem tripleJacobi_ex43_5 (χ : MulChar (ZMod 7) ℂ) (hχ : orderOf χ=3) :
    χ^3=1 ∧ χ≠1 ∧
    tripleJacobiJ χ= -(gaussSum χ ZMod.stdAddChar)^3/7 ∧
    ‖gaussSum χ ZMod.stdAddChar‖=Real.sqrt 7 ∧ ‖tripleJacobiJ χ‖=Real.sqrt 7 ∧
    tripleJacobiC χ 0= -6*tripleJacobiJ χ ∧ tripleJacobiC χ 0≠0 ∧
    gaussSum (χ^3) ZMod.stdAddChar= -1 ∧
    ‖(gaussSum χ ZMod.stdAddChar)^3/gaussSum (χ^3) ZMod.stdAddChar‖=7*Real.sqrt 7 ∧
    (gaussSum χ ZMod.stdAddChar)^3/gaussSum (χ^3) ZMod.stdAddChar≠tripleJacobiJ χ := by
  exact ⟨(tripleJacobi_character χ hχ).1,(tripleJacobi_character χ hχ).2,
    tripleJacobi_exceptional χ hχ,(tripleJacobi_norm χ hχ).1,(tripleJacobi_norm χ hχ).2,
    tripleJacobi_zero_slice χ hχ,tripleJacobi_zero_nonzero χ hχ,tripleJacobi_wrong_denominator χ hχ⟩

#check TripleJacobiVector
#print axioms TripleJacobiVector
#check tripleJacobiSlice
#print axioms tripleJacobiSlice
#check tripleJacobiWeight
#print axioms tripleJacobiWeight
#check tripleJacobiC
#print axioms tripleJacobiC
#check tripleJacobiJ
#print axioms tripleJacobiJ
#check tripleJacobi_double
#print axioms tripleJacobi_double
#check tripleJacobi_character
#print axioms tripleJacobi_character
#check tripleJacobi_nonzero
#print axioms tripleJacobi_nonzero
#check tripleJacobi_product_sum
#print axioms tripleJacobi_product_sum
#check tripleJacobi_total_zero
#print axioms tripleJacobi_total_zero
#check tripleJacobi_nonzero_total
#print axioms tripleJacobi_nonzero_total
#check tripleJacobi_zero_slice
#print axioms tripleJacobi_zero_slice
#check tripleJacobi_gauss_transform
#print axioms tripleJacobi_gauss_transform
#check tripleJacobi_nonzero_transform
#print axioms tripleJacobi_nonzero_transform
#check tripleJacobi_exceptional
#print axioms tripleJacobi_exceptional
#check tripleJacobi_norm
#print axioms tripleJacobi_norm
#check tripleJacobi_zero_nonzero
#print axioms tripleJacobi_zero_nonzero
#check tripleJacobi_wrong_denominator
#print axioms tripleJacobi_wrong_denominator
#check tripleJacobi_ex43_5
#print axioms tripleJacobi_ex43_5

end MathLibrary.ClassicalNumberTheory
