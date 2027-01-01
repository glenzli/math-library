import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def quarticPhaseIndex (x : ZMod 5) : ℕ :=
  if x=1 then 0 else if x=2 then 1 else if x=4 then 2 else 3

private theorem quarticIndex_mul :
    ∀ x y : ZMod 5, x≠0 → y≠0 →
      quarticPhaseIndex (x*y)=(quarticPhaseIndex x+quarticPhaseIndex y)%4 := by decide

private noncomputable def quarticValue (x : ZMod 5) : ℂ :=
  if x=0 then 0 else I^quarticPhaseIndex x

/-- The actual native multiplicative character on F5. The finite exponent
table is proved multiplicatively compatible, with the nonunit mapped to zero.
Math Workspace anchor: h-63cb4138b3c52dbd -/
noncomputable def quartic5Char : MulChar (ZMod 5) ℂ where
  toFun := quarticValue
  map_one' := by
    unfold quarticValue
    rw [if_neg (by decide : (1:ZMod 5)≠0),show quarticPhaseIndex 1=0 by decide,pow_zero]
  map_mul' := by
    intro x y
    by_cases hx : x=0
    · simp [quarticValue,hx]
    by_cases hy : y=0
    · simp [quarticValue,hy]
    unfold quarticValue
    rw [if_neg (mul_ne_zero hx hy),if_neg hx,if_neg hy,quarticIndex_mul x y hx hy,
      ←Complex.I_pow_eq_pow_mod,pow_add]
  map_nonunit' := by
    intro x hx
    have hz : x=0 := by
      by_contra h
      exact hx (isUnit_iff_ne_zero.mpr h)
    simp [quarticValue,hz]

/-- The standard actual additive character of the original F5.
Math Workspace anchor: h-63cb4138b3c52dbd -/
noncomputable def quartic5Psi : AddChar (ZMod 5) ℂ := ZMod.stdAddChar

/-- The original additive exponent is represented by its true complex exponential.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_additive_formula (j : ℤ) :
    quartic5Psi (j:ZMod 5) = Complex.exp (2*Real.pi*I*j/5) := by
  simpa only [quartic5Psi] using (ZMod.stdAddChar_coe (N:=5) j)

/-- The actual four powers of the generator two and the exhaustive unit group.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_generator :
    (2:ZMod 5)^0=1 ∧ (2:ZMod 5)^1=2 ∧ (2:ZMod 5)^2=4 ∧ (2:ZMod 5)^3=3 ∧
    (2:ZMod 5)^4=1 ∧
    (∀ x : ZMod 5, x≠0 → ∃ k : Fin 4, (2:ZMod 5)^(k:ℕ)=x) := by decide

/-- Values of the actual character on every field element, in particular χ(2)=i.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_values :
    quartic5Char 0=0 ∧ quartic5Char 1=1 ∧ quartic5Char 2=I ∧
    quartic5Char 3= -I ∧ quartic5Char 4= -1 := by
  refine ⟨quartic5Char.map_zero,quartic5Char.map_one,?_,?_,?_⟩
  · change quarticValue 2=I
    rw [quarticValue,if_neg (by decide : (2:ZMod 5)≠0),show quarticPhaseIndex 2=1 by decide,pow_one]
  · change quarticValue 3= -I
    rw [quarticValue,if_neg (by decide : (3:ZMod 5)≠0),show quarticPhaseIndex 3=3 by decide,Complex.I_pow_three]
  · change quarticValue 4= -1
    rw [quarticValue,if_neg (by decide : (4:ZMod 5)≠0),show quarticPhaseIndex 4=2 by decide,Complex.I_sq]

/-- Its value at the actual negative one, and proof it is nontrivial.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_neg_one_nontrivial : quartic5Char (-1)= -1 ∧ quartic5Char≠1 := by
  constructor
  · rw [show (-1:ZMod 5)=4 by decide,quartic5_values.2.2.2.2]
  · intro h
    have hh : I=(1:ℂ) := calc
      I=quartic5Char 2 := quartic5_values.2.2.1.symm
      _=(1:MulChar (ZMod 5) ℂ) 2 := congrArg (fun χ : MulChar (ZMod 5) ℂ => χ 2) h
      _=1 := MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (2:ZMod 5)≠0))
    have hIm := congrArg Complex.im hh
    norm_num at hIm

/-- Every nonzero original field element maps to the actual complex unit circle.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_unit_norm (x : ZMod 5) (hx : x≠0) : ‖quartic5Char x‖=1 := by
  change ‖quarticValue x‖=1
  rw [quarticValue,if_neg hx,norm_pow,Complex.norm_I,one_pow]

/-- The inverse character agrees with the genuine complex-conjugate character
on the whole field, explicitly including the zero field element.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_conjugate (x : ZMod 5) : quartic5Char⁻¹ x=conj (quartic5Char x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : x=0
  · rw [hx,quartic5Char.map_zero]
    simp
  · rw [Complex.inv_def,Complex.normSq_eq_norm_sq,quartic5_unit_norm x hx]
    simp

private theorem quartic5_additive_conjugate (x : ZMod 5) : quartic5Psi⁻¹ x=conj (quartic5Psi x) := by
  rw [AddChar.inv_apply',quartic5Psi,ZMod.stdAddChar_apply]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle x)

/-- The true native Gauss sum with the two above characters.
Math Workspace anchor: h-63cb4138b3c52dbd -/
noncomputable def quartic5Tau : ℂ := gaussSum quartic5Char quartic5Psi

/-- The true sum for the complex-conjugate multiplicative character with the
same original additive character (not its conjugate).
Math Workspace anchor: h-63cb4138b3c52dbd -/
noncomputable def quartic5TauBar : ℂ := gaussSum quartic5Char⁻¹ quartic5Psi

/-- The conjugate of the actual Gauss sum, with both factors conjugated
pointwise, is the native sum with both inverse characters.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_conjugate_sum : conj quartic5Tau = gaussSum quartic5Char⁻¹ quartic5Psi⁻¹ := by
  unfold quartic5Tau gaussSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul,←quartic5_conjugate,←quartic5_additive_conjugate]

private theorem quartic5_product_inverse :
    quartic5Tau * gaussSum quartic5Char⁻¹ quartic5Psi⁻¹=5 := by
  have hp : quartic5Psi.IsPrimitive := ZMod.isPrimitive_stdAddChar 5
  have h := gaussSum_mul_gaussSum_eq_card quartic5_neg_one_nontrivial.2 hp
  change quartic5Tau * gaussSum quartic5Char⁻¹ quartic5Psi⁻¹ = ((Fintype.card (ZMod 5)):ℂ) at h
  rw [ZMod.card] at h
  exact h

/-- Exact complex modulus of the actual Gauss sum for the specified χ(2)=i.
The genuine primitive/nontrivial hypotheses of Mathlib's product identity
are verified rather than assumed.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_tau_norm : ‖quartic5Tau‖=Real.sqrt 5 := by
  have h := quartic5_product_inverse
  rw [←quartic5_conjugate_sum,Complex.mul_conj] at h
  have hs : Complex.normSq quartic5Tau=5 := by exact_mod_cast h
  rw [Complex.norm_def,hs]

/-- The product with the complex-conjugate multiplicative character and the
same additive character is exactly −5.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_tau_product : quartic5Tau*quartic5TauBar= -5 := by
  have hflip := mul_gaussSum_inv_eq_gaussSum quartic5Char⁻¹ quartic5Psi
  have hneg : quartic5Char⁻¹ (-1)= -1 := by
    rw [quartic5_conjugate,quartic5_neg_one_nontrivial.1]
    simp
  calc
    quartic5Tau*quartic5TauBar =
        quartic5Tau*(quartic5Char⁻¹ (-1)*gaussSum quartic5Char⁻¹ quartic5Psi⁻¹) := by
      rw [quartic5TauBar,hflip]
    _ = (-1)*(quartic5Tau*gaussSum quartic5Char⁻¹ quartic5Psi⁻¹) := by
      rw [hneg,mul_left_comm]
    _ = -5 := by rw [quartic5_product_inverse,neg_one_mul]

/-- The actual reindexed Gauss sum replacing x by 2x in the additive factor
is exactly −i times the original sum.
Math Workspace anchor: h-63cb4138b3c52dbd -/
theorem quartic5_shift :
    (∑ x : ZMod 5, quartic5Char x * quartic5Psi (2*x)) = -I*quartic5Tau := by
  let u : (ZMod 5)ˣ := Units.mk0 (2:ZMod 5) (by decide)
  have h := gaussSum_mulShift quartic5Char quartic5Psi u
  change quartic5Char 2 * gaussSum quartic5Char (AddChar.mulShift quartic5Psi 2)=quartic5Tau at h
  rw [quartic5_values.2.2.1] at h
  have hh : gaussSum quartic5Char (AddChar.mulShift quartic5Psi 2) = -I*quartic5Tau := calc
    _ = (-I*I)*gaussSum quartic5Char (AddChar.mulShift quartic5Psi 2) := by rw [neg_mul,Complex.I_mul_I,neg_neg,one_mul]
    _ = -I*quartic5Tau := by rw [mul_assoc,h]
  simpa only [gaussSum,AddChar.mulShift_apply] using hh

#check quartic5Char
#print axioms quartic5Char
#check quartic5Psi
#print axioms quartic5Psi
#check quartic5_additive_formula
#print axioms quartic5_additive_formula
#check quartic5_generator
#print axioms quartic5_generator
#check quartic5_values
#print axioms quartic5_values
#check quartic5_neg_one_nontrivial
#print axioms quartic5_neg_one_nontrivial
#check quartic5_unit_norm
#print axioms quartic5_unit_norm
#check quartic5_conjugate
#print axioms quartic5_conjugate
#check quartic5Tau
#print axioms quartic5Tau
#check quartic5TauBar
#print axioms quartic5TauBar
#check quartic5_conjugate_sum
#print axioms quartic5_conjugate_sum
#check quartic5_tau_norm
#print axioms quartic5_tau_norm
#check quartic5_tau_product
#print axioms quartic5_tau_product
#check quartic5_shift
#print axioms quartic5_shift

end MathLibrary.ClassicalNumberTheory
