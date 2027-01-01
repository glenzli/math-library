import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The source's complete actual nonzero-square list in F11.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_square_classes (x : ZMod 11) (hx : x≠0) :
    IsSquare x ↔ x=1∨x=3∨x=4∨x=5∨x=9 := by
  rw [isSquare_iff_exists_sq]
  exact (show ∀ y : ZMod 11, y≠0 →
    ((∃ z : ZMod 11, y=z^2) ↔ y=1∨y=3∨y=4∨y=5∨y=9) from by decide) x hx

/-- Actual negative one is 10 and is not a square in the original field;
therefore its actual native quadratic character equals -1.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_negative_one :
    (-1:ZMod 11)=10 ∧ ¬IsSquare (-1:ZMod 11) ∧ quadraticChar (ZMod 11) (-1)= -1 := by
  have he : (-1:ZMod 11)=10 := by decide
  have hn : ¬IsSquare (-1:ZMod 11) := by
    intro hs
    exact (show ¬((-1:ZMod 11)=1∨(-1:ZMod 11)=3∨(-1:ZMod 11)=4∨(-1:ZMod 11)=5∨(-1:ZMod 11)=9)
      from by decide) ((jacobi11_square_classes (-1) (by decide)).mp hs)
  exact ⟨he,hn,quadraticChar_neg_one_iff_not_isSquare.mpr hn⟩

/-- The actual source trivial multiplicative character is the native
zero-extended one, not a constant-one function at the zero element.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_trivial_convention :
    (1:MulChar (ZMod 11) ℂ) 0=0 ∧
    ∀ x : ZMod 11, x≠0 → (1:MulChar (ZMod 11) ℂ) x=1 := by
  exact ⟨(1:MulChar (ZMod 11) ℂ).map_zero,fun x hx =>
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)⟩

/-- Native complex quadratic character, canonically embedded from the
actual integer-valued native quadratic character.
Math Workspace anchor: h-2aba2dea9774b69c -/
noncomputable def jacobi11QuadraticChar : MulChar (ZMod 11) ℂ :=
  (quadraticChar (ZMod 11)).ringHomComp (Int.castRingHom ℂ)

/-- The true complex character is nontrivial and is its own inverse, and
the actual negative-one value is -1.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_character_properties :
    jacobi11QuadraticChar≠1 ∧ jacobi11QuadraticChar⁻¹=jacobi11QuadraticChar ∧
    jacobi11QuadraticChar (-1)= -1 := by
  have hodd : ringChar (ZMod 11)≠2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hn := quadraticChar_ne_one hodd
  have hq : jacobi11QuadraticChar.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod 11)).comp (Int.castRingHom ℂ)
  refine ⟨?_,hq.inv,?_⟩
  · unfold jacobi11QuadraticChar
    exact (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).2 hn
  · rw [jacobi11QuadraticChar,MulChar.ringHomComp_apply,jacobi11_negative_one.2.2,map_neg,map_one]

/-- Inverse character really equals the pointwise complex conjugate of
the source quadratic character, at all elements including zero.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_inverse_conj (x : ZMod 11) :
    jacobi11QuadraticChar⁻¹ x=conj (jacobi11QuadraticChar x) := by
  rw [jacobi11_character_properties.2.1,jacobi11QuadraticChar,MulChar.ringHomComp_apply]
  change ((quadraticChar (ZMod 11) x:ℤ):ℂ)=conj ((quadraticChar (ZMod 11) x:ℤ):ℂ)
  rw [map_intCast]

/-- Actual value of the true native Jacobi sum of two trivial characters:
F11 has 11 elements, and its zero and one contributions are excluded.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_trivial_trivial :
    jacobiSum (1:MulChar (ZMod 11) ℂ) 1=9 := by
  rw [jacobiSum_one_one,ZMod.card]
  norm_num

/-- Arbitrary native complex nontrivial character: exact one-trivial
exception, with nontriviality explicitly required as in the source.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_trivial_nontrivial (χ : MulChar (ZMod 11) ℂ) (hχ : χ≠1) :
    jacobiSum 1 χ= -1 :=
  jacobiSum_one_nontrivial hχ

/-- The native inverse-character exception for the actual quadratic
character; the inverse is genuinely the source conjugate and equals
the same character, not a square-root cancellation case.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_inverse_values :
    jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar⁻¹=1 ∧
      jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar=1 := by
  have h : jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar⁻¹=1 := by
    rw [jacobiSum_nontrivial_inv jacobi11_character_properties.1,
      jacobi11_character_properties.2.2,neg_neg]
  exact ⟨h,(congrArg (jacobiSum jacobi11QuadraticChar)
      jacobi11_character_properties.2.1.symm).trans h⟩

/-- All exact values requested by the source (including any nontrivial
second character for the middle value), without treating it as trivial.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_exception_values (χ : MulChar (ZMod 11) ℂ) (hχ : χ≠1) :
    jacobiSum (1:MulChar (ZMod 11) ℂ) 1=9 ∧ jacobiSum 1 χ= -1 ∧
      jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar⁻¹=1 :=
  ⟨jacobi11_trivial_trivial,jacobi11_trivial_nontrivial χ hχ,jacobi11_inverse_values.1⟩

/-- True norms of the three native exceptional values are 9,1,1, each
different from the normal square-root-of-11 magnitude.
Math Workspace anchor: h-2aba2dea9774b69c -/
theorem jacobi11_exception_norms (χ : MulChar (ZMod 11) ℂ) (hχ : χ≠1) :
    ‖jacobiSum (1:MulChar (ZMod 11) ℂ) 1‖=9 ∧ ‖jacobiSum 1 χ‖=1 ∧
      ‖jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar⁻¹‖=1 ∧
      ‖jacobiSum (1:MulChar (ZMod 11) ℂ) 1‖≠Real.sqrt 11 ∧
      ‖jacobiSum 1 χ‖≠Real.sqrt 11 ∧
      ‖jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar⁻¹‖≠Real.sqrt 11 := by
  have h9 : (9:ℝ)≠Real.sqrt 11 := by
    intro h
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤11)
    rw [←h] at hs
    norm_num at hs
  have h1 : (1:ℝ)≠Real.sqrt 11 := by
    intro h
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤11)
    rw [←h] at hs
    norm_num at hs
  have hv9 : ‖jacobiSum (1:MulChar (ZMod 11) ℂ) 1‖=9 := by
    rw [jacobi11_trivial_trivial,Complex.norm_ofNat]
  have hv1 : ‖jacobiSum 1 χ‖=1 := by
    rw [jacobi11_trivial_nontrivial χ hχ,norm_neg,norm_one]
  have hv2 : ‖jacobiSum jacobi11QuadraticChar jacobi11QuadraticChar⁻¹‖=1 := by
    rw [jacobi11_inverse_values.1,norm_one]
  exact ⟨hv9,hv1,hv2,hv9.symm ▸ h9,hv1.symm ▸ h1,hv2.symm ▸ h1⟩

#check jacobi11_square_classes
#print axioms jacobi11_square_classes
#check jacobi11_negative_one
#print axioms jacobi11_negative_one
#check jacobi11_trivial_convention
#print axioms jacobi11_trivial_convention
#check jacobi11QuadraticChar
#print axioms jacobi11QuadraticChar
#check jacobi11_character_properties
#print axioms jacobi11_character_properties
#check jacobi11_inverse_conj
#print axioms jacobi11_inverse_conj
#check jacobi11_trivial_trivial
#print axioms jacobi11_trivial_trivial
#check jacobi11_trivial_nontrivial
#print axioms jacobi11_trivial_nontrivial
#check jacobi11_inverse_values
#print axioms jacobi11_inverse_values
#check jacobi11_exception_values
#print axioms jacobi11_exception_values
#check jacobi11_exception_norms
#print axioms jacobi11_exception_norms

end MathLibrary.ClassicalNumberTheory
