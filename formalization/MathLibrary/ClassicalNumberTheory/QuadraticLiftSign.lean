import MathLibrary.ClassicalNumberTheory.QuadraticLiftEulerWeights
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace MathLibrary.ClassicalNumberTheory

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- For an actual nontrivial quadratic multiplicative character and
a nontrivial additive character of the prime field, native Gauss-square
and the already verified degree-two lift fix the full complex sign.
Math Workspace anchor: h-6f4f71c489b99bec -/
theorem quadLiftSign_square_formula (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ≠1) (hq : χ.IsQuadratic)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) :
    (gaussSum χ ψ)^2 = χ (-1)*(p:ℂ) ∧
    quadLift_gauss p χ ψ = -(χ (-1)*(p:ℂ)) := by
  have hb := gaussSum_sq hχ hq (AddChar.IsPrimitive.of_ne_one hψ)
  rw [ZMod.card] at hb
  refine ⟨hb,?_⟩
  rw [quadLift_gauss_identity p χ ψ hψ,hb]

/-- The actual native quadratic character on every odd prime field,
viewed in ℂ, satisfies exactly the nontrivial and quadratic hypotheses.
Math Workspace anchor: h-6f4f71c489b99bec -/
theorem quadLiftSign_native_props (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    χ≠1 ∧ χ.IsQuadratic := by
  dsimp only
  have hn : quadraticChar (ZMod p)≠1 := quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])
  exact ⟨(MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).2 hn,
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)⟩

/-- The original lifted Gauss sum for the concrete native quadratic
character of any odd prime p is exactly −χ(−1)p.
Math Workspace anchor: h-6f4f71c489b99bec -/
theorem quadLiftSign_native_formula (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (hp : p≠2) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) :
    let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    quadLift_gauss p χ ψ = -(χ (-1)*(p:ℂ)) := by
  exact (quadLiftSign_square_formula p _ (quadLiftSign_native_props p hp).1
    (quadLiftSign_native_props p hp).2 ψ hψ).2

/-- The actual negative-one element of ZMod 3 is not a square. The
native complex-valued quadratic character therefore has value −1 there.
Math Workspace anchor: h-6f4f71c489b99bec -/
theorem quadLiftSign_three_minusOne :
    ¬IsSquare (-1:ZMod 3) ∧
    ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) (-1)= -1 := by
  have hn : ¬IsSquare (-1:ZMod 3) := by
    rintro ⟨x,hx⟩
    exact (show ∀ a : ZMod 3, (-1:ZMod 3)≠a*a from by decide) x hx
  refine ⟨hn,?_⟩
  rw [MulChar.ringHomComp_apply,quadraticChar_neg_one_iff_not_isSquare.mpr hn]
  norm_num

/-- The precise original value in the actual quadratic extension of F3
is +3, for every nontrivial additive character of the base field.
Math Workspace anchor: h-6f4f71c489b99bec -/
theorem quadLiftSign_three_value [Fintype (GaloisField 3 2)]
    (ψ : AddChar (ZMod 3) ℂ) (hψ : ψ≠1) :
    quadLift_gauss 3 ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) ψ=3 := by
  rw [quadLiftSign_native_formula 3 (by decide) ψ hψ,quadLiftSign_three_minusOne.2]
  norm_num

/-- In particular, the actual standard primitive additive phase on F3
with the canonical finite enumeration of its degree-two extension
gives precisely +3, not merely absolute value three.
Math Workspace anchor: h-6f4f71c489b99bec -/
theorem quadLiftSign_three_standard :
    letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
    quadLift_gauss 3 ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar=3 := by
  have hψ : (ZMod.stdAddChar (N:=3))≠1 := by
    have hp := (ZMod.isPrimitive_stdAddChar 3) (a:=(1:ZMod 3)) one_ne_zero
    simpa using hp
  letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  exact quadLiftSign_three_value _ hψ

#check quadLiftSign_square_formula
#print axioms quadLiftSign_square_formula
#check quadLiftSign_native_props
#print axioms quadLiftSign_native_props
#check quadLiftSign_native_formula
#print axioms quadLiftSign_native_formula
#check quadLiftSign_three_minusOne
#print axioms quadLiftSign_three_minusOne
#check quadLiftSign_three_value
#print axioms quadLiftSign_three_value
#check quadLiftSign_three_standard
#print axioms quadLiftSign_three_standard

end MathLibrary.ClassicalNumberTheory
