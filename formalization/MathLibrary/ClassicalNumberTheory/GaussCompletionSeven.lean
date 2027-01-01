import MathLibrary.ClassicalNumberTheory.QuadraticGaussSmall
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Exact values used in the original finite-field completion, including
the genuine polynomial identity for every element of the field.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_completion_identity :
    (4:ZMod 7)*2=1 ∧ (3:ZMod 7)^2=2 ∧
    (1:ZMod 7)-3^2/(4*2)=6 ∧
    (∀ x : ZMod 7, 2*x^2+3*x+1=2*(x+6)^2+6) := by decide

/-- Exhaustive nonzero square classification in the original field F7.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_nonzero_square_classes (x : ZMod 7) (hx : x≠0) :
    IsSquare x ↔ x=1 ∨ x=2 ∨ x=4 := by
  rw [isSquare_iff_exists_sq]
  exact (show ∀ y : ZMod 7, y≠0 →
    ((∃ z : ZMod 7, y=z^2) ↔ y=1 ∨ y=2 ∨ y=4) from by decide) x hx

/-- Actual values of the quadratic multiplicative character at 2 and −1.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_chi_values : gaussQuadraticChar 7 2=1 ∧ gaussQuadraticChar 7 (-1)= -1 := by
  have h2 := (gauss7_nonzero_square_classes 2 (by decide)).2 (Or.inr (Or.inl rfl))
  have hn : ¬IsSquare (-1:ZMod 7) := by
    intro h
    exact (show ¬((-1:ZMod 7)=1 ∨ (-1:ZMod 7)=2 ∨ (-1:ZMod 7)=4) from by decide)
      ((gauss7_nonzero_square_classes (-1) (by decide)).1 h)
  have hχ2 := (quadraticChar_one_iff_isSquare (by decide : (2:ZMod 7)≠0)).2 h2
  have hχn := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  constructor
  · rw [gaussQuadraticChar,MulChar.ringHomComp_apply,hχ2]
    norm_num
  · rw [gaussQuadraticChar,MulChar.ringHomComp_apply,hχn]
    norm_num

private theorem gauss7_char_odd : ringChar (ZMod 7)≠2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

/-- The number of actual roots of x²=y, including y=0, agrees with
1+χ(y); unrestricted Mathlib's native theorem is applied to F7 only.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_root_count (y : ZMod 7) :
    ((Finset.univ.filter (fun x : ZMod 7 => x^2=y)).card:ℂ)=gaussQuadraticChar 7 y+1 := by
  have h := quadraticChar_card_sqrts gauss7_char_odd y
  rw [Set.toFinset_setOf] at h
  rw [gaussQuadraticChar,MulChar.ringHomComp_apply]
  change ((Finset.univ.filter (fun x : ZMod 7 => x^2=y)).card:ℂ)=((quadraticChar (ZMod 7) y:ℤ):ℂ)+1
  exact_mod_cast h

/-- Actual additive orthogonality after the nonzero multiplicative shift 2.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_additive_zero : (∑ y : ZMod 7, ZMod.stdAddChar (2*y))=0 := by
  have h := AddChar.sum_mulShift (ψ:=ZMod.stdAddChar (N:=7)) (2:ZMod 7) (ZMod.isPrimitive_stdAddChar 7)
  simpa only [mul_comm,if_neg (by decide : (2:ZMod 7)≠0),Nat.cast_zero] using h

/-- The actual shift of the quadratic Gauss sum by 2 leaves it unchanged,
because the actual character value χ(2) equals one.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_quadratic_shift :
    (∑ y : ZMod 7, gaussQuadraticChar 7 y*ZMod.stdAddChar (2*y))=gaussQuadraticSum 7 := by
  let u : (ZMod 7)ˣ := Units.mk0 (2:ZMod 7) (by decide)
  have h := gaussSum_mulShift (gaussQuadraticChar 7) ZMod.stdAddChar u
  change gaussQuadraticChar 7 2*gaussSum (gaussQuadraticChar 7) (AddChar.mulShift ZMod.stdAddChar 2)=gaussQuadraticSum 7 at h
  rw [gauss7_chi_values.1,one_mul] at h
  simpa only [gaussSum,AddChar.mulShift_apply] using h

/-- Group the actual finite sum by the fibers of the square map and
apply the established exact additive and multiplicative sums.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_square_sum :
    (∑ x : ZMod 7, ZMod.stdAddChar (2*x^2))=gaussQuadraticSum 7 := by
  calc
    _ = ∑ y : ZMod 7, ∑ x ∈ Finset.univ.filter (fun x : ZMod 7 => x^2=y), ZMod.stdAddChar (2*y) :=
      (Finset.sum_fiberwise' Finset.univ (fun x : ZMod 7 => x^2)
        (fun y => (ZMod.stdAddChar (2*y):ℂ))).symm
    _ = ∑ y : ZMod 7, (gaussQuadraticChar 7 y+1)*ZMod.stdAddChar (2*y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_const,nsmul_eq_mul,gauss7_root_count]
    _ = (∑ y : ZMod 7, gaussQuadraticChar 7 y*ZMod.stdAddChar (2*y))+
        (∑ y : ZMod 7, ZMod.stdAddChar (2*y)) := by
      simp only [add_mul,one_mul,Finset.sum_add_distrib]
    _ = gaussQuadraticSum 7 := by rw [gauss7_additive_zero,add_zero,gauss7_quadratic_shift]

/-- The original complete finite sum, not a replacement expression.
Math Workspace anchor: h-2ee0f7fea5717994 -/
noncomputable def gauss7OriginalSum : ℂ :=
  ∑ x : ZMod 7, ZMod.stdAddChar (2*x^2+3*x+1)

/-- Concrete completion with the genuine translation bijection x ↦ x+6,
and exact coefficient ψ(6)=ζ⁶.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_completion :
    gauss7OriginalSum=ZMod.stdAddChar (6:ZMod 7)*gaussQuadraticSum 7 ∧
    ZMod.stdAddChar (6:ZMod 7)=gaussRoot 7^6 := by
  constructor
  · unfold gauss7OriginalSum
    calc
      _ = ∑ y : ZMod 7, ZMod.stdAddChar (2*y^2+6) :=
        Fintype.sum_bijective (fun x : ZMod 7 => x+6) (Equiv.addRight (6:ZMod 7)).bijective
          _ _ (fun x => congrArg ZMod.stdAddChar (gauss7_completion_identity.2.2.2 x))
      _ = ZMod.stdAddChar (6:ZMod 7)*(∑ y : ZMod 7, ZMod.stdAddChar (2*y^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.map_add_eq_mul,mul_comm]
      _ = ZMod.stdAddChar (6:ZMod 7)*gaussQuadraticSum 7 := by rw [gauss7_square_sum]
  · simpa only [gaussRoot,Nat.smul_one_eq_cast] using
      (ZMod.stdAddChar (N:=7)).map_nsmul_eq_pow 6 (1:ZMod 7)

/-- The actual F7 quadratic Gauss sum has square −7. Verified quadratic,
nontrivial and primitive premises allow the original native square theorem.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_tau_sq : gaussQuadraticSum 7^2= -7 := by
  have hn : quadraticChar (ZMod 7)≠1 := quadraticChar_ne_one gauss7_char_odd
  have hn' : gaussQuadraticChar 7≠1 := by
    unfold gaussQuadraticChar
    exact (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).2 hn
  have hq : (gaussQuadraticChar 7).IsQuadratic := (quadraticChar_isQuadratic (ZMod 7)).comp (Int.castRingHom ℂ)
  unfold gaussQuadraticSum
  rw [gaussSum_sq hn' hq (ZMod.isPrimitive_stdAddChar 7),gauss7_chi_values.2,ZMod.card]
  norm_num

/-- The true modulus of the original quadratic Gauss sum is √7.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_tau_norm : ‖gaussQuadraticSum 7‖=Real.sqrt 7 := by
  have hs : ‖gaussQuadraticSum 7‖^2=(7:ℝ) := calc
    _ = ‖(gaussQuadraticSum 7)^2‖ := (norm_pow _ _).symm
    _ = 7 := by rw [gauss7_tau_sq,norm_neg]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (Real.sq_sqrt (by norm_num : (0:ℝ)≤7)).symm) with h|h
  · exact h
  · linarith [norm_nonneg (gaussQuadraticSum 7),Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<7)]

/-- The coefficient has genuine modulus one and the original sum therefore
has modulus √7, exactly matching the paired textbook answer.
Math Workspace anchor: h-2ee0f7fea5717994 -/
theorem gauss7_original_norm :
    ‖(ZMod.stdAddChar (6:ZMod 7):ℂ)‖=1 ∧ ‖gauss7OriginalSum‖=Real.sqrt 7 := by
  have hc : ‖(ZMod.stdAddChar (6:ZMod 7):ℂ)‖=1 := Circle.norm_coe (ZMod.toCircle (6:ZMod 7))
  exact ⟨hc,by rw [gauss7_completion.1,norm_mul,hc,one_mul,gauss7_tau_norm]⟩

#check gauss7_completion_identity
#print axioms gauss7_completion_identity
#check gauss7_nonzero_square_classes
#print axioms gauss7_nonzero_square_classes
#check gauss7_chi_values
#print axioms gauss7_chi_values
#check gauss7_root_count
#print axioms gauss7_root_count
#check gauss7_additive_zero
#print axioms gauss7_additive_zero
#check gauss7_quadratic_shift
#print axioms gauss7_quadratic_shift
#check gauss7_square_sum
#print axioms gauss7_square_sum
#check gauss7OriginalSum
#print axioms gauss7OriginalSum
#check gauss7_completion
#print axioms gauss7_completion
#check gauss7_tau_sq
#print axioms gauss7_tau_sq
#check gauss7_tau_norm
#print axioms gauss7_tau_norm
#check gauss7_original_norm
#print axioms gauss7_original_norm

end MathLibrary.ClassicalNumberTheory
