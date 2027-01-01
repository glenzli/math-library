import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators
open Complex

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The true complex-valued quadratic multiplicative character, obtained
from Mathlib's native integer-valued quadratic character on the prime field.
Math Workspace anchor: h-09be1170b31fd350 -/
noncomputable def gaussQuadraticChar (p : ℕ) [Fact (Nat.Prime p)] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- The true standard additive root exp(2πi/p) of the finite prime field.
Math Workspace anchor: h-09be1170b31fd350 -/
noncomputable def gaussRoot (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1:ZMod p)

/-- Actual native Gauss sum over every element of the original field.
Math Workspace anchor: h-09be1170b31fd350 -/
noncomputable def gaussQuadraticSum (p : ℕ) [Fact (Nat.Prime p)] : ℂ :=
  gaussSum (gaussQuadraticChar p) ZMod.stdAddChar

/-- The exact additive character specified in the textbook, from its
integer representative and true exponential phase.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_additive_exp (p : ℕ) [NeZero p] (j : ℤ) :
    ZMod.stdAddChar (j:ZMod p)=Complex.exp (((2*Real.pi*(j:ℝ)/(p:ℝ):ℝ):ℂ)*I) := by
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private theorem gauss_root_pow (p : ℕ) [NeZero p] (n : ℕ) :
    ZMod.stdAddChar (n:ZMod p)=gaussRoot p^n := by
  simpa only [gaussRoot,Nat.smul_one_eq_cast] using (ZMod.stdAddChar (N:=p)).map_nsmul_eq_pow n (1:ZMod p)

private theorem nonsq3 : ¬IsSquare (2:ZMod 3) := by
  rintro ⟨x,hx⟩
  exact (show ∀ a : ZMod 3, (2:ZMod 3)≠a*a from by decide) x hx
private theorem nonsq5_2 : ¬IsSquare (2:ZMod 5) := by
  rintro ⟨x,hx⟩
  exact (show ∀ a : ZMod 5, (2:ZMod 5)≠a*a from by decide) x hx
private theorem nonsq5_3 : ¬IsSquare (3:ZMod 5) := by
  rintro ⟨x,hx⟩
  exact (show ∀ a : ZMod 5, (3:ZMod 5)≠a*a from by decide) x hx

/-- The actual quadratic character values on every element of F3.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_quad3_values : gaussQuadraticChar 3 0=0 ∧ gaussQuadraticChar 3 1=1 ∧ gaussQuadraticChar 3 2= -1 := by
  have h := quadraticChar_neg_one_iff_not_isSquare.mpr nonsq3
  refine ⟨(gaussQuadraticChar 3).map_zero,(gaussQuadraticChar 3).map_one,?_⟩
  rw [gaussQuadraticChar,MulChar.ringHomComp_apply,h]
  norm_num

/-- The actual quadratic character values on every element of F5.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_quad5_values : gaussQuadraticChar 5 0=0 ∧ gaussQuadraticChar 5 1=1 ∧ gaussQuadraticChar 5 2= -1 ∧
    gaussQuadraticChar 5 3= -1 ∧ gaussQuadraticChar 5 4=1 := by
  have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr nonsq5_2
  have h3 := quadraticChar_neg_one_iff_not_isSquare.mpr nonsq5_3
  have h4 := (quadraticChar_one_iff_isSquare (by decide : (4:ZMod 5)≠0)).2 ⟨2,by decide⟩
  refine ⟨(gaussQuadraticChar 5).map_zero,(gaussQuadraticChar 5).map_one,?_,?_,?_⟩
  · rw [gaussQuadraticChar,MulChar.ringHomComp_apply,h2]; norm_num
  · rw [gaussQuadraticChar,MulChar.ringHomComp_apply,h3]; norm_num
  · rw [gaussQuadraticChar,MulChar.ringHomComp_apply,h4]; norm_num

/-- Exact direct evaluation of the true finite sums as the original powers
of the standard additive roots; the zero field element contributes zero.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_small_direct_sums :
    gaussQuadraticSum 3=gaussRoot 3-(gaussRoot 3)^2 ∧
    gaussQuadraticSum 5=gaussRoot 5+(gaussRoot 5)^4-(gaussRoot 5)^2-(gaussRoot 5)^3 := by
  have h3u : (Finset.univ:Finset (ZMod 3))={0,1,2} := by decide
  have h5u : (Finset.univ:Finset (ZMod 5))={0,1,2,3,4} := by decide
  obtain ⟨h30,h31,h32⟩ := gauss_quad3_values
  obtain ⟨h50,h51,h52,h53,h54⟩ := gauss_quad5_values
  constructor
  · unfold gaussQuadraticSum gaussSum
    rw [h3u,Finset.sum_insert (by decide : (0:ZMod 3)∉({1,2}:Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1:ZMod 3)∉({2}:Finset (ZMod 3))),Finset.sum_singleton,h30,h31,h32]
    simp only [zero_mul,one_mul,zero_add,neg_one_mul]
    rw [show ZMod.stdAddChar (1:ZMod 3)=gaussRoot 3 from rfl,
      show ZMod.stdAddChar (2:ZMod 3)=(gaussRoot 3)^2 from gauss_root_pow 3 2]
    ring
  · unfold gaussQuadraticSum gaussSum
    rw [h5u,Finset.sum_insert (by decide : (0:ZMod 5)∉({1,2,3,4}:Finset (ZMod 5))),
      Finset.sum_insert (by decide : (1:ZMod 5)∉({2,3,4}:Finset (ZMod 5))),
      Finset.sum_insert (by decide : (2:ZMod 5)∉({3,4}:Finset (ZMod 5))),
      Finset.sum_insert (by decide : (3:ZMod 5)∉({4}:Finset (ZMod 5))),Finset.sum_singleton,h50,h51,h52,h53,h54]
    simp only [zero_mul,one_mul,zero_add,neg_one_mul]
    rw [show ZMod.stdAddChar (1:ZMod 5)=gaussRoot 5 from rfl,
      show ZMod.stdAddChar (2:ZMod 5)=(gaussRoot 5)^2 from gauss_root_pow 5 2,
      show ZMod.stdAddChar (3:ZMod 5)=(gaussRoot 5)^3 from gauss_root_pow 5 3,
      show ZMod.stdAddChar (4:ZMod 5)=(gaussRoot 5)^4 from gauss_root_pow 5 4]
    ring

private theorem gauss_native_square (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    gaussQuadraticSum p^2=gaussQuadraticChar p (-1)*(p:ℂ) := by
  have hn : quadraticChar (ZMod p)≠1 := quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])
  have hn' : gaussQuadraticChar p≠1 := by
    unfold gaussQuadraticChar
    exact (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).2 hn
  have hq : (gaussQuadraticChar p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  unfold gaussQuadraticSum
  rw [gaussSum_sq hn' hq (ZMod.isPrimitive_stdAddChar p),ZMod.card]

/-- Exact Mathlib square formula at these actual quadratic characters, with
native primitive additive character and nontrivial quadratic hypotheses
proved. The two signs of the square root remain to be distinguished.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_small_squares : (gaussQuadraticSum 3)^2= -3 ∧ (gaussQuadraticSum 5)^2=5 := by
  constructor
  · rw [gauss_native_square 3 (by decide),show (-1:ZMod 3)=2 by decide,gauss_quad3_values.2.2]; norm_num
  · rw [gauss_native_square 5 (by decide),show (-1:ZMod 5)=4 by decide,gauss_quad5_values.2.2.2.2]; norm_num

private theorem gauss_pow_exp (p : ℕ) [NeZero p] (n : ℕ) (j : ℤ)
    (h : (n:ZMod p)=(j:ZMod p)) :
    gaussRoot p^n=Complex.exp (((2*Real.pi*(j:ℝ)/(p:ℝ):ℝ):ℂ)*I) := by
  rw [←gauss_root_pow p n,h,gauss_additive_exp]

private theorem phase_plus (t : ℝ) : Complex.exp ((t:ℂ)*I)+Complex.exp (((-t:ℝ):ℂ)*I)=(2*Real.cos t:ℂ) := by
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring
private theorem phase_minus (t : ℝ) : Complex.exp ((t:ℂ)*I)-Complex.exp (((-t:ℝ):ℂ)*I)=(2*Real.sin t:ℂ)*I := by
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

/-- Exact phase expressions for both directly evaluated finite sums. In
particular the second is the claimed real cosine difference, not a modulus
calculation alone.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_small_phase : gaussQuadraticSum 3=(2*Real.sin (2*Real.pi/3):ℂ)*I ∧
    gaussQuadraticSum 5=(2*Real.cos (2*Real.pi/5)-2*Real.cos (4*Real.pi/5):ℂ) := by
  constructor
  · have e1 : gaussRoot 3=Complex.exp (((2*Real.pi*((1:ℤ):ℝ)/((3:ℕ):ℝ):ℝ):ℂ)*I) := by
      simpa only [pow_one] using gauss_pow_exp 3 1 1 (by decide)
    have e2 := gauss_pow_exp 3 2 (-1) (by decide)
    rw [gauss_small_direct_sums.1,e2,e1]
    have h1 : 2*Real.pi*((1:ℤ):ℝ)/((3:ℕ):ℝ)=2*Real.pi/3 := by push_cast; ring
    have h2 : 2*Real.pi*((-1:ℤ):ℝ)/((3:ℕ):ℝ)= -(2*Real.pi/3) := by push_cast; ring
    rw [h1,h2]
    exact phase_minus _
  · have e1 : gaussRoot 5=Complex.exp (((2*Real.pi*((1:ℤ):ℝ)/((5:ℕ):ℝ):ℝ):ℂ)*I) := by
      simpa only [pow_one] using gauss_pow_exp 5 1 1 (by decide)
    have e4 := gauss_pow_exp 5 4 (-1) (by decide)
    have e2 := gauss_pow_exp 5 2 2 (by decide)
    have e3 := gauss_pow_exp 5 3 (-2) (by decide)
    rw [gauss_small_direct_sums.2,e4,e2,e3,e1]
    have h1 : 2*Real.pi*((1:ℤ):ℝ)/((5:ℕ):ℝ)=2*Real.pi/5 := by push_cast; ring
    have h2 : 2*Real.pi*((-1:ℤ):ℝ)/((5:ℕ):ℝ)= -(2*Real.pi/5) := by push_cast; ring
    have h3 : 2*Real.pi*((2:ℤ):ℝ)/((5:ℕ):ℝ)=4*Real.pi/5 := by push_cast; ring
    have h4 : 2*Real.pi*((-2:ℤ):ℝ)/((5:ℕ):ℝ)= -(4*Real.pi/5) := by push_cast; ring
    rw [h1,h2,h3,h4]
    rw [sub_sub,phase_plus,phase_plus]

/-- The actual F3 sum has strictly positive imaginary part and the actual
F5 sum has strictly positive real part, from the genuine trigonometric
phases. These select the signs of their square roots.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_small_phase_positive : 0<(gaussQuadraticSum 3).im ∧ 0<(gaussQuadraticSum 5).re := by
  constructor
  · rw [gauss_small_phase.1]
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0<2*Real.pi/3 by linarith [Real.pi_pos])
      (show 2*Real.pi/3<Real.pi by linarith [Real.pi_pos])
    simp only [Complex.mul_I_im,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    linarith only [hs]
  · rw [gauss_small_phase.2]
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤2*Real.pi/5 by linarith [Real.pi_pos])
      (show 4*Real.pi/5≤Real.pi by linarith [Real.pi_pos])
      (show 2*Real.pi/5<4*Real.pi/5 by linarith [Real.pi_pos])
    simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    linarith only [hc]

/-- The actual complex Gauss sums, including their signs: i√3 and +√5,
respectively. The proof uses the actual native square formula and the
independently verified direct phase, exactly as the paired answer.
Math Workspace anchor: h-09be1170b31fd350 -/
theorem gauss_small_exact_values : gaussQuadraticSum 3=I*(Real.sqrt 3:ℂ) ∧ gaussQuadraticSum 5=(Real.sqrt 5:ℂ) := by
  have hs3 : (I*(Real.sqrt 3:ℂ))^2= -3 := by
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs5 : (Real.sqrt 5:ℂ)^2=5 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    all_goals norm_num
  obtain ⟨h3,h5⟩ := gauss_small_squares
  obtain ⟨hp3,hp5⟩ := gauss_small_phase_positive
  constructor
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h3.trans hs3.symm) with h|h
    · exact h
    · rw [h] at hp3
      simp [Complex.mul_im] at hp3
      all_goals linarith [Real.sqrt_nonneg 3]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h5.trans hs5.symm) with h|h
    · exact h
    · rw [h] at hp5
      simp at hp5
      all_goals linarith [Real.sqrt_nonneg 5]

#check gaussQuadraticChar
#print axioms gaussQuadraticChar
#check gaussRoot
#print axioms gaussRoot
#check gaussQuadraticSum
#print axioms gaussQuadraticSum
#check gauss_additive_exp
#print axioms gauss_additive_exp
#check gauss_quad3_values
#print axioms gauss_quad3_values
#check gauss_quad5_values
#print axioms gauss_quad5_values
#check gauss_small_direct_sums
#print axioms gauss_small_direct_sums
#check gauss_small_squares
#print axioms gauss_small_squares
#check gauss_small_phase
#print axioms gauss_small_phase
#check gauss_small_phase_positive
#print axioms gauss_small_phase_positive
#check gauss_small_exact_values
#print axioms gauss_small_exact_values

end MathLibrary.ClassicalNumberTheory
