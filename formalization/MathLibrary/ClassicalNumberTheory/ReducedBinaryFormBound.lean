import MathLibrary.ClassicalNumberTheory.QuadraticBoundarySwapExample
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.ClassicalNumberTheory

/-- The precise discriminant bound for an actual integer reduced binary
quadratic form, together with the real square-root bound in (26.4).
Math Workspace anchor: h-41a0237b8f7a9c56 -/
theorem reduced_binary_form_bound (a b c : ℤ) (h : quadraticReducedBoundary a b c) :
    let D : ℤ := b^2-4*a*c
    D≤ -3*a^2 ∧ 1≤a ∧
      (a:ℝ)≤Real.sqrt (|(D:ℝ)|/3) ∧ -a≤b ∧ b≤a := by
  dsimp only
  obtain ⟨ha,hb,hc,_⟩ := h
  have hab := abs_le.mp hb
  have hb2 : b^2≤a^2 := by
    have hm : 0≤(a-b)*(a+b) :=
      mul_nonneg (sub_nonneg.mpr hab.2) (by linarith [hab.1])
    nlinarith
  have hac : a^2≤a*c := by
    have hm : 0≤a*(c-a) := mul_nonneg ha.le (sub_nonneg.mpr hc)
    nlinarith
  have hD : b^2-4*a*c≤ -3*a^2 := by linarith
  have hDneg : b^2-4*a*c<0 := by
    have ha2 : 0<a^2 := sq_pos_of_pos ha
    linarith
  have hDR : ((b^2-4*a*c:ℤ):ℝ) ≤ -3*(a:ℝ)^2 := by exact_mod_cast hD
  have hDnR : ((b^2-4*a*c:ℤ):ℝ)<0 := by exact_mod_cast hDneg
  refine ⟨hD,by omega,?_,hab.1,hab.2⟩
  apply Real.le_sqrt_of_sq_le
  rw [abs_of_neg hDnR]
  linarith

/-- For each fixed positive first coefficient and middle coefficient, the
last coefficient of a fixed discriminant is uniquely determined by the
exact rational expression in the source.
Math Workspace anchor: h-41a0237b8f7a9c56 -/
theorem reduced_binary_form_last_coefficient (a b c : ℤ) (ha : 0<a) :
    let D : ℤ := b^2-4*a*c
    (c:ℚ)=((b:ℚ)^2-(D:ℚ))/(4*(a:ℚ)) ∧
      ∀ c' : ℤ, b^2-4*a*c'=D → c'=c := by
  dsimp only
  have haQ : (a:ℚ)≠0 := by exact_mod_cast (ne_of_gt ha)
  constructor
  · push_cast
    field_simp [haQ]
    all_goals ring
  · intro c' h
    have he : a*c'=a*c := by linarith
    exact mul_left_cancel₀ (ne_of_gt ha) he

end MathLibrary.ClassicalNumberTheory
