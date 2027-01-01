import MathLibrary.ClassicalNumberTheory.ReducedQuadraticThree
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory

/-- Actual larger real root for positive leading coefficient and
discriminant thirteen.
Math Workspace anchor: h-8e3d51569960dd30 -/
noncomputable def reducedD13Plus (A B : ℤ) : ℝ :=
  (-(B:ℝ)+Real.sqrt 13)/(2*(A:ℝ))

/-- Actual smaller real root for the same quadratic equation.
Math Workspace anchor: h-8e3d51569960dd30 -/
noncomputable def reducedD13Minus (A B : ℤ) : ℝ :=
  (-(B:ℝ)-Real.sqrt 13)/(2*(A:ℝ))

/-- This is exactly the textbook primitive positive-leading-coefficient
integer state with D=13 whose ordered real roots satisfy the reduced
inequalities. The root-formula equivalence is checked below.
Math Workspace anchor: h-8e3d51569960dd30 -/
noncomputable def reducedD13State (A B C : ℤ) : Prop :=
  0<A ∧ Int.gcd (Int.gcd A B:ℤ) C=1 ∧ B^2-4*A*C=13 ∧
    1<reducedD13Plus A B ∧ -1<reducedD13Minus A B ∧ reducedD13Minus A B<0

/-- The two radical values are exactly all real roots of the actual
coefficient equation with discriminant thirteen.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_actual_roots {A B C : ℤ} (hA : 0<A) (hD : B^2-4*A*C=13)
    (x : ℝ) :
    (A:ℝ)*x^2+(B:ℝ)*x+(C:ℝ)=0 ↔
      x=reducedD13Plus A B ∨ x=reducedD13Minus A B := by
  have hAr : (0:ℝ)<A := by exact_mod_cast hA
  have hDr : (B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=13 := by exact_mod_cast hD
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤13)
  have hdisc : discrim (A:ℝ) (B:ℝ) (C:ℝ)=Real.sqrt 13*Real.sqrt 13 := by
    unfold discrim
    nlinarith only [hDr,hs]
  simpa only [reducedD13Plus,reducedD13Minus,pow_two] using
    quadratic_eq_zero_iff hAr.ne' hdisc x

/-- The integer coefficient bounds used in the original enumeration
follow directly from the genuine ordered root inequalities.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_state_bounds {A B C : ℤ} (h : reducedD13State A B C) :
    (A:ℝ)<Real.sqrt 13 ∧ -Real.sqrt 13<(B:ℝ) ∧ (B:ℝ)<0 ∧
    1≤A ∧ A≤3 ∧ -3≤B ∧ B≤ -1 := by
  obtain ⟨hA,_,_,hp,hm,hm'⟩ := h
  have hAr : (0:ℝ)<A := by exact_mod_cast hA
  have hd : 0<2*(A:ℝ) := by positivity
  unfold reducedD13Plus at hp
  unfold reducedD13Minus at hm hm'
  have hp' := (lt_div_iff₀ hd).1 hp
  have hm₁ := (lt_div_iff₀ hd).1 hm
  have hm₂ := (div_lt_iff₀ hd).1 hm'
  have hs : Real.sqrt (13:ℝ)<4 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hAb : (A:ℝ)<Real.sqrt 13 := by linarith
  have hBl : -Real.sqrt 13<(B:ℝ) := by linarith
  have hBu : (B:ℝ)<0 := by linarith
  have hA4 : A<4 := by exact_mod_cast (hAb.trans hs)
  have hB4 : -4<B := by
    have h' : (-4:ℝ)<(B:ℝ) := by linarith
    exact_mod_cast h'
  have hB0 : B<0 := by exact_mod_cast hBu
  exact ⟨hAb,hBl,hBu,by omega,by omega,by omega,by omega⟩

/-- Before imposing the reduced inequalities, the bounded integer
coefficient/discriminant search has exactly the three source candidates.
This uses all integer possibilities, not a truncated numerical search.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_integer_candidates (A B C : ℤ)
    (ha : 1≤A ∧ A≤3) (hb : -3≤B ∧ B≤ -1) :
    B^2-4*A*C=13 ↔
      (A=1 ∧ B= -1 ∧ C= -3) ∨
      (A=3 ∧ B= -1 ∧ C= -1) ∨
      (A=1 ∧ B= -3 ∧ C= -1) := by
  constructor
  · intro hD
    have ha' : A=1 ∨ A=2 ∨ A=3 := by omega
    have hb' : B= -3 ∨ B= -2 ∨ B= -1 := by omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      (norm_num at hD; omega)
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num

/-- The parity restriction used in the source follows for every
bounded candidate of the actual discriminant equation.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_odd_middle (A B C : ℤ) (ha : 1≤A ∧ A≤3) (hb : -3≤B ∧ B≤ -1)
    (hD : B^2-4*A*C=13) : Odd B := by
  rcases (reduced_D13_integer_candidates A B C ha hb).1 hD with h | h | h
  · exact ⟨-1,by omega⟩
  · exact ⟨-1,by omega⟩
  · exact ⟨-2,by omega⟩

/-- The two rejected integer candidates fail the actual reduced root
conditions by the exact radical inequalities in the answer.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_rejected_roots :
    reducedD13Minus 1 (-1)< -1 ∧ reducedD13Plus 3 (-1)<1 := by
  have hl : (3:ℝ)<Real.sqrt 13 := reduced_three_root_intervals.1
  have hu : Real.sqrt (13:ℝ)<5 := reduced_three_root_intervals.2.1
  constructor
  · unfold reducedD13Minus
    norm_num
    linarith
  · unfold reducedD13Plus
    norm_num
    linarith

/-- The exact surviving coefficient triple really is reduced; its roots
are the actual conjugate pair previously proved.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_surviving_state :
    reducedD13State 1 (-3) (-1) ∧
    reducedD13Plus 1 (-3)=reducedThreeRoot ∧
    reducedD13Minus 1 (-3)=reducedThreeOtherRoot := by
  have hplus : reducedD13Plus 1 (-3)=reducedThreeRoot := by
    norm_num [reducedD13Plus,reducedThreeRoot]
  have hminus : reducedD13Minus 1 (-3)=reducedThreeOtherRoot := by
    norm_num [reducedD13Minus,reducedThreeOtherRoot]
  have h := reduced_three_is_reduced
  refine ⟨?_,hplus,hminus⟩
  unfold reducedD13State
  rw [hplus,hminus]
  exact ⟨by norm_num,by decide,by norm_num,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

/-- Exhaustive actual reduced D=13 state classification: exactly one
primitive positive-leading coefficient triple survives.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_unique_state (A B C : ℤ) :
    reducedD13State A B C ↔ A=1 ∧ B= -3 ∧ C= -1 := by
  constructor
  · intro h
    obtain ⟨_,_,_,hAl,hAu,hBl,hBu⟩ := reduced_D13_state_bounds h
    have hD := h.2.2.1
    rcases (reduced_D13_integer_candidates A B C ⟨hAl,hAu⟩ ⟨hBl,hBu⟩).1 hD with h1 | h2 | h3
    · obtain ⟨rfl,rfl,rfl⟩ := h1
      exact False.elim ((not_lt_of_ge reduced_D13_rejected_roots.1.le) h.2.2.2.2.1)
    · obtain ⟨rfl,rfl,rfl⟩ := h2
      exact False.elim ((not_lt_of_ge reduced_D13_rejected_roots.2.le) h.2.2.2.1)
    · exact h3
  · rintro ⟨rfl,rfl,rfl⟩
    exact reduced_D13_surviving_state.1

/-- The unique reduced state has genuine algebraic conjugate roots and
its actual continued fraction is a fixed point of period one, with digit 3.
Math Workspace anchor: h-8e3d51569960dd30 -/
theorem reduced_D13_unique_period (A B C : ℤ) (h : reducedD13State A B C) :
    IsConjRoot ℚ (reducedD13Plus A B) (reducedD13Minus A B) ∧
    reducedD13Plus A B=3+1/reducedD13Plus A B ∧
    ∀ n : ℕ, cfCompleteQuotient (reducedD13Plus A B) n=reducedD13Plus A B ∧
      ⌊cfCompleteQuotient (reducedD13Plus A B) n⌋=(3:ℤ) := by
  obtain ⟨rfl,rfl,rfl⟩ := (reduced_D13_unique_state A B C).1 h
  rw [reduced_D13_surviving_state.2.1,reduced_D13_surviving_state.2.2]
  exact ⟨reduced_three_is_reduced.1,reduced_three_fixed_point.1,fun n =>
    ⟨reduced_three_complete_quotient n,reduced_three_digits n⟩⟩

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.reducedD13Plus
#print axioms MathLibrary.ClassicalNumberTheory.reducedD13Plus
#check MathLibrary.ClassicalNumberTheory.reducedD13Minus
#print axioms MathLibrary.ClassicalNumberTheory.reducedD13Minus
#check MathLibrary.ClassicalNumberTheory.reducedD13State
#print axioms MathLibrary.ClassicalNumberTheory.reducedD13State
#check MathLibrary.ClassicalNumberTheory.reduced_D13_actual_roots
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_actual_roots
#check MathLibrary.ClassicalNumberTheory.reduced_D13_state_bounds
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_state_bounds
#check MathLibrary.ClassicalNumberTheory.reduced_D13_integer_candidates
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_integer_candidates
#check MathLibrary.ClassicalNumberTheory.reduced_D13_odd_middle
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_odd_middle
#check MathLibrary.ClassicalNumberTheory.reduced_D13_rejected_roots
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_rejected_roots
#check MathLibrary.ClassicalNumberTheory.reduced_D13_surviving_state
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_surviving_state
#check MathLibrary.ClassicalNumberTheory.reduced_D13_unique_state
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_unique_state
#check MathLibrary.ClassicalNumberTheory.reduced_D13_unique_period
#print axioms MathLibrary.ClassicalNumberTheory.reduced_D13_unique_period
