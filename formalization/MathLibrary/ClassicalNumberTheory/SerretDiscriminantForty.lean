import MathLibrary.ClassicalNumberTheory.SerretPrefixMatrices
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot

namespace MathLibrary.ClassicalNumberTheory
open Polynomial

/-- Real ordered roots at discriminant 40.
Math Workspace anchor: h-338c06aa6545e9b2 -/
noncomputable def serretD40Plus (A B : ℤ) : ℝ :=
  (-(B:ℝ)+Real.sqrt 40)/(2*(A:ℝ))

/-- The smaller root of the same equation.
Math Workspace anchor: h-338c06aa6545e9b2 -/
noncomputable def serretD40Minus (A B : ℤ) : ℝ :=
  (-(B:ℝ)-Real.sqrt 40)/(2*(A:ℝ))

/-- The actual primitive reduced integer coefficient state, with positive
leading coefficient, discriminant 40, and both strict reduced root bounds.
Math Workspace anchor: h-338c06aa6545e9b2 -/
noncomputable def serretD40State (A B C : ℤ) : Prop :=
  0<A ∧ Int.gcd (Int.gcd A B:ℤ) C=1 ∧ B^2-4*A*C=40 ∧
    1<serretD40Plus A B ∧ -1<serretD40Minus A B ∧ serretD40Minus A B<0

private theorem d40_rad_bounds : (6:ℝ)<Real.sqrt 40 ∧ Real.sqrt 40<7 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

private theorem d40_nonsquare : ¬IsSquare (40:ℕ) := by
  rintro ⟨k,hk⟩
  by_cases h : k≤6
  · have hh := Nat.mul_le_mul h h
    omega
  · have h' : 7≤k := by omega
    have hh := Nat.mul_le_mul h' h'
    omega

/-- Actual root equation, for every positive leading coefficient and
the given discriminant.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_actual_roots {A B C : ℤ} (hA : 0<A) (hD : B^2-4*A*C=40)
    (x : ℝ) :
    (A:ℝ)*x^2+(B:ℝ)*x+(C:ℝ)=0 ↔
      x=serretD40Plus A B ∨ x=serretD40Minus A B := by
  have hAr : (0:ℝ)<A := by exact_mod_cast hA
  have hDr : (B:ℝ)^2-4*(A:ℝ)*(C:ℝ)=40 := by exact_mod_cast hD
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤40)
  have hdisc : discrim (A:ℝ) (B:ℝ) (C:ℝ)=Real.sqrt 40*Real.sqrt 40 := by
    unfold discrim
    nlinarith only [hDr,hs]
  simpa only [serretD40Plus,serretD40Minus,pow_two] using
    quadratic_eq_zero_iff hAr.ne' hdisc x

/-- Both real roots are irrational, independently of the particular
primitive coefficient state.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_irrational_roots {A B : ℤ} (hA : 0<A) :
    Irrational (serretD40Plus A B) ∧ Irrational (serretD40Minus A B) := by
  have hs : Irrational (Real.sqrt 40) := irrational_sqrt_natCast_iff.mpr d40_nonsquare
  have hn : (2:ℤ)*A≠0 := by positivity
  have hp := (hs.intCast_add (-B)).div_intCast hn
  have hm := (hs.neg.intCast_add (-B)).div_intCast hn
  constructor
  · simpa [serretD40Plus,Int.cast_mul,Int.cast_neg] using hp
  · simpa [serretD40Minus,Int.cast_mul,Int.cast_neg,sub_eq_add_neg] using hm

/-- The monic rational polynomial associated with the actual integer
coefficient equation; for nonzero A its two roots must be the above pair.
Math Workspace anchor: h-338c06aa6545e9b2 -/
noncomputable def serretD40Polynomial (A B C0 : ℤ) : ℚ[X] :=
  C 1*X^2+C ((B:ℚ)/A)*X+C ((C0:ℚ)/A)

private theorem d40_monic_degree (A B C0 : ℤ) :
    (serretD40Polynomial A B C0).Monic ∧
    (serretD40Polynomial A B C0).natDegree=2 := by
  unfold serretD40Polynomial
  exact ⟨leadingCoeff_quadratic (by norm_num : (1:ℚ)≠0),
    natDegree_quadratic (by norm_num : (1:ℚ)≠0)⟩

private theorem d40_aeval (A B C0 : ℤ) (x : ℝ) :
    aeval x (serretD40Polynomial A B C0)=
      x^2+((B:ℝ)/A)*x+((C0:ℝ)/A) := by
  simp [serretD40Polynomial]

private theorem d40_norm_equation {A B C0 : ℤ} (hA : 0<A) (x : ℝ) :
    aeval x (serretD40Polynomial A B C0)=0 ↔
      (A:ℝ)*x^2+(B:ℝ)*x+(C0:ℝ)=0 := by
  have ha : (A:ℝ)≠0 := by exact_mod_cast hA.ne'
  rw [d40_aeval]
  have he : (x^2+((B:ℝ)/A)*x+((C0:ℝ)/A)) =
      ((A:ℝ)*x^2+(B:ℝ)*x+(C0:ℝ))/A := by
    field_simp [ha]
  rw [he,div_eq_zero_iff]
  simp [ha]

/-- The actual two roots are algebraic conjugates, with the same genuine
monic irreducible rational minimal polynomial.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_conjugates {A B C0 : ℤ} (hA : 0<A)
    (hD : B^2-4*A*C0=40) :
    minpoly ℚ (serretD40Plus A B)=serretD40Polynomial A B C0 ∧
    minpoly ℚ (serretD40Minus A B)=serretD40Polynomial A B C0 ∧
    IsConjRoot ℚ (serretD40Plus A B) (serretD40Minus A B) := by
  have hir := serret_d40_irrational_roots (B:=B) hA
  have hi : Irreducible (serretD40Polynomial A B C0) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [(d40_monic_degree A B C0).2]; decide
    · intro r hr
      have hq : r^2+((B:ℚ)/A)*r+((C0:ℚ)/A)=0 := by
        simpa [IsRoot,serretD40Polynomial] using hr
      have hreal : (r:ℝ)^2+((B:ℝ)/A)*(r:ℝ)+((C0:ℝ)/A)=0 := by
        exact_mod_cast hq
      have he := (d40_norm_equation (B:=B) (C0:=C0) hA (r:ℝ)).1
        ((d40_aeval A B C0 (r:ℝ)).trans hreal)
      rcases (serret_d40_actual_roots hA hD (r:ℝ)).1 he with h | h
      · exact hir.1.ne_rat r h.symm
      · exact hir.2.ne_rat r h.symm
  have hp : minpoly ℚ (serretD40Plus A B)=serretD40Polynomial A B C0 := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hi _ (d40_monic_degree A B C0).1
    exact (d40_norm_equation hA _).2 ((serret_d40_actual_roots hA hD _).2 (Or.inl rfl))
  have hm : minpoly ℚ (serretD40Minus A B)=serretD40Polynomial A B C0 := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hi _ (d40_monic_degree A B C0).1
    exact (d40_norm_equation hA _).2 ((serret_d40_actual_roots hA hD _).2 (Or.inr rfl))
  exact ⟨hp,hm,hp.trans hm.symm⟩

/-- The four stated primitive integer triples genuinely satisfy all the
reduced inequalities and discriminant equation.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_four_states :
    serretD40State 1 (-6) (-1) ∧ serretD40State 2 (-4) (-3) ∧
    serretD40State 3 (-4) (-2) ∧ serretD40State 3 (-2) (-3) := by
  obtain ⟨hl,hu⟩ := d40_rad_bounds
  unfold serretD40State
  refine ⟨⟨by decide,by decide,by decide,?_,?_,?_⟩,
    ⟨by decide,by decide,by decide,?_,?_,?_⟩,
    ⟨by decide,by decide,by decide,?_,?_,?_⟩,
    ⟨by decide,by decide,by decide,?_,?_,?_⟩⟩ <;>
    norm_num [serretD40Plus,serretD40Minus] <;> linarith

/-- The actual substitution on primitive quadratic coefficients after
subtracting the floor and taking the reciprocal.
Math Workspace anchor: h-338c06aa6545e9b2 -/
def serretD40Step (A B C0 m : ℤ) : ℤ×ℤ×ℤ :=
  (-(A*m^2+B*m+C0),-(2*A*m+B),-A)

/-- The exact homogenized coordinate substitution X=m+1/z, with the
overall sign change, gives the displayed new coefficient equation.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_step_substitution (A B C0 m : ℤ) (z : ℝ) :
    let q := serretD40Step A B C0 m
    (q.1:ℝ)*z^2+(q.2.1:ℝ)*z+(q.2.2:ℝ) =
      -((A:ℝ)*((m:ℝ)*z+1)^2+(B:ℝ)*((m:ℝ)*z+1)*z+(C0:ℝ)*z^2) := by
  dsimp [serretD40Step]
  push_cast
  ring

/-- Actual four coefficient transitions as listed in the paired answer.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_coeff_steps :
    serretD40Step 1 (-6) (-1) 6=(1,-6,-1) ∧
    serretD40Step 2 (-4) (-3) 2=(3,-4,-2) ∧
    serretD40Step 3 (-4) (-2) 1=(3,-2,-3) ∧
    serretD40Step 3 (-2) (-3) 1=(2,-4,-3) := by decide

/-- Actual integer parts of the four larger roots.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_floors :
    ⌊serretD40Plus 1 (-6)⌋=(6:ℤ) ∧ ⌊serretD40Plus 2 (-4)⌋=(2:ℤ) ∧
    ⌊serretD40Plus 3 (-4)⌋=(1:ℤ) ∧ ⌊serretD40Plus 3 (-2)⌋=(1:ℤ) := by
  obtain ⟨hl,hu⟩ := d40_rad_bounds
  refine ⟨?_,?_,?_,?_⟩ <;> apply Int.floor_eq_iff.mpr <;>
    norm_num [serretD40Plus] <;> constructor <;> linarith

/-- Actual continued fraction recurrence at all four roots; the two
cycles are verified by exact radical identities, not solely formal labels.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_quotient_steps :
    (Int.fract (serretD40Plus 1 (-6)))⁻¹=serretD40Plus 1 (-6) ∧
    (Int.fract (serretD40Plus 2 (-4)))⁻¹=serretD40Plus 3 (-4) ∧
    (Int.fract (serretD40Plus 3 (-4)))⁻¹=serretD40Plus 3 (-2) ∧
    (Int.fract (serretD40Plus 3 (-2)))⁻¹=serretD40Plus 2 (-4) := by
  obtain ⟨h0,h1,h2,h3⟩ := serret_d40_floors
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤40)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Int.fract,h0]
    apply inv_eq_of_mul_eq_one_right
    norm_num [serretD40Plus]
    nlinarith only [hs]
  · rw [Int.fract,h1]
    apply inv_eq_of_mul_eq_one_right
    norm_num [serretD40Plus]
    nlinarith only [hs]
  · rw [Int.fract,h2]
    apply inv_eq_of_mul_eq_one_right
    norm_num [serretD40Plus]
    nlinarith only [hs]
  · rw [Int.fract,h3]
    apply inv_eq_of_mul_eq_one_right
    norm_num [serretD40Plus]
    nlinarith only [hs]

/-- The first genuine complete quotient is a fixed point.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_fixed_quotients (n : ℕ) :
    cfCompleteQuotient (serretD40Plus 1 (-6)) n=serretD40Plus 1 (-6) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient (serretD40Plus 1 (-6)) n))⁻¹=_
    rw [ih,serret_d40_quotient_steps.1]

/-- The other representative's actual complete quotients cycle through
the three specified roots in the correct order.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_three_quotients (n : ℕ) :
    cfCompleteQuotient (serretD40Plus 2 (-4)) n =
      if n%3=0 then serretD40Plus 2 (-4)
      else if n%3=1 then serretD40Plus 3 (-4)
      else serretD40Plus 3 (-2) := by
  obtain ⟨_,h1,h2,h3⟩ := serret_d40_quotient_steps
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient (serretD40Plus 2 (-4)) n))⁻¹=_
    rw [ih]
    by_cases hm : n%3=0
    · rw [if_pos hm,if_neg (by omega : (n+1)%3≠0),if_pos (by omega : (n+1)%3=1),h1]
    · by_cases hm' : n%3=1
      · rw [if_neg hm,if_pos hm',if_neg (by omega : (n+1)%3≠0),
          if_neg (by omega : (n+1)%3≠1),h2]
      · rw [if_neg hm,if_neg hm',if_pos (by omega : (n+1)%3=0),h3]

/-- Actual digit sequences are the indicated period words 6 and 2,1,1.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_period_words (n : ℕ) :
    ⌊cfCompleteQuotient (serretD40Plus 1 (-6)) n⌋=(6:ℤ) ∧
    ⌊cfCompleteQuotient (serretD40Plus 2 (-4)) n⌋ =
      if n%3=0 then (2:ℤ) else 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := serret_d40_floors
  constructor
  · rw [serret_d40_fixed_quotients,h0]
  · rw [serret_d40_three_quotients]
    by_cases h : n%3=0
    · simp [h,h1]
    · by_cases h' : n%3=1
      · simp [h',h2]
      · simp [h,h',h3]

/-- The two words have no common infinite tail. Already the first
remaining integer part after any respective deletions differs.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_not_tail_equivalent :
    ¬serretTailEquivalent (serretD40Plus 1 (-6)) (serretD40Plus 2 (-4)) := by
  rintro ⟨m,n,h⟩
  have he := congrArg (fun x : ℝ => ⌊x⌋) h
  change ⌊cfCompleteQuotient (serretD40Plus 1 (-6)) m⌋ =
    ⌊cfCompleteQuotient (serretD40Plus 2 (-4)) n⌋ at he
  rw [(serret_d40_period_words m).1,(serret_d40_period_words n).2] at he
  split at he <;> norm_num at he

/-- Actual integer unimodular fractional-linear equivalence, with
the denominator's nonzero condition expressed explicitly.
Math Workspace anchor: h-338c06aa6545e9b2 -/
def serretIntegerMobius (x y : ℝ) : Prop :=
  ∃ a b c d : ℤ, (a*d-b*c=1 ∨ a*d-b*c= -1) ∧
    (c:ℝ)*x+(d:ℝ)≠0 ∧ y=((a:ℝ)*x+b)/((c:ℝ)*x+d)

/-- The previous general Serret implication is explicitly a premise,
exactly as invoked in the paired answer; the two true primitive reduced
states share discriminant 40 yet are not unimodular equivalent.
Math Workspace anchor: h-338c06aa6545e9b2 -/
theorem serret_d40_distinct_classes
    (hSerret : ∀ x y : ℝ, Irrational x → Irrational y →
      serretIntegerMobius x y → serretTailEquivalent x y) :
    serretD40State 1 (-6) (-1) ∧ serretD40State 2 (-4) (-3) ∧
    ¬serretIntegerMobius (serretD40Plus 1 (-6)) (serretD40Plus 2 (-4)) := by
  refine ⟨serret_d40_four_states.1,serret_d40_four_states.2.1,?_⟩
  intro h
  exact serret_d40_not_tail_equivalent
    (hSerret _ _ (serret_d40_irrational_roots (B:= -6) (by norm_num : (0:ℤ)<1)).1
      (serret_d40_irrational_roots (B:= -4) (by norm_num : (0:ℤ)<2)).1 h)

#check serretD40Plus
#print axioms serretD40Plus
#check serretD40Minus
#print axioms serretD40Minus
#check serretD40State
#print axioms serretD40State
#check serret_d40_actual_roots
#print axioms serret_d40_actual_roots
#check serret_d40_irrational_roots
#print axioms serret_d40_irrational_roots
#check serretD40Polynomial
#print axioms serretD40Polynomial
#check serret_d40_conjugates
#print axioms serret_d40_conjugates
#check serret_d40_four_states
#print axioms serret_d40_four_states
#check serretD40Step
#print axioms serretD40Step
#check serret_d40_step_substitution
#print axioms serret_d40_step_substitution
#check serret_d40_coeff_steps
#print axioms serret_d40_coeff_steps
#check serret_d40_floors
#print axioms serret_d40_floors
#check serret_d40_quotient_steps
#print axioms serret_d40_quotient_steps
#check serret_d40_fixed_quotients
#print axioms serret_d40_fixed_quotients
#check serret_d40_three_quotients
#print axioms serret_d40_three_quotients
#check serret_d40_period_words
#print axioms serret_d40_period_words
#check serret_d40_not_tail_equivalent
#print axioms serret_d40_not_tail_equivalent
#check serretIntegerMobius
#print axioms serretIntegerMobius
#check serret_d40_distinct_classes
#print axioms serret_d40_distinct_classes

end MathLibrary.ClassicalNumberTheory
