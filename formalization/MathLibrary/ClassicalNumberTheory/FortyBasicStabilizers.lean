import MathLibrary.ClassicalNumberTheory.PellStabilizerForty

namespace MathLibrary.ClassicalNumberTheory

/-- The exact two integer matrix families attached to the two actual
primitive reduced forms of discriminant forty.
Math Workspace anchor: h-5c82c281bcaa088a -/
def pellFortyFirst (r u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![r+3*u,u;u,r-3*u]

/-- The actual matrix family of the second reduced form.
Math Workspace anchor: h-5c82c281bcaa088a -/
def pellFortySecond (r u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![r+2*u,3*u;2*u,r-2*u]

/-- Exactly the source's parameter t=2r gives these actual matrices;
both actual determinants equal r²−10u².
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_basic_parameters (r u : ℤ) :
    pellStabilizerMatrix 1 (-6) (-1) (2*r) u=pellFortyFirst r u ∧
    pellStabilizerMatrix 2 (-4) (-3) (2*r) u=pellFortySecond r u ∧
    (pellFortyFirst r u).det=r^2-10*u^2 ∧
    (pellFortySecond r u).det=r^2-10*u^2 := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pellStabilizerMatrix,pellFortyFirst]
    all_goals omega
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pellStabilizerMatrix,pellFortySecond]
    all_goals omega
  · rw [pellFortyFirst,Matrix.det_fin_two_of]
    ring
  · rw [pellFortySecond,Matrix.det_fin_two_of]
    ring

/-- Actual eigenvalue along the real line (a,1), the denominator of the
fractional-linear map at the root.
Math Workspace anchor: h-5c82c281bcaa088a -/
noncomputable def pellFortyEigen (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  (M 1 0:ℝ)*a+(M 1 1:ℝ)

/-- Genuine integer unimodular matrices fixing the specified real root.
Math Workspace anchor: h-5c82c281bcaa088a -/
def pellFortyRootStabilizer (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (M.det=1 ∨ M.det= -1) ∧ pellFortyEigen a M≠0 ∧
    ((M 0 0:ℝ)*a+(M 0 1:ℝ))/pellFortyEigen a M=a

/-- Actual original ordered positive roots, with their exact radical
expressions and primitive reduced-form data from the previous chapter.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_actual_two_roots :
    serretD40State 1 (-6) (-1) ∧ serretD40State 2 (-4) (-3) ∧
    serretD40Plus 1 (-6)=3+Real.sqrt 10 ∧
    serretD40Plus 2 (-4)=1+Real.sqrt 10/2 ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (serretD40Plus 1 (-6)) n⌋=(6:ℤ)) ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (serretD40Plus 2 (-4)) n⌋=
      if n%3=0 then (2:ℤ) else 1) := by
  have hs : Real.sqrt 40=2*Real.sqrt 10 := by
    rw [show (40:ℝ)=4*10 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt (4:ℝ)=2 by
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
  refine ⟨serret_d40_four_states.1,serret_d40_four_states.2.1,?_,?_,
    fun n => (serret_d40_period_words n).1,fun n => (serret_d40_period_words n).2⟩
  · norm_num [serretD40Plus,hs]
    ring
  · norm_num [serretD40Plus,hs]
    ring

/-- Both actual families have the same eigenvalue in their respective
larger root lines, and its genuine conjugate product is the determinant.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_eigen_parameters (r u : ℤ) :
    pellFortyEigen (serretD40Plus 1 (-6)) (pellFortyFirst r u)=(r:ℝ)+(u:ℝ)*Real.sqrt 10 ∧
    pellFortyEigen (serretD40Plus 2 (-4)) (pellFortySecond r u)=(r:ℝ)+(u:ℝ)*Real.sqrt 10 ∧
    ((r:ℝ)+(u:ℝ)*Real.sqrt 10)*((r:ℝ)-(u:ℝ)*Real.sqrt 10)=
      (r:ℝ)^2-10*(u:ℝ)^2 := by
  refine ⟨?_,?_,?_⟩
  · simp [pellFortyEigen,pellFortyFirst,pell_forty_actual_two_roots.2.2.1]
    ring
  · simp [pellFortyEigen,pellFortySecond,pell_forty_actual_two_roots.2.2.2.1]
    ring
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
    calc
      _ = (r:ℝ)^2-(u:ℝ)^2*(Real.sqrt 10)^2 := by ring
      _ = _ := by rw [hs]; ring

private theorem forty_fixed_int_equations (A B C : ℤ) (a : ℝ)
    (hirr : Irrational a) (hroot : (A:ℝ)*a^2+(B:ℝ)*a+(C:ℝ)=0)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : pellFortyRootStabilizer a M) :
    A*(M 0 0-M 1 1)+B*M 1 0=0 ∧ A*M 0 1+C*M 1 0=0 := by
  obtain ⟨_,hd,hfix⟩ := hM
  have hc : (M 0 0:ℝ)*a+(M 0 1:ℝ)=a*((M 1 0:ℝ)*a+(M 1 1:ℝ)) :=
    (div_eq_iff hd).1 hfix
  let r := A*(M 0 0-M 1 1)+B*M 1 0
  let s := A*M 0 1+C*M 1 0
  have hr : (r:ℝ)*a=((-s:ℤ):ℝ) := by
    dsimp [r,s]
    push_cast
    linear_combination (A:ℝ)*hc+(M 1 0:ℝ)*hroot
  have hz : r=0 := by
    by_contra h
    exact (hirr.intCast_mul h).ne_int (-s) hr
  rw [hz,Int.cast_zero,zero_mul,Int.cast_neg] at hr
  have hs : (s:ℝ)=0 := by linarith
  exact ⟨hz,by exact_mod_cast hs⟩

private theorem forty_fixed_of_int_equations (A B C : ℤ) (a : ℝ) (hA : A≠0)
    (hroot : (A:ℝ)*a^2+(B:ℝ)*a+(C:ℝ)=0)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det=1 ∨ M.det= -1)
    (hd : pellFortyEigen a M≠0)
    (h1 : A*(M 0 0-M 1 1)+B*M 1 0=0) (h2 : A*M 0 1+C*M 1 0=0) :
    pellFortyRootStabilizer a M := by
  refine ⟨hdet,hd,(div_eq_iff hd).2 ?_⟩
  have hAr : (A:ℝ)≠0 := by exact_mod_cast hA
  have h1r : (A:ℝ)*((M 0 0:ℝ)-(M 1 1:ℝ))+(B:ℝ)*(M 1 0:ℝ)=0 := by exact_mod_cast h1
  have h2r : (A:ℝ)*(M 0 1:ℝ)+(C:ℝ)*(M 1 0:ℝ)=0 := by exact_mod_cast h2
  unfold pellFortyEigen
  apply mul_left_cancel₀ hAr
  linear_combination a*h1r+h2r-(M 1 0:ℝ)*hroot

private theorem forty_first_root_equation :
    ((1:ℤ):ℝ)*(serretD40Plus 1 (-6))^2+((-6:ℤ):ℝ)*serretD40Plus 1 (-6)+((-1:ℤ):ℝ)=0 :=
  (serret_d40_actual_roots (A:=1) (B:= -6) (C:= -1) (by decide) (by decide) _).2 (Or.inl rfl)

private theorem forty_second_root_equation :
    ((2:ℤ):ℝ)*(serretD40Plus 2 (-4))^2+((-4:ℤ):ℝ)*serretD40Plus 2 (-4)+((-3:ℤ):ℝ)=0 :=
  (serret_d40_actual_roots (A:=2) (B:= -4) (C:= -3) (by decide) (by decide) _).2 (Or.inl rfl)

private theorem forty_eigen_ne_zero (r u : ℤ) (h : r^2-10*u^2=1 ∨ r^2-10*u^2= -1) :
    (r:ℝ)+(u:ℝ)*Real.sqrt 10≠0 := by
  intro hz
  have hn := (pell_forty_eigen_parameters r u).2.2
  rw [hz,zero_mul] at hn
  rcases h with h | h
  · have h' : (r:ℝ)^2-10*(u:ℝ)^2=1 := by exact_mod_cast h
    rw [h'] at hn
    norm_num at hn
  · have h' : (r:ℝ)^2-10*(u:ℝ)^2= -1 := by exact_mod_cast h
    rw [h'] at hn
    norm_num at hn

/-- Every actual integer unimodular first-root stabilizer is exactly
of the indicated signed Pell family, in both directions.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_first_classification (M : Matrix (Fin 2) (Fin 2) ℤ) :
    pellFortyRootStabilizer (serretD40Plus 1 (-6)) M ↔
      ∃ r u : ℤ, M=pellFortyFirst r u ∧ (r^2-10*u^2=1 ∨ r^2-10*u^2= -1) := by
  constructor
  · intro hM
    obtain ⟨h1,h2⟩ := forty_fixed_int_equations 1 (-6) (-1) _
      (serret_d40_irrational_roots (A:=1) (B:= -6) (by decide)).1 forty_first_root_equation M hM
    let u := M 1 0
    let r := M 1 1+3*u
    have hm : M=pellFortyFirst r u := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pellFortyFirst,r,u]
      all_goals omega
    refine ⟨r,u,hm,?_⟩
    have hd := hM.1
    rw [hm,(pell_forty_basic_parameters r u).2.2.1] at hd
    exact hd
  · rintro ⟨r,u,rfl,h⟩
    apply forty_fixed_of_int_equations 1 (-6) (-1) _ (by decide) forty_first_root_equation
    · rw [(pell_forty_basic_parameters r u).2.2.1]
      exact h
    · rw [(pell_forty_eigen_parameters r u).1]
      exact forty_eigen_ne_zero r u h
    · simp [pellFortyFirst]
      ring
    · simp [pellFortyFirst]

/-- For the second actual root the integer equation 2b=3c forces
c even; this proves the exact second signed-Pell family in both
 directions, not a classification assumed from the textbook.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_second_classification (M : Matrix (Fin 2) (Fin 2) ℤ) :
    pellFortyRootStabilizer (serretD40Plus 2 (-4)) M ↔
      ∃ r u : ℤ, M=pellFortySecond r u ∧ (r^2-10*u^2=1 ∨ r^2-10*u^2= -1) := by
  constructor
  · intro hM
    obtain ⟨h1,h2⟩ := forty_fixed_int_equations 2 (-4) (-3) _
      (serret_d40_irrational_roots (A:=2) (B:= -4) (by decide)).1 forty_second_root_equation M hM
    let u := M 1 0/2
    let r := M 1 1+2*u
    have hc : M 1 0=2*u := by dsimp [u]; omega
    have hm : M=pellFortySecond r u := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pellFortySecond,r]
      all_goals omega
    refine ⟨r,u,hm,?_⟩
    have hd := hM.1
    rw [hm,(pell_forty_basic_parameters r u).2.2.2] at hd
    exact hd
  · rintro ⟨r,u,rfl,h⟩
    apply forty_fixed_of_int_equations 2 (-4) (-3) _ (by decide) forty_second_root_equation
    · rw [(pell_forty_basic_parameters r u).2.2.2]
      exact h
    · rw [(pell_forty_eigen_parameters r u).2.1]
      exact forty_eigen_ne_zero r u h
    · simp [pellFortySecond]
      ring
    · simp [pellFortySecond]
      ring

/-- Both actual stabilizer families have exactly the same set of real
root-line eigenvalues. This is equality of genuine sets for the two
specified reduced forms, without asserting all discriminants.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_same_eigenvalues (z : ℝ) :
    ((∃ M : Matrix (Fin 2) (Fin 2) ℤ, pellFortyRootStabilizer (serretD40Plus 1 (-6)) M ∧
      pellFortyEigen (serretD40Plus 1 (-6)) M=z) ↔
     ∃ r u : ℤ, (r^2-10*u^2=1 ∨ r^2-10*u^2= -1) ∧ (r:ℝ)+(u:ℝ)*Real.sqrt 10=z) ∧
    ((∃ M : Matrix (Fin 2) (Fin 2) ℤ, pellFortyRootStabilizer (serretD40Plus 2 (-4)) M ∧
      pellFortyEigen (serretD40Plus 2 (-4)) M=z) ↔
     ∃ r u : ℤ, (r^2-10*u^2=1 ∨ r^2-10*u^2= -1) ∧ (r:ℝ)+(u:ℝ)*Real.sqrt 10=z) := by
  constructor
  · constructor
    · rintro ⟨M,hM,he⟩
      rcases (pell_forty_first_classification M).1 hM with ⟨r,u,rfl,hn⟩
      exact ⟨r,u,hn,(pell_forty_eigen_parameters r u).1.symm.trans he⟩
    · rintro ⟨r,u,hn,he⟩
      exact ⟨_,(pell_forty_first_classification _).2 ⟨r,u,rfl,hn⟩,
        (pell_forty_eigen_parameters r u).1.trans he⟩
  · constructor
    · rintro ⟨M,hM,he⟩
      rcases (pell_forty_second_classification M).1 hM with ⟨r,u,rfl,hn⟩
      exact ⟨r,u,hn,(pell_forty_eigen_parameters r u).2.1.symm.trans he⟩
    · rintro ⟨r,u,hn,he⟩
      exact ⟨_,(pell_forty_second_classification _).2 ⟨r,u,rfl,hn⟩,
        (pell_forty_eigen_parameters r u).2.1.trans he⟩

/-- The actual signed norm and positive integer coefficient give the
strict exclusion of the whole real interval (1,3+sqrt 10).
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_signed_minimum (r u : ℤ)
    (h : r^2-10*u^2=1 ∨ r^2-10*u^2= -1)
    (ha : 1<(r:ℝ)+(u:ℝ)*Real.sqrt 10) :
    3+Real.sqrt 10≤(r:ℝ)+(u:ℝ)*Real.sqrt 10 := by
  let s := Real.sqrt 10
  let a := (r:ℝ)+(u:ℝ)*s
  let b := (r:ℝ)-(u:ℝ)*s
  have ha' : 1<a := ha
  have hs : s^2=10 := Real.sq_sqrt (by norm_num)
  have hspos : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hslt : s<4 := by nlinarith [sq_nonneg (s-4)]
  have hn := (pell_forty_eigen_parameters r u).2.2
  change a*b=_ at hn
  have hprod : a*b=1 ∨ a*b= -1 := by
    rcases h with h | h
    · exact Or.inl (hn.trans (by exact_mod_cast h))
    · exact Or.inr (hn.trans (by exact_mod_cast h))
  have hap : 0<a := by linarith
  have hab : b<a := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hap.le
    have hsq : 1<a*a := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0<a+1 by linarith)]
    rcases hprod with hp | hp <;> linarith
  have hd : a-b=2*(u:ℝ)*s := by dsimp [a,b]; ring
  have hu : 1≤u := by
    by_contra hh
    have hule : u≤0 := by omega
    have hule' : (u:ℝ)≤0 := by exact_mod_cast hule
    have he := mul_nonpos_of_nonpos_of_nonneg (show 2*(u:ℝ)≤0 by linarith) hspos.le
    linarith
  have hu' : (1:ℝ)≤(u:ℝ) := by exact_mod_cast hu
  have hg := mul_le_mul_of_nonneg_right hu' (show 0≤2*s by linarith)
  have hb : b≤a-2*s := by linarith
  have hm := mul_le_mul_of_nonneg_left hb hap.le
  change 3+s≤a
  by_contra hh
  have hf := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) (show 0<a-(s-3) by linarith)
  rcases hprod with hp | hp <;> nlinarith only [hm,hf,hp,hs]

/-- The shared true value is the minimum for all actual stabilizers of
both specified roots, not merely a Pell candidate seen in one circle.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_stabilizer_minima (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (pellFortyRootStabilizer (serretD40Plus 1 (-6)) M →
      1<pellFortyEigen (serretD40Plus 1 (-6)) M →
      3+Real.sqrt 10≤pellFortyEigen (serretD40Plus 1 (-6)) M) ∧
    (pellFortyRootStabilizer (serretD40Plus 2 (-4)) M →
      1<pellFortyEigen (serretD40Plus 2 (-4)) M →
      3+Real.sqrt 10≤pellFortyEigen (serretD40Plus 2 (-4)) M) := by
  constructor
  · intro hM hval
    rcases (pell_forty_first_classification M).1 hM with ⟨r,u,rfl,hn⟩
    rw [(pell_forty_eigen_parameters r u).1] at hval ⊢
    exact pell_forty_signed_minimum r u hn hval
  · intro hM hval
    rcases (pell_forty_second_classification M).1 hM with ⟨r,u,rfl,hn⟩
    rw [(pell_forty_eigen_parameters r u).2.1] at hval ⊢
    exact pell_forty_signed_minimum r u hn hval

/-- The literal matrices in the paired answer are genuinely distinct,
have the same minimum eigenvalue above one, and both determinant −1.
The exact generalized Pell parameters (6,1) and radical are retained.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_basic_attainments :
    let M₁ := pellFortyFirst 3 1
    let M₂ := pellFortySecond 3 1
    M₁=pellStabilizerMatrix 1 (-6) (-1) 6 1 ∧
    M₂=pellStabilizerMatrix 2 (-4) (-3) 6 1 ∧
    M₁=!![6,1;1,0] ∧ M₂=!![5,3;2,1] ∧ M₁≠M₂ ∧
    (6:ℤ)^2-40*1^2= -4 ∧ M₁.det= -1 ∧ M₂.det= -1 ∧
    pellFortyRootStabilizer (serretD40Plus 1 (-6)) M₁ ∧
    pellFortyRootStabilizer (serretD40Plus 2 (-4)) M₂ ∧
    pellFortyEigen (serretD40Plus 1 (-6)) M₁=3+Real.sqrt 10 ∧
    pellFortyEigen (serretD40Plus 2 (-4)) M₂=3+Real.sqrt 10 ∧
    (6+Real.sqrt 40)/2=3+Real.sqrt 10 ∧ 1<3+Real.sqrt 10 := by
  have hp := pell_forty_basic_parameters 3 1
  have he := pell_forty_eigen_parameters 3 1
  dsimp only
  refine ⟨hp.1.symm,hp.2.1.symm,by norm_num [pellFortyFirst],by norm_num [pellFortySecond],?_,
    by decide,hp.2.2.1.trans (by decide),hp.2.2.2.trans (by decide),
    (pell_forty_first_classification _).2 ⟨3,1,rfl,Or.inr (by decide)⟩,
    (pell_forty_second_classification _).2 ⟨3,1,rfl,Or.inr (by decide)⟩,?_,?_,?_,?_⟩
  · intro hh
    have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hh
    norm_num [pellFortyFirst,pellFortySecond] at hz
  · simpa using he.1
  · simpa using he.2.1
  · rw [show (40:ℝ)=4*10 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
      show Real.sqrt (4:ℝ)=2 by
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
    ring
  · linarith [Real.sqrt_nonneg 10]

private theorem forty_sqrt_ten_irrational : Irrational (Real.sqrt 10) := by
  have hi := (serret_d40_irrational_roots (A:=1) (B:= -6) (by decide)).1
  rw [pell_forty_actual_two_roots.2.2.1] at hi
  apply Irrational.of_add_intCast 3
  simpa [add_comm] using hi

private theorem forty_minimum_coordinate_unique (r u : ℤ)
    (h : (r:ℝ)+(u:ℝ)*Real.sqrt 10=3+Real.sqrt 10) : r=3 ∧ u=1 := by
  have hh : ((u-1:ℤ):ℝ)*Real.sqrt 10=((3-r:ℤ):ℝ) := by
    push_cast
    linear_combination h
  have hu : u=1 := by
    by_contra hn
    exact (forty_sqrt_ten_irrational.intCast_mul (sub_ne_zero.mpr hn)).ne_int (3-r) hh
  rw [hu,sub_self,Int.cast_zero,zero_mul] at hh
  have he : (3-r:ℤ)=0 := by exact_mod_cast hh.symm
  exact ⟨by omega,hu⟩

/-- Equality at the shared minimum determines the two respective
actual basic matrices uniquely. Their difference is not a choice of
another representative at the same eigenvalue within one circle.
Math Workspace anchor: h-5c82c281bcaa088a -/
theorem pell_forty_unique_basic (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (pellFortyRootStabilizer (serretD40Plus 1 (-6)) M →
      pellFortyEigen (serretD40Plus 1 (-6)) M=3+Real.sqrt 10 → M=pellFortyFirst 3 1) ∧
    (pellFortyRootStabilizer (serretD40Plus 2 (-4)) M →
      pellFortyEigen (serretD40Plus 2 (-4)) M=3+Real.sqrt 10 → M=pellFortySecond 3 1) := by
  constructor
  · intro hM he
    rcases (pell_forty_first_classification M).1 hM with ⟨r,u,rfl,_⟩
    rw [(pell_forty_eigen_parameters r u).1] at he
    obtain ⟨hr,hu⟩ := forty_minimum_coordinate_unique r u he
    rw [hr,hu]
  · intro hM he
    rcases (pell_forty_second_classification M).1 hM with ⟨r,u,rfl,_⟩
    rw [(pell_forty_eigen_parameters r u).2.1] at he
    obtain ⟨hr,hu⟩ := forty_minimum_coordinate_unique r u he
    rw [hr,hu]

#check pellFortyFirst
#print axioms pellFortyFirst
#check pellFortySecond
#print axioms pellFortySecond
#check pell_forty_basic_parameters
#print axioms pell_forty_basic_parameters
#check pellFortyEigen
#print axioms pellFortyEigen
#check pellFortyRootStabilizer
#print axioms pellFortyRootStabilizer
#check pell_forty_actual_two_roots
#print axioms pell_forty_actual_two_roots
#check pell_forty_eigen_parameters
#print axioms pell_forty_eigen_parameters
#check pell_forty_first_classification
#print axioms pell_forty_first_classification
#check pell_forty_second_classification
#print axioms pell_forty_second_classification
#check pell_forty_same_eigenvalues
#print axioms pell_forty_same_eigenvalues
#check pell_forty_signed_minimum
#print axioms pell_forty_signed_minimum
#check pell_forty_stabilizer_minima
#print axioms pell_forty_stabilizer_minima
#check pell_forty_basic_attainments
#print axioms pell_forty_basic_attainments
#check pell_forty_unique_basic
#print axioms pell_forty_unique_basic

end MathLibrary.ClassicalNumberTheory
