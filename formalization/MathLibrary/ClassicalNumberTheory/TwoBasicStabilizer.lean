import MathLibrary.ClassicalNumberTheory.PellStabilizerTwo

namespace MathLibrary.ClassicalNumberTheory

/-- The actual real eigenvalue of an integer matrix fixing sqrt 2,
namely the denominator of its fractional-linear map at this root.
Math Workspace anchor: h-f2b63ff0c10db31a -/
noncomputable def pellTwoEigen (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  (M 1 1:ℝ)+(M 1 0:ℝ)*Real.sqrt 2

/-- For every actual signed-norm pair with lambda > 1, the conjugate
has smaller value, forcing the genuine coefficient u to be positive.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_positive_coefficient (r u : ℤ)
    (h : r^2-2*u^2=1 ∨ r^2-2*u^2= -1)
    (ha : 1<(r:ℝ)+(u:ℝ)*Real.sqrt 2) : 1≤u := by
  let s := Real.sqrt 2
  let a := (r:ℝ)+(u:ℝ)*s
  let b := (r:ℝ)-(u:ℝ)*s
  have ha' : 1<a := ha
  have hn := pell_two_norm r u
  change a*b=_ at hn
  have hprod : a*b=1 ∨ a*b= -1 := by
    rcases h with h | h
    · exact Or.inl (hn.trans (by exact_mod_cast h))
    · exact Or.inr (hn.trans (by exact_mod_cast h))
  have hpos : 0<a := by linarith
  have hab : b<a := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hpos.le
    have hs : 1<a*a := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0<a+1 by linarith)]
    rcases hprod with hprod | hprod <;> linarith
  have hdiff : a-b=2*(u:ℝ)*s := by dsimp [a,b]; ring
  have hs : 0<s := Real.sqrt_pos.2 (by norm_num)
  by_contra hh
  have hu : u≤0 := by omega
  have hur : (u:ℝ)≤0 := by exact_mod_cast hu
  have hm := mul_nonpos_of_nonpos_of_nonneg (show 2*(u:ℝ)≤0 by linarith) hs.le
  linarith

/-- Signed norm ±1 yields the exact lower bound 1+sqrt 2 for all
actual values above one. The integer gap excludes the full smaller
interval, not just a search over a few parameter examples.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_signed_minimum (r u : ℤ)
    (h : r^2-2*u^2=1 ∨ r^2-2*u^2= -1)
    (ha : 1<(r:ℝ)+(u:ℝ)*Real.sqrt 2) :
    1+Real.sqrt 2≤(r:ℝ)+(u:ℝ)*Real.sqrt 2 := by
  let s := Real.sqrt 2
  let a := (r:ℝ)+(u:ℝ)*s
  let b := (r:ℝ)-(u:ℝ)*s
  have ha' : 1<a := ha
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hslt : s<2 := by nlinarith [sq_nonneg (s-2)]
  have hu : (1:ℝ)≤(u:ℝ) := by exact_mod_cast pell_two_positive_coefficient r u h ha
  have hd : a-b=2*(u:ℝ)*s := by dsimp [a,b]; ring
  have hg := mul_le_mul_of_nonneg_right hu (show 0≤2*s by linarith)
  have hb : b≤a-2*s := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤a by linarith)
  change 1+s≤a
  by_contra hh
  have hf := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) (show 0<a-(s-1) by linarith)
  have hn := pell_two_norm r u
  change a*b=_ at hn
  rcases h with h | h
  · have h' : (r:ℝ)^2-2*(u:ℝ)^2=1 := by exact_mod_cast h
    rw [h'] at hn
    nlinarith only [hm,hf,hn,hs]
  · have h' : (r:ℝ)^2-2*(u:ℝ)^2= -1 := by exact_mod_cast h
    rw [h'] at hn
    nlinarith only [hm,hf,hn,hs]

/-- Positive norm and lambda > 1 exclude u=1, because the true Pell
identity would then give an impossible integer square r²=3.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_positive_norm_coefficient (r u : ℤ)
    (h : r^2-2*u^2=1)
    (ha : 1<(r:ℝ)+(u:ℝ)*Real.sqrt 2) : 2≤u := by
  have hu := pell_two_positive_coefficient r u (Or.inl h) ha
  by_contra hh
  have he : u=1 := by omega
  rw [he] at h
  have hr : r^2=3 := by nlinarith
  have hp : r<2 := by
    by_contra h'
    have hle : 2≤r := by omega
    nlinarith [sq_nonneg (r-2)]
  have hm : -2<r := by
    by_contra h'
    have hle : r≤ -2 := by omega
    nlinarith [sq_nonneg (r+2)]
  interval_cases r <;> norm_num at hr

/-- The same true conjugate gap at positive norm now has u≥2;
exclude every lambda in (1,3+2sqrt 2) by an exact quadratic inequality.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_positive_minimum (r u : ℤ)
    (h : r^2-2*u^2=1)
    (ha : 1<(r:ℝ)+(u:ℝ)*Real.sqrt 2) :
    3+2*Real.sqrt 2≤(r:ℝ)+(u:ℝ)*Real.sqrt 2 := by
  let s := Real.sqrt 2
  let a := (r:ℝ)+(u:ℝ)*s
  let b := (r:ℝ)-(u:ℝ)*s
  have ha' : 1<a := ha
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hslt : s<2 := by nlinarith [sq_nonneg (s-2)]
  have hu : (2:ℝ)≤(u:ℝ) := by exact_mod_cast pell_two_positive_norm_coefficient r u h ha
  have hd : a-b=2*(u:ℝ)*s := by dsimp [a,b]; ring
  have hg := mul_le_mul_of_nonneg_right hu (show 0≤2*s by linarith)
  have hb : b≤a-4*s := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤a by linarith)
  change 3+2*s≤a
  by_contra hh
  have hf := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) (show 0<a-(2*s-3) by linarith)
  have hn := pell_two_norm r u
  change a*b=_ at hn
  have h' : (r:ℝ)^2-2*(u:ℝ)^2=1 := by exact_mod_cast h
  rw [h'] at hn
  nlinarith only [hm,hf,hn,hs]

/-- The prior exact all-stabilizer classification identifies every
actual integer unimodular matrix fixing sqrt 2. Thus the two lower
bounds apply to all matrices, with no general theorem on cyclic
stabilizer generation required.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_stabilizer_minima (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellTwoRootStabilizer M) (hval : 1<pellTwoEigen M) :
    1+Real.sqrt 2≤pellTwoEigen M ∧
    (M.det=1 → 3+2*Real.sqrt 2≤pellTwoEigen M) := by
  rcases (pell_two_all_stabilizers M).1 hM with ⟨r,u,rfl,h⟩
  change 1<(r:ℝ)+(u:ℝ)*Real.sqrt 2 at hval
  change 1+Real.sqrt 2≤(r:ℝ)+(u:ℝ)*Real.sqrt 2 ∧
    ((pellTwoStabilizer r u).det=1 → 3+2*Real.sqrt 2≤(r:ℝ)+(u:ℝ)*Real.sqrt 2)
  refine ⟨pell_two_signed_minimum r u h hval,?_⟩
  rw [(pell_two_parameters r u).2]
  intro hp
  exact pell_two_positive_minimum r u hp hval

/-- On genuine sqrt 2 stabilizers, preservation of the entire actual
form X²−2Y² is equivalent to determinant +1.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_preservation_iff (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellTwoRootStabilizer M) : M.det=1 ↔
    ∀ x y : ℝ, let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y];
      pellQuadraticForm 1 0 (-2) (v 0) (v 1)=pellQuadraticForm 1 0 (-2) x y := by
  rcases (pell_two_all_stabilizers M).1 hM with ⟨r,u,rfl,_⟩
  rw [(pell_two_parameters r u).2]
  constructor
  · exact (pell_two_signed_forms r u).1
  · intro hp
    have hv := hp 1 0
    dsimp only at hv
    rw [pell_two_form_transform] at hv
    have he : (r:ℝ)^2-2*(u:ℝ)^2=1 := by simpa [pellQuadraticForm] using hv
    exact_mod_cast he

/-- The exact previously verified actual matrices attain the new
minimum eigenvalues. The large-root eigenvalue of the first is
1+sqrt 2 and of its actual square is 3+2sqrt 2. Both true signed
Pell parameters are included, rather than a proxy value.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_basic_attainment :
    let M := pellTwoStabilizer 1 1
    M=pellStabilizerMatrix 1 0 (-2) 2 1 ∧
    M=!![1,2;1,1] ∧ M*M=!![3,4;2,3] ∧
    M.det= -1 ∧ (M*M).det=1 ∧
    (2:ℤ)^2-8*1^2= -4 ∧ (6:ℤ)^2-8*2^2=4 ∧
    pellTwoRootStabilizer M ∧ pellTwoRootStabilizer (M*M) ∧
    pellTwoEigen M=1+Real.sqrt 2 ∧ pellTwoEigen (M*M)=3+2*Real.sqrt 2 ∧
    1<1+Real.sqrt 2 ∧ 1<3+2*Real.sqrt 2 := by
  have hM := pell_two_example_matrices
  have hF := pell_two_example_forms
  have hs : pellTwoStabilizer 1 1 * pellTwoStabilizer 1 1=pellTwoStabilizer 3 2 := hM.2.2.2.2
  dsimp only
  refine ⟨?_,hM.1,hM.2.1,hM.2.2.1,hM.2.2.2.1,by decide,by decide,hF.1,hF.2.1,?_,?_,?_,?_⟩
  · exact (pell_two_parameters 1 1).1.symm
  · simp [pellTwoEigen,pellTwoStabilizer]
  · rw [hs]
    norm_num [pellTwoEigen,pellTwoStabilizer]
  · linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]
  · linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]

private theorem pell_two_eigen_injective (r u p q : ℤ)
    (h : (r:ℝ)+(u:ℝ)*Real.sqrt 2=(p:ℝ)+(q:ℝ)*Real.sqrt 2) : r=p ∧ u=q := by
  have hlin : ((u-q:ℤ):ℝ)*Real.sqrt 2=((p-r:ℤ):ℝ) := by
    push_cast
    linear_combination h
  have hu : u=q := by
    by_contra hh
    exact (irrational_sqrt_two.intCast_mul (sub_ne_zero.mpr hh)).ne_int (p-r) hlin
  rw [hu,sub_self,Int.cast_zero,zero_mul] at hlin
  have he : p-r=0 := by exact_mod_cast hlin.symm
  exact ⟨by omega,hu⟩

/-- Equality at either proven minimum specifies its unique actual
integer stabilizer matrix, via irrationality of sqrt 2.
Math Workspace anchor: h-f2b63ff0c10db31a -/
theorem pell_two_unique_basic (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellTwoRootStabilizer M) :
    (pellTwoEigen M=1+Real.sqrt 2 → M=pellTwoStabilizer 1 1) ∧
    (pellTwoEigen M=3+2*Real.sqrt 2 → M=pellTwoStabilizer 3 2) := by
  rcases (pell_two_all_stabilizers M).1 hM with ⟨r,u,rfl,_⟩
  constructor
  · intro h
    change (r:ℝ)+(u:ℝ)*Real.sqrt 2=1+Real.sqrt 2 at h
    obtain ⟨hr,hu⟩ := pell_two_eigen_injective r u 1 1 (by simpa using h)
    rw [hr,hu]
  · intro h
    change (r:ℝ)+(u:ℝ)*Real.sqrt 2=3+2*Real.sqrt 2 at h
    obtain ⟨hr,hu⟩ := pell_two_eigen_injective r u 3 2 (by simpa using h)
    rw [hr,hu]

#check pellTwoEigen
#print axioms pellTwoEigen
#check pell_two_positive_coefficient
#print axioms pell_two_positive_coefficient
#check pell_two_signed_minimum
#print axioms pell_two_signed_minimum
#check pell_two_positive_norm_coefficient
#print axioms pell_two_positive_norm_coefficient
#check pell_two_positive_minimum
#print axioms pell_two_positive_minimum
#check pell_two_stabilizer_minima
#print axioms pell_two_stabilizer_minima
#check pell_two_preservation_iff
#print axioms pell_two_preservation_iff
#check pell_two_basic_attainment
#print axioms pell_two_basic_attainment
#check pell_two_unique_basic
#print axioms pell_two_unique_basic

end MathLibrary.ClassicalNumberTheory
