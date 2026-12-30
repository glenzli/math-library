import MathLibrary.ClassicalNumberTheory.SqrtCFPeriodTwo

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- All actual period states and digits of square root six, from the verified
family m²+2, with actual minimal digit period and first return.
Math Workspace anchor: h-d094936437c77c4a -/
theorem sqrt_six_period :
    sqrtCFState 6 1=(2,2) ∧ sqrtCFState 6 2=(2,1) ∧ sqrtCFState 6 3=(2,2) ∧
    (GenContFract.of (Real.sqrt 6)).h=2 ∧
    cfCompleteQuotient (Real.sqrt 6) 1≠cfCompleteQuotient (Real.sqrt 6) 2 ∧
    cfCompleteQuotient (Real.sqrt 6) 1=cfCompleteQuotient (Real.sqrt 6) 3 ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 6) (n+1)⌋=if n%2=0 then 2 else 4) ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt 6)).s.get? n=some ⟨1,if n%2=0 then 2 else 4⟩) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 6) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt 6) (n+k+1)⌋) → 2≤k) := by
  obtain ⟨s1,s2,s3,_⟩ := sqrt_m_sq_add_two_first_states 2 (by decide)
  obtain ⟨h,hn,hr,hd,hs,_,hm⟩ := sqrt_m_sq_add_two_period 2 (by decide)
  norm_num at s1 s2 s3 h hn hr hd hs hm ⊢
  exact ⟨s1,s2,s3,h,hn,hr,hd,hs,hm⟩

private theorem seven_nonsquare : ¬IsSquare (7:ℕ) := by
  rintro ⟨r,hr⟩
  by_cases h : r≤2
  · interval_cases r <;> norm_num at hr
  · have hh : 3≤r := by omega
    have := Nat.mul_le_mul hh hh
    omega

private theorem seven_bounds : 2<Real.sqrt 7 ∧ Real.sqrt 7<3 := by
  constructor
  · calc
      (2:ℝ)=Real.sqrt 4 := by rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
      _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc
      Real.sqrt 7<Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _=3 := by rw [show (9:ℝ)=3^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ)≤3)]

private theorem seven_step (n : ℕ) (p q a : ℤ)
    (hs : sqrtCFState 7 n=(p,q))
    (hf : ⌊cfCompleteQuotient (Real.sqrt 7) n⌋=a) :
    sqrtCFState 7 (n+1)=(a*q-p,(7-(a*q-p)^2)/q) := by
  obtain ⟨hp,hq⟩ := sqrtCFState_recurrence 7 n
  norm_num at hp
  rw [hs,hf] at hp
  rw [hs,hp] at hq
  exact Prod.ext hp hq

private theorem seven_digit (n : ℕ) (p q a : ℤ)
    (hs : sqrtCFState 7 n=(p,q))
    (ha : (a:ℝ)≤(Real.sqrt 7+(p:ℝ))/(q:ℝ))
    (hb : (Real.sqrt 7+(p:ℝ))/(q:ℝ)<(a:ℝ)+1) :
    ⌊cfCompleteQuotient (Real.sqrt 7) n⌋=a := by
  obtain ⟨_,_,h⟩ := sqrtCFState_exact 7 seven_nonsquare n
  rw [hs] at h
  norm_num at h
  rw [h]
  exact Int.floor_eq_iff.mpr ⟨ha,hb⟩

/-- Actual five integer states and actual four partial quotients of square root
seven, with first state after the integer part at index one.
Math Workspace anchor: h-d094936437c77c4a -/
theorem sqrt_seven_states :
    ⌊Real.sqrt 7⌋=2 ∧ sqrtCFState 7 1=(2,3) ∧ sqrtCFState 7 2=(1,2) ∧
    sqrtCFState 7 3=(1,3) ∧ sqrtCFState 7 4=(2,1) ∧ sqrtCFState 7 5=(2,3) ∧
    ⌊cfCompleteQuotient (Real.sqrt 7) 1⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 7) 2⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 7) 3⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 7) 4⌋=4 := by
  obtain ⟨hl,hu⟩ := seven_bounds
  have h0 : ⌊Real.sqrt 7⌋=(2:ℤ) := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hl.le,hu⟩)
  have hs1 : sqrtCFState 7 1=(2,3) := by
    have h := seven_step 0 0 1 2 rfl (by exact h0)
    norm_num at h
    exact h
  have hf1 := seven_digit 1 2 3 1 hs1 (by norm_num; linarith) (by norm_num; linarith)
  have hs2 : sqrtCFState 7 2=(1,2) := by
    have h := seven_step 1 2 3 1 hs1 hf1
    norm_num at h
    exact h
  have hf2 := seven_digit 2 1 2 1 hs2 (by norm_num; linarith) (by norm_num; linarith)
  have hs3 : sqrtCFState 7 3=(1,3) := by
    have h := seven_step 2 1 2 1 hs2 hf2
    norm_num at h
    exact h
  have hf3 := seven_digit 3 1 3 1 hs3 (by norm_num; linarith) (by norm_num; linarith)
  have hs4 : sqrtCFState 7 4=(2,1) := by
    have h := seven_step 3 1 3 1 hs3 hf3
    norm_num at h
    exact h
  have hf4 := seven_digit 4 2 1 4 hs4 (by norm_num; linarith) (by norm_num; linarith)
  have hs5 : sqrtCFState 7 5=(2,3) := by
    have h := seven_step 4 2 1 4 hs4 hf4
    norm_num at h
    exact h
  exact ⟨h0,hs1,hs2,hs3,hs4,hs5,hf1,hf2,hf3,hf4⟩

/-- Actual first return, complete digit pattern and exact least period four.
Math Workspace anchor: h-d094936437c77c4a -/
theorem sqrt_seven_period :
    (GenContFract.of (Real.sqrt 7)).h=2 ∧
    cfCompleteQuotient (Real.sqrt 7) 1=cfCompleteQuotient (Real.sqrt 7) 5 ∧
    (∀ k : ℕ, 0<k → k<4 → cfCompleteQuotient (Real.sqrt 7) 1≠
      cfCompleteQuotient (Real.sqrt 7) (k+1)) ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 7) (n+1)⌋=if n%4=3 then 4 else 1) ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt 7)).s.get? n=some ⟨1,if n%4=3 then 4 else 1⟩) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 7) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt 7) (n+k+1)⌋) → 4≤k) := by
  obtain ⟨h0,s1,s2,s3,s4,s5,f1,f2,f3,f4⟩ := sqrt_seven_states
  have hr : cfCompleteQuotient (Real.sqrt 7) 1=cfCompleteQuotient (Real.sqrt 7) 5 := by
    exact (sqrtCFState_repeat_iff 7 seven_nonsquare 1 5).mpr (s1.trans s5.symm)
  have hfirst : ∀ k : ℕ, 0<k → k<4 → cfCompleteQuotient (Real.sqrt 7) 1≠
      cfCompleteQuotient (Real.sqrt 7) (k+1) := by
    intro k hk hk' he
    have h := (sqrtCFState_repeat_iff 7 seven_nonsquare 1 (k+1)).mp he
    interval_cases k
    · rw [s1,s2] at h; norm_num at h
    · rw [s1,s3] at h; norm_num at h
    · rw [s1,s4] at h; norm_num at h
  have hp : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt 7) (n+1)=
      cfCompleteQuotient (Real.sqrt 7) (n+4+1) := by
    intro n
    induction n with
    | zero => exact hr
    | succ n ih =>
      have h := congrArg (fun x : ℝ => (Int.fract x)⁻¹) ih
      change cfCompleteQuotient (Real.sqrt 7) (n+1+1)=
        cfCompleteQuotient (Real.sqrt 7) (n+4+1+1) at h
      rw [show n+4+1+1=n+1+4+1 by omega] at h
      exact h
  have hmod : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt 7) (n+1)=
      cfCompleteQuotient (Real.sqrt 7) (n%4+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n<4
      · rw [Nat.mod_eq_of_lt hn]
      · have hn' : n-4<n := by omega
        have he := hp (n-4)
        rw [show n-4+4+1=n+1 by omega] at he
        rw [←he,ih (n-4) hn',show (n-4)%4=n%4 by omega]
  have hd : ∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 7) (n+1)⌋=if n%4=3 then 4 else 1 := by
    intro n
    rw [hmod n]
    have hn : n%4<4 := Nat.mod_lt _ (by decide)
    interval_cases h : n%4 <;> simp [f1,f2,f3,f4]
  refine ⟨?_,hr,hfirst,hd,?_,?_⟩
  · rw [of_h_eq_floor,h0]; norm_cast
  · intro n
    have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream
      (cfCompleteQuotient_stream (irrational_sqrt_natCast_iff.mpr seven_nonsquare) (n+1))
    change (GenContFract.of (Real.sqrt 7)).s.get? n=some ⟨1,(⌊cfCompleteQuotient (Real.sqrt 7) (n+1)⌋:ℝ)⟩ at hs
    rw [hd n] at hs
    by_cases h : n%4=3 <;> simpa [h] using hs
  · intro k hk hper
    by_contra! hk'
    have h := hper (3-k)
    rw [hd,hd] at h
    have ha : (3-k)%4≠3 := by omega
    have hb : (3-k+k)%4=3 := by omega
    rw [if_neg ha,if_pos hb] at h
    norm_num at h

end MathLibrary.ClassicalNumberTheory
