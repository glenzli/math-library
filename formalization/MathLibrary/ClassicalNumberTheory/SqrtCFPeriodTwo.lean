import MathLibrary.ClassicalNumberTheory.SqrtCFPeriodOne

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Exact nonsquare and floor bounds for the actual m²+2.
Math Workspace anchor: h-b6c1dde29abe3c8b -/
theorem sqrt_m_sq_add_two_bounds (m : ℕ) (hm : 1≤m) :
    ¬IsSquare (m^2+2) ∧
    (m:ℝ)<Real.sqrt ((m^2+2:ℕ):ℝ) ∧
    Real.sqrt ((m^2+2:ℕ):ℝ)<(m:ℝ)+1 ∧
    ⌊Real.sqrt ((m^2+2:ℕ):ℝ)⌋=(m:ℤ) := by
  have hn : m^2+2<(m+1)^2 := by nlinarith
  have hs : ¬IsSquare (m^2+2) := by
    rintro ⟨r,hr⟩
    by_cases h : r≤m
    · have hle := Nat.mul_le_mul h h
      nlinarith
    · have h' : m+1≤r := by omega
      have hle := Nat.mul_le_mul h' h'
      nlinarith
  have hm0 : (0:ℝ)≤m := by positivity
  have h1 : (m:ℝ)<Real.sqrt ((m^2+2:ℕ):ℝ) := by
    calc
      _ = Real.sqrt ((m:ℝ)^2) := (Real.sqrt_sq hm0).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by push_cast; linarith)
  have h2 : Real.sqrt ((m^2+2:ℕ):ℝ)<(m:ℝ)+1 := by
    calc
      _ < Real.sqrt (((m:ℝ)+1)^2) := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hn)
      _ = _ := Real.sqrt_sq (by positivity)
  have hf : ⌊Real.sqrt ((m^2+2:ℕ):ℝ)⌋=(m:ℤ) := Int.floor_eq_iff.mpr (by change (m:ℝ)≤Real.sqrt ((m^2+2:ℕ):ℝ) ∧ Real.sqrt ((m^2+2:ℕ):ℝ)<(m:ℝ)+1; exact ⟨h1.le,h2⟩)
  exact ⟨hs,h1,h2,hf⟩

/-- Actual first three states, actual first two complete quotients and digits
of the m²+2 family, including the strict first-quotient bounds.
Math Workspace anchor: h-b6c1dde29abe3c8b -/
theorem sqrt_m_sq_add_two_first_states (m : ℕ) (hm : 1≤m) :
    let D : ℕ := m^2+2
    sqrtCFState D 1=((m:ℤ),2) ∧ sqrtCFState D 2=((m:ℤ),1) ∧
    sqrtCFState D 3=((m:ℤ),2) ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=(Real.sqrt (D:ℝ)+(m:ℝ))/2 ∧
    (m:ℝ)<cfCompleteQuotient (Real.sqrt (D:ℝ)) 1 ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1<(m:ℝ)+1/2 ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 2=Real.sqrt (D:ℝ)+(m:ℝ) ∧
    ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 1⌋=(m:ℤ) ∧
    ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 2⌋=2*(m:ℤ) := by
  let D : ℕ := m^2+2
  obtain ⟨hD,ha,hb,hfloor⟩ := sqrt_m_sq_add_two_bounds m hm
  change ¬IsSquare D at hD
  change (m:ℝ)<Real.sqrt (D:ℝ) at ha
  change Real.sqrt (D:ℝ)<(m:ℝ)+1 at hb
  change ⌊Real.sqrt (D:ℝ)⌋=(m:ℤ) at hfloor
  obtain ⟨hp1,hq1⟩ := sqrtCFState_recurrence D 0
  change (sqrtCFState D 1).1=⌊Real.sqrt (D:ℝ)⌋*1-0 at hp1
  have hp1' : (sqrtCFState D 1).1=(m:ℤ) := by simpa [hfloor] using hp1
  have hq1' : (sqrtCFState D 1).2=2 := by
    rw [hq1,hp1']
    change ((D:ℤ)-(m:ℤ)^2)/1=2
    rw [Int.ediv_one]
    dsimp [D]; ring
  have hs1 : sqrtCFState D 1=((m:ℤ),2) := Prod.ext hp1' hq1'
  obtain ⟨_,_,hval⟩ := sqrtCFState_exact D hD 1
  rw [hs1] at hval
  have hv1 : cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=(Real.sqrt (D:ℝ)+(m:ℝ))/2 := by simpa using hval
  have hlow : (m:ℝ)<cfCompleteQuotient (Real.sqrt (D:ℝ)) 1 := by rw [hv1]; linarith
  have hhigh : cfCompleteQuotient (Real.sqrt (D:ℝ)) 1<(m:ℝ)+1/2 := by rw [hv1]; linarith
  have hf1 : ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 1⌋=(m:ℤ) := by
    apply Int.floor_eq_iff.mpr
    change (m:ℝ)≤cfCompleteQuotient (Real.sqrt (D:ℝ)) 1 ∧ cfCompleteQuotient (Real.sqrt (D:ℝ)) 1<(m:ℝ)+1
    exact ⟨hlow.le,by linarith⟩
  obtain ⟨hp2,hq2⟩ := sqrtCFState_recurrence D 1
  have hp2' : (sqrtCFState D 2).1=(m:ℤ) := by rw [hp2,hs1,hf1]; ring
  have hq2' : (sqrtCFState D 2).2=1 := by
    rw [hq2,hs1,hp2']
    change ((D:ℤ)-(m:ℤ)^2)/2=1
    have he : (D:ℤ)-(m:ℤ)^2=2 := by dsimp [D]; ring
    rw [he]
    decide
  have hs2 : sqrtCFState D 2=((m:ℤ),1) := Prod.ext hp2' hq2'
  obtain ⟨_,_,hval2⟩ := sqrtCFState_exact D hD 2
  rw [hs2] at hval2
  have hv2 : cfCompleteQuotient (Real.sqrt (D:ℝ)) 2=Real.sqrt (D:ℝ)+(m:ℝ) := by simpa using hval2
  have hf2 : ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 2⌋=2*(m:ℤ) := by
    rw [hv2]
    change ⌊Real.sqrt (D:ℝ)+((m:ℤ):ℝ)⌋=2*(m:ℤ)
    rw [Int.floor_add_intCast,hfloor]
    ring
  obtain ⟨hp3,hq3⟩ := sqrtCFState_recurrence D 2
  have hp3' : (sqrtCFState D 3).1=(m:ℤ) := by rw [hp3,hs2,hf2]; simp only [mul_one]; ring
  have hq3' : (sqrtCFState D 3).2=2 := by
    rw [hq3,hs2,hp3']
    change ((D:ℤ)-(m:ℤ)^2)/1=2
    rw [Int.ediv_one]
    dsimp [D]; ring
  exact ⟨hs1,hs2,Prod.ext hp3' hq3',hv1,hlow,hhigh,hv2,hf1,hf2⟩

/-- The genuine period two, alternating actual digits and actual stream
for every m≥1; period one is excluded by distinct integer states and digits.
Math Workspace anchor: h-b6c1dde29abe3c8b -/
theorem sqrt_m_sq_add_two_period (m : ℕ) (hm : 1≤m) :
    let D : ℕ := m^2+2
    (GenContFract.of (Real.sqrt (D:ℝ))).h=(m:ℝ) ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1≠cfCompleteQuotient (Real.sqrt (D:ℝ)) 2 ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) 3 ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=
      if n%2=0 then (m:ℤ) else 2*(m:ℤ)) ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt (D:ℝ))).s.get? n=
      some ⟨1,if n%2=0 then (m:ℝ) else 2*(m:ℝ)⟩) ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+2+1)⌋) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+k+1)⌋) → 2≤k) := by
  dsimp only
  let D : ℕ := m^2+2
  obtain ⟨hD,_,_,hfloor⟩ := sqrt_m_sq_add_two_bounds m hm
  change ¬IsSquare D at hD
  change ⌊Real.sqrt (D:ℝ)⌋=(m:ℤ) at hfloor
  obtain ⟨hs1,hs2,hs3,_,_,_,_,hf1,hf2⟩ := sqrt_m_sq_add_two_first_states m hm
  have hret : cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) 3 :=
    (sqrtCFState_repeat_iff D hD 1 3).mpr (hs1.trans hs3.symm)
  have hne : cfCompleteQuotient (Real.sqrt (D:ℝ)) 1≠cfCompleteQuotient (Real.sqrt (D:ℝ)) 2 := by
    intro h
    have he := (sqrtCFState_repeat_iff D hD 1 2).mp h
    rw [hs1,hs2] at he
    have hq := congrArg Prod.snd he
    exact (by decide : (2:ℤ)≠1) hq
  have hper : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)=cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+2+1) := by
    intro n
    induction n with
    | zero => exact hret
    | succ n ih =>
      have h := congrArg (fun x : ℝ => (Int.fract x)⁻¹) ih
      change cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1+1)=cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+2+1+1) at h
      rw [show n+2+1+1=n+1+2+1 by omega] at h
      exact h
  have hmod : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)=
      cfCompleteQuotient (Real.sqrt (D:ℝ)) (n%2+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n<2
      · rw [Nat.mod_eq_of_lt hn]
      · have hn' : n-2<n := by omega
        have he := hper (n-2)
        rw [show n-2+2+1=n+1 by omega] at he
        rw [←he,ih (n-2) hn',show (n-2)%2=n%2 by omega]
  have hf : ∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=
      if n%2=0 then (m:ℤ) else 2*(m:ℤ) := by
    intro n
    rw [hmod n]
    by_cases hn : n%2=0
    · rw [if_pos hn,hn]; exact hf1
    · rw [if_neg hn,show n%2=1 by omega]; exact hf2
  refine ⟨?_,hne,hret,hf,?_,fun n => congrArg Int.floor (hper n),?_⟩
  · rw [of_h_eq_floor,hfloor]; norm_cast
  · intro n
    have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream
      (cfCompleteQuotient_stream (irrational_sqrt_natCast_iff.mpr hD) (n+1))
    change (GenContFract.of (Real.sqrt (D:ℝ))).s.get? n = some ⟨1,(⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋:ℝ)⟩ at hs
    rw [hf n] at hs
    by_cases hn : n%2=0
    · rw [if_pos hn] at hs ⊢
      exact hs
    · rw [if_neg hn] at hs ⊢
      push_cast at hs
      exact hs
  · intro k hk hdigits
    by_contra! hlt
    have he : k=1 := by omega
    have hh := hdigits 0
    rw [he] at hh
    change ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 1⌋=⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 2⌋ at hh
    rw [hf1,hf2] at hh
    omega

end MathLibrary.ClassicalNumberTheory
