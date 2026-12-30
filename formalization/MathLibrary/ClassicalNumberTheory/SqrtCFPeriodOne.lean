import MathLibrary.ClassicalNumberTheory.SqrtCFReturnDivisibility

namespace MathLibrary.ClassicalNumberTheory

open GenContFract

/-- The actual nonsquare and strict square-root bounds in Exercise 19.2.
Math Workspace anchor: h-e5c6248830f175a2 -/
theorem sqrt_m_sq_add_one_bounds (m : ℕ) (hm : 1≤m) :
    ¬IsSquare (m^2+1) ∧
    (m:ℝ)<Real.sqrt ((m^2+1:ℕ):ℝ) ∧
    Real.sqrt ((m^2+1:ℕ):ℝ)<(m:ℝ)+1 ∧
    ⌊Real.sqrt ((m^2+1:ℕ):ℝ)⌋=(m:ℤ) := by
  have hn : m^2+1<(m+1)^2 := by nlinarith
  have hs : ¬IsSquare (m^2+1) := by
    rintro ⟨r,hr⟩
    by_cases h : r≤m
    · have hle := Nat.mul_le_mul h h
      nlinarith
    · have h' : m+1≤r := by omega
      have hle := Nat.mul_le_mul h' h'
      nlinarith
  have hmr : (1:ℝ)≤m := by exact_mod_cast hm
  have hm0 : (0:ℝ)≤m := by positivity
  have h1 : (m:ℝ)<Real.sqrt ((m^2+1:ℕ):ℝ) := by
    calc
      _ = Real.sqrt ((m:ℝ)^2) := (Real.sqrt_sq hm0).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by push_cast; linarith)
  have h2 : Real.sqrt ((m^2+1:ℕ):ℝ)<(m:ℝ)+1 := by
    calc
      _ < Real.sqrt (((m:ℝ)+1)^2) := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hn)
      _ = _ := Real.sqrt_sq (by positivity)
  have hf : ⌊Real.sqrt ((m^2+1:ℕ):ℝ)⌋=(m:ℤ) := Int.floor_eq_iff.mpr (by change (m:ℝ)≤Real.sqrt ((m^2+1:ℕ):ℝ) ∧ Real.sqrt ((m^2+1:ℕ):ℝ)<(m:ℝ)+1; exact ⟨h1.le,h2⟩)
  exact ⟨hs,h1,h2,hf⟩

/-- The actual first two integer states and digit values are calculated,
using the actual recurrence rather than a stipulated periodic expansion.
Math Workspace anchor: h-e5c6248830f175a2 -/
theorem sqrt_m_sq_add_one_first_states (m : ℕ) (hm : 1≤m) :
    let D : ℕ := m^2+1
    sqrtCFState D 1=((m:ℤ),1) ∧ sqrtCFState D 2=((m:ℤ),1) ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=Real.sqrt (D:ℝ)+(m:ℝ) ∧
    ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 1⌋=2*(m:ℤ) := by
  let D : ℕ := m^2+1
  obtain ⟨hD,ha,hb,hfloor⟩ := sqrt_m_sq_add_one_bounds m hm
  change ¬IsSquare D at hD
  change (m:ℝ)<Real.sqrt (D:ℝ) at ha
  change Real.sqrt (D:ℝ)<(m:ℝ)+1 at hb
  change ⌊Real.sqrt (D:ℝ)⌋=(m:ℤ) at hfloor
  change sqrtCFState D 1=((m:ℤ),1) ∧ sqrtCFState D 2=((m:ℤ),1) ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=Real.sqrt (D:ℝ)+(m:ℝ) ∧
    ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 1⌋=2*(m:ℤ)
  obtain ⟨hp1,hq1⟩ := sqrtCFState_recurrence D 0
  change (sqrtCFState D 1).1=⌊Real.sqrt (D:ℝ)⌋*1-0 at hp1
  have hp1' : (sqrtCFState D 1).1=(m:ℤ) := by simpa [hfloor] using hp1
  have hq1' : (sqrtCFState D 1).2=1 := by
    rw [hq1,hp1']
    change ((D:ℤ)-(m:ℤ)^2)/1=1
    rw [Int.ediv_one]
    dsimp [D]; ring
  have hs1 : sqrtCFState D 1=((m:ℤ),1) := Prod.ext hp1' hq1'
  obtain ⟨_,_,hval⟩ := sqrtCFState_exact D hD 1
  rw [hs1] at hval
  have hv : cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=Real.sqrt (D:ℝ)+(m:ℝ) := by simpa using hval
  have hf1 : ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) 1⌋=2*(m:ℤ) := by
    rw [hv]
    change ⌊Real.sqrt (D:ℝ)+((m:ℤ):ℝ)⌋=2*(m:ℤ)
    rw [Int.floor_add_intCast,hfloor]
    ring
  obtain ⟨hp2,hq2⟩ := sqrtCFState_recurrence D 1
  have hp2' : (sqrtCFState D 2).1=(m:ℤ) := by rw [hp2,hs1,hf1]; simp only [mul_one]; ring
  have hq2' : (sqrtCFState D 2).2=1 := by
    rw [hq2,hs1,hp2']
    change ((D:ℤ)-(m:ℤ)^2)/1=1
    rw [Int.ediv_one]
    dsimp [D]; ring
  exact ⟨hs1,Prod.ext hp2' hq2',hv,hf1⟩

/-- All actual CF digits after a0=m equal 2m. The genuine first return and
least positive digit period are both one, with the real Mathlib CF stream.
Math Workspace anchor: h-e5c6248830f175a2 -/
theorem sqrt_m_sq_add_one_period (m : ℕ) (hm : 1≤m) :
    let D : ℕ := m^2+1
    (GenContFract.of (Real.sqrt (D:ℝ))).h=(m:ℝ) ∧
    cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) (1+1) ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=2*(m:ℤ)) ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt (D:ℝ))).s.get? n=some ⟨1,2*(m:ℝ)⟩) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+k+1)⌋) → 1≤k) := by
  dsimp only
  let D : ℕ := m^2+1
  obtain ⟨hD,_,_,hfloor⟩ := sqrt_m_sq_add_one_bounds m hm
  change ¬IsSquare D at hD
  change ⌊Real.sqrt (D:ℝ)⌋=(m:ℤ) at hfloor
  obtain ⟨hs1,hs2,hval,hf1⟩ := sqrt_m_sq_add_one_first_states m hm
  have hret := (sqrtCFState_repeat_iff D hD 1 2).mpr (hs1.trans hs2.symm)
  have hall : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)=cfCompleteQuotient (Real.sqrt (D:ℝ)) 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Int.fract (cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)))⁻¹=cfCompleteQuotient (Real.sqrt (D:ℝ)) 1
      rw [ih]
      exact hret.symm
  have hf : ∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋=2*(m:ℤ) := by
    intro n; rw [hall n]; exact hf1
  refine ⟨?_,hret,hf,?_,?_⟩
  · rw [of_h_eq_floor,hfloor]
    norm_cast
  · intro n
    have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream
      (cfCompleteQuotient_stream (irrational_sqrt_natCast_iff.mpr hD) (n+1))
    change (GenContFract.of (Real.sqrt (D:ℝ))).s.get? n = some ⟨1,(⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) (n+1)⌋:ℝ)⟩ at hs
    rw [hf n] at hs
    push_cast at hs
    exact hs
  · intro k hk _
    omega

end MathLibrary.ClassicalNumberTheory
