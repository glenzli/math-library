import MathLibrary.ClassicalNumberTheory.PellMSquareOne
import Mathlib.Data.Nat.Squarefree

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Eight is both nonsquare and not squarefree, and its real square root is
irrational.
Math Workspace anchor: h-e1ed5afe7c89036b -/
theorem eight_nonsquare_not_squarefree : ¬IsSquare (8:ℕ) ∧ ¬Squarefree (8:ℕ) ∧ Irrational (Real.sqrt 8) := by
  have hn : ¬IsSquare (8:ℕ) := by
    rintro ⟨r,hr⟩
    by_cases h : r≤2
    · interval_cases r <;> norm_num at hr
    · have hh : 3≤r := by omega
      have := Nat.mul_le_mul hh hh
      omega
  have hf : ¬Squarefree (8:ℕ) := by
    intro h
    exact (by decide : ¬IsUnit (2:ℕ)) (h 2 (by decide))
  exact ⟨hn,hf,irrational_sqrt_natCast_iff.mpr hn⟩

private theorem eight_bounds : 2<Real.sqrt 8 ∧ Real.sqrt 8<3 := by
  constructor
  · calc
      (2:ℝ)=Real.sqrt 4 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
      _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc
      Real.sqrt 8<Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _=3 := by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤3)]

private theorem eight_step (n : ℕ) (p q a : ℤ)
    (hs : sqrtCFState 8 n=(p,q))
    (hf : ⌊cfCompleteQuotient (Real.sqrt 8) n⌋=a) :
    sqrtCFState 8 (n+1)=(a*q-p,(8-(a*q-p)^2)/q) := by
  obtain ⟨hp,hq⟩ := sqrtCFState_recurrence 8 n
  norm_num at hp
  rw [hs,hf] at hp
  rw [hs,hp] at hq
  exact Prod.ext hp hq

private theorem eight_digit (n : ℕ) (p q a : ℤ)
    (hs : sqrtCFState 8 n=(p,q))
    (ha : (a:ℝ)≤(Real.sqrt 8+(p:ℝ))/(q:ℝ))
    (hb : (Real.sqrt 8+(p:ℝ))/(q:ℝ)<(a:ℝ)+1) :
    ⌊cfCompleteQuotient (Real.sqrt 8) n⌋=a := by
  obtain ⟨_,_,h⟩ := sqrtCFState_exact 8 eight_nonsquare_not_squarefree.1 n
  rw [hs] at h
  norm_num at h
  rw [h]
  exact Int.floor_eq_iff.mpr ⟨ha,hb⟩

/-- Actual integer states and digits, including the third state returning to first.
Math Workspace anchor: h-e1ed5afe7c89036b -/
theorem sqrt_eight_actual_states :
    ⌊Real.sqrt 8⌋=2 ∧ sqrtCFState 8 1=(2,4) ∧
    sqrtCFState 8 2=(2,1) ∧ sqrtCFState 8 3=(2,4) ∧
    ⌊cfCompleteQuotient (Real.sqrt 8) 1⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 8) 2⌋=4 := by
  obtain ⟨hl,hu⟩ := eight_bounds
  have h0 : ⌊Real.sqrt 8⌋=(2:ℤ) := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hl.le,hu⟩)
  have hs1 : sqrtCFState 8 1=(2,4) := by
    have h := eight_step 0 0 1 2 rfl (by exact h0)
    norm_num at h
    exact h
  have hf1 := eight_digit 1 2 4 1 hs1 (by norm_num; linarith) (by norm_num; linarith)
  have hs2 : sqrtCFState 8 2=(2,1) := by
    have h := eight_step 1 2 4 1 hs1 hf1
    norm_num at h
    exact h
  have hf2 := eight_digit 2 2 1 4 hs2 (by norm_num; linarith) (by norm_num; linarith)
  have hs3 : sqrtCFState 8 3=(2,4) := by
    have h := eight_step 2 2 1 4 hs2 hf2
    norm_num at h
    exact h
  exact ⟨h0,hs1,hs2,hs3,hf1,hf2⟩

/-- Whole actual digit pattern, first return and least positive digit period two.
Math Workspace anchor: h-e1ed5afe7c89036b -/
theorem sqrt_eight_actual_period :
    (GenContFract.of (Real.sqrt 8)).h=2 ∧
    cfCompleteQuotient (Real.sqrt 8) 1=cfCompleteQuotient (Real.sqrt 8) 3 ∧
    cfCompleteQuotient (Real.sqrt 8) 1≠cfCompleteQuotient (Real.sqrt 8) 2 ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt 8)).s.get? n=some ⟨1,if n%2=0 then 1 else 4⟩) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 8) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt 8) (n+k+1)⌋) → 2≤k) := by
  obtain ⟨h0,s1,s2,s3,f1,f2⟩ := sqrt_eight_actual_states
  have hi := eight_nonsquare_not_squarefree.2.2
  have hn := eight_nonsquare_not_squarefree.1
  have hr : cfCompleteQuotient (Real.sqrt 8) 1=cfCompleteQuotient (Real.sqrt 8) 3 :=
    (sqrtCFState_repeat_iff 8 hn 1 3).mpr (s1.trans s3.symm)
  have hfirst : cfCompleteQuotient (Real.sqrt 8) 1≠cfCompleteQuotient (Real.sqrt 8) 2 := by
    intro h; have h' := (sqrtCFState_repeat_iff 8 hn 1 2).mp h
    rw [s1,s2] at h'
    norm_num at h'
  have hp : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt 8) (n+1)=
      cfCompleteQuotient (Real.sqrt 8) (n+2+1) := by
    intro n
    induction n with
    | zero => exact hr
    | succ n ih =>
      have h := congrArg (fun x : ℝ => (Int.fract x)⁻¹) ih
      change cfCompleteQuotient (Real.sqrt 8) (n+1+1)=
        cfCompleteQuotient (Real.sqrt 8) (n+2+1+1) at h
      rw [show n+2+1+1=n+1+2+1 by omega] at h
      exact h
  have hmod : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt 8) (n+1)=
      cfCompleteQuotient (Real.sqrt 8) (n%2+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn' : n<2
      · rw [Nat.mod_eq_of_lt hn']
      · have hn'' : n-2<n := by omega
        have he := hp (n-2)
        rw [show n-2+2+1=n+1 by omega] at he
        rw [←he,ih (n-2) hn'',show (n-2)%2=n%2 by omega]
  have hd : ∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 8) (n+1)⌋=if n%2=0 then 1 else 4 := by
    intro n; rw [hmod n]
    have hn' : n%2<2 := Nat.mod_lt _ (by decide)
    interval_cases h : n%2 <;> simp [f1,f2]
  refine ⟨?_,hr,hfirst,?_,?_⟩
  · rw [of_h_eq_floor,h0]; norm_cast
  · intro n
    have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream
      (cfCompleteQuotient_stream hi (n+1))
    change (GenContFract.of (Real.sqrt 8)).s.get? n=some ⟨1,(⌊cfCompleteQuotient (Real.sqrt 8) (n+1)⌋:ℝ)⟩ at hs
    rw [hd n] at hs
    by_cases h : n%2=0 <;> simpa [h] using hs
  · intro k hk h
    by_contra! hlt
    have he : k=1 := by omega
    have hn' := h 0
    rw [he] at hn'
    change ⌊cfCompleteQuotient (Real.sqrt 8) 1⌋=⌊cfCompleteQuotient (Real.sqrt 8) 2⌋ at hn'
    rw [f1,f2] at hn'
    omega

/-- No negative-one integer solution by ordinary square residues modulo eight.
Math Workspace anchor: h-e1ed5afe7c89036b -/
theorem pell_eight_negative_impossible (u v : ℤ) : u^2-8*v^2≠ -1 := by
  intro h
  have hc := congrArg (fun z : ℤ => (z:ZMod 8)) h
  push_cast at hc
  rw [show (8:ZMod 8)=0 by decide,zero_mul,sub_zero,show (-1:ZMod 8)=7 by decide] at hc
  have hu : (u:ZMod 8)^2=7 := hc
  revert hu
  generalize (u:ZMod 8)=a
  fin_cases a <;> decide

/-- The actual smallest positive norm-one pair, with minimum in both coordinates.
Math Workspace anchor: h-e1ed5afe7c89036b -/
theorem pell_eight_minimum :
    (3:ℤ)^2-8*1^2=1 ∧
    ∀ u v : ℤ, 0<u → 0<v → u^2-8*v^2=1 → 3≤u ∧ 1≤v := by
  refine ⟨by norm_num,?_⟩
  intro u v hu hv h
  have hv1 : 1≤v := by omega
  have hv2 := (sq_le_sq₀ (by decide : (0:ℤ)≤1) hv.le).mpr hv1
  have hs : (3:ℤ)^2≤u^2 := by nlinarith
  exact ⟨(sq_le_sq₀ (by decide : (0:ℤ)≤3) hu.le).mp hs,hv1⟩

end MathLibrary.ClassicalNumberTheory
