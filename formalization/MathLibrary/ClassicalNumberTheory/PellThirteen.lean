import MathLibrary.ClassicalNumberTheory.PellEight

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

private theorem thirteen_nonsquare : ¬IsSquare (13:ℕ) := by
  rintro ⟨r,hr⟩
  by_cases h : r≤3
  · interval_cases r <;> norm_num at hr
  · have hh : 4≤r := by omega
    have := Nat.mul_le_mul hh hh
    omega

private theorem thirteen_bounds : 3<Real.sqrt 13 ∧ Real.sqrt 13<4 := by
  constructor
  · calc
      (3:ℝ)=Real.sqrt 9 := by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤3)]
      _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc
      Real.sqrt 13<Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _=4 := by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]

private theorem thirteen_step (n : ℕ) (p q a : ℤ)
    (hs : sqrtCFState 13 n=(p,q))
    (hf : ⌊cfCompleteQuotient (Real.sqrt 13) n⌋=a) :
    sqrtCFState 13 (n+1)=(a*q-p,(13-(a*q-p)^2)/q) := by
  obtain ⟨hp,hq⟩ := sqrtCFState_recurrence 13 n
  norm_num at hp
  rw [hs,hf] at hp
  rw [hs,hp] at hq
  exact Prod.ext hp hq

private theorem thirteen_digit (n : ℕ) (p q a : ℤ)
    (hs : sqrtCFState 13 n=(p,q))
    (ha : (a:ℝ)≤(Real.sqrt 13+(p:ℝ))/(q:ℝ))
    (hb : (Real.sqrt 13+(p:ℝ))/(q:ℝ)<(a:ℝ)+1) :
    ⌊cfCompleteQuotient (Real.sqrt 13) n⌋=a := by
  obtain ⟨_,_,h⟩ := sqrtCFState_exact 13 thirteen_nonsquare n
  rw [hs] at h
  norm_num at h
  rw [h]
  exact Int.floor_eq_iff.mpr ⟨ha,hb⟩

/-- Actual recurrence states and digits of square root thirteen.
Math Workspace anchor: h-b132a5ac8554aa13 -/
theorem sqrt_thirteen_actual_states :
    ⌊Real.sqrt 13⌋=3 ∧ sqrtCFState 13 1=(3,4) ∧
    sqrtCFState 13 2=(1,3) ∧ sqrtCFState 13 3=(2,3) ∧
    sqrtCFState 13 4=(1,4) ∧ sqrtCFState 13 5=(3,1) ∧
    sqrtCFState 13 6=(3,4) ∧
    ⌊cfCompleteQuotient (Real.sqrt 13) 1⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 13) 2⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 13) 3⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 13) 4⌋=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt 13) 5⌋=6 := by
  obtain ⟨hl,hu⟩ := thirteen_bounds
  have h0 : ⌊Real.sqrt 13⌋=(3:ℤ) := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hl.le,hu⟩)
  have s1 : sqrtCFState 13 1=(3,4) := by
    have h := thirteen_step 0 0 1 3 rfl (by exact h0)
    norm_num at h
    exact h
  have f1 := thirteen_digit 1 3 4 1 s1 (by norm_num; linarith) (by norm_num; linarith)
  have s2 : sqrtCFState 13 2=(1,3) := by
    have h := thirteen_step 1 3 4 1 s1 f1
    norm_num at h
    exact h
  have f2 := thirteen_digit 2 1 3 1 s2 (by norm_num; linarith) (by norm_num; linarith)
  have s3 : sqrtCFState 13 3=(2,3) := by
    have h := thirteen_step 2 1 3 1 s2 f2
    norm_num at h
    exact h
  have f3 := thirteen_digit 3 2 3 1 s3 (by norm_num; linarith) (by norm_num; linarith)
  have s4 : sqrtCFState 13 4=(1,4) := by
    have h := thirteen_step 3 2 3 1 s3 f3
    norm_num at h
    exact h
  have f4 := thirteen_digit 4 1 4 1 s4 (by norm_num; linarith) (by norm_num; linarith)
  have s5 : sqrtCFState 13 5=(3,1) := by
    have h := thirteen_step 4 1 4 1 s4 f4
    norm_num at h
    exact h
  have f5 := thirteen_digit 5 3 1 6 s5 (by norm_num; linarith) (by norm_num; linarith)
  have s6 : sqrtCFState 13 6=(3,4) := by
    have h := thirteen_step 5 3 1 6 s5 f5
    norm_num at h
    exact h
  exact ⟨h0,s1,s2,s3,s4,s5,s6,f1,f2,f3,f4,f5⟩

/-- Complete actual simple continued fraction digit stream and least positive
period five.
Math Workspace anchor: h-b132a5ac8554aa13 -/
theorem sqrt_thirteen_actual_period :
    (GenContFract.of (Real.sqrt 13)).h=3 ∧
    cfCompleteQuotient (Real.sqrt 13) 1=cfCompleteQuotient (Real.sqrt 13) 6 ∧
    (∀ k : ℕ, 0<k → k<5 → cfCompleteQuotient (Real.sqrt 13) 1≠
      cfCompleteQuotient (Real.sqrt 13) (k+1)) ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 13) (n+1)⌋=if n%5=4 then 6 else 1) ∧
    (∀ n : ℕ, (GenContFract.of (Real.sqrt 13)).s.get? n=some ⟨1,if n%5=4 then 6 else 1⟩) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 13) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt 13) (n+k+1)⌋) → 5≤k) := by
  obtain ⟨h0,s1,s2,s3,s4,s5,s6,f1,f2,f3,f4,f5⟩ := sqrt_thirteen_actual_states
  have hi : Irrational (Real.sqrt 13) := irrational_sqrt_natCast_iff.mpr thirteen_nonsquare
  have hr : cfCompleteQuotient (Real.sqrt 13) 1=cfCompleteQuotient (Real.sqrt 13) 6 :=
    (sqrtCFState_repeat_iff 13 thirteen_nonsquare 1 6).mpr (s1.trans s6.symm)
  have hfirst : ∀ k : ℕ, 0<k → k<5 → cfCompleteQuotient (Real.sqrt 13) 1≠
      cfCompleteQuotient (Real.sqrt 13) (k+1) := by
    intro k hk hk' he
    have h := (sqrtCFState_repeat_iff 13 thirteen_nonsquare 1 (k+1)).mp he
    interval_cases k
    · rw [s1,s2] at h; norm_num at h
    · rw [s1,s3] at h; norm_num at h
    · rw [s1,s4] at h; norm_num at h
    · rw [s1,s5] at h; norm_num at h
  have hp : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt 13) (n+1)=
      cfCompleteQuotient (Real.sqrt 13) (n+5+1) := by
    intro n
    induction n with
    | zero => exact hr
    | succ n ih =>
      have h := congrArg (fun x : ℝ => (Int.fract x)⁻¹) ih
      change cfCompleteQuotient (Real.sqrt 13) (n+1+1)=
        cfCompleteQuotient (Real.sqrt 13) (n+5+1+1) at h
      rw [show n+5+1+1=n+1+5+1 by omega] at h
      exact h
  have hmod : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt 13) (n+1)=
      cfCompleteQuotient (Real.sqrt 13) (n%5+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n<5
      · rw [Nat.mod_eq_of_lt hn]
      · have hn' : n-5<n := by omega
        have he := hp (n-5)
        rw [show n-5+5+1=n+1 by omega] at he
        rw [←he,ih (n-5) hn',show (n-5)%5=n%5 by omega]
  have hd : ∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 13) (n+1)⌋=if n%5=4 then 6 else 1 := by
    intro n
    rw [hmod n]
    have hn : n%5<5 := Nat.mod_lt _ (by decide)
    interval_cases h : n%5 <;> simp [f1,f2,f3,f4,f5]
  refine ⟨?_,hr,hfirst,hd,?_,?_⟩
  · rw [of_h_eq_floor,h0]; norm_cast
  · intro n
    have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream
      (cfCompleteQuotient_stream hi (n+1))
    change (GenContFract.of (Real.sqrt 13)).s.get? n=some ⟨1,(⌊cfCompleteQuotient (Real.sqrt 13) (n+1)⌋:ℝ)⟩ at hs
    rw [hd n] at hs
    by_cases h : n%5=4 <;> simpa [h] using hs
  · intro k hk hper
    by_contra! hlt
    have h := hper (4-k)
    rw [hd,hd] at h
    have ha : (4-k)%5≠4 := by omega
    have hb : (4-k+k)%5=4 := by omega
    rw [if_neg ha,if_pos hb] at h
    norm_num at h

/-- Actual fourth convergent is the negative minimal pair 18/5.
Math Workspace anchor: h-b132a5ac8554aa13 -/
theorem sqrt_thirteen_fourth_convergent :
    (GenContFract.of (Real.sqrt 13)).nums 4=18 ∧
    (GenContFract.of (Real.sqrt 13)).dens 4=5 ∧
    (GenContFract.of (Real.sqrt 13)).convs 4=18/5 := by
  obtain ⟨hh,_,_,_,hs,_⟩ := sqrt_thirteen_actual_period
  let g := GenContFract.of (Real.sqrt 13)
  have h0 : g.s.get? 0=some ⟨1,1⟩ := by simpa [g] using hs 0
  have h1 : g.s.get? 1=some ⟨1,1⟩ := by simpa [g] using hs 1
  have h2 : g.s.get? 2=some ⟨1,1⟩ := by simpa [g] using hs 2
  have h3 : g.s.get? 3=some ⟨1,1⟩ := by simpa [g] using hs 3
  change g.h=3 at hh
  have c0 : g.conts 0=⟨3,1⟩ := by rw [zeroth_cont_eq_h_one,hh]
  have c1 : g.conts 1=⟨4,1⟩ := by rw [first_cont_eq h0,hh]; norm_num
  have c2 : g.conts 2=⟨7,2⟩ := by
    have h := conts_recurrence (n:=0) h1 c0 c1
    norm_num at h
    exact h
  have c3 : g.conts 3=⟨11,3⟩ := by
    have h := conts_recurrence (n:=1) h2 c1 c2
    norm_num at h
    exact h
  have c4 : g.conts 4=⟨18,5⟩ := by
    have h := conts_recurrence (n:=2) h3 c2 c3
    norm_num at h
    exact h
  change g.nums 4=18 ∧ g.dens 4=5 ∧ g.convs 4=18/5
  norm_num [GenContFract.convs,num_eq_conts_a,den_eq_conts_b,c4]

private theorem thirteen_no_square_between (u a : ℤ) (hu : 0<u) (ha : 0≤a)
    (h1 : a^2<u^2) (h2 : u^2<(a+1)^2) : False := by
  have hl := (sq_lt_sq₀ ha hu.le).mp h1
  have hr := (sq_lt_sq₀ hu.le (by omega : 0≤a+1)).mp h2
  omega

/-- Any positive negative-one solution has both coordinates at least (18,5).
Math Workspace anchor: h-b132a5ac8554aa13 -/
theorem pell_thirteen_negative_minimum :
    (18:ℤ)^2-13*5^2= -1 ∧
    ∀ u v : ℤ, 0<u → 0<v → u^2-13*v^2= -1 → 18≤u ∧ 5≤v := by
  refine ⟨by norm_num,?_⟩
  intro u v hu hv h
  have hv5 : 5≤v := by
    by_contra! hh
    interval_cases v
    · exact thirteen_no_square_between u 3 hu (by decide) (by nlinarith) (by nlinarith)
    · exact thirteen_no_square_between u 7 hu (by decide) (by nlinarith) (by nlinarith)
    · exact thirteen_no_square_between u 10 hu (by decide) (by nlinarith) (by nlinarith)
    · exact thirteen_no_square_between u 14 hu (by decide) (by nlinarith) (by nlinarith)
  have hv25 := (sq_le_sq₀ (by decide : (0:ℤ)≤5) hv.le).mpr hv5
  refine ⟨(sq_le_sq₀ (by decide : (0:ℤ)≤18) hu.le).mp (by nlinarith),hv5⟩

/-- Actual square of the least negative unit and literal square norms.
Math Workspace anchor: h-b132a5ac8554aa13 -/
theorem pell_thirteen_square_minimum :
    (18+5*Real.sqrt 13)^2=649+180*Real.sqrt 13 ∧
    (18:ℤ)^2-13*5^2= -1 ∧ (649:ℤ)^2-13*180^2=1 ∧
    ∀ u v : ℤ, 0<u → 0<v → u^2-13*v^2=1 → 649≤u ∧ 180≤v := by
  have hs : (Real.sqrt 13)^2=13 := Real.sq_sqrt (by norm_num)
  refine ⟨by linear_combination 25*hs,by norm_num,by norm_num,?_⟩
  intro u v hu hv h
  have hv180 : 180≤v := by
    by_contra! hlt
    let w := 65*v-18*u
    let z := 5*u-18*v
    have hpos : 0<z := by
      have he : (18*v)^2<(5*u)^2 := by nlinarith [sq_nonneg v]
      have hl := (sq_lt_sq₀ (by positivity : 0≤18*v) (by positivity : 0≤5*u)).mp he
      dsimp [z]
      omega
    have hsmall : z<5 := by
      have hp := mul_pos hv (sub_pos.mpr hlt)
      have he : (5*u)^2<(18*v+5)^2 := by nlinarith
      have hl := (sq_lt_sq₀ (by positivity : 0≤5*u) (by positivity : 0≤18*v+5)).mp he
      dsimp [z]
      omega
    have hnorm : w^2-13*z^2= -1 := by
      dsimp [w,z]
      linear_combination -h
    have hw : w≠0 := by
      intro hw
      rw [hw] at hnorm
      have hz1 : 1≤z := by omega
      have hz2 := (sq_le_sq₀ (by decide : (0:ℤ)≤1) hpos.le).mpr hz1
      nlinarith
    have hnorm' : |w|^2-13*z^2= -1 := by rw [sq_abs]; exact hnorm
    have hmin := (pell_thirteen_negative_minimum.2 |w| z (abs_pos.mpr hw) hpos hnorm').2
    omega
  have hv2 := (sq_le_sq₀ (by decide : (0:ℤ)≤180) hv.le).mpr hv180
  exact ⟨(sq_le_sq₀ (by decide : (0:ℤ)≤649) hu.le).mp (by nlinarith),hv180⟩

end MathLibrary.ClassicalNumberTheory
