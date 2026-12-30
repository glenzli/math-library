import MathLibrary.ClassicalNumberTheory.ContinuedFractionError
import Mathlib.NumberTheory.Real.Irrational

namespace MathLibrary.ClassicalNumberTheory

/-- Actual integer state from the previously formalized complete quotients,
with the exact recurrence (19.1), not an assumed sequence.
Math Workspace anchor: h-6c2efbd8008803a2 -/
noncomputable def sqrtCFState (D : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | n+1 =>
    let t := sqrtCFState D n
    let p := ⌊cfCompleteQuotient (Real.sqrt D) n⌋*t.2-t.1
    (p,((D:ℤ)-p^2)/t.2)

/-- The recurrence satisfies precisely the two integer update identities.
Math Workspace anchor: h-6c2efbd8008803a2 -/
theorem sqrtCFState_recurrence (D n : ℕ) :
    (sqrtCFState D (n+1)).1 =
      ⌊cfCompleteQuotient (Real.sqrt D) n⌋*(sqrtCFState D n).2-(sqrtCFState D n).1 ∧
    (sqrtCFState D (n+1)).2 =
      ((D:ℤ)-(sqrtCFState D (n+1)).1^2)/(sqrtCFState D n).2 := by
  constructor <;> rfl

private theorem sqrtCF_alpha_ne_int {D : ℕ} (hD : ¬IsSquare D) (p : ℤ) :
    Real.sqrt D≠(p:ℝ) := by
  intro hp
  have hi := irrational_sqrt_natCast_iff.mpr hD
  exact hi.ne_rational p 1 (by simpa using hp)

private theorem sqrtCF_state_step {D : ℕ} (hD : ¬IsSquare D) (x : ℝ)
    (p q : ℤ) (hq : q≠0) (hd : q∣(D:ℤ)-p^2)
    (hx : x=(Real.sqrt D+(p:ℝ))/(q:ℝ)) :
    let p' := ⌊x⌋*q-p
    let q' := ((D:ℤ)-p'^2)/q
    q'≠0 ∧ q'∣(D:ℤ)-p'^2 ∧ q*q'=(D:ℤ)-p'^2 ∧
      (Int.fract x)⁻¹=(Real.sqrt D+(p':ℝ))/(q':ℝ) := by
  dsimp only
  let a := ⌊x⌋
  let p' := a*q-p
  let q' := ((D:ℤ)-p'^2)/q
  change q'≠0 ∧ q'∣(D:ℤ)-p'^2 ∧ q*q'=(D:ℤ)-p'^2 ∧
    (Int.fract x)⁻¹=(Real.sqrt D+(p':ℝ))/(q':ℝ)
  obtain ⟨k,hk⟩ := hd
  have hdiv : q∣(D:ℤ)-p'^2 := by
    refine ⟨k+2*a*p-a^2*q,?_⟩
    dsimp [p']
    calc
      _ = ((D:ℤ)-p^2)+q*(2*a*p-a^2*q) := by ring
      _ = _ := by rw [hk]; ring
  have hprod : q*q'=(D:ℤ)-p'^2 := by
    dsimp [q']
    rw [mul_comm]
    exact Int.ediv_mul_cancel hdiv
  have hsq := Real.sq_sqrt (Nat.cast_nonneg D)
  have hminus : Real.sqrt D-(p':ℝ)≠0 :=
    sub_ne_zero.mpr (sqrtCF_alpha_ne_int hD p')
  have hplus : Real.sqrt D+(p':ℝ)≠0 := by
    intro he
    apply sqrtCF_alpha_ne_int hD (-p')
    push_cast
    linarith
  have hpr : (q:ℝ)*(q':ℝ)=(D:ℝ)-(p':ℝ)^2 := by exact_mod_cast hprod
  have hq' : q'≠0 := by
    intro he
    have hz : (q':ℝ)=0 := by exact_mod_cast he
    rw [hz,mul_zero] at hpr
    have hmul : (Real.sqrt D-(p':ℝ))*(Real.sqrt D+(p':ℝ))=0 := by nlinarith
    exact (mul_ne_zero hminus hplus) hmul
  have hqd : (q:ℝ)≠0 := by exact_mod_cast hq
  have hq'd : (q':ℝ)≠0 := by exact_mod_cast hq'
  refine ⟨hq',⟨q,by simpa [mul_comm] using hprod.symm⟩,hprod,?_⟩
  have hfr : Int.fract x=(Real.sqrt D-(p':ℝ))/(q:ℝ) := by
    rw [←Int.self_sub_floor]
    change x-(a:ℝ)=(Real.sqrt D-(p':ℝ))/(q:ℝ)
    rw [hx]
    dsimp [p']
    push_cast
    field_simp
    ring
  rw [hfr,inv_div]
  apply (div_eq_div_iff hminus hq'd).mpr
  nlinarith

/-- Every actual state gives the exact actual complete quotient, with
nonzero integer denominator and preserved divisibility.
Math Workspace anchor: h-6c2efbd8008803a2 -/
theorem sqrtCFState_exact (D : ℕ) (hD : ¬IsSquare D) (n : ℕ) :
    (sqrtCFState D n).2≠0 ∧
    (sqrtCFState D n).2∣(D:ℤ)-(sqrtCFState D n).1^2 ∧
    cfCompleteQuotient (Real.sqrt D) n =
      (Real.sqrt D+((sqrtCFState D n).1:ℝ))/((sqrtCFState D n).2:ℝ) := by
  induction n with
  | zero => simp [sqrtCFState,cfCompleteQuotient]
  | succ n ih =>
    obtain ⟨hq,hd,hx⟩ := ih
    have hstep := sqrtCF_state_step hD (cfCompleteQuotient (Real.sqrt D) n)
      (sqrtCFState D n).1 (sqrtCFState D n).2 hq hd hx
    dsimp only at hstep
    rcases hstep with ⟨hq',hd',_,hx'⟩
    exact ⟨hq',hd',hx'⟩

/-- Real equality of two integer-state quotients forces equality of each
integer coordinate by rational independence of the actual irrational root.
Math Workspace anchor: h-6c2efbd8008803a2 -/
theorem sqrtCFState_unique (D : ℕ) (hD : ¬IsSquare D)
    (p q P Q : ℤ) (hq : q≠0) (hQ : Q≠0)
    (he : (Real.sqrt D+(p:ℝ))/(q:ℝ)=(Real.sqrt D+(P:ℝ))/(Q:ℝ)) :
    p=P ∧ q=Q := by
  have hqr : (q:ℝ)≠0 := by exact_mod_cast hq
  have hQr : (Q:ℝ)≠0 := by exact_mod_cast hQ
  have he' := (div_eq_div_iff hqr hQr).mp he
  have hqQ : q=Q := by
    by_contra hn
    have hi := irrational_sqrt_natCast_iff.mpr hD
    apply hi.ne_rational (P*q-p*Q) (Q-q)
    have hne : ((Q:ℤ):ℝ)-(q:ℝ)≠0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast Ne.symm hn
    push_cast
    apply (eq_div_iff hne).mpr
    linarith
  subst Q
  have hp : (p:ℝ)=(P:ℝ) := by
    have h := mul_right_cancel₀ hqr he'
    linarith
  exact ⟨by exact_mod_cast hp,rfl⟩

/-- Repetition of an actual complete quotient is exactly repetition of
its pair of integer coordinates.
Math Workspace anchor: h-6c2efbd8008803a2 -/
theorem sqrtCFState_repeat_iff (D : ℕ) (hD : ¬IsSquare D) (m n : ℕ) :
    cfCompleteQuotient (Real.sqrt D) m=cfCompleteQuotient (Real.sqrt D) n ↔
      sqrtCFState D m=sqrtCFState D n := by
  obtain ⟨hm,_,hem⟩ := sqrtCFState_exact D hD m
  obtain ⟨hn,_,hen⟩ := sqrtCFState_exact D hD n
  rw [hem,hen]
  constructor
  · intro h
    obtain ⟨hp,hq⟩ := sqrtCFState_unique D hD _ _ _ _ hm hn h
    exact Prod.ext hp hq
  · intro h
    rw [h]

end MathLibrary.ClassicalNumberTheory
