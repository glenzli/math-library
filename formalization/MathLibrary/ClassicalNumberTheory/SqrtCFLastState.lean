import MathLibrary.ClassicalNumberTheory.SqrtCFPeriod

namespace MathLibrary.ClassicalNumberTheory

/-- The floor bounds are strict on both sides for an actual nonsquare root.
Math Workspace anchor: h-d58530acb5e33583 -/
theorem sqrtCF_floor_strict (D : ℕ) (hD : ¬IsSquare D) :
    (⌊Real.sqrt D⌋:ℝ)<Real.sqrt D ∧ Real.sqrt D<(⌊Real.sqrt D⌋:ℝ)+1 := by
  have hirr := irrational_sqrt_natCast_iff.mpr hD
  have hne : Real.sqrt D≠(⌊Real.sqrt D⌋:ℝ) := by
    intro he
    exact hirr.ne_rational ⌊Real.sqrt D⌋ 1 (by simpa using he)
  exact ⟨lt_of_le_of_ne (Int.floor_le _) hne.symm,Int.lt_floor_add_one _⟩

/-- The actual integer inside the open interval of length one adjacent to
the irrational root is its integer part.
Math Workspace anchor: h-d58530acb5e33583 -/
theorem sqrtCF_integer_below (D : ℕ) (hD : ¬IsSquare D) (P : ℤ)
    (hlo : Real.sqrt D-1<(P:ℝ)) (hhi : (P:ℝ)<Real.sqrt D) :
    P=⌊Real.sqrt D⌋ := by
  have hle : P≤⌊Real.sqrt D⌋ := Int.le_floor.mpr hhi.le
  have hge : ⌊Real.sqrt D⌋≤P := by
    by_contra! h
    have hh : P≤⌊Real.sqrt D⌋-1 := by omega
    have hh' : (P:ℝ)≤(⌊Real.sqrt D⌋:ℝ)-1 := by exact_mod_cast hh
    linarith [(sqrtCF_floor_strict D hD).1]
  exact le_antisymm hle hge

/-- The terminal integer state and terminal digit for every actual positive
return to the first complete quotient, hence in particular for the least return.
Math Workspace anchor: h-d58530acb5e33583 -/
theorem sqrtCF_return_last_state (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (ell : ℕ) (hell : 0<ell)
    (hret : cfCompleteQuotient (Real.sqrt D) (ell+1)=cfCompleteQuotient (Real.sqrt D) 1) :
    (sqrtCFState D ell).1=⌊Real.sqrt D⌋ ∧
    (sqrtCFState D ell).2=1 ∧
    ⌊cfCompleteQuotient (Real.sqrt D) ell⌋=2*⌊Real.sqrt D⌋ ∧
    cfCompleteQuotient (Real.sqrt D) ell=Real.sqrt D+(⌊Real.sqrt D⌋:ℝ) ∧
    sqrtCFConjugate D ell= -Real.sqrt D+(⌊Real.sqrt D⌋:ℝ) := by
  let a0 := ⌊Real.sqrt D⌋
  let a := ⌊cfCompleteQuotient (Real.sqrt D) ell⌋
  let p := (sqrtCFState D ell).1
  let q := (sqrtCFState D ell).2
  have hfr : Int.fract (cfCompleteQuotient (Real.sqrt D) ell)=Int.fract (Real.sqrt D) := by
    apply inv_injective
    exact hret
  have hex : cfCompleteQuotient (Real.sqrt D) ell=Real.sqrt D+((a-a0:ℤ):ℝ) := by
    rw [←Int.self_sub_floor,←Int.self_sub_floor] at hfr
    change cfCompleteQuotient (Real.sqrt D) ell-(a:ℝ)=Real.sqrt D-(a0:ℝ) at hfr
    push_cast
    linarith
  obtain ⟨hq,_,hstate⟩ := sqrtCFState_exact D hD ell
  change q≠0 at hq
  have hval : (Real.sqrt D+(p:ℝ))/(q:ℝ) =
      (Real.sqrt D+((a-a0:ℤ):ℝ))/(1:ℝ) := by
    rw [div_one,←hex]
    exact hstate.symm
  obtain ⟨hp,hq1⟩ := sqrtCFState_unique D hD p q (a-a0) 1 hq (by decide) (by simpa using hval)
  have hconj : sqrtCFConjugate D ell=(-Real.sqrt D+((a-a0:ℤ):ℝ)) := by
    unfold sqrtCFConjugate
    change ((p:ℝ)-Real.sqrt D)/(q:ℝ)=_
    rw [hp,hq1,Int.cast_one,div_one]
    ring
  have hr := sqrtCFState_reduced D hD hD2 (ell-1)
  have hell' : ell-1+1=ell := by omega
  rw [hell',hconj] at hr
  have ha0 : a-a0=a0 := sqrtCF_integer_below D hD (a-a0) (by linarith [hr.2.1]) (by linarith [hr.2.2])
  have ha : a=2*a0 := by omega
  refine ⟨hp.trans ha0,hq1,ha,?_,?_⟩
  · rw [hex,ha0]
  · rw [hconj,ha0]

/-- In particular the least positive return has the exact terminal
state and digit (19.4), without assuming the existence of a period.
Math Workspace anchor: h-d58530acb5e33583 -/
theorem sqrtCF_minimal_period_terminal (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ ell : ℕ, 0<ell ∧
      cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (ell+1) ∧
      (∀ k : ℕ, 0<k → k<ell →
        cfCompleteQuotient (Real.sqrt D) 1≠cfCompleteQuotient (Real.sqrt D) (k+1)) ∧
      (sqrtCFState D ell).1=⌊Real.sqrt D⌋ ∧ (sqrtCFState D ell).2=1 ∧
      ⌊cfCompleteQuotient (Real.sqrt D) ell⌋=2*⌊Real.sqrt D⌋ ∧
      cfCompleteQuotient (Real.sqrt D) ell=Real.sqrt D+(⌊Real.sqrt D⌋:ℝ) ∧
      sqrtCFConjugate D ell= -Real.sqrt D+(⌊Real.sqrt D⌋:ℝ) := by
  obtain ⟨ell,hp,hret,hmin,_⟩ := sqrtCF_minimal_period D hD hD2
  exact ⟨ell,hp,hret,hmin,sqrtCF_return_last_state D hD hD2 ell hp hret.symm⟩

end MathLibrary.ClassicalNumberTheory
