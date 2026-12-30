import MathLibrary.ClassicalNumberTheory.SqrtCFLastState

namespace MathLibrary.ClassicalNumberTheory

/-- In a positive-index reduced state, denominator one is equivalent to the
actual next quotient returning to the first quotient.
Math Workspace anchor: h-ea2d20db4a0eb709 -/
theorem sqrtCF_denominator_one_iff_return (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (j : ℕ) (hj : 0<j) :
    (sqrtCFState D j).2=1 ↔
      cfCompleteQuotient (Real.sqrt D) (j+1)=cfCompleteQuotient (Real.sqrt D) 1 := by
  constructor
  · intro hq
    have h := sqrtCFState_reduced_bounds D hD hD2 (j-1)
    dsimp only at h
    rw [show j-1+1=j by omega] at h
    obtain ⟨_,_,hlo,_,_,hhi,_⟩ := h
    rw [hq,Int.cast_one] at hlo
    have hp := sqrtCF_integer_below D hD (sqrtCFState D j).1 (by linarith) hhi
    obtain ⟨_,_,hval⟩ := sqrtCFState_exact D hD j
    rw [hq,hp,Int.cast_one,div_one] at hval
    change (Int.fract (cfCompleteQuotient (Real.sqrt D) j))⁻¹=(Int.fract (Real.sqrt D))⁻¹
    rw [hval,Int.fract_add_intCast]
  · intro hret
    exact (sqrtCF_return_last_state D hD hD2 j hj hret).2.1

private theorem periodic_multiple {X : Type*} (f : ℕ → X) (ell : ℕ)
    (hper : ∀ n, f n=f (n+ell)) (n k : ℕ) :
    f (n+ell*k)=f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←hper (n+ell*k)]
    exact ih

/-- Every return time of the actual first quotient is exactly a multiple of
its least positive return period. This is a consequence of the already
verified true periodicity and minimality, not a guessed period.
Math Workspace anchor: h-ea2d20db4a0eb709 -/
theorem sqrtCF_return_iff_period_dvd (D ell : ℕ) (hell : 0<ell)
    (hmin : ∀ k : ℕ, 0<k → k<ell →
      cfCompleteQuotient (Real.sqrt D) 1≠cfCompleteQuotient (Real.sqrt D) (k+1))
    (hper : ∀ n : ℕ, cfCompleteQuotient (Real.sqrt D) (n+1)=
      cfCompleteQuotient (Real.sqrt D) (n+ell+1))
    (j : ℕ) :
    cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (j+1) ↔ ell∣j := by
  let f (n : ℕ) := cfCompleteQuotient (Real.sqrt D) (n+1)
  have hpf : ∀ n, f n=f (n+ell) := hper
  have hmod : f j=f (j%ell) := by
    calc
      f j=f (j%ell+ell*(j/ell)) := congrArg f (Nat.mod_add_div j ell).symm
      _=f (j%ell) := periodic_multiple f ell hpf _ _
  change f 0=f j ↔ ell∣j
  constructor
  · intro he
    have hz : j%ell=0 := by
      by_contra hn
      apply hmin (j%ell) (Nat.pos_of_ne_zero hn) (Nat.mod_lt j hell)
      exact he.trans hmod
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  · intro he
    rw [hmod,Nat.mod_eq_zero_of_dvd he]

/-- Original (19.5): an actual positive-index integer denominator is one
if and only if its index is divisible by the genuine minimal period.
Math Workspace anchor: h-ea2d20db4a0eb709 -/
theorem sqrtCF_minimal_period_denominator_one (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ ell : ℕ, 0<ell ∧
      cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (ell+1) ∧
      (∀ k : ℕ, 0<k → k<ell →
        cfCompleteQuotient (Real.sqrt D) 1≠cfCompleteQuotient (Real.sqrt D) (k+1)) ∧
      (∀ j : ℕ, 0<j → ((sqrtCFState D j).2=1 ↔ ell∣j)) := by
  obtain ⟨ell,hp,hr,hm,hper,_⟩ := sqrtCF_minimal_period D hD hD2
  refine ⟨ell,hp,hr,hm,?_⟩
  intro j hj
  rw [sqrtCF_denominator_one_iff_return D hD hD2 j hj,eq_comm]
  exact sqrtCF_return_iff_period_dvd D ell hp hm hper j

end MathLibrary.ClassicalNumberTheory
