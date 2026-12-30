import MathLibrary.ClassicalNumberTheory.SqrtCFPeriodTwo

namespace MathLibrary.ClassicalNumberTheory

/-- Actual positive-index digit equals twice the initial integer part
exactly when the actual reduced denominator is one.
Math Workspace anchor: h-429f8be42ca624c9 -/
theorem sqrtCF_double_digit_iff_denominator_one (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (j : ℕ) (hj : 0<j) :
    ⌊cfCompleteQuotient (Real.sqrt (D:ℝ)) j⌋=2*⌊Real.sqrt (D:ℝ)⌋ ↔
      (sqrtCFState D j).2=1 := by
  constructor
  · intro h
    by_contra hn
    have hb := sqrtCFState_reduced_bounds D hD hD2 (j-1)
    dsimp only at hb
    rw [show j-1+1=j by omega] at hb
    obtain ⟨hq,_,_,_,_,hpmax,_⟩ := hb
    have ht : (2:ℤ)≤(sqrtCFState D j).2 := by omega
    have hqr : (0:ℝ)<((sqrtCFState D j).2:ℝ) := by exact_mod_cast hq
    have htr : (2:ℝ)≤((sqrtCFState D j).2:ℝ) := by exact_mod_cast ht
    obtain ⟨_,_,he⟩ := sqrtCFState_exact D hD j
    have hxlt : cfCompleteQuotient (Real.sqrt (D:ℝ)) j<Real.sqrt (D:ℝ) := by
      rw [he,div_lt_iff₀ hqr]
      have hh := mul_le_mul_of_nonneg_left htr (Real.sqrt_nonneg (D:ℝ))
      linarith
    have hα : 1<Real.sqrt (D:ℝ) := by
      have hD' : (1:ℝ)<D := by exact_mod_cast (show 1<D by omega)
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) hD'
    have hflo : (1:ℤ)≤⌊Real.sqrt (D:ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast hα.le)
    have hfr : (1:ℝ)≤(⌊Real.sqrt (D:ℝ)⌋:ℝ) := by exact_mod_cast hflo
    have hfup := (sqrtCF_floor_strict D hD).2
    have ha := Int.floor_le (cfCompleteQuotient (Real.sqrt (D:ℝ)) j)
    rw [h] at ha
    push_cast at ha
    linarith
  · intro hq
    have hret := (sqrtCF_denominator_one_iff_return D hD hD2 j hj).mp hq
    exact (sqrtCF_return_last_state D hD hD2 j hj hret).2.2.1

private theorem cf_equal_forward (x : ℝ) (m n : ℕ)
    (he : cfCompleteQuotient x (m+1)=cfCompleteQuotient x (n+1)) :
    ∀ k : ℕ, cfCompleteQuotient x (m+k+1)=cfCompleteQuotient x (n+k+1) := by
  intro k
  induction k with
  | zero => simpa using he
  | succ k ih =>
    have h := congrArg (fun t : ℝ => (Int.fract t)⁻¹) ih
    change cfCompleteQuotient x (m+k+1+1)=cfCompleteQuotient x (n+k+1+1) at h
    rw [show m+k+1+1=m+(k+1)+1 by omega,show n+k+1+1=n+(k+1)+1 by omega] at h
    exact h

/-- Distinct indices in an actual minimal period give distinct integer
states, via forward shifting to the first return.
Math Workspace anchor: h-429f8be42ca624c9 -/
theorem sqrtCF_period_state_injective (D : ℕ) (hD : ¬IsSquare D) (ell : ℕ)
    (hr : cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) (ell+1))
    (hm : ∀ k : ℕ, 0<k → k<ell →
      cfCompleteQuotient (Real.sqrt (D:ℝ)) 1≠cfCompleteQuotient (Real.sqrt (D:ℝ)) (k+1)) :
    Function.Injective (fun j : Fin ell => sqrtCFState D (j.val+1)) := by
  intro m n he
  by_contra hne
  have hneq : m.val≠n.val := fun h => hne (Fin.ext h)
  have hbefore : ∀ i j : Fin ell, i.val<j.val →
      sqrtCFState D (i.val+1)=sqrtCFState D (j.val+1) → False := by
    intro i j hij hijstate
    have hq := (sqrtCFState_repeat_iff D hD (i.val+1) (j.val+1)).mpr hijstate
    have hshift := cf_equal_forward (Real.sqrt (D:ℝ)) i.val j.val hq (ell-j.val)
    have hix : 0 < i.val+(ell-j.val) := by have := j.isLt; omega
    have hix' : i.val+(ell-j.val)<ell := by have := j.isLt; omega
    have hjx : j.val+(ell-j.val)+1=ell+1 := by have := j.isLt; omega
    rw [hjx] at hshift
    exact hm _ hix hix' (hr.trans hshift.symm)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact hbefore m n hlt he
  · exact hbefore n m hgt he.symm

/-- The genuine least period is bounded by the actual rectangle's number of
integer points, exactly the source bound floor sqrt D times floor 2 sqrt D.
Math Workspace anchor: h-429f8be42ca624c9 -/
theorem sqrtCF_minimal_period_card_bound (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ ell : ℕ, 0<ell ∧
      cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) (ell+1) ∧
      (∀ k : ℕ, 0<k → k<ell →
        cfCompleteQuotient (Real.sqrt (D:ℝ)) 1≠cfCompleteQuotient (Real.sqrt (D:ℝ)) (k+1)) ∧
      (ell:ℤ)≤⌊Real.sqrt (D:ℝ)⌋*⌊2*Real.sqrt (D:ℝ)⌋ := by
  obtain ⟨ell,hp,hr,hm,_⟩ := sqrtCF_minimal_period D hD hD2
  let S := (Finset.Icc (1:ℤ) ⌊Real.sqrt (D:ℝ)⌋) ×ˢ (Finset.Icc (1:ℤ) ⌊2*Real.sqrt (D:ℝ)⌋)
  let f : Fin ell → S := fun j => ⟨sqrtCFState D (j.val+1),sqrtCFState_finite_rectangle D hD hD2 j.val⟩
  have hinj : Function.Injective f := by
    intro m n he
    apply sqrtCF_period_state_injective D hD ell hr hm
    exact congrArg Subtype.val he
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  dsimp [S] at hcard
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc,add_sub_cancel_right,add_sub_cancel_right] at hcard
  have h0 : (0:ℤ)≤⌊Real.sqrt (D:ℝ)⌋ := Int.le_floor.mpr (by simp)
  have h1 : (0:ℤ)≤⌊2*Real.sqrt (D:ℝ)⌋ := Int.le_floor.mpr (by push_cast; positivity)
  have hcast : (ell:ℤ)≤((⌊Real.sqrt (D:ℝ)⌋.toNat:ℕ):ℤ)*((⌊2*Real.sqrt (D:ℝ)⌋.toNat:ℕ):ℤ) := by
    exact_mod_cast hcard
  rw [Int.toNat_of_nonneg h0,Int.toNat_of_nonneg h1] at hcast
  exact ⟨ell,hp,hr,hm,hcast⟩

end MathLibrary.ClassicalNumberTheory
