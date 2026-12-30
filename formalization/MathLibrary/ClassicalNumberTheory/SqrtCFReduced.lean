import MathLibrary.ClassicalNumberTheory.SqrtCFState

namespace MathLibrary.ClassicalNumberTheory

/-- The actual conjugate of the actual integer-state quotient.
Math Workspace anchor: h-504b62c576e7ccde -/
noncomputable def sqrtCFConjugate (D n : ℕ) : ℝ :=
  (((sqrtCFState D n).1:ℝ)-Real.sqrt D)/((sqrtCFState D n).2:ℝ)

/-- Exact conjugate recurrence using the same floor, not an independently
chosen sequence of integer parts.
Math Workspace anchor: h-504b62c576e7ccde -/
theorem sqrtCFConjugate_recurrence (D : ℕ) (hD : ¬IsSquare D) (n : ℕ) :
    sqrtCFConjugate D (n+1)=
      (sqrtCFConjugate D n - (⌊cfCompleteQuotient (Real.sqrt D) n⌋:ℝ))⁻¹ := by
  let p := (sqrtCFState D n).1
  let q := (sqrtCFState D n).2
  let P := (sqrtCFState D (n+1)).1
  let Q := (sqrtCFState D (n+1)).2
  let a := ⌊cfCompleteQuotient (Real.sqrt D) n⌋
  obtain ⟨hq,hd,_⟩ := sqrtCFState_exact D hD n
  obtain ⟨hQ,_,_⟩ := sqrtCFState_exact D hD (n+1)
  change q≠0 at hq
  change Q≠0 at hQ
  change q∣(D:ℤ)-p^2 at hd
  obtain ⟨hP,hQeq⟩ := sqrtCFState_recurrence D n
  change P=a*q-p at hP
  change Q=((D:ℤ)-P^2)/q at hQeq
  obtain ⟨k,hk⟩ := hd
  have hd' : q∣(D:ℤ)-P^2 := by
    refine ⟨k+2*a*p-a^2*q,?_⟩
    rw [hP]
    calc
      _ = ((D:ℤ)-p^2)+q*(2*a*p-a^2*q) := by ring
      _ = _ := by rw [hk]; ring
  have he : Q*q=(D:ℤ)-P^2 := by rw [hQeq]; exact Int.ediv_mul_cancel hd'
  have he' : (Q:ℝ)*(q:ℝ)=(D:ℝ)-(P:ℝ)^2 := by exact_mod_cast he
  have hPr : (P:ℝ)=(a:ℝ)*(q:ℝ)-(p:ℝ) := by exact_mod_cast hP
  have hqr : (q:ℝ)≠0 := by exact_mod_cast hq
  have hQr : (Q:ℝ)≠0 := by exact_mod_cast hQ
  have hp0 : -(Real.sqrt D+(P:ℝ))≠0 := by
    intro hz
    have hirr := irrational_sqrt_natCast_iff.mpr hD
    apply hirr.ne_rational (-P) 1
    push_cast
    linarith
  change ((P:ℝ)-Real.sqrt D)/(Q:ℝ)=(((p:ℝ)-Real.sqrt D)/(q:ℝ)-(a:ℝ))⁻¹
  have hsub : ((p:ℝ)-Real.sqrt D)/(q:ℝ)-(a:ℝ)=-(Real.sqrt D+(P:ℝ))/(q:ℝ) := by
    rw [hPr]
    field_simp
    ring
  rw [hsub,inv_div]
  apply (div_eq_div_iff hQr hp0).mpr
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg D)]

private theorem inv_negative_reduced (x : ℝ) (hx : x < -1) :
    -1<x⁻¹ ∧ x⁻¹<0 := by
  have h1 : 1< -x := by linarith
  have h2 := inv_lt_one_of_one_lt₀ h1
  have h3 := inv_pos.mpr (zero_lt_one.trans h1)
  rw [inv_neg] at h2 h3
  exact ⟨by linarith,by linarith⟩

/-- All actual positive-index quotients are reduced, with their exact
conjugates strictly in (-1,0).
Math Workspace anchor: h-504b62c576e7ccde -/
theorem sqrtCFState_reduced (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) (n : ℕ) :
    1<cfCompleteQuotient (Real.sqrt D) (n+1) ∧
    -1<sqrtCFConjugate D (n+1) ∧ sqrtCFConjugate D (n+1)<0 := by
  have hirr := irrational_sqrt_natCast_iff.mpr hD
  have hα : 1<Real.sqrt D := by
    have htwo : (1:ℝ)<D := by exact_mod_cast (show 1<D by omega)
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) htwo
  have hFloor : ∀ j : ℕ, (1:ℤ)≤⌊cfCompleteQuotient (Real.sqrt D) j⌋ := by
    intro j
    apply Int.le_floor.mpr
    norm_num
    cases j with
    | zero => exact hα.le
    | succ j => exact (cfCompleteQuotient_succ_gt_one hirr j).le
  have hconj : ∀ j : ℕ, -1<sqrtCFConjugate D (j+1) ∧ sqrtCFConjugate D (j+1)<0 := by
    intro j
    induction j with
    | zero =>
      rw [sqrtCFConjugate_recurrence D hD 0]
      apply inv_negative_reduced
      have hfloor : (1:ℝ)≤(⌊cfCompleteQuotient (Real.sqrt D) 0⌋:ℝ) := by exact_mod_cast hFloor 0
      simp only [sqrtCFConjugate,sqrtCFState,Int.cast_zero,Int.cast_one,zero_sub,div_one]
      linarith
    | succ j ih =>
      rw [sqrtCFConjugate_recurrence D hD (j+1)]
      apply inv_negative_reduced
      have hfloor : (1:ℝ)≤(⌊cfCompleteQuotient (Real.sqrt D) (j+1)⌋:ℝ) := by exact_mod_cast hFloor (j+1)
      linarith [ih.2]
  exact ⟨cfCompleteQuotient_succ_gt_one hirr n,hconj n⟩

/-- Full exact bounds (19.3) on the true reduced integer state.
Math Workspace anchor: h-504b62c576e7ccde -/
theorem sqrtCFState_reduced_bounds (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) (n : ℕ) :
    let p := (sqrtCFState D (n+1)).1
    let q := (sqrtCFState D (n+1)).2
    0<q ∧
    0<Real.sqrt D-(p:ℝ) ∧
    Real.sqrt D-(p:ℝ)<(q:ℝ) ∧
    (q:ℝ)<Real.sqrt D+(p:ℝ) ∧
    0<p ∧ (p:ℝ)<Real.sqrt D ∧ (q:ℝ)<2*Real.sqrt D := by
  dsimp only
  let p := (sqrtCFState D (n+1)).1
  let q := (sqrtCFState D (n+1)).2
  obtain ⟨hx,hl,hu⟩ := sqrtCFState_reduced D hD hD2 n
  obtain ⟨hq,_,he⟩ := sqrtCFState_exact D hD (n+1)
  change q≠0 at hq
  change cfCompleteQuotient (Real.sqrt D) (n+1)=(Real.sqrt D+(p:ℝ))/(q:ℝ) at he
  rw [he] at hx
  change -1<((p:ℝ)-Real.sqrt D)/(q:ℝ) at hl
  change ((p:ℝ)-Real.sqrt D)/(q:ℝ)<0 at hu
  have hdiff : 0<2*Real.sqrt D/(q:ℝ) := by
    have heq : (Real.sqrt D+(p:ℝ))/(q:ℝ)-((p:ℝ)-Real.sqrt D)/(q:ℝ)=2*Real.sqrt D/(q:ℝ) := by
      rw [←sub_div]; congr 1; ring
    rw [←heq]
    linarith
  have hDpos : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hnum : 0<2*Real.sqrt D := by positivity
  have hqr : (0:ℝ)<q := (div_pos_iff_of_pos_left hnum).mp hdiff
  have hqpos : 0<q := by exact_mod_cast hqr
  have hpl : (p:ℝ)-Real.sqrt D<0 := by simpa only [zero_mul] using (div_lt_iff₀ hqr).mp hu
  have hqm : -1*(q:ℝ)<(p:ℝ)-Real.sqrt D := (lt_div_iff₀ hqr).mp hl
  have hqp : 1*(q:ℝ)<Real.sqrt D+(p:ℝ) := (lt_div_iff₀ hqr).mp hx
  have hpr : (0:ℝ)<p := by linarith
  have hp : 0<p := by exact_mod_cast hpr
  exact ⟨hqpos,by linarith,by linarith,by linarith,hp,by linarith,by linarith⟩

/-- Every actual positive-index state lies in the finite integer rectangle
specified by the original floor bounds.
Math Workspace anchor: h-504b62c576e7ccde -/
theorem sqrtCFState_finite_rectangle (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) (n : ℕ) :
    sqrtCFState D (n+1) ∈ (Finset.Icc (1:ℤ) ⌊Real.sqrt D⌋) ×ˢ
      (Finset.Icc (1:ℤ) ⌊2*Real.sqrt D⌋) := by
  obtain ⟨hq,_,_,_,hp,hpmax,hqmax⟩ := sqrtCFState_reduced_bounds D hD hD2 n
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨by omega,Int.le_floor.mpr hpmax.le⟩,
    Finset.mem_Icc.mpr ⟨by omega,Int.le_floor.mpr hqmax.le⟩⟩

end MathLibrary.ClassicalNumberTheory
