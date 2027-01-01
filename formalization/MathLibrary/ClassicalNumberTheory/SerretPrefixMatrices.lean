import MathLibrary.ClassicalNumberTheory.SerretElementaryOperations

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- The genuine pure-period 4,1 complete quotient.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
noncomputable def serretPrefixZ : ℝ := 2+2*Real.sqrt 2

/-- The other complete quotient in the same pure period.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
noncomputable def serretPrefixW : ℝ := (1+Real.sqrt 2)/2

/-- The two actual continued fractions with the indicated finite prefixes.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
noncomputable def serretPrefixX : ℝ := 2+(3+serretPrefixZ⁻¹)⁻¹

/-- The second actual continued fraction with initial digits -1;5.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
noncomputable def serretPrefixY : ℝ := -1+(5+serretPrefixZ⁻¹)⁻¹

/-- Exact two-state return equations and integer parts, not simply an
assumed pure period.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_period41_eqs :
    4<serretPrefixZ ∧ serretPrefixZ<5 ∧
    1<serretPrefixW ∧ serretPrefixW<2 ∧
    ⌊serretPrefixZ⌋=(4:ℤ) ∧ ⌊serretPrefixW⌋=(1:ℤ) ∧
    (Int.fract serretPrefixZ)⁻¹=serretPrefixW ∧
    (Int.fract serretPrefixW)⁻¹=serretPrefixZ := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hlo : (1:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 2<(3/2:ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hz : 4<serretPrefixZ := by unfold serretPrefixZ; linarith
  have hZ : serretPrefixZ<5 := by unfold serretPrefixZ; linarith
  have hw : 1<serretPrefixW := by unfold serretPrefixW; linarith
  have hW : serretPrefixW<2 := by unfold serretPrefixW; linarith
  have hfz : ⌊serretPrefixZ⌋=4 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨hz.le,hZ⟩
  have hfw : ⌊serretPrefixW⌋=1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨hw.le,hW⟩
  refine ⟨hz,hZ,hw,hW,hfz,hfw,?_,?_⟩
  · rw [Int.fract,hfz]
    norm_num only [Int.cast_ofNat]
    apply inv_eq_of_mul_eq_one_right
    unfold serretPrefixZ serretPrefixW
    nlinarith only [hs]
  · rw [Int.fract,hfw,Int.cast_one]
    apply inv_eq_of_mul_eq_one_right
    unfold serretPrefixZ serretPrefixW
    nlinarith only [hs]

/-- Every actual complete quotient of Z alternates between these two
states, so the genuine positive digits are 4,1 repeated.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_period41_quotients (n : ℕ) :
    cfCompleteQuotient serretPrefixZ n =
      if n%2=0 then serretPrefixZ else serretPrefixW := by
  obtain ⟨_,_,_,_,_,_,hz,hw⟩ := serret_prefix_period41_eqs
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient serretPrefixZ n))⁻¹=_
    rw [ih]
    by_cases h : n%2=0
    · rw [if_pos h,if_neg (by omega : (n+1)%2≠0),hz]
    · rw [if_neg h,if_pos (by omega : (n+1)%2=0),hw]

/-- All actual digits of the shared pure-period quotient.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_period41_digits (n : ℕ) :
    ⌊cfCompleteQuotient serretPrefixZ n⌋ =
      if n%2=0 then (4:ℤ) else 1 := by
  obtain ⟨_,_,_,_,hfz,hfw,_,_⟩ := serret_prefix_period41_eqs
  rw [serret_prefix_period41_quotients]
  by_cases h : n%2=0
  · simp [h,hfz]
  · simp [h,hfw]

private theorem serret_prefix_insert (a : ℤ) {t : ℝ} (ht : 1<t) :
    ⌊(a:ℝ)+t⁻¹⌋=a ∧ cfCompleteQuotient ((a:ℝ)+t⁻¹) 1=t := by
  have hp : 0<t⁻¹ := inv_pos.mpr (zero_lt_one.trans ht)
  have hb : t⁻¹<1 := inv_lt_one_of_one_lt₀ ht
  have hf : ⌊(a:ℝ)+t⁻¹⌋=a := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by linarith,by linarith⟩
  refine ⟨hf,?_⟩
  change (Int.fract ((a:ℝ)+t⁻¹))⁻¹=t
  rw [Int.fract,hf,add_sub_cancel_left,inv_inv]

/-- The given X and Y have exactly the specified first two digits and
then share the actual quotient Z.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_heads :
    ⌊serretPrefixX⌋=(2:ℤ) ∧ ⌊cfCompleteQuotient serretPrefixX 1⌋=(3:ℤ) ∧
    cfCompleteQuotient serretPrefixX 2=serretPrefixZ ∧
    ⌊serretPrefixY⌋=(-1:ℤ) ∧ ⌊cfCompleteQuotient serretPrefixY 1⌋=(5:ℤ) ∧
    cfCompleteQuotient serretPrefixY 2=serretPrefixZ := by
  have hz : 1<serretPrefixZ := by linarith [serret_prefix_period41_eqs.1]
  have hzp := inv_pos.mpr (zero_lt_one.trans hz)
  obtain ⟨hx1,hx2⟩ := serret_prefix_insert 3 hz
  obtain ⟨hy1,hy2⟩ := serret_prefix_insert 5 hz
  have hu : 1<3+serretPrefixZ⁻¹ := by linarith
  have hv : 1<5+serretPrefixZ⁻¹ := by linarith
  obtain ⟨hxf,hxq⟩ := serret_prefix_insert 2 hu
  obtain ⟨hyf,hyq⟩ := serret_prefix_insert (-1) hv
  change ⌊serretPrefixX⌋=2 at hxf
  change cfCompleteQuotient serretPrefixX 1=3+serretPrefixZ⁻¹ at hxq
  norm_num only [Int.cast_neg,Int.cast_one] at hyf hyq
  change ⌊serretPrefixY⌋= -1 at hyf
  change cfCompleteQuotient serretPrefixY 1=5+serretPrefixZ⁻¹ at hyq
  refine ⟨hxf,?_,?_,hyf,?_,?_⟩
  · rw [hxq]; exact hx1
  · change (Int.fract (cfCompleteQuotient serretPrefixX 1))⁻¹=serretPrefixZ
    rw [hxq]; exact hx2
  · rw [hyq]; exact hy1
  · change (Int.fract (cfCompleteQuotient serretPrefixY 1))⁻¹=serretPrefixZ
    rw [hyq]; exact hy2

/-- The entire actual infinite tails agree with the pure periodic Z,
at every subsequent index of each of the two given numbers.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_complete_tails (n : ℕ) :
    cfCompleteQuotient serretPrefixX (2+n)=cfCompleteQuotient serretPrefixZ n ∧
    cfCompleteQuotient serretPrefixY (2+n)=cfCompleteQuotient serretPrefixZ n := by
  obtain ⟨_,_,hx,_,_,hy⟩ := serret_prefix_heads
  constructor
  · simpa only [zero_add] using serret_shared_complete_tail
      (show cfCompleteQuotient serretPrefixX 2=cfCompleteQuotient serretPrefixZ 0 from hx) n
  · simpa only [zero_add] using serret_shared_complete_tail
      (show cfCompleteQuotient serretPrefixY 2=cfCompleteQuotient serretPrefixZ 0 from hy) n

/-- Both true numbers and the common quotient are irrational, and their
native continued fraction streams have the exact common infinite tail.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_irrational_tails :
    Irrational serretPrefixZ ∧ Irrational serretPrefixX ∧ Irrational serretPrefixY ∧
    serretTailEquivalent serretPrefixX serretPrefixY ∧
    ∀ n : ℕ, (GenContFract.of serretPrefixX).s.get? (n+1) =
      (GenContFract.of serretPrefixY).s.get? (n+1) := by
  have hz : Irrational serretPrefixZ := by
    have h := (irrational_sqrt_two.intCast_mul (m:=2) (by decide)).intCast_add 2
    simpa only [serretPrefixZ,Int.cast_ofNat] using h
  have hx : Irrational serretPrefixX := by
    have h := ((hz.inv.intCast_add 3).inv).intCast_add 2
    simpa only [serretPrefixX,Int.cast_ofNat] using h
  have hy : Irrational serretPrefixY := by
    have h := ((hz.inv.intCast_add 5).inv).intCast_add (-1)
    simpa [serretPrefixY] using h
  obtain ⟨_,_,hx2,_,_,hy2⟩ := serret_prefix_heads
  have hq : cfCompleteQuotient serretPrefixX 2=cfCompleteQuotient serretPrefixY 2 :=
    hx2.trans hy2.symm
  refine ⟨hz,hx,hy,⟨2,2,hq⟩,?_⟩
  intro n
  have h := serret_prefix_complete_tails n
  have hc : cfCompleteQuotient serretPrefixX (n+1+1)=
      cfCompleteQuotient serretPrefixY (n+1+1) := by
    rw [show n+1+1=2+n by omega,h.1,h.2]
  have hpx := get?_of_eq_some_of_succ_get?_intFractPair_stream
    (cfCompleteQuotient_stream hx (n+1+1))
  have hpy := get?_of_eq_some_of_succ_get?_intFractPair_stream
    (cfCompleteQuotient_stream hy (n+1+1))
  rw [hpx,hpy,hc]

/-- The exact integer matrix M(a) of initial digit a.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
def serretPrefixMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a,1;1,0]

/-- Genuine matrix multiplication for the two prefixes, the two-sided
integer inverse of Mx, their connecting product and determinant.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_matrices :
    let mx := (!![7,2;3,1] : Matrix (Fin 2) (Fin 2) ℤ)
    let my := (!![-4,-1;5,1] : Matrix (Fin 2) (Fin 2) ℤ)
    let ix := (!![1,-2;-3,7] : Matrix (Fin 2) (Fin 2) ℤ)
    let m := (!![-1,1;2,-3] : Matrix (Fin 2) (Fin 2) ℤ)
    serretPrefixMatrix 2 * serretPrefixMatrix 3=mx ∧
    serretPrefixMatrix (-1)*serretPrefixMatrix 5=my ∧
    mx*ix=1 ∧ ix*mx=1 ∧ my*ix=m ∧ m.det=1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [serretPrefixMatrix,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [serretPrefixMatrix,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  · norm_num [Matrix.det_fin_two_of]

/-- The actual rational actions of the two finite-prefix matrices, with
the true common quotient Z as input.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_actions :
    serretPrefixX=(7*serretPrefixZ+2)/(3*serretPrefixZ+1) ∧
    serretPrefixY=(-4*serretPrefixZ-1)/(5*serretPrefixZ+1) := by
  have hz : 0<serretPrefixZ := by linarith [serret_prefix_period41_eqs.1]
  have hi := inv_pos.mpr hz
  have h3 : 0<3*serretPrefixZ+1 := by linarith
  have h5 : 0<5*serretPrefixZ+1 := by linarith
  have hx : 0<3+serretPrefixZ⁻¹ := by linarith
  have hy : 0<5+serretPrefixZ⁻¹ := by linarith
  constructor
  · unfold serretPrefixX
    field_simp [hz.ne',h3.ne',hx.ne']
    ring
  · unfold serretPrefixY
    field_simp [hz.ne',h5.ne',hy.ne']
    ring

/-- Applying the actual connecting matrix delivers precisely the required
fractional linear relation, on the true two input numbers.
Math Workspace anchor: h-4c5cc9f3ee0a7b1c -/
theorem serret_prefix_relation :
    (2*serretPrefixX-3)≠0 ∧
    serretPrefixY=(1-serretPrefixX)/(2*serretPrefixX-3) := by
  have hz : 0<serretPrefixZ := by linarith [serret_prefix_period41_eqs.1]
  have hi := inv_pos.mpr hz
  have h3 : 0<3*serretPrefixZ+1 := by linarith
  have h5 : 0<5*serretPrefixZ+1 := by linarith
  have hx : 2<serretPrefixX := by
    unfold serretPrefixX
    linarith [inv_pos.mpr (show 0<3+serretPrefixZ⁻¹ by linarith)]
  have hd : 2*serretPrefixX-3≠0 := by linarith
  refine ⟨hd, (eq_div_iff hd).mpr ?_⟩
  rw [serret_prefix_actions.1,serret_prefix_actions.2]
  field_simp [h3.ne',h5.ne']
  ring

#check serretPrefixZ
#print axioms serretPrefixZ
#check serretPrefixW
#print axioms serretPrefixW
#check serretPrefixX
#print axioms serretPrefixX
#check serretPrefixY
#print axioms serretPrefixY
#check serret_prefix_period41_eqs
#print axioms serret_prefix_period41_eqs
#check serret_prefix_period41_quotients
#print axioms serret_prefix_period41_quotients
#check serret_prefix_period41_digits
#print axioms serret_prefix_period41_digits
#check serret_prefix_heads
#print axioms serret_prefix_heads
#check serret_prefix_complete_tails
#print axioms serret_prefix_complete_tails
#check serret_prefix_irrational_tails
#print axioms serret_prefix_irrational_tails
#check serretPrefixMatrix
#print axioms serretPrefixMatrix
#check serret_prefix_matrices
#print axioms serret_prefix_matrices
#check serret_prefix_actions
#print axioms serret_prefix_actions
#check serret_prefix_relation
#print axioms serret_prefix_relation

end MathLibrary.ClassicalNumberTheory
