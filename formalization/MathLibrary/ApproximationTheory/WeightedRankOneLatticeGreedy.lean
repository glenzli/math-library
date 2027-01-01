import MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-e946768b326db012 -/
def lCBCOne (p : ℕ) [Fact p.Prime] : lCBCChoice p := ⟨1,one_ne_zero⟩

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_one_int (p : ℕ) [hp : Fact p.Prime] : lCBCInt (lCBCOne p)=1 := by
  have h : (1 : ZMod p).val=1 := ZMod.val_one'' hp.out.ne_one
  change ((1 : ZMod p).val:ℤ)=1
  exact_mod_cast h

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_first_mem {p : ℕ} [Fact p.Prime] (u : lFrequency 0) (z : lCBCChoice p) (k : lFrequency 1) :
    k∈lCBCNewDual p u (lCBCInt z) ↔ k (Fin.last 0)≠0 ∧ (p:ℤ)∣k (Fin.last 0) := by
  rw [l_cbc_new_mem]
  have h : lDot (Fin.init k) u=0 := by simp [lDot]
  rw [h,zero_add]
  constructor
  · rintro ⟨hk,hd⟩
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at H
    rw [l_cbc_choice_cast] at H
    exact ⟨hk,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp H).resolve_right z.property)⟩
  · rintro ⟨hk,hd⟩
    exact ⟨hk,dvd_mul_of_dvd_left hd _⟩

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_first_delta_equal {p : ℕ} [Fact p.Prime] (s γ : Fin 1 → ℝ) (u : lFrequency 0)
    (a b : lCBCChoice p) : lCBCDelta s γ p u (lCBCInt a)=lCBCDelta s γ p u (lCBCInt b) := by
  have h : lCBCNewDual p u (lCBCInt a)=lCBCNewDual p u (lCBCInt b) := by
    ext k
    rw [l_cbc_first_mem u a k,l_cbc_first_mem u b k]
  unfold lCBCDelta
  rw [h]

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_minimizer_exists {d p : ℕ} [Fact p.Prime] (s γ : Fin (d+1) → ℝ) (u : lFrequency d) :
    ∃ z : lCBCChoice p,∀ y : lCBCChoice p,lCBCDelta s γ p u (lCBCInt z)≤lCBCDelta s γ p u (lCBCInt y) := by
  letI : Nonempty (lCBCChoice p) := ⟨lCBCOne p⟩
  obtain ⟨z,_,hz⟩:=Finset.exists_min_image Finset.univ
    (fun a : lCBCChoice p=>lCBCDelta s γ p u (lCBCInt a)) Finset.univ_nonempty
  exact ⟨z,fun y=>hz y (Finset.mem_univ y)⟩

/-- Math Workspace anchor: h-e946768b326db012 -/
def lCBCMinimumChoice {d p : ℕ} [Fact p.Prime] (s γ : Fin (d+1) → ℝ) (u : lFrequency d) : lCBCChoice p :=
  if d=0 then lCBCOne p else Classical.choose (l_cbc_minimizer_exists (p:=p) s γ u)

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_choice_minimum {d p : ℕ} [Fact p.Prime] (s γ : Fin (d+1) → ℝ) (u : lFrequency d)
    (y : lCBCChoice p) : lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))≤lCBCDelta s γ p u (lCBCInt y) := by
  by_cases hd : d=0
  · subst d
    rw [lCBCMinimumChoice,if_pos rfl]
    exact (l_cbc_first_delta_equal s γ u (lCBCOne p) y).le
  · rw [lCBCMinimumChoice,if_neg hd]
    exact Classical.choose_spec (l_cbc_minimizer_exists (p:=p) s γ u) y

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_choice_first_one {p : ℕ} [Fact p.Prime] (s γ : Fin 1 → ℝ) (u : lFrequency 0) :
    lCBCInt (lCBCMinimumChoice (p:=p) s γ u)=1 := by
  rw [lCBCMinimumChoice,if_pos rfl,l_cbc_one_int]

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_mean_dominates {p : ℕ} [hp : Fact p.Prime] (f : lCBCChoice p → ℝ) (z : lCBCChoice p)
    (hmin : ∀ y,f z≤f y) : f z≤lCBCMean f := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have H : (∑ _y : lCBCChoice p,f z)≤∑ y : lCBCChoice p,f y := Finset.sum_le_sum (fun y _=>hmin y)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,l_cbc_choice_card,Nat.cast_sub hp.out.one_lt.le,Nat.cast_one] at H
  unfold lCBCMean
  calc
    f z = ((p:ℝ)-1)⁻¹*(((p:ℝ)-1)*f z) := by rw [←mul_assoc,inv_mul_cancel₀ hp0.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hp0.le)

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_choice_frac_le_mean {d p : ℕ} [Fact p.Prime] (s : Fin (d+1) → ℝ) {γ : Fin (d+1) → ℝ}
    (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 0<lam) (u : lFrequency d) :
    (lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u)))^lam≤
      lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam) := by
  apply l_cbc_mean_dominates (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam) (lCBCMinimumChoice (p:=p) s γ u)
  intro y
  exact Real.rpow_le_rpow (l_cbc_delta_nonneg s hg p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u)))
    (l_cbc_choice_minimum s γ u y) hl.le

/-- Math Workspace anchor: h-e946768b326db012 -/
def lCBCError {d : ℕ} (s γ : Fin d → ℝ) (p : ℕ) (u : lFrequency d) (θ : lTorus d) : ℝ :=
  if d=0 then 0 else lWeightedEDet s γ p u θ

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_error_nonneg {d p : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hp : 0<p) (u : lFrequency d) (θ : lTorus d) :
    0≤lCBCError s γ p u θ := by
  by_cases hd : d=0
  · rw [lCBCError,if_pos hd]
  · rw [lCBCError,if_neg hd,(l_weighted_det_exact_square (Nat.pos_of_ne_zero hd) hs hg hp u θ).1]
    exact Real.sqrt_nonneg _

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_error_square {d : ℕ} (s γ : Fin d → ℝ) (p : ℕ) (u : lFrequency d) (θ : lTorus d) :
    (lCBCError s γ p u θ)^2=lCBCSquaredRisk s γ p u θ := by
  by_cases hd : d=0 <;> simp [lCBCError,lCBCSquaredRisk,hd]

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_error_fractional {d p : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hp : 0<p) (u : lFrequency d) (θ : lTorus d) (lam : ℝ) :
    (lCBCError s γ p u θ)^(2*lam)=(lCBCSquaredRisk s γ p u θ)^lam := by
  rw [←l_cbc_error_square,←Real.rpow_two,←Real.rpow_mul (l_cbc_error_nonneg hs hg hp u θ)]

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_fractional_recurrence {d p : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hp : 0<p) {lam : ℝ} (hl : 0<lam) (h1 : lam≤1)
    (u : lFrequency d) (z : ℤ) (θ : lTorus (d+1)) (θ' : lTorus d) :
    (lCBCError s γ p (Fin.snoc u z) θ)^(2*lam)≤
      (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+(lCBCDelta s γ p u z)^lam := by
  have hprev : (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)=
      (lCBCSquaredRisk (Fin.init s) (Fin.init γ) p u θ')^lam :=
    l_cbc_error_fractional (s:=Fin.init s) (γ:=Fin.init γ) (fun i=>hs i.castSucc) (fun i=>hg i.castSucc) hp u θ' lam
  rw [l_cbc_error_fractional hs hg hp, l_cbc_squared_risk_split hs hg hp u z θ θ',hprev]
  have hP : 0≤lCBCSquaredRisk (Fin.init s) (Fin.init γ) p u θ' := by
    rw [←l_cbc_error_square]
    exact sq_nonneg _
  exact Real.rpow_add_le_add_rpow hP (l_cbc_delta_nonneg s hg p u z) hl.le h1

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_greedy_recurrence {d p : ℕ} [hp : Fact p.Prime] {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (u : lFrequency d) (θ : lTorus (d+1)) (θ' : lTorus d) :
    let z := lCBCInt (lCBCMinimumChoice (p:=p) s γ u)
    (lCBCError s γ p (Fin.snoc u z) θ)^(2*lam)≤
      (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+(lCBCDelta s γ p u z)^lam ∧
    (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+(lCBCDelta s γ p u z)^lam≤
      (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+
        (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  dsimp only
  refine ⟨l_cbc_fractional_recurrence hs hg hp.out.pos hl h1 u _ θ θ',?_⟩
  have H := (l_cbc_choice_frac_le_mean (p:=p) s hg hl u).trans
    ((l_cbc_mean_delta_chain (p:=p) hs hg hsm hl h1 u).1.trans (l_cbc_mean_delta_chain (p:=p) hs hg hsm hl h1 u).2)
  exact add_le_add le_rfl H

/-- Math Workspace anchor: h-e946768b326db012 -/
theorem l_cbc_greedy_original {d p : ℕ} [Fact p.Prime] {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth (Nat.zero_lt_succ d) s)<lam)
    (h1 : lam≤1) (u : lFrequency d) (θ : lTorus (d+1)) (θ' : lTorus d) :
    (lCBCError s γ p (Fin.snoc u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))) θ)^(2*lam)≤
      (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+
        (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  obtain ⟨hl0,hsm⟩:=l_cbc_fractional_smooth (Nat.zero_lt_succ d) hs hl
  obtain ⟨H1,H2⟩:=l_cbc_greedy_recurrence (p:=p) hs hg hsm hl0 h1 u θ θ'
  exact H1.trans H2

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy
