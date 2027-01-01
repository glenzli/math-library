import MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseOne

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseTwo
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
def lCBCEx2Root {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1)) : ZMod p :=
  -(lDot (Fin.init k) u : ZMod p)/(k (Fin.last d):ZMod p)

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_root_iff {p : ℕ} [Fact p.Prime] (b c z : ZMod p) (hc : c≠0) :
    b+c*z=0 ↔ z=(-b)/c := by
  constructor
  · intro h
    apply (eq_div_iff hc).2
    calc
      z*c = c*z := mul_comm _ _
      _ = (b+c*z)-b := by ring
      _ = -b := by rw [h,zero_sub]
  · intro h
    have he := (eq_div_iff hc).1 h
    calc
      b+c*z = b+z*c := by ring
      _ = b+(-b) := congrArg (fun x : ZMod p=>b+x) he
      _ = 0 := add_neg_cancel _

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_event_iff {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (a : lCBCChoice p) :
    a∈lCBCEvent (p:=p) u k ↔ k (Fin.last d)≠0 ∧
      (lDot (Fin.init k) u:ZMod p)+(k (Fin.last d):ZMod p)*a.val=0 := by
  change a∈Finset.univ.filter (fun z : lCBCChoice p=>k∈lCBCNewDual p u (lCBCInt z)) ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,l_cbc_new_mem]
  have H := ZMod.intCast_zmod_eq_zero_iff_dvd (lDot (Fin.init k) u+k (Fin.last d)*lCBCInt a) p
  push_cast at H
  rw [l_cbc_choice_cast] at H
  exact and_congr_right (fun _=>H.symm)

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_nondiv_full_root {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hdiv : ¬((p:ℤ)∣k (Fin.last d))) :
    ∀ z : ZMod p, (lDot (Fin.init k) u:ZMod p)+(k (Fin.last d):ZMod p)*z=0 ↔ z=lCBCEx2Root (p:=p) u k := by
  have hn : (k (Fin.last d):ZMod p)≠0 := fun h=>hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  intro z
  exact l_cbc_ex2_root_iff _ _ z hn

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_nondiv_event_iff {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hdiv : ¬((p:ℤ)∣k (Fin.last d))) (a : lCBCChoice p) :
    a∈lCBCEvent (p:=p) u k ↔ a.val=lCBCEx2Root (p:=p) u k := by
  have hk : k (Fin.last d)≠0 := by intro h; apply hdiv; rw [h]; exact dvd_zero _
  constructor
  · intro ha
    exact (l_cbc_ex2_nondiv_full_root u k hdiv a.val).mp ((l_cbc_ex2_event_iff u k a).mp ha).2
  · intro ha
    exact (l_cbc_ex2_event_iff u k a).mpr ⟨hk,(l_cbc_ex2_nondiv_full_root u k hdiv a.val).mpr ha⟩

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_nondiv_zero_event {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hdiv : ¬((p:ℤ)∣k (Fin.last d))) (hr : lCBCEx2Root (p:=p) u k=0) :
    lCBCEvent (p:=p) u k=∅ := by
  ext a
  rw [l_cbc_ex2_nondiv_event_iff u k hdiv,hr]
  simp [a.property]

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_nondiv_single_event {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hdiv : ¬((p:ℤ)∣k (Fin.last d))) (hr : lCBCEx2Root (p:=p) u k≠0) :
    lCBCEvent (p:=p) u k={⟨lCBCEx2Root (p:=p) u k,hr⟩} := by
  ext a
  rw [l_cbc_ex2_nondiv_event_iff u k hdiv,Finset.mem_singleton]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_nondiv_prob_exact {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hdiv : ¬((p:ℤ)∣k (Fin.last d))) :
    lCBCProb (p:=p) u k=if lCBCEx2Root (p:=p) u k=0 then 0 else ((p:ℝ)-1)⁻¹ := by
  by_cases hr : lCBCEx2Root (p:=p) u k=0
  · rw [if_pos hr,lCBCProb,l_cbc_ex2_nondiv_zero_event u k hdiv hr,Finset.card_empty,Nat.cast_zero,mul_zero]
  · rw [if_neg hr,lCBCProb,l_cbc_ex2_nondiv_single_event u k hdiv hr,Finset.card_singleton,Nat.cast_one,mul_one]

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_div_event_exact {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hk : k (Fin.last d)≠0) (hdiv : (p:ℤ)∣k (Fin.last d)) :
    lCBCEvent (p:=p) u k=if (lDot (Fin.init k) u:ZMod p)=0 then Finset.univ else ∅ := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  by_cases ha : (lDot (Fin.init k) u:ZMod p)=0
  · rw [if_pos ha]
    ext a
    simp [l_cbc_ex2_event_iff,hk,hz,ha]
  · rw [if_neg ha]
    ext a
    simp [l_cbc_ex2_event_iff,hk,hz,ha]

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_div_prob_exact {d p : ℕ} [hp : Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hk : k (Fin.last d)≠0) (hdiv : (p:ℤ)∣k (Fin.last d)) :
    lCBCProb (p:=p) u k=if (lDot (Fin.init k) u:ZMod p)=0 then 1 else 0 := by
  rw [lCBCProb,l_cbc_ex2_div_event_exact u k hk hdiv]
  by_cases ha : (lDot (Fin.init k) u:ZMod p)=0
  · rw [if_pos ha,if_pos ha,Finset.card_univ,l_cbc_choice_card,Nat.cast_sub hp.out.one_lt.le,Nat.cast_one]
    have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hp1.ne')
  · rw [if_neg ha,if_neg ha,Finset.card_empty,Nat.cast_zero,mul_zero]

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_two_masses {d p : ℕ} [hp : Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) :
    (∑' k,(lCBCLastMask (d:=d) {m : ℤ | m≠0}).indicator (lCBCFracWeight s γ lam) k)=
      lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) ∧
    (∑' k,(lCBCLastMask (d:=d) {m : ℤ | m≠0 ∧ (p:ℤ)∣m}).indicator (lCBCFracWeight s γ lam) k)=
      (p:ℝ)^(-(2*(s (Fin.last d)*lam)))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
        ∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) :=
  ⟨l_cbc_mask_full_exact hg hsm,l_cbc_mask_div_exact hp.out.pos hg hsm⟩

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_expectation_collision {d p : ℕ} [hp : Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (hl : 0<lam) (h1 : lam≤1)
    (u : lFrequency d) :
    lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam)≤
      ∑' k,lCBCProb (p:=p) u k*lCBCFracWeight s γ lam k := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hi : 0≤((p:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  calc
    _ ≤ lCBCMean (fun z : lCBCChoice p=>∑' k,(lCBCNewDual p u (lCBCInt z)).indicator (lCBCFracWeight s γ lam) k) := by
      unfold lCBCMean
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z _=>l_cbc_delta_fractional_le hs hg hsm hl h1 p u (lCBCInt z))) hi
    _ = _ := l_cbc_mean_frac_collision hg hsm u

/-- Math Workspace anchor: h-e66e9031867a2fb0 -/
theorem l_cbc_ex2_expected_bound {d p : ℕ} [Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (hl : 0<lam) (h1 : lam≤1)
    (u : lFrequency d) :
    lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam)≤
      (((p:ℝ)-1)⁻¹+(p:ℝ)^(-(2*(s (Fin.last d)*lam))))*
        lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) ∧
    (((p:ℝ)-1)⁻¹+(p:ℝ)^(-(2*(s (Fin.last d)*lam))))*
        lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam)≤
      (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
        ∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := l_cbc_mean_delta_chain hs hg hsm hl h1 u

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseTwo
