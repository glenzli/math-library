import MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
abbrev lCBCChoice (p : ℕ) := {z : ZMod p // z≠0}

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCInt {p : ℕ} (z : lCBCChoice p) : ℤ := (z.val.val : ℤ)

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_choice_card (p : ℕ) [Fact p.Prime] : Fintype.card (lCBCChoice p)=p-1 := by
  unfold lCBCChoice
  rw [Fintype.card_subtype_compl (fun z : ZMod p=>z=0),Fintype.card_subtype_eq,ZMod.card]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_choice_cast {p : ℕ} [Fact p.Prime] (z : lCBCChoice p) :
    (lCBCInt z : ZMod p)=z.val := by
  rw [lCBCInt,Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCMean {p : ℕ} [Fact p.Prime] (f : lCBCChoice p → ℝ) : ℝ :=
  ((p:ℝ)-1)⁻¹*(∑ z,f z)

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_mean_uniform {p : ℕ} [hp : Fact p.Prime] (f : lCBCChoice p → ℝ) :
    lCBCMean f=(Fintype.card (lCBCChoice p):ℝ)⁻¹*(∑ z,f z) := by
  rw [lCBCMean,l_cbc_choice_card,Nat.cast_sub hp.out.one_lt.le,Nat.cast_one]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCEvent {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1)) :
    Finset (lCBCChoice p) := Finset.univ.filter (fun z=>k∈lCBCNewDual p u (lCBCInt z))

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCProb {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1)) : ℝ :=
  ((p:ℝ)-1)⁻¹*((lCBCEvent (p:=p) u k).card:ℝ)

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_event_card_le_one {d p : ℕ} [Fact p.Prime] (u : lFrequency d)
    (k : lFrequency (d+1)) (hdiv : ¬((p:ℤ)∣k (Fin.last d))) :
    (lCBCEvent (p:=p) u k).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  change a∈Finset.univ.filter (fun z : lCBCChoice p=>k∈lCBCNewDual p u (lCBCInt z)) at ha
  change b∈Finset.univ.filter (fun z : lCBCChoice p=>k∈lCBCNewDual p u (lCBCInt z)) at hb
  have ha' : k∈lCBCNewDual p u (lCBCInt a) := (Finset.mem_filter.mp ha).2
  have hb' : k∈lCBCNewDual p u (lCBCInt b) := (Finset.mem_filter.mp hb).2
  have hA := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((l_cbc_new_mem p u (lCBCInt a) k).mp ha').2
  have hB := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((l_cbc_new_mem p u (lCBCInt b) k).mp hb').2
  push_cast at hA hB
  rw [l_cbc_choice_cast] at hA hB
  have hn : (k (Fin.last d):ZMod p)≠0 := fun h=>hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  apply Subtype.ext
  exact mul_left_cancel₀ hn (add_left_cancel (hA.trans hB.symm))

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_prob_bounds {d p : ℕ} [hp : Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1)) :
    0≤lCBCProb (p:=p) u k ∧ lCBCProb (p:=p) u k≤1 := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have hc : ((lCBCEvent (p:=p) u k).card:ℝ)≤(p:ℝ)-1 := by
    have hn : (lCBCEvent (p:=p) u k).card≤Fintype.card (lCBCChoice p) := Finset.card_le_univ _
    rw [l_cbc_choice_card] at hn
    have H : ((lCBCEvent (p:=p) u k).card:ℝ)≤((p-1:ℕ):ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub hp.out.one_lt.le,Nat.cast_one] at H
    exact H
  unfold lCBCProb
  refine ⟨mul_nonneg (inv_nonneg.mpr hp0.le) (Nat.cast_nonneg _),?_⟩
  calc
    _ ≤ ((p:ℝ)-1)⁻¹*((p:ℝ)-1) := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hp0.le)
    _ = 1 := inv_mul_cancel₀ hp0.ne'

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_prob_nondiv {d p : ℕ} [hp : Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hdiv : ¬((p:ℤ)∣k (Fin.last d))) : lCBCProb (p:=p) u k≤((p:ℝ)-1)⁻¹ := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hn : 0≤((p:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hc : ((lCBCEvent (p:=p) u k).card:ℝ)≤1 := by exact_mod_cast l_cbc_event_card_le_one u k hdiv
  unfold lCBCProb
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hn

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_prob_last_zero {d p : ℕ} [Fact p.Prime] (u : lFrequency d) (k : lFrequency (d+1))
    (hk : k (Fin.last d)=0) : lCBCProb (p:=p) u k=0 := by
  have h : lCBCEvent (p:=p) u k=∅ := by
    ext z
    simp [lCBCEvent,l_cbc_new_mem,hk]
  rw [lCBCProb,h,Finset.card_empty,Nat.cast_zero,mul_zero]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCFracWeight {d : ℕ} (s γ : Fin d → ℝ) (lam : ℝ) (k : lFrequency d) : ℝ :=
  (lWeightedInvWeight s γ k)^lam

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_frac_weight_nonneg {d : ℕ} (s : Fin d → ℝ) {γ : Fin d → ℝ}
    (hg : ∀ i,0<γ i) (lam : ℝ) (k : lFrequency d) : 0≤lCBCFracWeight s γ lam k :=
  Real.rpow_nonneg (l_weighted_product_pos s hg k).le lam

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_frac_mask_summable {d : ℕ} {s γ : Fin d → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (U : Set (lFrequency d)) :
    Summable (U.indicator (lCBCFracWeight s γ lam)) := by
  apply (l_cbc_frac_full_sum hg hsm).1.of_nonneg_of_le
  · intro k
    by_cases hk : k∈U
    · rw [Set.indicator_of_mem hk]
      exact l_cbc_frac_weight_nonneg s hg lam k
    · rw [Set.indicator_of_notMem hk]
  · intro k
    by_cases hk : k∈U
    · rw [Set.indicator_of_mem hk]
      exact le_rfl
    · rw [Set.indicator_of_notMem hk]
      exact l_cbc_frac_weight_nonneg s hg lam k

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_delta_fractional_le {d : ℕ} {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (N : ℕ) (u : lFrequency d) (z : ℤ) :
    (lCBCDelta s γ N u z)^lam≤∑' k,(lCBCNewDual N u z).indicator (lCBCFracWeight s γ lam) k := by
  rw [←tsum_subtype (lCBCNewDual N u z) (lCBCFracWeight s γ lam)]
  exact l_frac_tsum_real (fun k : ↥(lCBCNewDual N u z)=>lWeightedInvWeight s γ k.val)
    (fun k=>(l_weighted_product_pos s hg k.val).le) hl h1 (l_cbc_delta_summable hs hg N u z)
    ((l_cbc_frac_full_sum hg hsm).1.subtype _)

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_mean_frac_collision {d p : ℕ} [Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (u : lFrequency d) :
    lCBCMean (fun z : lCBCChoice p=>∑' k,(lCBCNewDual p u (lCBCInt z)).indicator (lCBCFracWeight s γ lam) k)=
      ∑' k,lCBCProb (p:=p) u k*lCBCFracWeight s γ lam k := by
  unfold lCBCMean
  rw [←Summable.tsum_finsetSum (fun (z : lCBCChoice p) _=>l_cbc_frac_mask_summable hg hsm (lCBCNewDual p u (lCBCInt z))),←tsum_mul_left]
  apply tsum_congr
  intro k
  have H (z : lCBCChoice p) : (lCBCNewDual p u (lCBCInt z)).indicator (lCBCFracWeight s γ lam) k=
      (if k∈lCBCNewDual p u (lCBCInt z) then (1:ℝ) else 0)*lCBCFracWeight s γ lam k := by
    by_cases hz : k∈lCBCNewDual p u (lCBCInt z) <;> simp [Set.indicator,hz]
  simp_rw [H]
  rw [←Finset.sum_mul,Finset.sum_boole]
  unfold lCBCProb lCBCEvent
  ring

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCLastMask {d : ℕ} (P : Set ℤ) : Set (lFrequency (d+1)) := {k | k (Fin.last d)∈P}

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_frac_split {d : ℕ} (s : Fin (d+1) → ℝ) {γ : Fin (d+1) → ℝ}
    (hg : ∀ i,0<γ i) (lam : ℝ) (k : lFrequency (d+1)) :
    lCBCFracWeight s γ lam k =
      lCBCFracWeight (Fin.init s) (Fin.init γ) lam (Fin.init k)*
        (lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) (k (Fin.last d)))^lam := by
  have hP : 0≤lWeightedInvWeight (Fin.init s) (Fin.init γ) (Fin.init k) :=
    (l_weighted_product_pos (Fin.init s) (γ:=Fin.init γ) (fun i=>hg i.castSucc) (Fin.init k)).le
  have hL := (l_weighted_inv_pos (s (Fin.last d)) (hg (Fin.last d)) (k (Fin.last d))).le
  unfold lCBCFracWeight
  rw [l_cbc_weight_split,Real.mul_rpow hP hL]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_last_mask_factor {d : ℕ} {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (P : Set ℤ) :
    (∑' k,(lCBCLastMask (d:=d) P).indicator (lCBCFracWeight s γ lam) k)=
      (∑' m : ℤ,P.indicator (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam) m)*
        ∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  let f := P.indicator (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam)
  let g := lCBCFracWeight (Fin.init s) (Fin.init γ) lam
  let W := (lCBCLastMask (d:=d) P).indicator (lCBCFracWeight s γ lam)
  let e : ℤ × lFrequency d ≃ lFrequency (d+1) := Fin.snocEquiv (fun _=>ℤ)
  have hf0 (m : ℤ) : 0≤(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam :=
    Real.rpow_nonneg (l_weighted_inv_pos (s (Fin.last d)) (hg (Fin.last d)) m).le lam
  have hfN : ∀ m,0≤f m := by
    intro m
    change 0≤P.indicator (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam) m
    by_cases hm : m∈P
    · rw [Set.indicator_of_mem hm]
      exact hf0 m
    · rw [Set.indicator_of_notMem hm]
  have hf : Summable f := by
    apply (l_cbc_frac_row_sum (hg (Fin.last d)) (hsm (Fin.last d))).1.of_nonneg_of_le hfN
    intro m
    change P.indicator (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam) m≤
      (lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam
    by_cases hm : m∈P
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      exact hf0 m
  have hgN : ∀ k,0≤g k := fun k=>l_cbc_frac_weight_nonneg (Fin.init s) (fun i=>hg i.castSucc) lam k
  have hgS : Summable g := (l_cbc_frac_full_sum (s:=Fin.init s) (γ:=Fin.init γ) (lam:=lam)
    (fun i=>hg i.castSucc) (fun i=>hsm i.castSucc)).1
  have hgE : (∑' k,g k)=∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) :=
    (l_cbc_frac_full_sum (s:=Fin.init s) (γ:=Fin.init γ) (lam:=lam)
      (fun i=>hg i.castSucc) (fun i=>hsm i.castSucc)).2
  have hsplit (q : ℤ × lFrequency d) : W (e q)=f q.1*g q.2 := by
    have hL : (e q) (Fin.last d)=q.1 := by simp [e]
    have hI : Fin.init (e q)=q.2 := by
      have he : e q=Fin.snoc (α:=fun _ : Fin (d+1)=>ℤ) q.2 q.1 := rfl
      exact (congrArg (fun k : lFrequency (d+1)=>Fin.init k) he).trans
        (Fin.init_snoc (α:=fun _ : Fin (d+1)=>ℤ) q.1 q.2)
    have hmem : e q∈lCBCLastMask P ↔ q.1∈P := by
      change (e q) (Fin.last d)∈P ↔ _
      rw [hL]
    change (lCBCLastMask (d:=d) P).indicator (lCBCFracWeight s γ lam) (e q)=
      P.indicator (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam) q.1*
        lCBCFracWeight (Fin.init s) (Fin.init γ) lam q.2
    by_cases hq : q.1∈P
    · rw [Set.indicator_of_mem (hmem.mpr hq),l_cbc_frac_split s hg lam,hI,hL,Set.indicator_of_mem hq]
      exact mul_comm _ _
    · rw [Set.indicator_of_notMem (fun h=>hq (hmem.mp h)),Set.indicator_of_notMem hq,zero_mul]
  have hp : Summable (fun q : ℤ × lFrequency d=>f q.1*g q.2) := Summable.mul_of_nonneg hf hgS hfN hgN
  change (∑' k,W k)= (∑' m,f m)*_
  calc
    _ = ∑' q : ℤ × lFrequency d,W (e q) := (e.tsum_eq W).symm
    _ = ∑' q : ℤ × lFrequency d,f q.1*g q.2 := tsum_congr hsplit
    _ = (∑' m,f m)*(∑' k,g k) := (hf.tsum_mul_tsum hgS hp).symm
    _ = _ := by rw [hgE]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
def lCBCDivMap {p : ℕ} (hp : 0<p) (m : {m : ℤ // m≠0}) : {m : ℤ // m≠0 ∧ (p:ℤ)∣m} :=
  ⟨(p:ℤ)*m.val,mul_ne_zero (by exact_mod_cast hp.ne') m.property,⟨m.val,rfl⟩⟩

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_div_map_bijective {p : ℕ} (hp : 0<p) : Function.Bijective (lCBCDivMap hp) := by
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  constructor
  · intro a b h
    apply Subtype.ext
    apply mul_left_cancel₀ hp0
    exact congrArg Subtype.val h
  · intro k
    obtain ⟨m,hm⟩:=k.property.2
    have hm0 : m≠0 := fun h=>k.property.1 (by rw [hm,h,mul_zero])
    exact ⟨⟨m,hm0⟩,Subtype.ext hm.symm⟩

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_frac_row_scale {p : ℕ} (hp : 0<p) (s : ℝ) {γ : ℝ}
    (hg : 0<γ) (lam : ℝ) {m : ℤ} (hm : m≠0) :
    (lWeightedInvFactor s γ ((p:ℤ)*m))^lam=(p:ℝ)^(-(2*(s*lam)))*(lWeightedInvFactor s γ m)^lam := by
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  rw [l_cbc_factor_fractional s hg lam,l_cbc_factor_fractional s hg lam,
    l_weighted_inv_nonzero (s*lam) (γ^lam) (mul_ne_zero hp0 hm),l_weighted_inv_nonzero (s*lam) (γ^lam) hm]
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ)≤p)]
  rw [Real.mul_rpow (Nat.cast_nonneg p) (abs_nonneg _)]
  ring

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_div_row_sum {p : ℕ} (hp : 0<p) {s γ lam : ℝ} (hg : 0<γ) (hs : 1/2<s*lam) :
    (∑' m : {m : ℤ // m≠0 ∧ (p:ℤ)∣m},(lWeightedInvFactor s γ m.val)^lam)=
      (p:ℝ)^(-(2*(s*lam)))*lCBCA s γ lam := by
  let e := Equiv.ofBijective (lCBCDivMap hp) (l_cbc_div_map_bijective hp)
  calc
    _ = ∑' m : {m : ℤ // m≠0},(lWeightedInvFactor s γ (e m).val)^lam := (e.tsum_eq _).symm
    _ = ∑' m : {m : ℤ // m≠0},(p:ℝ)^(-(2*(s*lam)))*(lWeightedInvFactor s γ m.val)^lam := by
      apply tsum_congr
      intro m
      have H : (e m).val=(p:ℤ)*m.val := rfl
      rw [H,l_cbc_frac_row_scale hp s hg lam m.property]
    _ = _ := by rw [tsum_mul_left,(l_cbc_frac_row_punctured hg hs).2]

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_mask_full_exact {d : ℕ} {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) :
    (∑' k,(lCBCLastMask (d:=d) {m : ℤ | m≠0}).indicator (lCBCFracWeight s γ lam) k)=
      lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  rw [l_cbc_last_mask_factor hg hsm,←tsum_subtype {m : ℤ | m≠0} (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam)]
  exact congrArg (fun x : ℝ=>x*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam))
    (l_cbc_frac_row_punctured (hg (Fin.last d)) (hsm (Fin.last d))).2

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_mask_div_exact {d p : ℕ} (hp : 0<p) {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) :
    (∑' k,(lCBCLastMask (d:=d) {m : ℤ | m≠0 ∧ (p:ℤ)∣m}).indicator (lCBCFracWeight s γ lam) k)=
      (p:ℝ)^(-(2*(s (Fin.last d)*lam)))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
        ∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  rw [l_cbc_last_mask_factor hg hsm,←tsum_subtype {m : ℤ | m≠0 ∧ (p:ℤ)∣m} (fun m=>(lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) m)^lam)]
  exact congrArg (fun x : ℝ=>x*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam))
    (l_cbc_div_row_sum hp (hg (Fin.last d)) (hsm (Fin.last d)))

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_prob_weight_bound {d p : ℕ} [hp : Fact p.Prime] (s : Fin (d+1) → ℝ)
    {γ : Fin (d+1) → ℝ} (hg : ∀ i,0<γ i) (lam : ℝ) (u : lFrequency d) (k : lFrequency (d+1)) :
    lCBCProb (p:=p) u k*lCBCFracWeight s γ lam k≤
      ((p:ℝ)-1)⁻¹*(lCBCLastMask (d:=d) {m : ℤ | m≠0}).indicator (lCBCFracWeight s γ lam) k+
      (lCBCLastMask (d:=d) {m : ℤ | m≠0 ∧ (p:ℤ)∣m}).indicator (lCBCFracWeight s γ lam) k := by
  have hw := l_cbc_frac_weight_nonneg s hg lam k
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hi : 0≤((p:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  by_cases hk : k (Fin.last d)=0
  · rw [l_cbc_prob_last_zero u k hk,zero_mul]
    simp [Set.indicator,lCBCLastMask,hk]
  · by_cases hdiv : (p:ℤ)∣k (Fin.last d)
    · have H : lCBCProb (p:=p) u k*lCBCFracWeight s γ lam k≤lCBCFracWeight s γ lam k := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (l_cbc_prob_bounds (p:=p) u k).2 hw
      exact H.trans (by simpa [Set.indicator,lCBCLastMask,hk,hdiv] using
        (le_add_of_nonneg_left (mul_nonneg hi hw) : lCBCFracWeight s γ lam k≤((p:ℝ)-1)⁻¹*lCBCFracWeight s γ lam k+lCBCFracWeight s γ lam k))
    · simpa [Set.indicator,lCBCLastMask,hk,hdiv] using
        mul_le_mul_of_nonneg_right (l_cbc_prob_nondiv u k hdiv) hw

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_collision_weight_summable {d p : ℕ} [Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (u : lFrequency d) :
    Summable (fun k=>lCBCProb (p:=p) u k*lCBCFracWeight s γ lam k) := by
  apply (l_cbc_frac_full_sum hg hsm).1.of_nonneg_of_le
  · intro k
    exact mul_nonneg (l_cbc_prob_bounds (p:=p) u k).1 (l_cbc_frac_weight_nonneg s hg lam k)
  · intro k
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (l_cbc_prob_bounds (p:=p) u k).2
      (l_cbc_frac_weight_nonneg s hg lam k)

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_mean_delta_chain {d p : ℕ} [hp : Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) (hl : 0<lam) (h1 : lam≤1)
    (u : lFrequency d) :
    lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam)≤
      (((p:ℝ)-1)⁻¹+(p:ℝ)^(-(2*(s (Fin.last d)*lam))))*
        lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) ∧
    (((p:ℝ)-1)⁻¹+(p:ℝ)^(-(2*(s (Fin.last d)*lam))))*
        lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam)≤
      (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
        ∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hi : 0≤((p:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  let U := lCBCLastMask (d:=d) {m : ℤ | m≠0}
  let D := lCBCLastMask (d:=d) {m : ℤ | m≠0 ∧ (p:ℤ)∣m}
  let w := lCBCFracWeight s γ lam
  have hU := l_cbc_frac_mask_summable hg hsm U
  have hD := l_cbc_frac_mask_summable hg hsm D
  have hC := l_cbc_collision_weight_summable (p:=p) hg hsm u
  have hmean : lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam)≤
      lCBCMean (fun z : lCBCChoice p=>∑' k,(lCBCNewDual p u (lCBCInt z)).indicator w k) := by
    unfold lCBCMean
    apply mul_le_mul_of_nonneg_left _ hi
    exact Finset.sum_le_sum (fun z _=>l_cbc_delta_fractional_le hs hg hsm hl h1 p u (lCBCInt z))
  refine ⟨?_,?_⟩
  · calc
      _ ≤ lCBCMean (fun z : lCBCChoice p=>∑' k,(lCBCNewDual p u (lCBCInt z)).indicator w k) := hmean
      _ = ∑' k,lCBCProb (p:=p) u k*w k := l_cbc_mean_frac_collision hg hsm u
      _ ≤ tsum (fun k : lFrequency (d+1)=>((p:ℝ)-1)⁻¹*U.indicator w k+D.indicator w k) :=
        hC.tsum_le_tsum (l_cbc_prob_weight_bound (p:=p) s hg lam u) ((hU.mul_left _).add hD)
      _ = ((p:ℝ)-1)⁻¹*(∑' k,U.indicator w k)+(∑' k,D.indicator w k) := by
        rw [(hU.mul_left _).tsum_add hD,tsum_mul_left]
      _ = _ := by
        unfold U D w
        rw [l_cbc_mask_full_exact hg hsm,l_cbc_mask_div_exact hp.out.pos hg hsm]
        ring
  · have hp0 : 0<(p:ℝ)-1 := by linarith
    have hcap : (p:ℝ)^(-(2*(s (Fin.last d)*lam)))≤(p:ℝ)⁻¹ := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith [hsm (Fin.last d)])
    have hinv : (p:ℝ)⁻¹≤((p:ℝ)-1)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hp0 (show (p:ℝ)-1≤p by linarith)
    have ha := l_cbc_A_nonneg (hg (Fin.last d)) (hsm (Fin.last d))
    have hprod : 0≤∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) :=
      Finset.prod_nonneg (fun i _=>by linarith [l_cbc_A_nonneg (hg i.castSucc) (hsm i.castSucc)])
    have he : ((p:ℝ)-1)⁻¹+((p:ℝ)-1)⁻¹=2/((p:ℝ)-1) := by rw [div_eq_mul_inv]; ring
    rw [←he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hcap.trans hinv)) ha) hprod

/-- Math Workspace anchor: h-4af4637eaf927db4 -/
theorem l_cbc_mean_original {d p : ℕ} [Fact p.Prime] {s γ : Fin (d+1) → ℝ} {lam : ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hl : 1/(2*lPrimeMinSmooth (Nat.zero_lt_succ d) s)<lam)
    (h1 : lam≤1) (u : lFrequency d) :
    lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam)≤
      (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
        ∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam) := by
  obtain ⟨h0,hsm⟩:=l_cbc_fractional_smooth (Nat.zero_lt_succ d) hs hl
  obtain ⟨hA,hB⟩:=l_cbc_mean_delta_chain (p:=p) hs hg hsm h0 h1 u
  exact hA.trans hB

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
