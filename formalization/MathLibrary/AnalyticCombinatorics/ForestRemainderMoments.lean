import MathLibrary.AnalyticCombinatorics.LargestForestRemainder

namespace MathLibrary.AnalyticCombinatorics

open Finset Filter Asymptotics SimpleGraph
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-- Integer version of n/4 ≤ s ≤ 3n/4, with no rounding ambiguity. Math Workspace anchor: h-72034e1234968842 -/
def forestBalanceSizes (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun s => n≤4*s ∧ 4*s≤3*n)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalanceSizes_mem {n s : ℕ} :
    s∈forestBalanceSizes n ↔ s≤n ∧ n≤4*s ∧ 4*s≤3*n := by
  simp [forestBalanceSizes]

/-- Greedy stopping made exact by choosing a size-minimal subset of actual blocks. Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalancedSubset_exists (n : ℕ) (P : Finpartition (univ : Finset (Fin n)))
    (hsmall : 2*(P.parts.sup Finset.card)≤n) :
    ∃ T ⊆ P.parts, (T.sup id).card∈forestBalanceSizes n := by
  classical
  by_cases hn : n=0
  · refine ⟨∅,empty_subset _,?_⟩
    simp [forestBalanceSizes,hn]
  let size : Finset (Finset (Fin n)) → ℕ := fun T => ∑ B∈T,B.card
  let F := P.parts.powerset.filter (fun T => n≤4*size T)
  have hP : size P.parts=n := by simp [size,P.sum_card_parts]
  have hF : F.Nonempty := ⟨P.parts,by simp [F,hP]; omega⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image F size hF
  have ht : T⊆P.parts ∧ n≤4*size T := by
    simpa only [F,mem_filter,mem_powerset] using hT
  have hne : T.Nonempty := by
    by_contra h
    have he : T=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := ht.2
    simp [he,size] at hh
    omega
  obtain ⟨B,hB⟩ := hne
  have hBpos : 0<B.card := card_pos.mpr (P.nonempty_of_mem_parts (ht.1 hB))
  have hAdd : size (T.erase B)+B.card=size T := Finset.sum_erase_add _ _ hB
  have hbefore : 4*size (T.erase B)<n := by
    by_contra hn'
    have hm : T.erase B∈F := by
      simp only [F,mem_filter,mem_powerset]
      exact ⟨(erase_subset _ _).trans ht.1,by omega⟩
    have hh := hmin (T.erase B) hm
    omega
  have hBmax : B.card≤P.parts.sup Finset.card := Finset.le_sup (ht.1 hB)
  have hbound : 4*size T≤3*n := by omega
  let P' : Finpartition (T.sup id) := P.ofSubset ht.1 rfl
  have he : size T=(T.sup id).card := P'.sum_card_parts
  refine ⟨T,ht.1,forestBalanceSizes_mem.mpr ⟨?_,?_,?_⟩⟩
  · simpa using Finset.card_le_card (subset_univ (T.sup id))
  · omega
  · omega

/-- The complementary subfamily spans precisely the remaining labels. Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalance_complement_sup {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (T : Finset (Finset (Fin n))) (hT : T⊆P.parts) :
    (P.parts\T).sup id=univ\T.sup id := by
  have hd : Disjoint (T.sup id) ((P.parts\T).sup id) :=
    P.supIndep.disjoint_sup_sup hT (sdiff_subset) disjoint_sdiff_self_right
  have hu : T.sup id ∪ (P.parts\T).sup id=univ := by
    change T.sup id ⊔ (P.parts\T).sup id=univ
    rw [←Finset.sup_union,union_sdiff_of_subset hT,P.sup_parts]
  ext x
  constructor
  · intro hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun ht => Finset.disjoint_left.mp hd ht hx⟩
  · intro hx
    have h : x∈T.sup id ∪ (P.parts\T).sup id := by rw [hu]; exact mem_univ _
    exact (mem_union.mp h).resolve_left (mem_sdiff.mp hx).2

/-- Restrict the genuine tree-decorated partition to a selected subfamily. Math Workspace anchor: h-72034e1234968842 -/
def forestBalanceSelected {n : ℕ} (Q : UnrootedTreePartition (Fin n))
    (T : Finset (Finset (Fin n))) (hT : T⊆Q.1.parts) : ForestPartitionOn (T.sup id) :=
  ⟨Q.1.ofSubset hT rfl,fun t => Q.2 ⟨t.val,hT t.property⟩⟩

/-- Remaining genuine decorated blocks. Math Workspace anchor: h-72034e1234968842 -/
def forestBalanceComplement {n : ℕ} (Q : UnrootedTreePartition (Fin n))
    (T : Finset (Finset (Fin n))) (hT : T⊆Q.1.parts) :
    ForestPartitionOn (univ\T.sup id) :=
  ⟨Q.1.ofSubset sdiff_subset (forestBalance_complement_sup Q.1 T hT),
    fun t => Q.2 ⟨t.val,(mem_sdiff.mp t.property).1⟩⟩

/-- Merge actual disjoint-label decorated partitions, retaining every subtree. Math Workspace anchor: h-72034e1234968842 -/
def forestBalanceJoinPartition {n : ℕ} (B : Finset (Fin n))
    (P : Finpartition B) (Q : Finpartition (univ\B)) : Finpartition (univ : Finset (Fin n)) where
  parts := P.parts ∪ Q.parts
  supIndep := P.supIndep.union Q.supIndep (by
    rw [P.sup_parts,Q.sup_parts]
    exact disjoint_sdiff_self_right)
  sup_parts := by
    rw [Finset.sup_union,P.sup_parts,Q.sup_parts]
    exact sup_sdiff_cancel_right (subset_univ _)
  bot_notMem := by simp

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestBalanceJoin {n : ℕ} (B : Finset (Fin n))
    (P : ForestPartitionOn B) (Q : ForestPartitionOn (univ\B)) : UnrootedTreePartition (Fin n) :=
  ⟨forestBalanceJoinPartition B P.1 Q.1,fun t =>
    if h : t.val∈P.1.parts then P.2 ⟨t.val,h⟩
    else Q.2 ⟨t.val,(mem_union.mp t.property).resolve_left h⟩⟩

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalanceJoin_split {n : ℕ} (Q : UnrootedTreePartition (Fin n))
    (T : Finset (Finset (Fin n))) (hT : T⊆Q.1.parts) :
    forestBalanceJoin (T.sup id) (forestBalanceSelected Q T hT) (forestBalanceComplement Q T hT)=Q := by
  classical
  have hp : (forestBalanceJoin (T.sup id) (forestBalanceSelected Q T hT)
      (forestBalanceComplement Q T hT)).1=Q.1 := by
    apply Finpartition.ext
    change T∪(Q.1.parts\T)=Q.1.parts
    exact union_sdiff_of_subset hT
  apply forestPartition_eq_of_values _ _ hp
  intro C
  by_cases hc : C∈Q.1.parts
  · have hmem : C∈(forestBalanceJoin (T.sup id) (forestBalanceSelected Q T hT)
        (forestBalanceComplement Q T hT)).1.parts := by rw [hp]; exact hc
    rw [forestPartitionValueAt_mem _ _ hmem,forestPartitionValueAt_mem _ _ hc]
    congr 1
    change (if h : C∈T then Q.2 ⟨C,hT h⟩ else
      Q.2 ⟨C,(mem_sdiff.mp (mem_sdiff.mpr ⟨hc,h⟩)).1⟩)=Q.2 ⟨C,hc⟩
    split <;> rfl
  · have hmem : C∉(forestBalanceJoin (T.sup id) (forestBalanceSelected Q T hT)
        (forestBalanceComplement Q T hT)).1.parts := by rw [hp]; exact hc
    simp [forestPartitionValueAt,hc,hmem]

/-- Math Workspace anchor: h-72034e1234968842 -/
def ForestNoLargeTreeEvent (n : ℕ) :=
  {A : UnrootedLabelledForest (Fin n) // 2*forestLargestSize n A≤n}

/-- Math Workspace anchor: h-72034e1234968842 -/
def ForestBalancedSplitData (n : ℕ) :=
  Σ s : forestBalanceSizes n,
    Σ B : ↥((univ : Finset (Fin n)).powersetCard s.val),
      ForestPartitionOn B.val × ForestPartitionOn (univ\B.val)

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestBalancedSplitSelect (n : ℕ) (A : ForestNoLargeTreeEvent n) : ForestBalancedSplitData n := by
  let Q := unrootedForest_asPartition A.val
  have hsmall : 2*Q.1.parts.sup Finset.card≤n := A.property
  let T := Classical.choose (forestBalancedSubset_exists n Q.1 hsmall)
  have hT := Classical.choose_spec (forestBalancedSubset_exists n Q.1 hsmall)
  exact ⟨⟨(T.sup id).card,hT.2⟩,⟨T.sup id,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
    forestBalanceSelected Q T hT.1,forestBalanceComplement Q T hT.1⟩

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestBalancedSplitForget (n : ℕ) (X : ForestBalancedSplitData n) : UnrootedLabelledForest (Fin n) :=
  unrootedPartition_toForest (forestBalanceJoin X.2.1.val X.2.2.1 X.2.2.2)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalancedSplitForget_select (n : ℕ) (A : ForestNoLargeTreeEvent n) :
    forestBalancedSplitForget n (forestBalancedSplitSelect n A)=A.val := by
  unfold forestBalancedSplitForget forestBalancedSplitSelect
  dsimp only
  rw [forestBalanceJoin_split]
  apply Subtype.ext
  exact unrootedForest_asPartition_graph A.val

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalancedSplitSelect_injective (n : ℕ) :
    Function.Injective (forestBalancedSplitSelect n) := by
  intro A B h
  apply Subtype.ext
  simpa only [forestBalancedSplitForget_select] using congrArg (forestBalancedSplitForget n) h

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalancedSplitData_card (n : ℕ) :
    Nat.card (ForestBalancedSplitData n) =
      ∑ s∈forestBalanceSizes n,n.choose s *
        (Nat.card (UnrootedLabelledForest (Fin s))*Nat.card (UnrootedLabelledForest (Fin (n-s)))) := by
  classical
  unfold ForestBalancedSplitData
  rw [Nat.card_sigma]
  have he (s : forestBalanceSizes n) :
      Nat.card (Σ B : ↥((univ : Finset (Fin n)).powersetCard s.val),
        ForestPartitionOn B.val × ForestPartitionOn (univ\B.val)) =
        n.choose s.val*(Nat.card (UnrootedLabelledForest (Fin s.val))*
          Nat.card (UnrootedLabelledForest (Fin (n-s.val)))) := by
    rw [Nat.card_sigma]
    have hb (B : ↥((univ : Finset (Fin n)).powersetCard s.val)) :
        Nat.card (ForestPartitionOn B.val × ForestPartitionOn (univ\B.val)) =
          Nat.card (UnrootedLabelledForest (Fin s.val))*
            Nat.card (UnrootedLabelledForest (Fin (n-s.val))) := by
      rw [Nat.card_prod,forestPartitionOn_card,forestPartitionOn_card]
      have hB : B.val.card=s.val := (mem_powersetCard.mp B.property).2
      have hcomp : ((univ : Finset (Fin n))\B.val).card=n-s.val := by
        rw [←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin,hB]
      rw [hB,hcomp]
    simp_rw [hb]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin]
    rfl
  simp_rw [he]
  exact Finset.sum_attach (forestBalanceSizes n) (fun s : ℕ => n.choose s *
    (Nat.card (UnrootedLabelledForest (Fin s))*Nat.card (UnrootedLabelledForest (Fin (n-s)))))

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestNoLargeTreeEvent_card_le (n : ℕ) :
    Nat.card (ForestNoLargeTreeEvent n) ≤
      ∑ s∈forestBalanceSizes n,n.choose s *
        (Nat.card (UnrootedLabelledForest (Fin s))*Nat.card (UnrootedLabelledForest (Fin (n-s)))) := by
  letI : Finite (ForestBalancedSplitData n) := by unfold ForestBalancedSplitData; infer_instance
  have h := Nat.card_le_card_of_injective _ (forestBalancedSplitSelect_injective n)
  rwa [forestBalancedSplitData_card] at h

/-- The real tail probability calculated from the actual uniform-forest event. Math Workspace anchor: h-72034e1234968842 -/
def forestNoLargeTreeProb (n : ℕ) : ℝ :=
  (Nat.card (ForestNoLargeTreeEvent n):ℝ)/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBalancedSplit_scaled (n s : ℕ) (hs : s≤n) :
    ((n.choose s * (Nat.card (UnrootedLabelledForest (Fin s))*
        Nat.card (UnrootedLabelledForest (Fin (n-s))):ℕ)):ℝ)/
        (Nat.card (UnrootedLabelledForest (Fin n)):ℝ) =
      forestCriticalMass s*forestCriticalMass (n-s)/forestCriticalMass n := by
  rw [forestCriticalMass_actual,forestCriticalMass_actual,forestCriticalMass_actual,Nat.cast_mul]
  have hfact : (n.choose s:ℝ)*(s.factorial:ℝ)*((n-s).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hpow : treeRho^s*treeRho^(n-s)=treeRho^n := by rw [←pow_add,Nat.add_sub_of_le hs]
  have hden : (Nat.card (UnrootedLabelledForest (Fin n)):ℝ)≠0 := by
    rw [←uniformForestTotal_count]
    exact (unrootedForestWeightSum_pos n (by norm_num)).ne'
  have hρ : treeRho^n≠0 := (pow_pos treeRho_pos _).ne'
  have hf : (s.factorial:ℝ)≠0 := by positivity
  have hg : ((n-s).factorial:ℝ)≠0 := by positivity
  have hh : (n.factorial:ℝ)≠0 := by positivity
  rw [←hfact]
  field_simp
  rw [←hpow]
  ring

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestNoLargeTreeProb_le (n : ℕ) :
    forestNoLargeTreeProb n ≤
      (∑ s∈forestBalanceSizes n,forestCriticalMass s*forestCriticalMass (n-s))/forestCriticalMass n := by
  unfold forestNoLargeTreeProb
  have h := forestNoLargeTreeEvent_card_le n
  have hr : (Nat.card (ForestNoLargeTreeEvent n):ℝ) ≤
      (∑ s∈forestBalanceSizes n,(n.choose s:ℝ)*
        ((Nat.card (UnrootedLabelledForest (Fin s)):ℝ)*(Nat.card (UnrootedLabelledForest (Fin (n-s))):ℝ))) := by
    exact_mod_cast h
  have hnn : 0≤(Nat.card (UnrootedLabelledForest (Fin n)):ℝ) := by positivity
  apply (div_le_div_of_nonneg_right hr hnn).trans
  rw [Finset.sum_div,Finset.sum_div]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s hs
  simpa only [Nat.cast_mul] using forestBalancedSplit_scaled n s (forestBalanceSizes_mem.mp hs).1

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestCriticalMass_asymptotic :
    forestCriticalMass ~[atTop] (fun n : ℕ =>
      (Real.exp (1/2)*(1/Real.sqrt (2*Real.pi)))*(n:ℝ)^(-5/2:ℝ)) := by
  have hne : ∀ᶠ n : ℕ in atTop, Real.exp (1/2)*criticalUnrootedTreeWeight n≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_ne_zero (Real.exp_ne_zero _) (criticalUnrootedTreeWeight_pos n hn).ne'
  have h₁ : forestCriticalMass ~[atTop] (fun n => Real.exp (1/2)*criticalUnrootedTreeWeight n) := by
    apply (isEquivalent_iff_tendsto_one hne).mpr
    have h := forestCriticalMass_limit.div_const (Real.exp (1/2))
    rw [div_self (Real.exp_ne_zero _)] at h
    apply h.congr'
    filter_upwards with n
    simp [div_eq_mul_inv,mul_assoc,mul_comm]
  apply h₁.trans
  have h := (IsEquivalent.refl (u:=fun _ : ℕ => Real.exp (1/2))).mul criticalUnrootedTreeWeight_stirling
  apply h.congr_right
  filter_upwards with n
  change Real.exp (1/2)*unrootedTreeStirlingMain n=_
  unfold unrootedTreeStirlingMain
  ring

/-- Uniform two-sided power bounds, simultaneously for the true tree and forest coefficients. Math Workspace anchor: h-72034e1234968842 -/
theorem forestPowerBounds :
    ∃ L U : ℝ, 0<L ∧ 0<U ∧ ∀ n : ℕ,0<n →
      (L*(n:ℝ)^(-5/2:ℝ)≤forestCriticalMass n ∧ forestCriticalMass n≤U*(n:ℝ)^(-5/2:ℝ)) ∧
      (L*(n:ℝ)^(-5/2:ℝ)≤criticalUnrootedTreeWeight n ∧ criticalUnrootedTreeWeight n≤U*(n:ℝ)^(-5/2:ℝ)) := by
  let c : ℝ := 1/Real.sqrt (2*Real.pi)
  have hc : 0<c := by dsimp [c]; positivity
  have hfst : criticalUnrootedTreeWeight ~[atTop] (fun n : ℕ => c*(n:ℝ)^(-(5/2):ℝ)) := by
    convert criticalUnrootedTreeWeight_stirling using 1
    funext n
    unfold c unrootedTreeStirlingMain
    rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
  have hsnd : forestCriticalMass ~[atTop] (fun n : ℕ =>
      Real.exp (1/2)*c*(n:ℝ)^(-(5/2):ℝ)) := by
    convert forestCriticalMass_asymptotic using 1
    funext n
    rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
  obtain ⟨a,b,ha,hb,hab⟩ := powerTail_ratio_bounded hc criticalUnrootedTreeWeight_pos hfst
  obtain ⟨d,e,hd,he,hde⟩ := powerTail_ratio_bounded (mul_pos (Real.exp_pos _) hc)
    (fun n _ => forestCriticalMass_pos n) hsnd
  let L := min (a*c) (d*(Real.exp (1/2)*c))
  let U := max (b*c) (e*(Real.exp (1/2)*c))
  refine ⟨L,U,lt_min (mul_pos ha hc) (mul_pos hd (mul_pos (Real.exp_pos _) hc)),
    lt_max_of_lt_left (mul_pos hb hc),?_⟩
  intro n hn
  have hp : 0<(n:ℝ)^(-(5/2):ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hu := (hab n hn)
  have hf := (hde n hn)
  have huL := (le_div_iff₀ (mul_pos hc hp)).mp hu.1
  have huU := (div_le_iff₀ (mul_pos hc hp)).mp hu.2
  have hfL := (le_div_iff₀ (mul_pos (mul_pos (Real.exp_pos _) hc) hp)).mp hf.1
  have hfU := (div_le_iff₀ (mul_pos (mul_pos (Real.exp_pos _) hc) hp)).mp hf.2
  rw [←mul_assoc] at huL huU hfL hfU
  have hL : (-(5/2):ℝ)=(-5/2:ℝ) := by ring
  rw [hL] at huL huU hfL hfU hp
  dsimp [L,U]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans hfL
  · exact hfU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans huL
  · exact huU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestPower_quarter {n s : ℕ} (hn : 0<n) (hs : n≤4*s) :
    (s:ℝ)^(-5/2:ℝ) ≤ (1/4:ℝ)^(-5/2:ℝ)*(n:ℝ)^(-5/2:ℝ) := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hs' : (1/4:ℝ)*(n:ℝ)≤(s:ℝ) := by
    have h : (n:ℝ)≤4*(s:ℝ) := by exact_mod_cast hs
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hnr) hs' (by norm_num : (-5/2:ℝ)≤0)
  rwa [Real.mul_rpow (by norm_num : (0:ℝ)≤1/4) hnr.le] at hpow

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestNoLargeTreeProb_power_bound :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,0<n →
      forestNoLargeTreeProb n ≤ C*(n:ℝ)^(-3/2:ℝ) := by
  obtain ⟨L,U,hL,hU,hLU⟩ := forestPowerBounds
  let K := U*(1/4:ℝ)^(-5/2:ℝ)
  have hK : 0<K := mul_pos hU (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨2*K^2/L,by positivity,?_⟩
  intro n hn
  let p := (n:ℝ)^(-5/2:ℝ)
  have hp : 0<p := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have ha : 0<forestCriticalMass n := forestCriticalMass_pos n
  have hbound (s : ℕ) (hs : s∈forestBalanceSizes n) :
      forestCriticalMass s*forestCriticalMass (n-s)/forestCriticalMass n ≤ K^2/L*p := by
    have hh := forestBalanceSizes_mem.mp hs
    have hspos : 0<s := by omega
    have htpos : 0<n-s := by omega
    have ht : n≤4*(n-s) := by omega
    have hsu : forestCriticalMass s ≤ K*p := by
      apply ((hLU s hspos).1.2).trans
      dsimp [K,p]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (forestPower_quarter hn hh.2.1) hU.le
    have htu : forestCriticalMass (n-s) ≤ K*p := by
      apply ((hLU (n-s) htpos).1.2).trans
      dsimp [K,p]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (forestPower_quarter hn ht) hU.le
    have hm : forestCriticalMass s*forestCriticalMass (n-s)≤(K*p)^2 := by
      rw [pow_two]
      exact mul_le_mul hsu htu (forestCriticalMass_pos _).le (mul_pos hK hp).le
    calc
      _ ≤ (K*p)^2/(L*p) := by
        exact div_le_div₀ (by positivity) hm (mul_pos hL hp) (hLU n hn).1.1
      _ = _ := by field_simp
  apply (forestNoLargeTreeProb_le n).trans
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ s∈forestBalanceSizes n,K^2/L*p := Finset.sum_le_sum hbound
    _ = ((forestBalanceSizes n).card:ℝ)*(K^2/L*p) := by simp [nsmul_eq_mul]
    _ ≤ (2*(n:ℝ))*(K^2/L*p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : (forestBalanceSizes n).card≤n+1 := by
        unfold forestBalanceSizes
        exact (card_filter_le _ _).trans_eq (card_range _)
      have hcard' : (forestBalanceSizes n).card≤2*n := by omega
      exact_mod_cast hcard'
    _ = 2*K^2/L*(n:ℝ)^(-3/2:ℝ) := by
      have hnr : 0<(n:ℝ) := by exact_mod_cast hn
      have he : (n:ℝ)*p=(n:ℝ)^(-3/2:ℝ) := by
        dsimp [p]
        calc
          (n:ℝ)*(n:ℝ)^(-5/2:ℝ) = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-5/2:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hnr]; norm_num
      calc
        _ = 2*K^2/L*((n:ℝ)*p) := by ring
        _ = _ := by rw [he]

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestBadSizes (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun s => n≤2*s)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestBadSizes_mem {n s : ℕ} :
    s∈forestBadSizes n ↔ s≤n ∧ n≤2*s := by simp [forestBadSizes]

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestBadSizesEquiv (n : ℕ) :
    (Σ s : forestBadSizes n,LargestForestRemainderEvent n s.val) ≃ ForestNoLargeTreeEvent n where
  toFun X := ⟨X.2.val,by
    have h := (forestBadSizes_mem.mp X.1.property).2
    have he := X.2.property
    have hM := forestLargestSize_le n X.2.val
    unfold forestRemainderSize at he
    omega⟩
  invFun A := ⟨⟨forestRemainderSize n A.val,forestBadSizes_mem.mpr (by
    have h := A.property
    have hM := forestLargestSize_le n A.val
    unfold forestRemainderSize
    omega)⟩,⟨A.val,rfl⟩⟩
  left_inv X := by
    rcases X with ⟨⟨s,hs⟩,⟨A,hA⟩⟩
    change forestRemainderSize n A=s at hA
    subst s
    rfl
  right_inv A := rfl

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestNoLargeTreeProb_eq_bad_mass (n : ℕ) :
    forestNoLargeTreeProb n=∑ s∈forestBadSizes n,(forestRemainderPMF n s).toReal := by
  classical
  letI (s : forestBadSizes n) : Finite (LargestForestRemainderEvent n s.val) := by
    unfold LargestForestRemainderEvent; infer_instance
  rw [forestNoLargeTreeProb,←Nat.card_congr (forestBadSizesEquiv n),Nat.card_sigma,Nat.cast_sum,
    Finset.sum_div]
  simp_rw [forestRemainderPMF_real_count]
  exact Finset.sum_attach (forestBadSizes n) (fun s : ℕ =>
    (Nat.card (LargestForestRemainderEvent n s):ℝ)/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ))

/-- Actual finite PMF expectation of the qth power of R_n. Math Workspace anchor: h-72034e1234968842 -/
def forestRemainderMoment (n q : ℕ) : ℝ :=
  ∑ s∈range (n+1),(s:ℝ)^q*(forestRemainderPMF n s).toReal

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestRemainderGoodMoment (n q : ℕ) : ℝ :=
  ∑' s : ℕ, if 2*s<n then (s:ℝ)^q*(forestRemainderPMF n s).toReal else 0

/-- Math Workspace anchor: h-72034e1234968842 -/
def forestRemainderBadMoment (n q : ℕ) : ℝ :=
  ∑ s∈forestBadSizes n,(s:ℝ)^q*(forestRemainderPMF n s).toReal

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderGoodMoment_sum_range (n q : ℕ) :
    forestRemainderGoodMoment n q =
      ∑ s∈range (n+1), if 2*s<n then (s:ℝ)^q*(forestRemainderPMF n s).toReal else 0 := by
  unfold forestRemainderGoodMoment
  apply tsum_eq_sum
  intro s hs
  have he : ¬2*s<n := by simp only [mem_range,not_lt] at hs; omega
  simp [he]

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderMoment_split (n q : ℕ) :
    forestRemainderMoment n q=forestRemainderGoodMoment n q+forestRemainderBadMoment n q := by
  rw [forestRemainderGoodMoment_sum_range,forestRemainderBadMoment,forestBadSizes,Finset.sum_filter,
    ←Finset.sum_add_distrib]
  unfold forestRemainderMoment
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : 2*s<n
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderBadMoment_bound (n q : ℕ) :
    0≤forestRemainderBadMoment n q ∧
      forestRemainderBadMoment n q≤(n:ℝ)^q*forestNoLargeTreeProb n := by
  rw [forestRemainderBadMoment,forestNoLargeTreeProb_eq_bad_mass,Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity),Finset.sum_le_sum ?_⟩
  intro s hs
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (forestBadSizes_mem.mp hs).1) _

/-- True formal derivative of the actual forest generating series. Math Workspace anchor: h-72034e1234968842 -/
theorem forestCriticalSeries_derivative :
    PowerSeries.derivative ℝ (unrootedForestMarkedSeries 1)=
      unrootedForestMarkedSeries 1*PowerSeries.derivative ℝ criticalUnrootedTreeSeries := by
  have h := unrootedForestMarkedSeries_exp 1
  simp only [map_one,one_mul] at h
  rw [h,PowerSeries.derivative_subst ℝ (PowerSeries.HasSubst.of_constantCoeff_zero
    criticalUnrootedTreeSeries_const_zero),PowerSeries.derivative_exp]

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestCriticalMass_pointing (n : ℕ) :
    ((n+1:ℕ):ℝ)*forestCriticalMass (n+1)=
      ∑ p∈Finset.antidiagonal n,forestCriticalMass p.1*
        (((p.2+1:ℕ):ℝ)*criticalUnrootedTreeWeight (p.2+1)) := by
  have h := congrArg (PowerSeries.coeff n) forestCriticalSeries_derivative
  have hu (m : ℕ) : PowerSeries.coeff m criticalUnrootedTreeSeries=criticalUnrootedTreeWeight m := by
    simpa only [pow_one,powerTailConvPow_one] using criticalUnrootedTreeSeries_pow_coeff m 1
  simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_mul,unrootedForestMarkedSeries,PowerSeries.coeff_mk,hu] at h
  simp only [forestCriticalMass]
  calc
    _ = unrootedForestMarkedCoeff (n+1) 1 * (n+1:ℕ) := by ring
    _ = _ := by
      push_cast
      rw [h]
      apply Finset.sum_congr rfl
      intro p hp
      ring

set_option maxHeartbeats 400000 in
/-- Actual first moment of the limiting remainder coefficients via formal pointing and
the convergent Cauchy product, not an interchange of nonconvergent sums. Math Workspace anchor: h-72034e1234968842 -/
theorem forestCriticalMass_firstMoment :
    Summable (fun n : ℕ => (n:ℝ)*forestCriticalMass n) ∧
      (∑' n : ℕ,(n:ℝ)*forestCriticalMass n)=Real.exp (1/2) := by
  let u := fun n : ℕ => (n:ℝ)*criticalUnrootedTreeWeight n
  have hu : Summable u := by
    simp_rw [u,criticalUnrootedTreeWeight_pointing]
    exact criticalRootedTreeWeight_summable
  have hus : Summable (fun n => u (n+1)) := (summable_nat_add_iff 1).2 hu
  have ha := forestCriticalMass_total.1
  have hprod : Summable (fun p : ℕ×ℕ => forestCriticalMass p.1*u (p.2+1)) := ha.mul_of_nonneg hus (fun n => (forestCriticalMass_pos n).le) (fun n => by
    dsimp [u]; positivity [criticalUnrootedTreeWeight_nonneg (n+1)])
  have hs : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*forestCriticalMass (n+1)) := by
    simp_rw [forestCriticalMass_pointing]
    change Summable (fun n : ℕ => ∑ p∈Finset.antidiagonal n,forestCriticalMass p.1*u (p.2+1))
    exact summable_sum_mul_antidiagonal_of_summable_mul (f:=forestCriticalMass) (g:=fun k : ℕ => u (k+1)) hprod
  have hsall := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)*forestCriticalMass n) 1).mp hs
  refine ⟨hsall,?_⟩
  have hsumu : (∑' n,u (n+1))=1 := by
    have h := hu.tsum_eq_zero_add
    change (∑' n : ℕ,(n:ℝ)*criticalUnrootedTreeWeight n) = u 0 + ∑' n,u (n+1) at h
    rw [criticalUnrootedTreeWeight_firstMoment] at h
    simpa [u] using h.symm
  rw [hsall.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  simp_rw [forestCriticalMass_pointing]
  change (∑' n : ℕ, ∑ p∈Finset.antidiagonal n,forestCriticalMass p.1*u (p.2+1))=_
  rw [←ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hus hprod,forestCriticalMass_total.2,hsumu,mul_one]

/-- Uniform lower and upper bounds on the true coefficient ratio in the unique-largest regime. Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderRatio_bounds :
    ∃ l H : ℝ,0<l ∧ 0<H ∧ ∀ n s : ℕ,2*s<n →
      l≤criticalUnrootedTreeWeight (n-s)/forestCriticalMass n ∧
      criticalUnrootedTreeWeight (n-s)/forestCriticalMass n≤H := by
  obtain ⟨L,U,hL,hU,hLU⟩ := forestPowerBounds
  let K : ℝ := (1/2:ℝ)^(-5/2:ℝ)
  have hK : 0<K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨L/U,U*K/L,by positivity,by positivity,?_⟩
  intro n s hns
  have hn : 0<n := by omega
  have ht : 0<n-s := by omega
  have ht_le : n-s≤n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have htR : 0<((n-s:ℕ):ℝ) := by exact_mod_cast ht
  have hp : 0<(n:ℝ)^(-5/2:ℝ) := Real.rpow_pos_of_pos hnR _
  have hpowL : (n:ℝ)^(-5/2:ℝ)≤((n-s:ℕ):ℝ)^(-5/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos htR (by exact_mod_cast ht_le) (by norm_num)
  have hhalf : (1/2:ℝ)*(n:ℝ)≤((n-s:ℕ):ℝ) := by
    have h : n≤2*(n-s) := by omega
    have h' : (n:ℝ)≤2*((n-s:ℕ):ℝ) := by exact_mod_cast h
    linarith
  have hpowU : ((n-s:ℕ):ℝ)^(-5/2:ℝ)≤K*(n:ℝ)^(-5/2:ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hnR) hhalf
      (by norm_num : (-5/2:ℝ)≤0)
    rwa [Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) hnR.le] at hh
  have hNumL : L*(n:ℝ)^(-5/2:ℝ)≤criticalUnrootedTreeWeight (n-s) :=
    (mul_le_mul_of_nonneg_left hpowL hL.le).trans (hLU _ ht).2.1
  have hNumU : criticalUnrootedTreeWeight (n-s)≤U*K*(n:ℝ)^(-5/2:ℝ) := by
    rw [mul_assoc]
    exact (hLU _ ht).2.2.trans (mul_le_mul_of_nonneg_left hpowU hU.le)
  constructor
  · calc
      L/U = (L*(n:ℝ)^(-5/2:ℝ))/(U*(n:ℝ)^(-5/2:ℝ)) := by field_simp
      _ ≤ _ := div_le_div₀ (criticalUnrootedTreeWeight_nonneg _) hNumL (forestCriticalMass_pos n) (hLU n hn).1.2
  · calc
      _ ≤ (U*K*(n:ℝ)^(-5/2:ℝ))/(L*(n:ℝ)^(-5/2:ℝ)) :=
        div_le_div₀ (by positivity) hNumU (by positivity) (hLU n hn).1.1
      _ = _ := by field_simp

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderGoodFirst_limit :
    Tendsto (fun n => forestRemainderGoodMoment n 1) atTop (𝓝 1) := by
  obtain ⟨l,H,hl,hH,hbounds⟩ := forestRemainderRatio_bounds
  let f : ℕ → ℕ → ℝ := fun n s =>
    if 2*s<n then (s:ℝ)*(forestRemainderPMF n s).toReal else 0
  have hdom : ∀ᶠ n in (atTop : Filter ℕ), ∀ s,
      ‖f n s‖≤H*((s:ℝ)*forestCriticalMass s) := by
    filter_upwards with n s
    by_cases h : 2*s<n
    · rw [show f n s=(s:ℝ)*(forestRemainderPMF n s).toReal by simp [f,h]]
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),forestRemainderPMF_exact n s h,
        mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left (hbounds n s h).2
        (show 0≤(s:ℝ)*forestCriticalMass s by positivity [forestCriticalMass_pos s])
      simpa only [←mul_assoc,mul_comm H] using h
    · simp [f,h]
      positivity [forestCriticalMass_pos s]
  have hp (s : ℕ) : Tendsto (fun n => f n s) atTop (𝓝 ((s:ℝ)*(forestRemainderLimitPMF s).toReal)) := by
    have h := (forestRemainderPMF_pointwise s).const_mul (s:ℝ)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (2*s)] with n hn
    simp [f,hn]
  have ht := tendsto_tsum_of_dominated_convergence
    (bound:=fun s : ℕ => H*((s:ℝ)*forestCriticalMass s))
    (forestCriticalMass_firstMoment.1.mul_left H) hp hdom
  have hs : (∑' s : ℕ,(s:ℝ)*(forestRemainderLimitPMF s).toReal)=1 := by
    calc
      _ = ∑' s : ℕ, Real.exp (-1/2)*((s:ℝ)*forestCriticalMass s) := by
        apply tsum_congr
        intro s
        rw [forestRemainderLimitPMF_real,forestRemainderLimitMass]
        ring
      _ = _ := by
        rw [tsum_mul_left,forestCriticalMass_firstMoment.2,←Real.exp_add]
        norm_num
  rw [hs] at ht
  simpa only [forestRemainderGoodMoment,pow_one,f] using ht

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderBadFirst_limit :
    Tendsto (fun n => forestRemainderBadMoment n 1) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := forestNoLargeTreeProb_power_bound
  have hupper : ∀ᶠ n : ℕ in atTop,forestRemainderBadMoment n 1≤C*(n:ℝ)^(-1/2:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (n:ℝ)^1*forestNoLargeTreeProb n := (forestRemainderBadMoment_bound n 1).2
      _ ≤ (n:ℝ)^1*(C*(n:ℝ)^(-3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound n hn) (by positivity)
      _ = _ := by
        rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hnR]
        norm_num
  have h := ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/2:ℝ))).comp
    tendsto_natCast_atTop_atTop).const_mul C
  simp only [mul_zero,Function.comp_apply,show (-(1/2):ℝ)=(-1/2:ℝ) by ring] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall fun n => (forestRemainderBadMoment_bound n 1).1) hupper

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderMean_limit :
    Tendsto (fun n => forestRemainderMoment n 1) atTop (𝓝 1) := by
  simp_rw [forestRemainderMoment_split]
  simpa only [add_zero] using forestRemainderGoodFirst_limit.add forestRemainderBadFirst_limit

/-- Exact growth bound for the partial p-series, via the elementary telescoping sqrt inequality. Math Workspace anchor: h-72034e1234968842 -/
theorem forestHalfPower_sum_bound (n : ℕ) :
    (∑ s∈range (n+1),(s:ℝ)^(-1/2:ℝ))≤2*Real.sqrt n := by
  induction n with
  | zero => norm_num [Real.zero_rpow]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : 0<Real.sqrt ((n+1:ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have hb : 0≤Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
    have ha2 := Real.sq_sqrt (show 0≤((n+1:ℕ):ℝ) by positivity)
    have hb2 := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    have hstep : ((n+1:ℕ):ℝ)^(-1/2:ℝ)≤
        2*(Real.sqrt ((n+1:ℕ):ℝ)-Real.sqrt n) := by
      rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring,Real.rpow_neg (by positivity),
        ←Real.sqrt_eq_rpow,←one_div,div_le_iff₀ ha]
      push_cast at ha2 ⊢
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    linarith

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestSecondPower_factor (s : ℕ) (hs : 0<s) :
    (s:ℝ)^2*(s:ℝ)^(-5/2:ℝ)=(s:ℝ)^(-1/2:ℝ) := by
  rw [←Real.rpow_natCast,←Real.rpow_add (show 0<(s:ℝ) by exact_mod_cast hs)]
  norm_num

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderGoodSecond_upper :
    ∃ C : ℝ,0<C ∧ ∀ n, forestRemainderGoodMoment n 2≤C*Real.sqrt n := by
  obtain ⟨L,U,hL,hU,hLU⟩ := forestPowerBounds
  obtain ⟨l,H,hl,hH,hRatio⟩ := forestRemainderRatio_bounds
  refine ⟨2*H*U,by positivity,?_⟩
  intro n
  rw [forestRemainderGoodMoment_sum_range]
  have hp (s : ℕ) : (s:ℝ)^2*forestCriticalMass s≤U*(s:ℝ)^(-1/2:ℝ) := by
    by_cases hs : s=0
    · subst s
      norm_num [Real.zero_rpow]
    · calc
        _ ≤ (s:ℝ)^2*(U*(s:ℝ)^(-5/2:ℝ)) :=
          mul_le_mul_of_nonneg_left (hLU s (Nat.pos_of_ne_zero hs)).1.2 (by positivity)
        _ = _ := by rw [mul_left_comm,forestSecondPower_factor s (Nat.pos_of_ne_zero hs)]
  have hterm (s : ℕ) :
      (if 2*s<n then (s:ℝ)^2*(forestRemainderPMF n s).toReal else 0)≤
        H*U*(s:ℝ)^(-1/2:ℝ) := by
    by_cases h : 2*s<n
    · rw [if_pos h,forestRemainderPMF_exact n s h,mul_div_assoc]
      calc
        _ = ((s:ℝ)^2*forestCriticalMass s)*(criticalUnrootedTreeWeight (n-s)/forestCriticalMass n) := by ring
        _ ≤ (U*(s:ℝ)^(-1/2:ℝ))*H := mul_le_mul (hp s) (hRatio n s h).2
          (div_nonneg (criticalUnrootedTreeWeight_nonneg _) (forestCriticalMass_pos n).le)
          (by positivity)
        _ = _ := by ring
    · rw [if_neg h]
      positivity
  calc
    _ ≤ ∑ s∈range (n+1),H*U*(s:ℝ)^(-1/2:ℝ) := Finset.sum_le_sum (fun s _ => hterm s)
    _ = H*U*(∑ s∈range (n+1),(s:ℝ)^(-1/2:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ H*U*(2*Real.sqrt n) := mul_le_mul_of_nonneg_left (forestHalfPower_sum_bound n) (by positivity)
    _ = _ := by ring

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderBadSecond_upper :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,0<n →
      forestRemainderBadMoment n 2≤C*Real.sqrt n := by
  obtain ⟨C,hC,hbound⟩ := forestNoLargeTreeProb_power_bound
  refine ⟨C,hC,?_⟩
  intro n hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^2*forestNoLargeTreeProb n := (forestRemainderBadMoment_bound n 2).2
    _ ≤ (n:ℝ)^2*(C*(n:ℝ)^(-3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (hbound n hn) (by positivity)
    _ = _ := by
      rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hnR,Real.sqrt_eq_rpow]
      norm_num

/-- A genuine interior band of sizes supplies the matching lower bound. Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderSecond_lower :
    ∃ c : ℝ,0<c ∧ ∀ n : ℕ,24≤n →
      c*Real.sqrt n≤forestRemainderMoment n 2 := by
  obtain ⟨L,U,hL,hU,hLU⟩ := forestPowerBounds
  obtain ⟨l,H,hl,hH,hRatio⟩ := forestRemainderRatio_bounds
  refine ⟨l*L/24,by positivity,?_⟩
  intro n hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let S := Finset.Icc (n/4) (n/3)
  have hsub : S⊆range (n+1) := by
    intro s hs
    have h := Finset.mem_Icc.mp hs
    simp only [mem_range]
    omega
  have hcard : n≤24*S.card := by
    dsimp [S]
    rw [Nat.card_Icc]
    omega
  have hterm (s : ℕ) (hs : s∈S) :
      l*L*(n:ℝ)^(-1/2:ℝ)≤(s:ℝ)^2*(forestRemainderPMF n s).toReal := by
    have hh := Finset.mem_Icc.mp hs
    have hspos : 0<s := by omega
    have hsmall : 2*s<n := by omega
    have hsle : s≤n := by omega
    have hp : L*(s:ℝ)^(-1/2:ℝ)≤(s:ℝ)^2*forestCriticalMass s := by
      calc
        _ = (s:ℝ)^2*(L*(s:ℝ)^(-5/2:ℝ)) := by
          rw [mul_left_comm,forestSecondPower_factor s hspos]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLU s hspos).1.1 (by positivity)
    have hmono : (n:ℝ)^(-1/2:ℝ)≤(s:ℝ)^(-1/2:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hspos) (by exact_mod_cast hsle) (by norm_num)
    calc
      _ ≤ l*L*(s:ℝ)^(-1/2:ℝ) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (L*(s:ℝ)^(-1/2:ℝ))*l := by ring
      _ ≤ ((s:ℝ)^2*forestCriticalMass s)*(criticalUnrootedTreeWeight (n-s)/forestCriticalMass n) :=
        mul_le_mul hp (hRatio n s hsmall).1 hl.le (by positivity [forestCriticalMass_pos s])
      _ = _ := by rw [forestRemainderPMF_exact n s hsmall]; ring
  have hcardR : (n:ℝ)/24≤(S.card:ℝ) := by
    have hh : (n:ℝ)≤24*(S.card:ℝ) := by exact_mod_cast hcard
    linarith
  have hscale : (n:ℝ)*(n:ℝ)^(-1/2:ℝ)=Real.sqrt n := by
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-1/2:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hnR,Real.sqrt_eq_rpow]; norm_num
  calc
    _ = ((n:ℝ)/24)*(l*L*(n:ℝ)^(-1/2:ℝ)) := by rw [←hscale]; ring
    _ ≤ (S.card:ℝ)*(l*L*(n:ℝ)^(-1/2:ℝ)) := mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = ∑ s∈S,l*L*(n:ℝ)^(-1/2:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ s∈S,(s:ℝ)^2*(forestRemainderPMF n s).toReal := Finset.sum_le_sum hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderSecond_bounds :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ n : ℕ,24≤n →
      c*Real.sqrt n≤forestRemainderMoment n 2 ∧ forestRemainderMoment n 2≤C*Real.sqrt n := by
  obtain ⟨c,hc,hl⟩ := forestRemainderSecond_lower
  obtain ⟨C₁,hC₁,hg⟩ := forestRemainderGoodSecond_upper
  obtain ⟨C₂,hC₂,hb⟩ := forestRemainderBadSecond_upper
  refine ⟨c,C₁+C₂,hc,by positivity,fun n hn => ⟨hl n hn,?_⟩⟩
  rw [forestRemainderMoment_split,add_mul]
  exact add_le_add (hg n) (hb n (by omega))

/-- The actual finite variance as the second moment minus square of the mean. Math Workspace anchor: h-72034e1234968842 -/
def forestRemainderVariance (n : ℕ) : ℝ :=
  forestRemainderMoment n 2-(forestRemainderMoment n 1)^2

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderMoment_nonneg (n q : ℕ) : 0≤forestRemainderMoment n q :=
  Finset.sum_nonneg (fun _ _ => by positivity)

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderVariance_bounds :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      c*Real.sqrt n≤forestRemainderVariance n ∧ forestRemainderVariance n≤C*Real.sqrt n := by
  obtain ⟨c,C,hc,hC,hbounds⟩ := forestRemainderSecond_bounds
  refine ⟨c/2,C,by positivity,hC,?_⟩
  have he : ∀ᶠ n : ℕ in atTop, forestRemainderMoment n 1<2 :=
    forestRemainderMean_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  obtain ⟨N,hN⟩ := exists_nat_ge ((8/c)^2)
  filter_upwards [eventually_ge_atTop (24:ℕ),eventually_ge_atTop N,he] with n hn hbig hmean
  have hsq : (forestRemainderMoment n 1)^2≤4 := by
    nlinarith [forestRemainderMoment_nonneg n 1]
  have hnr : (0:ℝ)≤n := by positivity
  have hlarge : 8/c≤Real.sqrt n := by
    apply (Real.le_sqrt (by positivity : 0≤8/c) hnr).mpr
    exact hN.trans (by exact_mod_cast hbig)
  have hlarge' : 8≤Real.sqrt n*c := (div_le_iff₀ hc).mp hlarge
  constructor
  · unfold forestRemainderVariance
    nlinarith [(hbounds n hn).1]
  · unfold forestRemainderVariance
    exact (sub_le_self _ (sq_nonneg _)).trans (hbounds n hn).2

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderPMF_real_zero_outside (n s : ℕ) (h : n<s) :
    (forestRemainderPMF n s).toReal=0 := by
  letI : IsEmpty (LargestForestRemainderEvent n s) := ⟨fun A => by
    have he := A.property
    unfold forestRemainderSize at he
    omega⟩
  rw [forestRemainderPMF_real_count,Nat.card_eq_zero.mpr (Or.inl inferInstance),Nat.cast_zero,zero_div]

/-- The actual expectation agrees with its complete PMF series because the real support lies in [0,n]. Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderMoment_eq_tsum (n q : ℕ) :
    forestRemainderMoment n q=∑' s : ℕ,(s:ℝ)^q*(forestRemainderPMF n s).toReal := by
  symm
  apply tsum_eq_sum
  intro s hs
  have h : n<s := by simp only [mem_range,not_lt] at hs; omega
  rw [forestRemainderPMF_real_zero_outside n s h,mul_zero]

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderMoment_zero (n : ℕ) : forestRemainderMoment n 0=1 := by
  rw [forestRemainderMoment_eq_tsum]
  simp only [pow_zero,one_mul]
  exact (forestPMF_real_hasSum (forestRemainderPMF n)).tsum_eq

/-- Math Workspace anchor: h-72034e1234968842 -/
theorem forestRemainderVariance_eq_central (n : ℕ) :
    forestRemainderVariance n =
      ∑ s∈range (n+1),((s:ℝ)-forestRemainderMoment n 1)^2*(forestRemainderPMF n s).toReal := by
  let M := forestRemainderMoment n 1
  have hm : (∑ s∈range (n+1),(s:ℝ)*(forestRemainderPMF n s).toReal)=M := by
    simp [M,forestRemainderMoment]
  have hp : (∑ s∈range (n+1),(forestRemainderPMF n s).toReal)=1 := by
    simpa only [forestRemainderMoment,pow_zero,one_mul] using forestRemainderMoment_zero n
  have he (s : ℕ) : ((s:ℝ)-M)^2*(forestRemainderPMF n s).toReal =
      (s:ℝ)^2*(forestRemainderPMF n s).toReal -
        (2*M)*((s:ℝ)*(forestRemainderPMF n s).toReal) +
        M^2*(forestRemainderPMF n s).toReal := by ring
  change forestRemainderMoment n 2-M^2=∑ s∈range (n+1),((s:ℝ)-M)^2*(forestRemainderPMF n s).toReal
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hm,hp]
  change forestRemainderMoment n 2-M^2=forestRemainderMoment n 2-2*M*M+M^2*1
  ring

end
end MathLibrary.AnalyticCombinatorics
