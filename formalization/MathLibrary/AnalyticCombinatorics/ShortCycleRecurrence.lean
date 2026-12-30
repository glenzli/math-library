import MathLibrary.AnalyticCombinatorics.CycleTypeSizeBiased
import Mathlib.Algebra.BigOperators.Intervals

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Genuine longest cycle, using the actual SameCycle orbits; the empty
permutation has longest length zero. Math Workspace anchor: h-d5bda55e83951c99 -/
def longestCycle (σ : Perm α) : ℕ := univ.sup (readCycleLength σ)

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycleCondition (σ : Perm α) (m : ℕ) : Prop :=
  ∀ a,readCycleLength σ a≤m

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
abbrev ShortCyclePerm (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) :=
  {σ : Perm α // shortCycleCondition σ m}

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem longestCycle_le_iff (σ : Perm α) (m : ℕ) :
    longestCycle σ≤m ↔ shortCycleCondition σ m := by
  simp [longestCycle,shortCycleCondition,Finset.sup_le_iff]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem longestCycle_empty (σ : Perm (Fin 0)) : longestCycle σ=0 := by
  simp [longestCycle]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Genuine relabeling carries the complete orbit along the given equivalence. Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_sameCycle_congr (e : α≃β) (σ : Perm α) (a b : α) :
    (e.permCongr σ).SameCycle (e a) (e b) ↔ σ.SameCycle a b := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,e.injective ?_⟩
    have he : (e.permCongr σ)^i=e.permCongr (σ^i) :=
      (map_zpow e.permCongrHom σ i).symm
    rw [he,Equiv.permCongr_apply,e.symm_apply_apply] at hi
    exact hi
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    have he : (e.permCongr σ)^i=e.permCongr (σ^i) :=
      (map_zpow e.permCongrHom σ i).symm
    rw [he,Equiv.permCongr_apply,e.symm_apply_apply,hi]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_length_congr (e : α≃β) (σ : Perm α) (a : α) :
    readCycleLength (e.permCongr σ) (e a)=readCycleLength σ a := by
  have he : readCycleSet (e.permCongr σ) (e a)=(readCycleSet σ a).map e.toEmbedding := by
    ext b
    obtain ⟨x,rfl⟩:=e.surjective b
    rw [readCycleSet_mem,shortCycle_sameCycle_congr,mem_map]
    simp only [Equiv.toEmbedding_apply,readCycleSet_mem]
    constructor
    · intro h
      exact ⟨x,h,rfl⟩
    · rintro ⟨y,h,hy⟩
      exact e.injective hy ▸ h
  rw [readCycleLength,he,card_map]
  rfl

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycle_relabelEquiv (e : α≃β) (m : ℕ) :
    ShortCyclePerm α m ≃ ShortCyclePerm β m :=
  e.permCongr.subtypeEquiv (fun σ=>by
    constructor
    · intro h b
      obtain ⟨a,rfl⟩:=e.surjective b
      rw [shortCycle_length_congr]
      exact h a
    · intro h a
      have hh:=h (e a)
      rw [shortCycle_length_congr] at hh
      exact hh)

/-- Exact count of actual permutations satisfying the length cutoff. Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycleCount (n m : ℕ) : ℕ := Fintype.card (ShortCyclePerm (Fin n) m)

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_count_transport (m : ℕ) :
    Fintype.card (ShortCyclePerm α m)=shortCycleCount (Fintype.card α) m :=
  Fintype.card_congr (shortCycle_relabelEquiv (Fintype.equivFin α) m)

/-- Restriction to a permutation-invariant set preserves each included
genuine cycle, not merely a cycle-type count. Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycle_restrictOrbitEquiv (σ : Perm α) (p : α→Prop) [DecidablePred p]
    (h : ∀ x,p (σ x) ↔ p x) (a : {x//p x}) :
    (readCycleSet (σ.subtypePerm h) a : Type) ≃ (readCycleSet σ a.val : Type) where
  toFun b:=⟨b.val.val,(readCycleSet_mem σ a.val b.val.val).mpr
    (Perm.sameCycle_subtypePerm.mp ((readCycleSet_mem (σ.subtypePerm h) a b.val).mp b.prop))⟩
  invFun b:=by
    have hc := (readCycleSet_mem σ a.val b.val).mp b.prop
    have hb : p b.val := by
      obtain ⟨i,hi⟩:=hc
      let x : {x//p x} := ((σ.subtypePerm h)^i) a
      have he : x.val=b.val := by
        change (((σ.subtypePerm h)^i) a).val=b.val
        rw [Perm.subtypePerm_zpow,Perm.subtypePerm_apply]
        exact hi
      exact he ▸ x.prop
    refine ⟨⟨b.val,hb⟩,(readCycleSet_mem (σ.subtypePerm h) a _).mpr
      (Perm.sameCycle_subtypePerm.mpr hc)⟩
  left_inv b:=by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv b:=by apply Subtype.ext; rfl

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_restrict_length (σ : Perm α) (p : α→Prop) [DecidablePred p]
    (h : ∀ x,p (σ x) ↔ p x) (a : {x//p x}) :
    readCycleLength (σ.subtypePerm h) a=readCycleLength σ a.val := by
  have hh:=Fintype.card_congr (shortCycle_restrictOrbitEquiv σ p h a)
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  exact hh

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_sameOrbit_length (σ : Perm α) (a b : α) (h : σ.SameCycle a b) :
    readCycleLength σ a=readCycleLength σ b := by
  have he : readCycleSet σ a=readCycleSet σ b := by
    ext x
    rw [readCycleSet_mem,readCycleSet_mem]
    exact ⟨fun hx=>h.symm.trans hx,fun hx=>h.trans hx⟩
  rw [readCycleLength,readCycleLength,he]

omit [Fintype α] in
/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_assemble_complement {a : α} {l : ℕ} (d : ReadCycleData a l) :
    (assembleReadCycle d).subtypePerm (fun x=>not_congr (assembleReadCycle_invariant d x))=d.2.2 := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact Perm.subtypeCongr.right_apply_subtype _ _ x

/-- First complete cycle plus an actual remaining short permutation is
equivalent to the genuine original cutoff, when the first length is legal. Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_assemble_iff {a : α} {l : ℕ} (d : ReadCycleData a l) (m : ℕ) :
    shortCycleCondition (assembleReadCycle d) m ↔ l≤m ∧ shortCycleCondition d.2.2 m := by
  have hroot : readCycleLength (assembleReadCycle d) a=l := by
    rw [readCycleLength,assembleReadCycle_orbit]
    exact d.1.prop.2
  have hcomp (b : {x // x∉d.1.val}) :
      readCycleLength d.2.2 b=readCycleLength (assembleReadCycle d) b.val := by
    rw [←shortCycle_assemble_complement d]
    exact shortCycle_restrict_length (assembleReadCycle d) (fun x=>x∉d.1.val)
      (fun x=>not_congr (assembleReadCycle_invariant d x)) b
  constructor
  · intro h
    refine ⟨hroot ▸ h a,fun b=>?_⟩
    rw [hcomp b]
    exact h b.val
  · rintro ⟨hl,h⟩ b
    by_cases hb : b∈d.1.val
    · have hc : (assembleReadCycle d).SameCycle a b := by
        apply (readCycleSet_mem _ _ _).mp
        rw [assembleReadCycle_orbit]
        exact hb
      rw [←shortCycle_sameOrbit_length _ _ _ hc,hroot]
      exact hl
    · exact hcomp ⟨b,hb⟩ ▸ h ⟨b,hb⟩

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
abbrev ShortReadCycleData (a : α) (l m : ℕ) :=
  Σ S : ReadCycleSubset a l, FullRootCycle (⟨a,S.prop.1⟩ : S.val) × ShortCyclePerm {x//x∉S.val} m

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
abbrev ShortLengthFiber (a : α) (l m : ℕ) :=
  {σ : ReadCycleFiber a l // shortCycleCondition σ.val m}

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycle_readDataEquiv (a : α) (l m : ℕ) (hl : l≤m) :
    ShortReadCycleData a l m ≃ ShortLengthFiber a l m := by
  let e : ShortReadCycleData a l m ≃ {d : ReadCycleData a l // shortCycleCondition (assembleReadCycle d) m} := {
    toFun:=fun d=>⟨⟨d.1,d.2.1,d.2.2.val⟩,
      (shortCycle_assemble_iff (⟨d.1,d.2.1,d.2.2.val⟩ : ReadCycleData a l) m).mpr ⟨hl,d.2.2.prop⟩⟩
    invFun:=fun d=>⟨d.val.1,d.val.2.1,⟨d.val.2.2,((shortCycle_assemble_iff d.val m).mp d.prop).2⟩⟩
    left_inv:=by rintro ⟨S,c,d⟩; rfl
    right_inv:=by rintro ⟨⟨S,c,d⟩,h⟩; rfl }
  exact e.trans ((readCycleFiberEquiv a l).subtypeEquiv (fun _=>Iff.rfl))

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_lengthFiber_card (a : α) (l m : ℕ) (hl : 0<l) (hm : l≤m) :
    Fintype.card (ShortLengthFiber a l m)=
      (Nat.choose (Fintype.card α-1) (l-1))*(l-1).factorial*shortCycleCount (Fintype.card α-l) m := by
  rw [←Fintype.card_congr (shortCycle_readDataEquiv a l m hm),Fintype.card_sigma]
  calc
    _ = ∑ _ : ReadCycleSubset a l,(l-1).factorial*shortCycleCount (Fintype.card α-l) m := by
      apply sum_congr rfl
      intro S _
      rw [Fintype.card_prod,fullRootCycle_card,Fintype.card_coe,S.prop.2,shortCycle_count_transport,
        Fintype.card_subtype_compl]
      rw [show Fintype.card {x : α//x∈S.val}=S.val.card by exact Fintype.card_coe _,S.prop.2]
    _ = _ := by simp [readCycleSubset_card a l hl,mul_assoc]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycle_fiberSwap (a : α) (l m : ℕ) :
    {σ : ShortCyclePerm α m // readCycleLength σ.val a=l} ≃ ShortLengthFiber a l m where
  toFun σ:=⟨⟨σ.val.val,σ.prop⟩,σ.val.prop⟩
  invFun σ:=⟨⟨σ.val.val,σ.prop⟩,σ.val.prop⟩
  left_inv:=by intro σ; rfl
  right_inv:=by intro σ; rfl

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycleCount_recurrence (n m : ℕ) (hn : 0<n) :
    shortCycleCount n m=∑ l∈Icc 1 (min m n),
      (Nat.choose (n-1) (l-1))*(l-1).factorial*shortCycleCount (n-l) m := by
  let a : Fin n := ⟨0,hn⟩
  unfold shortCycleCount
  rw [←Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun σ : ShortCyclePerm (Fin n) m=>readCycleLength σ.val a)
    (t:=Icc 1 (min m n)) (fun σ _=>mem_Icc.mpr
      ⟨readCycleLength_pos σ.val a,le_min (σ.prop a) (by simpa using readCycleLength_le σ.val a)⟩)]
  apply sum_congr rfl
  intro l hl
  have h : ((univ : Finset (ShortCyclePerm (Fin n) m)).filter
      (fun σ=>readCycleLength σ.val a=l)).card=
      Fintype.card {σ : ShortCyclePerm (Fin n) m // readCycleLength σ.val a=l} := by
    symm
    exact Fintype.card_of_subtype _ (fun _=>by simp)
  rw [h,Fintype.card_congr (shortCycle_fiberSwap a l m),
    shortCycle_lengthFiber_card a l m (mem_Icc.mp hl).1 ((mem_Icc.mp hl).2.trans (min_le_left _ _)),
    Fintype.card_fin]
  rfl

/-- Original true probability of the longest-cycle cutoff, including n=0. Math Workspace anchor: h-d5bda55e83951c99 -/
def shortCycleProbability (n m : ℕ) : ℝ :=
  deletionUniformEvent (fun σ : Perm (Fin n)=>longestCycle σ≤m)

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycleProbability_eq_count (n m : ℕ) :
    shortCycleProbability n m=(shortCycleCount n m:ℝ)/n.factorial := by
  unfold shortCycleProbability shortCycleCount
  rw [deletionUniformEvent_card,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _=>longestCycle_le_iff _ _))]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycleProbability_trivial (n m : ℕ) (h : n≤m) :
    shortCycleProbability n m=1 := by
  rw [shortCycleProbability_eq_count]
  have he : ∀ σ : Perm (Fin n),shortCycleCondition σ m := fun σ a=>
    (readCycleLength_le σ a).trans (by simpa using h)
  rw [shortCycleCount,Fintype.card_congr (Equiv.subtypeUnivEquiv he),Fintype.card_perm,Fintype.card_fin]
  exact div_self (by positivity)

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycleProbability_zero (m : ℕ) : shortCycleProbability 0 m=1 :=
  shortCycleProbability_trivial 0 m (Nat.zero_le _)

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycleProbability_recurrence (n m : ℕ) (hn : 0<n) :
    shortCycleProbability n m=(1/(n:ℝ))*∑ l∈Icc 1 (min m n),shortCycleProbability (n-l) m := by
  rw [shortCycleProbability_eq_count,shortCycleCount_recurrence n m hn,Nat.cast_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro l hl
  have hpos := (mem_Icc.mp hl).1
  have hle := (mem_Icc.mp hl).2.trans (min_le_right _ _)
  rw [shortCycleProbability_eq_count]
  have h := Nat.choose_mul_factorial_mul_factorial (show l-1≤n-1 by omega)
  rw [show n-1-(l-1)=n-l by omega] at h
  have h' : ((n-1).choose (l-1):ℝ)*((l-1).factorial:ℝ)*((n-l).factorial:ℝ)=
      ((n-1).factorial:ℝ) := by exact_mod_cast h
  have hg : (((n-l).factorial:ℕ):ℝ)≠0 := by positivity
  push_cast
  rw [←Nat.mul_factorial_pred hn.ne']
  push_cast
  have hh : (((n-1).factorial:ℕ):ℝ)≠0 := by positivity
  have he : ((n-1).choose (l-1):ℝ)*((l-1).factorial:ℝ)/((n-1).factorial:ℝ)=
      1/((n-l).factorial:ℝ) := by
    apply (div_eq_div_iff hh hg).mpr
    simpa using h'
  calc
    _ = (1/(n:ℝ))*((shortCycleCount (n-l) m:ℝ)*
      (((n-1).choose (l-1):ℝ)*((l-1).factorial:ℝ)/((n-1).factorial:ℝ))) := by ring
    _ = _ := by rw [he]; ring

/-- Original numerical recurrence calculation, exact real probabilities. Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_q1_2 : shortCycleProbability 1 2=1 := shortCycleProbability_trivial 1 2 (by decide)
/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_q2_2 : shortCycleProbability 2 2=1 := shortCycleProbability_trivial 2 2 (by decide)

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_q3_2 : shortCycleProbability 3 2=2/3 := by
  rw [shortCycleProbability_recurrence 3 2 (by decide)]
  norm_num [show Icc (1:ℕ) 2={1,2} by decide,shortCycle_q1_2,shortCycle_q2_2]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_q4_2 : shortCycleProbability 4 2=5/12 := by
  rw [shortCycleProbability_recurrence 4 2 (by decide)]
  norm_num [show Icc (1:ℕ) 2={1,2} by decide,shortCycle_q2_2,shortCycle_q3_2]

/-- Every positive length in the actual complete cycle multiset is attained
and each actual label's orbit length occurs in that multiset. Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_condition_iff_fullType (σ : Perm α) (m : ℕ) :
    shortCycleCondition σ m ↔ ∀ l∈fullCycleType σ,l≤m := by
  constructor
  · intro h l hl
    have hpos : 0<l*(fullCycleType σ).count l :=
      Nat.mul_pos (fullCycleType_positive σ hl) (Multiset.count_pos.mpr hl)
    rw [←sizeBiased_actualLabel_card σ l] at hpos
    obtain ⟨⟨a,ha⟩⟩:=Fintype.card_pos_iff.mp hpos
    exact ha ▸ h a
  · intro h a
    have hc : 0<Fintype.card {b : α//readCycleLength σ b=readCycleLength σ a} :=
      Fintype.card_pos_iff.mpr ⟨⟨a,rfl⟩⟩
    rw [sizeBiased_actualLabel_card] at hc
    have hl : 0<(fullCycleType σ).count (readCycleLength σ a) := by
      by_contra! hh
      simp [show (fullCycleType σ).count (readCycleLength σ a)=0 by omega] at hc
    exact h _ (Multiset.count_pos.mp hl)

/-- Independently classify the three true possible nontrivial cycle types
at n=4 under cutoff 2; omitted fixed points are uniquely determined. Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_four_type_iff (σ : Perm (Fin 4)) :
    shortCycleCondition σ 2 ↔ σ.cycleType=0 ∨ σ.cycleType={2} ∨ σ.cycleType={2,2} := by
  rw [shortCycle_condition_iff_fullType]
  constructor
  · intro h
    have he : ∀ l∈σ.cycleType,l=2 := by
      intro l hl
      have hmem : l∈fullCycleType σ := by
        rw [fullCycleType_decomposition]
        exact Multiset.mem_add.mpr (Or.inl hl)
      have h1:=Perm.two_le_of_mem_cycleType hl
      have h2:=h l hmem
      omega
    have hr : σ.cycleType=Multiset.replicate σ.cycleType.card 2 := Multiset.eq_replicate_card.mpr he
    have hsum:=Perm.sum_cycleType_le σ
    have hs : σ.cycleType.sum=σ.cycleType.card*2 := by
      conv_lhs => rw [hr]
      rw [Multiset.sum_replicate,nsmul_eq_mul]
      rfl
    rw [hs,Fintype.card_fin] at hsum
    have hc : σ.cycleType.card=0 ∨ σ.cycleType.card=1 ∨ σ.cycleType.card=2 := by omega
    rcases hc with h0|h1|h2
    · left; simpa [h0] using hr
    · right; left; simpa [h1] using hr
    · right; right; simpa [h2,Multiset.replicate_succ] using hr
  · intro h l hl
    rw [fullCycleType_decomposition] at hl
    rcases Multiset.mem_add.mp hl with hl|hl
    · rcases h with h|h|h <;> simp [h] at hl <;> omega
    · exact (Multiset.eq_of_mem_replicate hl).le.trans (by decide)

/-- Exact actual cycle-type fiber cardinalities, independently from the
length recursion. Mathlib omits fixed points; this is why these three
profiles correspond to all fixed points, one transposition, two transpositions. Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_four_type_zero :
    Fintype.card {σ : Perm (Fin 4)//σ.cycleType=0}=1 := by
  have h : ∀ σ : Perm (Fin 4),σ.cycleType=0 ↔ σ=1 := fun _=>Perm.cycleType_eq_zero
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
  exact Fintype.card_eq_one_iff.mpr ⟨⟨1,rfl⟩,fun s=>Subtype.ext s.prop⟩

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_four_type_one :
    Fintype.card {σ : Perm (Fin 4)//σ.cycleType={2}}=6 := by
  have h := Fintype.card_of_subtype (p:=fun σ : Perm (Fin 4)=>σ.cycleType={2}) ((univ : Finset (Perm (Fin 4))).filter
      (fun σ=>σ.cycleType={2})) (fun _=>by simp)
  rw [h,Perm.card_of_cycleType_singleton (by decide : 2≤2) (by simp)]
  norm_num
  decide

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_four_type_two :
    Fintype.card {σ : Perm (Fin 4)//σ.cycleType={2,2}}=3 := by
  have h := Fintype.card_of_subtype (p:=fun σ : Perm (Fin 4)=>σ.cycleType={2,2}) ((univ : Finset (Perm (Fin 4))).filter
      (fun σ=>σ.cycleType={2,2})) (fun _=>by simp)
  rw [h,Perm.card_of_cycleType]
  norm_num [Multiset.toFinset_cons,Multiset.count_cons,Multiset.sum_cons,Multiset.prod_cons]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_four_direct :
    shortCycleCount 4 2=10 := by
  have h01 : (0 : Multiset ℕ)≠{2} := by decide
  have h02 : (0 : Multiset ℕ)≠{2,2} := by decide
  have h12 : ({2}:Multiset ℕ)≠{2,2} := by decide
  rw [shortCycleCount,Fintype.card_congr (Equiv.subtypeEquivRight shortCycle_four_type_iff)]
  rw [Fintype.card_subtype_or_disjoint _ _ (show Disjoint
    (fun σ : Perm (Fin 4)=>σ.cycleType=0) (fun σ=>σ.cycleType={2} ∨ σ.cycleType={2,2}) from by
      intro p hp hq σ hσ
      have hh:=hp _ hσ
      rcases hq _ hσ with h|h
      · exact h01 (hh.symm.trans h)
      · exact h02 (hh.symm.trans h)),
    Fintype.card_subtype_or_disjoint _ _ (show Disjoint
      (fun σ : Perm (Fin 4)=>σ.cycleType={2}) (fun σ=>σ.cycleType={2,2}) from by
        intro p hp hq σ hσ
        exact h12 ((hp _ hσ).symm.trans (hq _ hσ))),
    shortCycle_four_type_zero,shortCycle_four_type_one,shortCycle_four_type_two]

/-- Math Workspace anchor: h-d5bda55e83951c99 -/
theorem shortCycle_four_direct_probability :
    shortCycleProbability 4 2=5/12 := by
  rw [shortCycleProbability_eq_count,shortCycle_four_direct]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
