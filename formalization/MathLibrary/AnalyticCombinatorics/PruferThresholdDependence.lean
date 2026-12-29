import MathLibrary.AnalyticCombinatorics.PruferDegreeFractions

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Asymptotics
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype
local instance (n : ℕ) (i : Fin (n+1)) : DecidableEq (AwayFromRoot i) := inferInstanceAs (DecidableEq {v : Fin (n+1) // v≠i})
local instance (n : ℕ) (i : Fin (n+1)) : Fintype (AwayFromRoot i) := inferInstanceAs (Fintype {v : Fin (n+1) // v≠i})

/-- Math Workspace anchor: h-3dd845017537818c -/
def hits {I A : Type} [Fintype I] [DecidableEq A] (f : I → A) (j : A) : ℕ :=
  (univ.filter (fun r => f r=j)).card

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem hits_card {I A : Type} [Fintype I] [DecidableEq A] (f : I → A) (j : A) :
    hits f j=Nat.card {r : I // f r=j} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem hits_reindex {I J A : Type} [Fintype I] [Fintype J] [DecidableEq A]
    (e : I ≃ J) (f : J→A) (j : A) :
    hits (fun i => f (e i)) j=hits f j := by
  rw [hits_card,hits_card]
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem hits_le {I A : Type} [Fintype I] [DecidableEq A] (f : I→A) (j : A) :
    hits f j≤Fintype.card I := by
  exact card_le_univ _

/-- Math Workspace anchor: h-3dd845017537818c -/
def remainingPositionsEquiv {m c : ℕ} (S : RootSets (Fin m) c) :
    ↥(S.valᶜ : Finset (Fin m)) ≃ Fin (m-c) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card_compl,Fintype.card_fin,
    (mem_powersetCard.mp S.property).2])

/-- Math Workspace anchor: h-3dd845017537818c -/
def occurrenceProductEquiv (m n c : ℕ) (i : Fin (n+1)) :
    OccurrenceFunctions m n c i ≃ RootSets (Fin m) c × (Fin (m-c)→AwayFromRoot i) :=
  (occurrenceFunctionsEquiv m n c i).trans
    ((Equiv.sigmaCongrRight (fun S => Equiv.arrowCongr (remainingPositionsEquiv S) (Equiv.refl _))).trans
      (Equiv.sigmaEquivProd _ _))

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem occurrenceProduct_hits (m n c : ℕ) (i j : Fin (n+1)) (hij : i≠j)
    (f : OccurrenceFunctions m n c i) :
    hits f.val j=hits ((occurrenceProductEquiv m n c i f).2) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) := by
  let S := (occurrenceFunctionsEquiv m n c i f).1
  let g := (occurrenceFunctionsEquiv m n c i f).2
  let e := remainingPositionsEquiv S
  change hits f.val j=hits (fun k => g (e.symm k)) _
  rw [hits_reindex e.symm g]
  rw [hits_card,hits_card]
  let E : {r : Fin m // f.val r=j} ≃ {r : ↥(S.valᶜ : Finset (Fin m)) // g r=⟨j,Ne.symm hij⟩} :=
    { toFun := fun r => ⟨⟨r.val,by
        change r.val∈(univ.filter (fun k => f.val k=i))ᶜ
        simp [r.property,Ne.symm hij]⟩,Subtype.ext r.property⟩
      invFun := fun r => ⟨r.val.val,congrArg Subtype.val r.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr E

/-- Math Workspace anchor: h-3dd845017537818c -/
def wordTail {A : Type} [Fintype A] [DecidableEq A] (d : ℕ) (j : A) (b : ℕ) : ℚ :=
  finiteUniformMean (fun f : Fin d→A => if b≤hits f j then 1 else 0)

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem wordTail_card {A : Type} [Fintype A] [DecidableEq A] (d : ℕ) (j : A) (b : ℕ) :
    wordTail d j b = (Nat.card {f : Fin d→A // b≤hits f j}:ℚ)/(Nat.card (Fin d→A):ℚ) :=
  finiteUniformMean_indicator _

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem finiteUniformMean_prod_left {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A→ℚ) :
    finiteUniformMean (fun p : A×B => f p.1)=finiteUniformMean f := by
  unfold finiteUniformMean
  rw [Nat.card_prod,Fintype.sum_prod_type]
  simp_rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,←mul_sum,Nat.cast_mul]
  have hB : (Fintype.card B:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hA : (Fintype.card A:ℚ)=0
  · simp [hA]
  · field_simp

/-- Math Workspace anchor: h-3dd845017537818c -/
def wordSplitEquiv (d e : ℕ) (A : Type) :
    (Fin (d+e)→A) ≃ (Fin d→A)×(Fin e→A) :=
  (Equiv.arrowCongr (finSumFinEquiv (m:=d) (n:=e)).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem wordSplit_hits_le {A : Type} [DecidableEq A] (d e : ℕ) (j : A)
    (f : Fin (d+e)→A) : hits (wordSplitEquiv d e A f).1 j≤hits f j := by
  unfold hits
  apply card_le_card_of_injOn (fun k => Fin.castAdd e k)
  · intro k hk
    have h : f (Fin.castAdd e k)=j := by
      simpa [wordSplitEquiv,Equiv.arrowCongr] using (mem_filter.mp hk).2
    simp [h]
  · exact (Fin.castAddEmb e).injective.injOn

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem finiteUniformMean_mono {A : Type} [Fintype A] (f g : A→ℚ)
    (h : ∀ x,f x≤g x) : finiteUniformMean f≤finiteUniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem wordTail_mono {A : Type} [Fintype A] [DecidableEq A] (j : A) (b : ℕ) :
    Monotone (fun d => wordTail d j b) := by
  intro d k hdk
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hdk
  letI : Nonempty (Fin e→A) := ⟨fun _ => j⟩
  let E := wordSplitEquiv d e A
  have he : finiteUniformMean (fun f : Fin (d+e)→A => if b≤hits (E f).1 j then 1 else 0)=wordTail d j b := by
    rw [finiteUniformMean_equiv E (fun p => if b≤hits p.1 j then 1 else 0)]
    exact finiteUniformMean_prod_left (B:=Fin e→A) (fun p : Fin d→A => if b≤hits p j then 1 else 0)
  change wordTail d j b≤wordTail (d+e) j b
  rw [←he]
  apply finiteUniformMean_mono
  intro f
  have hh := wordSplit_hits_le d e j f
  change hits (E f).1 j≤hits f j at hh
  change (if b≤hits (E f).1 j then (1:ℚ) else 0)≤(if b≤hits f j then 1 else 0)
  split <;> split <;> (try omega) <;> norm_num


/-- Math Workspace anchor: h-3dd845017537818c -/
def wordHitEvent {A : Type} [Fintype A] [DecidableEq A] (d : ℕ) (j : A) (P : ℕ→Prop) [DecidablePred P] : ℚ :=
  finiteUniformMean (fun f : Fin d→A => if P (hits f j) then 1 else 0)

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem occurrenceConditional_fiber (m n c : ℕ) (i j : Fin (n+1)) (hij : i≠j)
    (P : ℕ→Prop) [DecidablePred P] :
    Nat.card {f : Fin m→Fin (n+1) // hits f i=c ∧ P (hits f j)} =
      Nat.card (RootSets (Fin m) c) *
        Nat.card {g : Fin (m-c)→AwayFromRoot i // P (hits g ⟨j,Ne.symm hij⟩)} := by
  let e₁ : {f : Fin m→Fin (n+1) // hits f i=c ∧ P (hits f j)} ≃
      {f : OccurrenceFunctions m n c i // P (hits f.val j)} :=
    { toFun := fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩
      invFun := fun f => ⟨f.val.val,⟨f.val.property,f.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {f : OccurrenceFunctions m n c i // P (hits f.val j)} ≃
      {p : RootSets (Fin m) c × (Fin (m-c)→AwayFromRoot i) // P (hits p.2 ⟨j,Ne.symm hij⟩)} :=
    Equiv.subtypeEquiv (occurrenceProductEquiv m n c i) (fun f => by rw [occurrenceProduct_hits m n c i j hij f])
  let e₃ : {p : RootSets (Fin m) c × (Fin (m-c)→AwayFromRoot i) // P (hits p.2 ⟨j,Ne.symm hij⟩)} ≃
      RootSets (Fin m) c × {g : Fin (m-c)→AwayFromRoot i // P (hits g ⟨j,Ne.symm hij⟩)} :=
    { toFun := fun p => (p.val.1,⟨p.val.2,p.property⟩)
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e₁.trans (e₂.trans e₃)),Nat.card_prod]

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem occurrenceConditional_weight (m n c : ℕ) (i j : Fin (n+1)) (hij : i≠j)
    (P : ℕ→Prop) [DecidablePred P] :
    (Nat.card {f : Fin m→Fin (n+1) // hits f i=c ∧ P (hits f j)}:ℚ) =
      (Nat.card (OccurrenceFunctions m n c i):ℚ) *
        wordHitEvent (m-c) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) P := by
  letI : Fintype (AwayFromRoot i) := inferInstanceAs (Fintype {v : Fin (n+1) // v≠i})
  letI : Nonempty (Fin (m-c)→AwayFromRoot i) := ⟨fun _ => ⟨j,Ne.symm hij⟩⟩
  rw [occurrenceConditional_fiber m n c i j hij P,
    Nat.card_congr (occurrenceProductEquiv m n c i),Nat.card_prod]
  unfold wordHitEvent
  rw [finiteUniformMean_indicator]
  push_cast
  have hn : (Nat.card (Fin (m-c)→AwayFromRoot i):ℚ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α:=Fin (m-c)→AwayFromRoot i)))
  change _ = _ * _ * (_ / (Nat.card (Fin (m-c)→AwayFromRoot i):ℚ))
  field_simp
  rfl

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem occurrenceConditional_law (m n c : ℕ) (i j : Fin (n+1)) (hij : i≠j)
    (hc : c≤m) (P : ℕ→Prop) [DecidablePred P] :
    (Nat.card {f : Fin m→Fin (n+1) // hits f i=c ∧ P (hits f j)}:ℚ) /
      (Nat.card (OccurrenceFunctions m n c i):ℚ) =
      wordHitEvent (m-c) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) P := by
  have hn : 0<n := by
    by_contra! h
    have h0 : n=0 := by omega
    subst n
    apply hij
    fin_cases i
    fin_cases j
    rfl
  rw [occurrenceConditional_weight m n c i j hij P,occurrenceFunctions_count]
  have hpos : 0<m.choose c*n^(m-c) :=
    Nat.mul_pos (Nat.choose_pos hc) (pow_pos hn _)
  have hh : ((m.choose c*n^(m-c):ℕ):ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  field_simp

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem occurrenceConditional_sum (m n : ℕ) (i j : Fin (n+1)) (hij : i≠j)
    (P : ℕ→Prop) [DecidablePred P] (w : ℕ→ℚ) :
    finiteUniformMean (fun f : Fin m→Fin (n+1) => w (hits f i)*(if P (hits f j) then 1 else 0)) =
    finiteUniformMean (fun f : Fin m→Fin (n+1) => w (hits f i) *
      wordHitEvent (m-hits f i) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) P) := by
  letI : Fintype (AwayFromRoot i) := inferInstanceAs (Fintype {v : Fin (n+1) // v≠i})
  let U := fun c => wordHitEvent (m-c) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) P
  unfold finiteUniformMean
  congr 1
  have hm (f : Fin m→Fin (n+1)) : hits f i∈range (m+1) := by
    rw [mem_range]
    have h := hits_le f i
    simpa using Nat.lt_succ_of_le (show hits f i≤m by simpa using h)
  rw [←sum_fiberwise_of_maps_to (g:=fun f => hits f i) (s:=univ) (t:=range (m+1))
    (fun f _ => hm f) (fun f => w (hits f i)*(if P (hits f j) then 1 else 0)),
    ←sum_fiberwise_of_maps_to (g:=fun f => hits f i) (s:=univ) (t:=range (m+1))
    (fun f _ => hm f) (fun f => w (hits f i)*U (hits f i))]
  apply sum_congr rfl
  intro c _
  let S := univ.filter (fun f : Fin m→Fin (n+1) => hits f i=c)
  change (∑ f∈S,w (hits f i)*(if P (hits f j) then 1 else 0))=
    ∑ f∈S,w (hits f i)*U (hits f i)
  have hleft : (∑ f∈S,w (hits f i)*(if P (hits f j) then 1 else 0)) =
      ∑ f∈S,w c*(if P (hits f j) then 1 else 0) := by
    apply sum_congr rfl
    intro f hf
    rw [(mem_filter.mp hf).2]
  have hright : (∑ f∈S,w (hits f i)*U (hits f i))=∑ _f∈S,w c*U c := by
    apply sum_congr rfl
    intro f hf
    rw [(mem_filter.mp hf).2]
  rw [hleft,hright,←mul_sum,sum_boole,sum_const,nsmul_eq_mul]
  have hS : S.card=Nat.card (OccurrenceFunctions m n c i) := by
    change S.card=Nat.card {f : Fin m→Fin (n+1) // hits f i=c}
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hSP : (S.filter (fun f => P (hits f j))).card =
      Nat.card {f : Fin m→Fin (n+1) // hits f i=c ∧ P (hits f j)} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext f
    simp [S]
  rw [hSP,hS,occurrenceConditional_weight m n c i j hij P]
  change w c*((Nat.card (OccurrenceFunctions m n c i):ℚ)*U c)=
    (Nat.card (OccurrenceFunctions m n c i):ℚ)*(w c*U c)
  ring


/-- Math Workspace anchor: h-3dd845017537818c -/
theorem finiteUniformCov_nonpos_of_anti {A : Type} [Fintype A] [Nonempty A]
    (f g : A→ℚ) (h : ∀ x y,(f x-f y)*(g x-g y)≤0) :
    finiteUniformCov f g≤0 := by
  have hs : (∑ x : A,∑ y : A,(f x-f y)*(g x-g y))≤0 :=
    sum_nonpos (fun x _ => sum_nonpos (fun y _ => h x y))
  have he (x y : A) : (f x-f y)*(g x-g y) =
      f x*g x-f x*g y-f y*g x+f y*g y := by ring
  simp_rw [he,sum_add_distrib,sum_sub_distrib] at hs
  have h1 : (∑ x : A,∑ _y : A,f x*g x) =
      (Fintype.card A:ℚ)*(∑ x : A,f x*g x) := by
    simp_rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  have h2 : (∑ x : A,∑ y : A,f x*g y) =
      (∑ x : A,f x)*(∑ y : A,g y) := (sum_mul_sum _ _ _ _).symm
  have h3 : (∑ x : A,∑ y : A,f y*g x) =
      (∑ x : A,f x)*(∑ y : A,g y) := by
    rw [sum_comm]
    exact h2
  have h4 : (∑ _x : A,∑ y : A,f y*g y) =
      (Fintype.card A:ℚ)*(∑ x : A,f x*g x) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [h1,h2,h3,h4] at hs
  have hN : 0<(Fintype.card A:ℚ) := by exact_mod_cast Fintype.card_pos
  unfold finiteUniformCov finiteUniformMean
  rw [Nat.card_eq_fintype_card]
  have hEq : (∑ a,f a*g a)/(Fintype.card A:ℚ) -
      (∑ a,f a)/(Fintype.card A:ℚ)*((∑ a,g a)/(Fintype.card A:ℚ))=
      ((Fintype.card A:ℚ)*(∑ a,f a*g a)-(∑ a,f a)*(∑ a,g a))/(Fintype.card A:ℚ)^2 := by
    field_simp
  rw [hEq]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith only [hs]
  · positivity

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem distinctWord_threshold_negative (m n : ℕ) (i j : Fin (n+1)) (hij : i≠j) (a b : ℕ) :
    finiteUniformMean (fun f : Fin m→Fin (n+1) => if a≤hits f i ∧ b≤hits f j then 1 else 0) ≤
      finiteUniformMean (fun f : Fin m→Fin (n+1) => if a≤hits f i then 1 else 0) *
      finiteUniformMean (fun f : Fin m→Fin (n+1) => if b≤hits f j then 1 else 0) := by
  letI : Nonempty (Fin m→Fin (n+1)) := ⟨fun _ => i⟩
  let v : (Fin m→Fin (n+1))→ℚ := fun f => if a≤hits f i then 1 else 0
  let u : (Fin m→Fin (n+1))→ℚ := fun f => wordTail (m-hits f i) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) b
  have hanti (f g : Fin m→Fin (n+1)) : (v f-v g)*(u f-u g)≤0 := by
    by_cases hfg : hits f i≤hits g i
    · have hu : u g≤u f := wordTail_mono _ _ (Nat.sub_le_sub_left hfg m)
      have hv : v f≤v g := by
        unfold v
        split <;> split <;> (try omega) <;> norm_num
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hu)
    · have hgf : hits g i≤hits f i := by omega
      have hu : u f≤u g := wordTail_mono _ _ (Nat.sub_le_sub_left hgf m)
      have hv : v g≤v f := by
        unfold v
        split <;> split <;> (try omega) <;> norm_num
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) (sub_nonpos.mpr hu)
  have hc := finiteUniformCov_nonpos_of_anti v u hanti
  unfold finiteUniformCov at hc
  have hm : finiteUniformMean (fun f : Fin m→Fin (n+1) => if b≤hits f j then 1 else 0) =
      finiteUniformMean u := by
    have h := occurrenceConditional_sum m n i j hij (fun k => b≤k) (fun _ => 1)
    simp only [one_mul] at h
    exact h
  have hjoint : finiteUniformMean (fun f : Fin m→Fin (n+1) => if a≤hits f i ∧ b≤hits f j then 1 else 0)=
      finiteUniformMean (fun f => v f*u f) := by
    have he : (fun f : Fin m→Fin (n+1) => if a≤hits f i ∧ b≤hits f j then (1:ℚ) else 0) =
        fun f => (if a≤hits f i then 1 else 0)*(if b≤hits f j then 1 else 0) := by
      funext f
      by_cases hi : a≤hits f i <;> by_cases hj : b≤hits f j <;> simp [hi,hj]
    rw [he]
    exact occurrenceConditional_sum m n i j hij (fun k => b≤k) (fun k => if a≤k then 1 else 0)
  rw [hjoint,hm]
  exact sub_nonpos.mp hc

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem treeProb_word_hits (n : ℕ) (hn : 2≤n) (i j : Fin n) (P : ℕ→ℕ→Prop) [DecidableRel P] :
    uniformTreeProb n (fun T => P (T.val.degree i-1) (T.val.degree j-1)) =
    finiteUniformMean (fun f : Fin (n-2)→Fin n => if P (hits f i) (hits f j) then 1 else 0) := by
  let E := pruferBijection n hn
  rw [←uniformTreeExpect_indicator]
  change finiteUniformMean (fun T : LabelledTree (Fin n) =>
    if P (T.val.degree i-1) (T.val.degree j-1) then 1 else 0)=_
  have he (T : LabelledTree (Fin n)) : hits (E T) i=T.val.degree i-1 ∧ hits (E T) j=T.val.degree j-1 :=
    ⟨pruferBijection_occurrences n hn T i,pruferBijection_occurrences n hn T j⟩
  calc
    _ = finiteUniformMean (fun T : LabelledTree (Fin n) => if P (hits (E T) i) (hits (E T) j) then 1 else 0) := by
      congr 1
      funext T
      rw [(he T).1,(he T).2]
    _ = _ := finiteUniformMean_equiv E (fun f => if P (hits f i) (hits f j) then 1 else 0)

set_option maxHeartbeats 800000 in
/-- Math Workspace anchor: h-3dd845017537818c -/
theorem distinctTree_threshold_negative (n : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j) (a b : ℕ) :
    uniformTreeProb n (fun T => a≤T.val.degree i-1 ∧ b≤T.val.degree j-1) ≤
      uniformTreeProb n (fun T => a≤T.val.degree i-1) *
      uniformTreeProb n (fun T => b≤T.val.degree j-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [treeProb_word_hits (n+1) hn i j (fun c d => a≤c ∧ b≤d),
      treeProb_word_hits (n+1) hn i j (fun c _ => a≤c),
      treeProb_word_hits (n+1) hn i j (fun _ d => b≤d)]
    exact distinctWord_threshold_negative (n+1-2) n i j hij a b


/-- Math Workspace anchor: h-3dd845017537818c -/
theorem hits_relabel {I A B : Type} [Fintype I] [DecidableEq A] [DecidableEq B]
    (e : A≃B) (f : I→A) (j : A) : hits (fun k => e (f k)) (e j)=hits f j := by
  unfold hits
  congr 1
  ext k
  simp

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem wordHitEvent_relabel {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A≃B) (d : ℕ) (j : A) (P : ℕ→Prop) [DecidablePred P] :
    wordHitEvent d (e j) P=wordHitEvent d j P := by
  let E := Equiv.arrowCongr (Equiv.refl (Fin d)) e
  unfold wordHitEvent
  rw [←finiteUniformMean_equiv E (fun f : Fin d→B => if P (hits f (e j)) then 1 else 0)]
  congr 1
  funext f
  change (if P (hits (fun k => e (f k)) (e j)) then (1:ℚ) else 0)=_
  rw [hits_relabel e f j]

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem wordHitEvent_fin_exact (d n : ℕ) (hn : 0<n) (j : Fin n) (k : ℕ) :
    wordHitEvent d j (fun x => x=k)=
      ((d.choose k:ℚ)*((n-1:ℕ):ℚ)^(d-k))/(n:ℚ)^d := by
  cases n with
  | zero => omega
  | succ n =>
    unfold wordHitEvent
    rw [finiteUniformMean_indicator]
    change (Nat.card (OccurrenceFunctions d n k j):ℚ)/(Nat.card (Fin d→Fin (n+1)):ℚ)=_
    rw [occurrenceFunctions_count,finiteWord_card]
    simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow]

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem wordHitEvent_away_exact (d n : ℕ) (i j : Fin (n+1)) (hij : i≠j) (k : ℕ) :
    wordHitEvent d (⟨j,Ne.symm hij⟩ : AwayFromRoot i) (fun x => x=k) =
      ((d.choose k:ℚ)*((n-1:ℕ):ℚ)^(d-k))/(n:ℚ)^d := by
  let r := (finSuccAboveEquiv i).symm (⟨j,Ne.symm hij⟩ : AwayFromRoot i)
  have hn : 0<n := Fin.pos r
  rw [←show finSuccAboveEquiv i r=(⟨j,Ne.symm hij⟩ : AwayFromRoot i) by simp [r],
    wordHitEvent_relabel (finSuccAboveEquiv i)]
  exact wordHitEvent_fin_exact d n hn r k

/- The residual word has actual independent uniform letters. For every selected set
of positions, the joint success event has probability (1/n)^|S|; for a singleton
it is exactly 1/n. Together with the count this identifies Bernoulli trial sums. -/
/-- Math Workspace anchor: h-3dd845017537818c -/
theorem awayWord_success_pattern (d n : ℕ) (i j : Fin (n+1)) (hij : i≠j)
    (S : Finset (Fin d)) :
    finiteUniformMean (fun g : Fin d→AwayFromRoot i =>
      if ∀ k : S,g k.val=⟨j,Ne.symm hij⟩ then 1 else 0)=(1/(n:ℚ))^S.card := by
  let e : Fin n ≃ AwayFromRoot i := finSuccAboveEquiv i
  let r := e.symm (⟨j,Ne.symm hij⟩ : AwayFromRoot i)
  let E : (Fin d→Fin n)≃(Fin d→AwayFromRoot i) := Equiv.arrowCongr (Equiv.refl (Fin d)) e
  have hn : 0<n := Fin.pos r
  rw [←finiteUniformMean_equiv E (fun g : Fin d→AwayFromRoot i =>
    if ∀ k : S,g k.val=⟨j,Ne.symm hij⟩ then 1 else 0)]
  have he : (fun f : Fin d→Fin n => if ∀ k : S,(E f) k.val=⟨j,Ne.symm hij⟩ then (1:ℚ) else 0) =
      fun f => if ∀ k : S,f k.val=r then 1 else 0 := by
    funext f
    have h : (∀ k : S,(E f) k.val=⟨j,Ne.symm hij⟩) ↔ ∀ k : S,f k.val=r := by
      constructor
      · intro h k
        apply e.injective
        change e (f k.val)=e r
        rw [show e r=⟨j,Ne.symm hij⟩ by simp [r]]
        exact h k
      · intro h k
        change e (f k.val)=⟨j,Ne.symm hij⟩
        rw [h k]
        simp [r]
    exact if_congr h rfl rfl
  rw [he]
  exact uniformWord_fixed_positions_prob d n hn S (fun _ => r)

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem treeDegreeCount_conditional (n : ℕ) (hn : 2≤n+1) (i j : Fin (n+1)) (hij : i≠j)
    (c : ℕ) (hc : c≤n+1-2) (P : ℕ→Prop) [DecidablePred P] :
    uniformTreeProb (n+1) (fun T => T.val.degree i-1=c ∧ P (T.val.degree j-1)) /
      uniformTreeProb (n+1) (fun T => T.val.degree i-1=c) =
    wordHitEvent (n+1-2-c) (⟨j,Ne.symm hij⟩ : AwayFromRoot i) P := by
  let m := n+1-2
  let e := pruferBijection (n+1) hn
  let E₁ : {T : LabelledTree (Fin (n+1)) // T.val.degree i-1=c ∧ P (T.val.degree j-1)} ≃
      {f : Fin m→Fin (n+1) // hits f i=c ∧ P (hits f j)} :=
    Equiv.subtypeEquiv e (fun T => by
      change _ ↔ hits (e T) i=c ∧ P (hits (e T) j)
      rw [show hits (e T) i=T.val.degree i-1 from pruferBijection_occurrences (n+1) hn T i,
        show hits (e T) j=T.val.degree j-1 from pruferBijection_occurrences (n+1) hn T j])
  let E₂ : {T : LabelledTree (Fin (n+1)) // T.val.degree i-1=c} ≃ OccurrenceFunctions m n c i :=
    Equiv.subtypeEquiv e (fun T => by
      change _ ↔ hits (e T) i=c
      rw [show hits (e T) i=T.val.degree i-1 from pruferBijection_occurrences (n+1) hn T i])
  unfold uniformTreeProb
  rw [Nat.card_congr E₁,Nat.card_congr E₂]
  have hN : (labelledTreeCount (n+1):ℚ)≠0 := by
    rw [cayley_unrooted (n+1) hn]
    positivity
  have hdiv : ∀ x y : ℚ, x/(labelledTreeCount (n+1):ℚ)/(y/(labelledTreeCount (n+1):ℚ))=x/y := by
    intro x y
    by_cases hy : y=0
    · simp [hy]
    · field_simp
  rw [hdiv]
  exact occurrenceConditional_law m n c i j hij hc P

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem treeDegreeCount_conditional_exact (n : ℕ) (hn : 2≤n+1) (i j : Fin (n+1)) (hij : i≠j)
    (c k : ℕ) (hc : c≤n+1-2) :
    uniformTreeProb (n+1) (fun T => T.val.degree i-1=c ∧ T.val.degree j-1=k) /
      uniformTreeProb (n+1) (fun T => T.val.degree i-1=c) =
      (((n+1-2-c).choose k:ℚ)*((n-1:ℕ):ℚ)^(n+1-2-c-k))/(n:ℚ)^(n+1-2-c) := by
  rw [treeDegreeCount_conditional n hn i j hij c hc (fun x => x=k),
    wordHitEvent_away_exact _ n i j hij k]

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem treeThree_threshold_single (i : Fin 3) :
    uniformTreeProb 3 (fun T => 1≤T.val.degree i-1)=1/3 := by
  have he : (fun T : LabelledTree (Fin 3) => 1≤T.val.degree i-1)=
      fun T => T.val.degree i-1=1 := by
    funext T
    apply propext
    have h := hits_le (pruferBijection 3 (by omega) T) i
    change hits (pruferBijection 3 (by omega) T) i≤1 at h
    rw [show hits (pruferBijection 3 (by omega) T) i=T.val.degree i-1 from
      pruferBijection_occurrences 3 (by omega) T i] at h
    omega
  rw [he,degreeMinusOne_distribution 3 (by omega) i 1]
  norm_num

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem treeThree_threshold_joint (i j : Fin 3) (hij : i≠j) :
    uniformTreeProb 3 (fun T => 1≤T.val.degree i-1 ∧ 1≤T.val.degree j-1)=0 := by
  haveI : IsEmpty {T : LabelledTree (Fin 3) // 1≤T.val.degree i-1 ∧ 1≤T.val.degree j-1} := ⟨fun T => by
    let f : Fin 1→Fin 3 := pruferBijection 3 (by omega) T.val
    have hi : 1≤hits f i := by
      rw [show hits f i=T.val.val.degree i-1 from pruferBijection_occurrences 3 (by omega) T.val i]
      exact T.property.1
    have hj : 1≤hits f j := by
      rw [show hits f j=T.val.val.degree j-1 from pruferBijection_occurrences 3 (by omega) T.val j]
      exact T.property.2
    have he (k : Fin 3) : 1≤hits f k → f 0=k := by
      intro h
      have hnon : (univ.filter (fun r : Fin 1 => f r=k)).Nonempty :=
        card_pos.mp h
      obtain ⟨r,hr⟩ := hnon
      have hr0 : r=0 := Subsingleton.elim _ _
      subst r
      exact (mem_filter.mp hr).2
    exact hij ((he i hi).symm.trans (he j hj))⟩
  unfold uniformTreeProb
  simp

/-- Math Workspace anchor: h-3dd845017537818c -/
theorem treeThree_threshold_nonindependent (i j : Fin 3) (hij : i≠j) :
    uniformTreeProb 3 (fun T => 1≤T.val.degree i-1 ∧ 1≤T.val.degree j-1)=0 ∧
      uniformTreeProb 3 (fun T => 1≤T.val.degree i-1)*
        uniformTreeProb 3 (fun T => 1≤T.val.degree j-1)=1/9 := by
  rw [treeThree_threshold_joint i j hij,treeThree_threshold_single,treeThree_threshold_single]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
