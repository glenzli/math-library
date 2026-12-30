import MathLibrary.AnalyticCombinatorics.BoundedDyckFourHeightExercise
import Mathlib.Algebra.BigOperators.Finprod

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv DyckStep Function
open scoped Classical
noncomputable section

/-- Enumerate actual step words, each exactly once by its final step. Math Workspace anchor: h-55cc80c9a038220b -/
def wallStepWords : ℕ → Finset (List DyckStep)
  | 0 => {[]}
  | m+1 => (wallStepWords m).image (fun l=>l++[U]) ∪
      (wallStepWords m).image (fun l=>l++[D])

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStepWords_mem (m : ℕ) (l : List DyckStep) :
    l∈wallStepWords m ↔ l.length=m := by
  induction m generalizing l with
  | zero => simp [wallStepWords]
  | succ m ih =>
    constructor
    · intro h
      simp only [wallStepWords,Finset.mem_union,Finset.mem_image] at h
      rcases h with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩ <;>
        rw [List.length_append,List.length_singleton,(ih _).1 hw]
    · intro h
      have hn : l≠[]:=by intro he; rw [he] at h; simp at h
      have hl : l.dropLast.length=m:=by rw [List.length_dropLast,h]; omega
      have he:=List.dropLast_append_getLast hn
      have hm: l.dropLast∈wallStepWords m:=(ih _).2 hl
      rw [wallStepWords]
      rcases DyckStep.dichotomy (l.getLast hn) with hU|hD
      · apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        exact ⟨l.dropLast,hm,by simpa only [hU] using he⟩
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        exact ⟨l.dropLast,hm,by simpa only [hD] using he⟩

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStepWords_snoc_injective (a : DyckStep) :
    Function.Injective (fun l : List DyckStep=>l++[a]) :=
  fun _ _ h=>(List.append_left_inj [a]).1 h

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStepWords_snoc_disjoint (s t : Finset (List DyckStep)) :
    Disjoint (s.image (fun l=>l++[U])) (t.image (fun l=>l++[D])) := by
  rw [Finset.disjoint_left]
  intro l hs ht
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hs
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp ht
  have he := congrArg List.reverse (ha.trans hb.symm)
  simp at he

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStepWords_card_filter_succ (m : ℕ) (P : List DyckStep → Prop) [DecidablePred P] :
    ((wallStepWords (m+1)).filter P).card =
      ((wallStepWords m).filter (fun l=>P (l++[U]))).card +
      ((wallStepWords m).filter (fun l=>P (l++[D]))).card := by
  rw [wallStepWords,Finset.filter_union,Finset.filter_image,Finset.filter_image,
    Finset.card_union_of_disjoint (wallStepWords_snoc_disjoint _ _),
    Finset.card_image_of_injective _ (wallStepWords_snoc_injective U),
    Finset.card_image_of_injective _ (wallStepWords_snoc_injective D)]

/-- Genuine signed displacement of an actual finite step word. Math Workspace anchor: h-55cc80c9a038220b -/
def wallStepDisp (l : List DyckStep) : ℤ := (l.count U:ℤ)-(l.count D:ℤ)

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStep_count_sum (l : List DyckStep) : l.count U+l.count D=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg (·+1) ih

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStepDisp_eq (l : List DyckStep) :
    wallStepDisp l=2*(l.count U:ℤ)-(l.length:ℤ) := by
  have h:=wallStep_count_sum l
  unfold wallStepDisp
  omega

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallStepDisp_snoc (l : List DyckStep) (a : DyckStep) :
    wallStepDisp (l++[a])=wallStepDisp l+(if a=U then 1 else -1) := by
  cases a <;> simp [wallStepDisp,List.count_append] <;> ring

/-- Math Workspace anchor: h-55cc80c9a038220b -/
def wallFreeCount (m : ℕ) (q : ℤ) : ℤ :=
    (((wallStepWords m).filter (fun l=>wallStepDisp l=q)).card:ℤ)

/-- Math Workspace anchor: h-55cc80c9a038220b -/
def wallUpCount (m : ℕ) (j : ℤ) : ℤ :=
    (((wallStepWords m).filter (fun l=>(l.count U:ℤ)=j)).card:ℤ)

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallFreeCount_succ (m : ℕ) (q : ℤ) :
    wallFreeCount (m+1) q=wallFreeCount m (q-1)+wallFreeCount m (q+1) := by
  unfold wallFreeCount
  rw [wallStepWords_card_filter_succ m (fun l=>wallStepDisp l=q),Nat.cast_add]
  have hU : (wallStepWords m).filter (fun l=>wallStepDisp (l++[U])=q)=
      (wallStepWords m).filter (fun l=>wallStepDisp l=q-1):=by
    ext l
    have hd : wallStepDisp (l++[U])=wallStepDisp l+1:=by simpa using wallStepDisp_snoc l U
    rw [Finset.mem_filter,Finset.mem_filter,hd]
    constructor
    · rintro ⟨hl,he⟩; exact ⟨hl,by omega⟩
    · rintro ⟨hl,he⟩; exact ⟨hl,by omega⟩
  have hD : (wallStepWords m).filter (fun l=>wallStepDisp (l++[D])=q)=
      (wallStepWords m).filter (fun l=>wallStepDisp l=q+1):=by
    ext l
    have hd : wallStepDisp (l++[D])=wallStepDisp l-1:=by simpa [sub_eq_add_neg] using wallStepDisp_snoc l D
    rw [Finset.mem_filter,Finset.mem_filter,hd]
    constructor
    · rintro ⟨hl,he⟩; exact ⟨hl,by omega⟩
    · rintro ⟨hl,he⟩; exact ⟨hl,by omega⟩
  rw [hU,hD]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallFreeCount_zero (q : ℤ) :
    wallFreeCount 0 q=if q=0 then 1 else 0 := by
  by_cases h:q=0
  · subst q; simp [wallFreeCount,wallStepWords,wallStepDisp,Finset.filter_singleton]
  · simp [wallFreeCount,wallStepWords,wallStepDisp,h,Ne.symm h]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallFreeCount_symm (m : ℕ) (q : ℤ) :
    wallFreeCount m (-q)=wallFreeCount m q := by
  induction m generalizing q with
  | zero => simp [wallFreeCount_zero]
  | succ m ih =>
    rw [wallFreeCount_succ,wallFreeCount_succ,
      show -q-1= -(q+1) by ring,show -q+1= -(q-1) by ring,ih,ih,add_comm]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallFreeCount_vanish (m : ℕ) (q : ℤ)
    (hq : q < -(m:ℤ) ∨ (m:ℤ)<q) : wallFreeCount m q=0 := by
  have hE : (wallStepWords m).filter (fun l=>wallStepDisp l=q)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hm,he⟩:=Finset.mem_filter.mp hl
    have hL:=(wallStepWords_mem _ _).1 hm
    have hsum:=wallStep_count_sum l
    have hdisp:=wallStepDisp_eq l
    omega
  simp [wallFreeCount,hE]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallUpCount_succ (m : ℕ) (j : ℤ) :
    wallUpCount (m+1) j=wallUpCount m (j-1)+wallUpCount m j := by
  unfold wallUpCount
  rw [wallStepWords_card_filter_succ m (fun l=>(l.count U:ℤ)=j),Nat.cast_add]
  have hU : (wallStepWords m).filter (fun l=>((l++[U]).count U:ℤ)=j)=
      (wallStepWords m).filter (fun l=>(l.count U:ℤ)=j-1):=by
    ext l
    have hd : ((l++[U]).count U:ℤ)=(l.count U:ℤ)+1:=by simp [List.count_append]
    rw [Finset.mem_filter,Finset.mem_filter,hd]
    constructor
    · rintro ⟨hl,he⟩; exact ⟨hl,by omega⟩
    · rintro ⟨hl,he⟩; exact ⟨hl,by omega⟩
  have hD : (wallStepWords m).filter (fun l=>((l++[D]).count U:ℤ)=j)=
      (wallStepWords m).filter (fun l=>(l.count U:ℤ)=j):=by
    ext l
    simp [List.count_append]
  rw [hU,hD]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallIntChoose_pascal (m : ℕ) (j : ℤ) :
    boundedDyckIntChoose (m+1) j=
      boundedDyckIntChoose m (j-1)+boundedDyckIntChoose m j := by
  unfold boundedDyckIntChoose
  by_cases hj : j<0
  · have hh : j-1<0:=by omega
    simp only [if_pos hj,if_pos hh,zero_add]
  · by_cases hz:j=0
    · subst j; norm_num
    · have hpos : ¬ j-1<0:=by omega
      simp only [if_neg hj,if_neg hpos]
      have he : j.toNat=(j-1).toNat+1:=by omega
      rw [he,Nat.choose_succ_succ,Nat.cast_add]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallUpCount_choose (m : ℕ) (j : ℤ) :
    wallUpCount m j=boundedDyckIntChoose m j := by
  induction m generalizing j with
  | zero =>
    by_cases hn:j<0
    · simp [wallUpCount,wallStepWords,boundedDyckIntChoose,hn,show 0≠j by omega]
    · by_cases hj:j=0
      · subst j; simp [wallUpCount,wallStepWords,boundedDyckIntChoose,Finset.filter_singleton]
      · have ht : 0<j.toNat:=by omega
        simp [wallUpCount,wallStepWords,boundedDyckIntChoose,hn,Ne.symm hj,Nat.choose_eq_zero_of_lt ht]
  | succ m ih => rw [wallUpCount_succ,ih,ih,wallIntChoose_pascal]

/-- Source free-walk binomial formula, including the impossible-parity
case. It is proved for actual finite step words. Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallFreeCount_binomial (m : ℕ) (q : ℤ) :
    wallFreeCount m q=
      if ((m:ℤ)+q)%2=0 then boundedDyckIntChoose m (((m:ℤ)+q)/2) else 0 := by
  by_cases h : ((m:ℤ)+q)%2=0
  · rw [if_pos h,←wallUpCount_choose]
    unfold wallFreeCount wallUpCount
    apply congrArg Int.ofNat
    apply congrArg Finset.card
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm,he⟩
      have hL:=(wallStepWords_mem _ _).1 hm
      have hd:=wallStepDisp_eq l
      exact ⟨hm,by omega⟩
    · rintro ⟨hm,he⟩
      have hL:=(wallStepWords_mem _ _).1 hm
      have hd:=wallStepDisp_eq l
      exact ⟨hm,by omega⟩
  · rw [if_neg h]
    have he : (wallStepWords m).filter (fun l=>wallStepDisp l=q)=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hm,hq⟩:=Finset.mem_filter.mp hl
      have hL:=(wallStepWords_mem _ _).1 hm
      have hd:=wallStepDisp_eq l
      omega
    simp [wallFreeCount,he]

/-- Actual bounded lattice path from position one, with both walls
strictly forbidden, at every prefix including the initial point. Math Workspace anchor: h-55cc80c9a038220b -/
def wallWalkInside (M : ℤ) (l : List DyckStep) : Prop :=
    ∀ i : ℕ,0<1+wallStepDisp (l.take i) ∧ 1+wallStepDisp (l.take i)<M

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallWalkInside_snoc (M : ℤ) (l : List DyckStep) (a : DyckStep) :
    wallWalkInside M (l++[a]) ↔ wallWalkInside M l ∧
      (0<1+wallStepDisp (l++[a]) ∧ 1+wallStepDisp (l++[a])<M) := by
  constructor
  · intro h
    constructor
    · intro i
      by_cases hi:i≤l.length
      · simpa only [List.take_append_of_le_length hi] using h i
      · have hh:=h l.length
        rw [List.take_append_of_le_length le_rfl,List.take_length] at hh
        rw [List.take_of_length_le (by omega)]
        exact hh
    · have hh:=h (l.length+1)
      rwa [List.take_of_length_le (by simp)] at hh
  · rintro ⟨h,he⟩ i
    by_cases hi:i≤l.length
    · rw [List.take_append_of_le_length hi]
      exact h i
    · rw [List.take_of_length_le (by simp; omega)]
      exact he

/-- Math Workspace anchor: h-55cc80c9a038220b -/
def wallBoundedCount (M : ℤ) (m : ℕ) (s : ℤ) : ℤ :=
    (((wallStepWords m).filter (fun l=>wallWalkInside M l ∧ 1+wallStepDisp l=s)).card:ℤ)

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallBoundedCount_outside (M : ℤ) (m : ℕ) (s : ℤ)
    (hs : ¬(0<s ∧ s<M)) : wallBoundedCount M m s=0 := by
  have hE : (wallStepWords m).filter (fun l=>wallWalkInside M l ∧ 1+wallStepDisp l=s)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨_,hi,he⟩:=Finset.mem_filter.mp hl
    have hh:=hi l.length
    rw [List.take_length,he] at hh
    exact hs hh
  simp [wallBoundedCount,hE]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallBoundedCount_succ (M : ℤ) (m : ℕ) (s : ℤ) (hs : 0<s ∧ s<M) :
    wallBoundedCount M (m+1) s=wallBoundedCount M m (s-1)+wallBoundedCount M m (s+1) := by
  unfold wallBoundedCount
  rw [wallStepWords_card_filter_succ m (fun l=>wallWalkInside M l ∧ 1+wallStepDisp l=s),Nat.cast_add]
  have hU : (wallStepWords m).filter (fun l=>wallWalkInside M (l++[U]) ∧ 1+wallStepDisp (l++[U])=s)=
      (wallStepWords m).filter (fun l=>wallWalkInside M l ∧ 1+wallStepDisp l=s-1):=by
    ext l
    have hd : wallStepDisp (l++[U])=wallStepDisp l+1:=by simpa using wallStepDisp_snoc l U
    rw [Finset.mem_filter,Finset.mem_filter,wallWalkInside_snoc,hd]
    constructor
    · rintro ⟨hl,⟨hi,_⟩,he⟩
      exact ⟨hl,hi,by omega⟩
    · rintro ⟨hl,hi,he⟩
      exact ⟨hl,⟨hi,by omega,by omega⟩,by omega⟩
  have hD : (wallStepWords m).filter (fun l=>wallWalkInside M (l++[D]) ∧ 1+wallStepDisp (l++[D])=s)=
      (wallStepWords m).filter (fun l=>wallWalkInside M l ∧ 1+wallStepDisp l=s+1):=by
    ext l
    have hd : wallStepDisp (l++[D])=wallStepDisp l-1:=by simpa [sub_eq_add_neg] using wallStepDisp_snoc l D
    rw [Finset.mem_filter,Finset.mem_filter,wallWalkInside_snoc,hd]
    constructor
    · rintro ⟨hl,⟨hi,_⟩,he⟩
      exact ⟨hl,hi,by omega⟩
    · rintro ⟨hl,hi,he⟩
      exact ⟨hl,⟨hi,by omega,by omega⟩,by omega⟩
  rw [hU,hD]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallBoundedCount_zero (M s : ℤ) (hM : 2≤M) :
    wallBoundedCount M 0 s=if s=1 then 1 else 0 := by
  have hi : wallWalkInside M []:=by
    intro i
    simp [wallStepDisp]
    omega
  by_cases h:s=1
  · subst s; simp [wallBoundedCount,wallStepWords,wallStepDisp,Finset.filter_singleton,hi]
  · simp [wallBoundedCount,wallStepWords,wallStepDisp,hi,h,Ne.symm h]

/-- Each periodically translated free-walk term is genuinely finitely
supported. The explicit interval is deliberately larger than needed. Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallTranslatedFinite (M : ℤ) (hM : 2≤M) (m : ℕ) (x : ℤ) :
    HasFiniteSupport (fun k : ℤ=>wallFreeCount m (x+2*k*M)) := by
  let B : ℤ := (m:ℤ)+|x|+1
  apply (Finset.Icc (-B) B).finite_toSet.subset
  intro k hk
  have hn : wallFreeCount m (x+2*k*M)≠0:=hk
  have hq : -(m:ℤ)≤x+2*k*M ∧ x+2*k*M≤(m:ℤ):=by
    constructor
    · by_contra! h; exact hn (wallFreeCount_vanish _ _ (.inl h))
    · by_contra! h; exact hn (wallFreeCount_vanish _ _ (.inr h))
  have ha:=le_abs_self x
  have hb:=neg_abs_le x
  have hab:=abs_nonneg x
  have hm : 0≤(2*M-1):=by omega
  rw [Finset.mem_coe,Finset.mem_Icc]
  by_cases hk0:0≤k
  · have hm0:=mul_nonneg hk0 hm
    dsimp [B]
    constructor <;> nlinarith
  · have hk1:0≤ -k:=by omega
    have hm0:=mul_nonneg hk1 hm
    dsimp [B]
    constructor <;> nlinarith

/-- Periodization of the true free-walk count by the wall spacing. Math Workspace anchor: h-55cc80c9a038220b -/
def wallPeriodicCount (M : ℤ) (m : ℕ) (x : ℤ) : ℤ :=
    ∑ᶠ k : ℤ,wallFreeCount m (x+2*k*M)

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallPeriodicCount_succ (M : ℤ) (hM : 2≤M) (m : ℕ) (x : ℤ) :
    wallPeriodicCount M (m+1) x=wallPeriodicCount M m (x-1)+wallPeriodicCount M m (x+1) := by
  unfold wallPeriodicCount
  calc
    _ = ∑ᶠ k : ℤ,(wallFreeCount m ((x-1)+2*k*M)+wallFreeCount m ((x+1)+2*k*M)) := by
      apply finsum_congr
      intro k
      rw [wallFreeCount_succ]
      congr 1 <;> congr 1 <;> ring
    _ = _ := finsum_add_distrib (wallTranslatedFinite M hM m (x-1)) (wallTranslatedFinite M hM m (x+1))

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallPeriodicCount_symm (M : ℤ) (m : ℕ) (x : ℤ) :
    wallPeriodicCount M m (-x)=wallPeriodicCount M m x := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k=> -k
      invFun := fun k=> -k
      left_inv := by intro k; ring
      right_inv := by intro k; ring }
  unfold wallPeriodicCount
  calc
    _ = ∑ᶠ k : ℤ,wallFreeCount m (x+2*(e k)*M) := by
      apply finsum_congr
      intro k
      rw [show -x+2*k*M= -(x+2*(e k)*M) by change -x+2*k*M= -(x+2*(-k)*M); ring,
        wallFreeCount_symm]
    _ = _ := finsum_comp_equiv e (f:=fun k : ℤ=>wallFreeCount m (x+2*k*M))

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallPeriodicCount_period (M : ℤ) (m : ℕ) (x : ℤ) :
    wallPeriodicCount M m (x+2*M)=wallPeriodicCount M m x := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k=>k+1
      invFun := fun k=>k-1
      left_inv := by intro k; ring
      right_inv := by intro k; ring }
  unfold wallPeriodicCount
  calc
    _ = ∑ᶠ k : ℤ,wallFreeCount m (x+2*(e k)*M) := by
      apply finsum_congr
      intro k
      congr 1
      change x+2*M+2*k*M=x+2*(k+1)*M
      ring
    _ = _ := finsum_comp_equiv e (f:=fun k : ℤ=>wallFreeCount m (x+2*k*M))

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallPeriodicCount_zero_local (M x : ℤ) (hM : 2≤M)
    (hx : 0≤x ∧ x<2*M) :
    wallPeriodicCount M 0 x=if x=0 then 1 else 0 := by
  unfold wallPeriodicCount
  rw [finsum_eq_sum_of_support_subset (s:={0}) _ (by
    intro k hk
    simp only [Finset.mem_coe,Finset.mem_singleton]
    by_contra hc
    have hn : wallFreeCount 0 (x+2*k*M)≠0:=hk
    rw [wallFreeCount_zero] at hn
    have he : x+2*k*M=0:=by by_contra h; simp [h] at hn
    by_cases hh:k<0
    · have hk1 : k≤ -1:=by omega
      have hm:=mul_le_mul_of_nonneg_right hk1 (show 0≤2*M by omega)
      nlinarith
    · have hk1 : 1≤k:=by omega
      have hm:=mul_le_mul_of_nonneg_right hk1 (show 0≤2*M by omega)
      nlinarith)]
  simp only [Finset.sum_singleton,zero_mul,mul_zero,add_zero,wallFreeCount_zero]

/-- Source image expression Q_m(s), as the difference of translated
free path counts, rather than a recursive surrogate. Math Workspace anchor: h-55cc80c9a038220b -/
def wallImageCount (M : ℤ) (m : ℕ) (s : ℤ) : ℤ :=
    wallPeriodicCount M m (s-1)-wallPeriodicCount M m (s+1)

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallImageCount_succ (M : ℤ) (hM : 2≤M) (m : ℕ) (s : ℤ) :
    wallImageCount M (m+1) s=wallImageCount M m (s-1)+wallImageCount M m (s+1) := by
  unfold wallImageCount
  rw [wallPeriodicCount_succ M hM,wallPeriodicCount_succ M hM]
  rw [show s+1-1=s by ring,show s-1+1=s by ring]; ring

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallImageCount_wall_zero (M : ℤ) (m : ℕ) : wallImageCount M m 0=0 := by
  unfold wallImageCount
  rw [zero_sub,zero_add,wallPeriodicCount_symm,sub_self]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallImageCount_wall_M (M : ℤ) (m : ℕ) : wallImageCount M m M=0 := by
  unfold wallImageCount
  have h:=wallPeriodicCount_period M m (-(M-1))
  rw [show -(M-1)+2*M=M+1 by ring,wallPeriodicCount_symm] at h
  rw [h,sub_self]

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallImageCount_zero_inside (M s : ℤ) (hM : 2≤M) (hs : 0<s ∧ s<M) :
    wallImageCount M 0 s=if s=1 then 1 else 0 := by
  unfold wallImageCount
  have hne : s+1≠0:=by omega
  rw [wallPeriodicCount_zero_local M (s-1) hM (by omega),
    wallPeriodicCount_zero_local M (s+1) hM (by omega),if_neg hne,sub_zero]
  have hh : s-1=0 ↔ s=1:=by omega
  simp only [hh]

/-- Equality by induction of the actual bounded-path recurrence and
the genuinely finite two-wall image sum, for all times and states. Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallImageCount_eq_bounded (M : ℤ) (hM : 2≤M) (m : ℕ) (s : ℤ)
    (hs : 0≤s ∧ s≤M) : wallImageCount M m s=wallBoundedCount M m s := by
  induction m generalizing s with
  | zero =>
    by_cases h0:s=0
    · subst s; rw [wallImageCount_wall_zero,wallBoundedCount_outside _ _ _ (by omega)]
    · by_cases h1:s=M
      · subst s; rw [wallImageCount_wall_M,wallBoundedCount_outside _ _ _ (by omega)]
      · rw [wallImageCount_zero_inside M s hM (by omega),wallBoundedCount_zero M s hM]
  | succ m ih =>
    by_cases h0:s=0
    · subst s; rw [wallImageCount_wall_zero,wallBoundedCount_outside _ _ _ (by omega)]
    · by_cases h1:s=M
      · subst s; rw [wallImageCount_wall_M,wallBoundedCount_outside _ _ _ (by omega)]
      · rw [wallImageCount_succ M hM,wallBoundedCount_succ M _ _ (by omega),
          ih (s-1) (by omega),ih (s+1) (by omega)]

/-- The exact image formula as the finite sum of the differences
given in the source. Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallImageCount_finsum (M : ℤ) (hM : 2≤M) (m : ℕ) (s : ℤ) :
    wallImageCount M m s=
      ∑ᶠ k : ℤ,(wallFreeCount m (s-1+2*k*M)-wallFreeCount m (s+1+2*k*M)) := by
  unfold wallImageCount wallPeriodicCount
  exact (finsum_sub_distrib (wallTranslatedFinite M hM m (s-1))
    (wallTranslatedFinite M hM m (s+1))).symm

/-- Actual correspondence between bounded step words ending at
position one and the earlier true Mathlib bounded Dyck word counts. Math Workspace anchor: h-55cc80c9a038220b -/
def wallDyckWordsEquiv (n h : ℕ) :
    BoundedDyckWord n h ≃
      {l : List DyckStep // l∈(wallStepWords (2*n)).filter
        (fun l=>wallWalkInside ((h:ℤ)+2) l ∧ 1+wallStepDisp l=1)} where
  toFun p:=by
    refine ⟨p.val.toList,Finset.mem_filter.mpr ⟨?_,?_,?_⟩⟩
    · apply (wallStepWords_mem _ _).2
      rw [←p.val.two_mul_semilength_eq_length,p.prop.1]
    · intro i
      have hh:=p.prop.2 i
      have hl:=p.val.count_D_le_count_U i
      unfold wallStepDisp
      omega
    · unfold wallStepDisp
      rw [p.val.count_U_eq_count_D]
      ring
  invFun l:=by
    have hL:=(Finset.mem_filter.mp l.prop).1
    have hi:=(Finset.mem_filter.mp l.prop).2.1
    have he:=(Finset.mem_filter.mp l.prop).2.2
    have hl:=(wallStepWords_mem _ _).1 hL
    have hd:=wallStepDisp_eq l.val
    have hb : l.val.count U=l.val.count D:=by unfold wallStepDisp at he; omega
    have hp : ∀ i,(l.val.take i).count D≤(l.val.take i).count U:=by
      intro i; have hh:=(hi i).1; unfold wallStepDisp at hh; omega
    let p:DyckWord:=⟨l.val,hb,hp⟩
    refine ⟨p,?_,?_⟩
    · change l.val.count U=n
      omega
    · intro i
      have hh:=(hi i).2
      unfold wallStepDisp at hh
      change (l.val.take i).count U≤(l.val.take i).count D+h
      omega
  left_inv p:=by
    apply Subtype.ext
    apply DyckWord.ext
    rfl
  right_inv l:=by apply Subtype.ext; rfl

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallBoundedCount_eq_Dyck (n h : ℕ) :
    wallBoundedCount ((h:ℤ)+2) (2*n) 1=(boundedDyckCount n h:ℤ) := by
  unfold wallBoundedCount boundedDyckCount
  have he:=Fintype.card_congr (wallDyckWordsEquiv n h)
  rw [Fintype.card_coe] at he
  exact_mod_cast he.symm

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem wallFreeCount_even (n : ℕ) (r : ℤ) :
    wallFreeCount (2*n) (2*r)=boundedDyckIntChoose (2*n) ((n:ℤ)+r) := by
  rw [wallFreeCount_binomial,if_pos (by push_cast; omega)]
  congr 1
  push_cast
  omega

/-- Original dual-wall binomial formula, for actual Dyck counts,
all n,h including zero, with true finite support of the image terms. Math Workspace anchor: h-55cc80c9a038220b -/
theorem boundedDyckTwoWall_formula (n h : ℕ) :
    (boundedDyckCount n h:ℤ)=
      ∑ᶠ k : ℤ,(boundedDyckIntChoose (2*n) ((n:ℤ)+k*((h:ℤ)+2))-
        boundedDyckIntChoose (2*n) ((n:ℤ)+1+k*((h:ℤ)+2))) := by
  rw [←wallBoundedCount_eq_Dyck,←wallImageCount_eq_bounded _ (by omega) _ _ (by omega),
    wallImageCount_finsum _ (by omega)]
  apply finsum_congr
  intro k
  rw [show (1:ℤ)-1+2*k*((h:ℤ)+2)=2*(k*((h:ℤ)+2)) by ring,
    show (1:ℤ)+1+2*k*((h:ℤ)+2)=2*(1+k*((h:ℤ)+2)) by ring,
    wallFreeCount_even,wallFreeCount_even]
  congr 1
  congr 1
  ring

/-- Math Workspace anchor: h-55cc80c9a038220b -/
theorem boundedDyckTwoWall_finite_support (n h : ℕ) :
    HasFiniteSupport (fun k : ℤ=>boundedDyckIntChoose (2*n) ((n:ℤ)+k*((h:ℤ)+2))-
        boundedDyckIntChoose (2*n) ((n:ℤ)+1+k*((h:ℤ)+2))) := by
  let M:ℤ:=(h:ℤ)+2
  have hM : 2≤M:=by unfold M; omega
  have h1:=wallTranslatedFinite M hM (2*n) 0
  have h2:=wallTranslatedFinite M hM (2*n) 2
  have hf : (fun k : ℤ=>boundedDyckIntChoose (2*n) ((n:ℤ)+k*M)-
       boundedDyckIntChoose (2*n) ((n:ℤ)+1+k*M))=
      (fun k : ℤ=>wallFreeCount (2*n) (0+2*k*M)-wallFreeCount (2*n) (2+2*k*M)):=by
    funext k
    rw [show (0:ℤ)+2*k*M=2*(k*M) by ring,show (2:ℤ)+2*k*M=2*(1+k*M) by ring,
      wallFreeCount_even,wallFreeCount_even]
    congr 1
    congr 1
    ring
  change HasFiniteSupport (fun k : ℤ=>boundedDyckIntChoose (2*n) ((n:ℤ)+k*M)-
       boundedDyckIntChoose (2*n) ((n:ℤ)+1+k*M))
  rw [hf]
  exact h1.sub h2

end
end MathLibrary.AnalyticCombinatorics
