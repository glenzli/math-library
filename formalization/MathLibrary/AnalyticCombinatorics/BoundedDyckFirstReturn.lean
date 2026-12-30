import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Logic.Equiv.Sum

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv PowerSeries DyckStep
open scoped Classical
noncomputable section

/-- Height of the actual Dyck step word after i steps. Mathlib's word
ensures every such height is nonnegative and the final height zero. Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckHeight (p : DyckWord) (i : ℕ) : ℕ :=
  (p.toList.take i).count U-(p.toList.take i).count D

/-- The genuine upper cap on every visited height, not a recursive
surrogate count. Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckCap (p : DyckWord) (h : ℕ) : Prop :=
  ∀ i : ℕ,(p.toList.take i).count U≤(p.toList.take i).count D+h

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCap_iff (p : DyckWord) (h : ℕ) :
    boundedDyckCap p h ↔ ∀ i,boundedDyckHeight p i≤ h := by
  simp only [boundedDyckCap,boundedDyckHeight,Nat.sub_le_iff_le_add,add_comm]

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCap_zero_word (h : ℕ) : boundedDyckCap 0 h := by
  intro i
  change (List.take i ([] : List DyckStep)).count U≤(List.take i []).count D+h
  simp

/-- Upper cap of a concatenation is precisely the cap of both words:
the first word finishes at height zero. Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCap_add (p q : DyckWord) (h : ℕ) :
    boundedDyckCap (p+q) h ↔ boundedDyckCap p h ∧ boundedDyckCap q h := by
  constructor
  · intro hpq
    constructor
    · intro i
      by_cases hi : i≤ p.toList.length
      · have hh:=hpq i
        change (List.take i (p.toList++q.toList)).count U≤(List.take i (p.toList++q.toList)).count D+h at hh
        rw [List.take_append_of_le_length hi] at hh
        exact hh
      · rw [List.take_of_length_le (by omega),p.count_U_eq_count_D]
        omega
    · intro i
      have hh:=hpq (p.toList.length+i)
      change (List.take (p.toList.length+i) (p.toList++q.toList)).count U≤
        (List.take (p.toList.length+i) (p.toList++q.toList)).count D+h at hh
      rw [List.take_append,List.take_of_length_le (by omega : p.toList.length≤ p.toList.length+i),
        Nat.add_sub_cancel_left,List.count_append,List.count_append,p.count_U_eq_count_D] at hh
      omega
  · rintro ⟨hp,hq⟩ i
    change (List.take i (p.toList++q.toList)).count U≤(List.take i (p.toList++q.toList)).count D+h
    by_cases hi : i≤ p.toList.length
    · rw [List.take_append_of_le_length hi]
      exact hp i
    · rw [List.take_append,List.take_of_length_le (by omega : p.toList.length≤ i),
        List.count_append,List.count_append,p.count_U_eq_count_D]
      have hh:=hq (i-p.toList.length)
      omega

/-- All internal prefixes of the nested word are the same prefixes
shifted by the initial up step. Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckNest_take (p : DyckWord) (i : ℕ) (hi : i≤ p.toList.length) :
    p.nest.toList.take (i+1)=U::p.toList.take i := by
  change List.take (i+1) (U::(p.toList++[D]))=_
  rw [List.take_succ_cons,List.take_append_of_le_length hi]

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCap_nest (p : DyckWord) (h : ℕ) :
    boundedDyckCap p.nest (h+1) ↔ boundedDyckCap p h := by
  constructor
  · intro hn i
    by_cases hi:i≤ p.toList.length
    · have hh:=hn (i+1)
      rw [boundedDyckNest_take p i hi] at hh
      simp only [List.count_cons_self,List.count_cons_of_ne (by decide : U≠D)] at hh
      omega
    · rw [List.take_of_length_le (by omega),p.count_U_eq_count_D]
      omega
  · intro hb i
    cases i with
    | zero => simp
    | succ j =>
      by_cases hj:j≤ p.toList.length
      · rw [boundedDyckNest_take p j hj]
        simp only [List.count_cons_self,List.count_cons_of_ne (by decide : U≠D)]
        have hh:=hb j
        omega
      · have hlen : p.nest.toList.length≤ j+1:=by
          change (U::(p.toList++[D])).length≤ j+1
          simp
          omega
        rw [List.take_of_length_le hlen,p.nest.count_U_eq_count_D]
        omega

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCap_height_zero (p : DyckWord) : boundedDyckCap p 0 ↔ p=0 := by
  constructor
  · intro hp
    by_contra h
    have hh:=hp 1
    rw [←p.cons_tail_dropLast_concat h] at hh
    simp at hh
  · rintro rfl
    exact boundedDyckCap_zero_word 0

/-- Actual nonnegative Dyck word of half length n and cap h. Math Workspace anchor: h-ac54ad52cbb60d3b -/
def BoundedDyckWord (n h : ℕ) :=
  {p : DyckWord // p.semilength=n ∧ boundedDyckCap p h}

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckWord_finite (n h : ℕ) : Finite (BoundedDyckWord n h) := by
  apply Finite.of_injective (fun p : BoundedDyckWord n h=>
    (⟨p.val,p.prop.1⟩ : {p : DyckWord//p.semilength=n}))
  intro p q he
  exact Subtype.ext (congrArg (fun z : {p : DyckWord//p.semilength=n} => z.val) he)

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
instance instFintypeBoundedDyckWord (n h : ℕ) : Fintype (BoundedDyckWord n h) := by
  letI := boundedDyckWord_finite n h
  exact Fintype.ofFinite _

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckCount (n h : ℕ) : ℕ := Fintype.card (BoundedDyckWord n h)

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyck_semilength_zero (p : DyckWord) : p.semilength=0 ↔ p=0 := by
  constructor
  · intro hp
    apply DyckWord.toList_eq_nil.mp
    apply List.length_eq_zero_iff.mp
    rw [←p.two_mul_semilength_eq_length,hp,mul_zero]
  · rintro rfl; exact DyckWord.semilength_zero

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCount_zero (h : ℕ) : boundedDyckCount 0 h=1 := by
  unfold boundedDyckCount
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨0,DyckWord.semilength_zero,boundedDyckCap_zero_word h⟩,?_⟩
  intro p
  apply Subtype.ext
  exact (boundedDyck_semilength_zero p.val).1 p.prop.1

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCount_height_zero_succ (n : ℕ) : boundedDyckCount (n+1) 0=0 := by
  unfold boundedDyckCount
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun p=>?_⟩
  have hp:=(boundedDyckCap_height_zero p.val).1 p.prop.2
  have hl:=p.prop.1
  rw [hp,DyckWord.semilength_zero] at hl
  omega

/-- Actual inside and outside Dyck words of combined half-length n;
this is the first-return split, not an independent recurrence definition. Math Workspace anchor: h-ac54ad52cbb60d3b -/
def BoundedDyckPair (n h : ℕ) :=
  {p : DyckWord×DyckWord // p.1.semilength+p.2.semilength=n ∧
      boundedDyckCap p.1 h ∧ boundedDyckCap p.2 (h+1)}

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckWord_succ_ne_zero (n h : ℕ) (p : BoundedDyckWord (n+1) h) :
    p.val≠0 := by
  intro he
  have hl:=p.prop.1
  rw [he,DyckWord.semilength_zero] at hl
  omega

/-- The genuine Mathlib first-return bijection restricted to upper caps. Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckFirstReturnEquiv (n h : ℕ) :
    BoundedDyckWord (n+1) (h+1) ≃ BoundedDyckPair n h where
  toFun p := by
    have hn:=boundedDyckWord_succ_ne_zero n (h+1) p
    have hL:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hn
    have hb := p.prop.2
    rw [←DyckWord.nest_insidePart_add_outsidePart hn,boundedDyckCap_add,boundedDyckCap_nest] at hb
    exact ⟨(p.val.insidePart,p.val.outsidePart),by change p.val.insidePart.semilength+p.val.outsidePart.semilength=n; have hp:=p.prop.1; omega,hb.1,hb.2⟩
  invFun p := ⟨p.val.1.nest+p.val.2,by
    rw [DyckWord.semilength_add,DyckWord.semilength_nest]
    have hp:=p.prop.1
    omega,(boundedDyckCap_add _ _ _).2 ⟨(boundedDyckCap_nest _ _).2 p.prop.2.1,p.prop.2.2⟩⟩
  left_inv p:=by
    apply Subtype.ext
    exact DyckWord.nest_insidePart_add_outsidePart (boundedDyckWord_succ_ne_zero n (h+1) p)
  right_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · change (p.val.1.nest+p.val.2).insidePart=p.val.1
      rw [DyckWord.insidePart_add DyckWord.nest_ne_zero,DyckWord.insidePart_nest]
    · change (p.val.1.nest+p.val.2).outsidePart=p.val.2
      rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero,DyckWord.outsidePart_nest,zero_add]

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckPairIndex (n h : ℕ) (p : BoundedDyckPair n h) : Fin (n+1) :=
  ⟨p.val.1.semilength,by have hp:=p.prop.1; omega⟩

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckPairFiberEquiv (n h : ℕ) (k : Fin (n+1)) :
    {p : BoundedDyckPair n h // boundedDyckPairIndex n h p=k} ≃
      BoundedDyckWord k.val h×BoundedDyckWord (n-k.val) (h+1) where
  toFun p := by
    have hk : p.val.val.1.semilength=k.val:=congrArg Fin.val p.prop
    have hp:=p.val.prop.1
    exact (⟨p.val.val.1,hk,p.val.prop.2.1⟩,⟨p.val.val.2,by omega,p.val.prop.2.2⟩)
  invFun p := ⟨⟨(p.1.val,p.2.val),by
    have h1:=p.1.prop.1
    have h2:=p.2.prop.1
    have hk:=k.isLt
    change p.1.val.semilength+p.2.val.semilength=n
    omega,p.1.prop.2,p.2.prop.2⟩,by apply Fin.ext; exact p.1.prop.1⟩
  left_inv p:=by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv p:=by apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckSplitEquiv (n h : ℕ) :
    BoundedDyckWord (n+1) (h+1) ≃
      (Σ k : Fin (n+1),BoundedDyckWord k.val h×BoundedDyckWord (n-k.val) (h+1)) :=
  (boundedDyckFirstReturnEquiv n h).trans
    ((Equiv.sigmaFiberEquiv (boundedDyckPairIndex n h)).symm.trans
      (Equiv.sigmaCongrRight (boundedDyckPairFiberEquiv n h)))

/-- Genuine first-return counting recurrence, including all boundary
cases and each possible inner half-length exactly once. Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckCount_succ (n h : ℕ) :
    boundedDyckCount (n+1) (h+1)=
      ∑ k∈range (n+1),boundedDyckCount k h*boundedDyckCount (n-k) (h+1) := by
  rw [boundedDyckCount,Fintype.card_congr (boundedDyckSplitEquiv n h),Fintype.card_sigma]
  simp only [Fintype.card_prod]
  change (∑ k : Fin (n+1), boundedDyckCount k.val h * boundedDyckCount (n-k.val) (h+1)) = _
  exact Fin.sum_univ_eq_sum_range (fun k=>boundedDyckCount k h*boundedDyckCount (n-k) (h+1)) _

/-- Exact ordinary generating series of actual bounded Dyck word counts. Math Workspace anchor: h-ac54ad52cbb60d3b -/
def boundedDyckOGF (h : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n=>(boundedDyckCount n h:ℚ))

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckOGF_coeff (n h : ℕ) :
    PowerSeries.coeff n (boundedDyckOGF h)=(boundedDyckCount n h:ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckOGF_const (h : ℕ) : (boundedDyckOGF h).constantCoeff=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff,boundedDyckOGF_coeff,boundedDyckCount_zero,Nat.cast_one]

/-- Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckOGF_height_zero : boundedDyckOGF 0=1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff,boundedDyckOGF_const,map_one]
  | succ n => rw [boundedDyckOGF_coeff,boundedDyckCount_height_zero_succ,Nat.cast_zero,
      PowerSeries.coeff_one,if_neg (by omega)]

/-- The original first-return functional equation in the true
formal power series ring; coefficient proof from the actual split. Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckOGF_equation (h : ℕ) :
    boundedDyckOGF (h+1)=1+PowerSeries.X*(boundedDyckOGF h*boundedDyckOGF (h+1)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,boundedDyckOGF_const,map_add,map_one,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,add_zero]
  | succ n =>
    rw [boundedDyckOGF_coeff,boundedDyckCount_succ,Nat.cast_sum,map_add,PowerSeries.coeff_one,
      if_neg (by omega),zero_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Nat.cast_mul,boundedDyckOGF_coeff]

/-- The exact source continued fraction, with the denominator unit
certified by its actual constant coefficient. Math Workspace anchor: h-ac54ad52cbb60d3b -/
theorem boundedDyckOGF_continuedFraction (h : ℕ) :
    boundedDyckOGF (h+1)=(1-PowerSeries.X*boundedDyckOGF h)⁻¹ := by
  let d:PowerSeries ℚ:=1-PowerSeries.X*boundedDyckOGF h
  have hD : d.constantCoeff=1:=by
    unfold d
    rw [map_sub,map_one,map_mul,PowerSeries.constantCoeff_X,zero_mul,sub_zero]
  have hd : d.constantCoeff≠0:=by rw [hD]; norm_num
  have hEq : d*boundedDyckOGF (h+1)=1 :=by
    have hh:=boundedDyckOGF_equation h
    unfold d
    rw [sub_mul,one_mul,mul_assoc]
    exact (sub_eq_iff_eq_add).2 hh
  change boundedDyckOGF (h+1)=d⁻¹
  calc
    _ = 1*boundedDyckOGF (h+1) := by rw [one_mul]
    _ = (d⁻¹*d)*boundedDyckOGF (h+1) := by rw [PowerSeries.inv_mul_cancel _ hd]
    _ = d⁻¹ := by rw [mul_assoc,hEq,mul_one]

end
end MathLibrary.AnalyticCombinatorics
