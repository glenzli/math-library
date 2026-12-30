import MathLibrary.AnalyticCombinatorics.BoundedDyckFirstReturn

namespace MathLibrary.AnalyticCombinatorics
open Finset DyckStep
open scoped BigOperators

/-- Actual area: sum of the heights preceding every step of the Mathlib Dyck word. Math Workspace anchor: h-15390e3e7aef4764 -/
def dyckPathArea (p : DyckWord) : ℕ :=
  ∑ i∈range p.toList.length,boundedDyckHeight p i

/-- Area normalization from (28.1). Its divisibility will be proved, not assumed. Math Workspace anchor: h-15390e3e7aef4764 -/
def dyckPathReducedArea (p : DyckWord) : ℕ := (dyckPathArea p-p.semilength)/2

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathArea_zero : dyckPathArea 0=0 := by
  change (∑ i∈range 0,boundedDyckHeight 0 i)=0
  simp

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathHeight_add_left (p q : DyckWord) (i : ℕ) (hi : i≤p.toList.length) :
    boundedDyckHeight (p+q) i=boundedDyckHeight p i := by
  unfold boundedDyckHeight
  change (List.take i (p.toList++q.toList)).count U-
    (List.take i (p.toList++q.toList)).count D=_
  rw [List.take_append_of_le_length hi]

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathHeight_add_right (p q : DyckWord) (i : ℕ) :
    boundedDyckHeight (p+q) (p.toList.length+i)=boundedDyckHeight q i := by
  unfold boundedDyckHeight
  change (List.take (p.toList.length+i) (p.toList++q.toList)).count U-
    (List.take (p.toList.length+i) (p.toList++q.toList)).count D=_
  rw [List.take_append,List.take_of_length_le (by omega : p.toList.length≤p.toList.length+i),
    Nat.add_sub_cancel_left,List.count_append,List.count_append,p.count_U_eq_count_D]
  omega

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathHeight_nest (p : DyckWord) (i : ℕ) (hi : i≤p.toList.length) :
    boundedDyckHeight p.nest (i+1)=boundedDyckHeight p i+1 := by
  unfold boundedDyckHeight
  rw [boundedDyckNest_take p i hi]
  simp only [List.count_cons_self,List.count_cons_of_ne (by decide:U≠D)]
  have hp:=p.count_D_le_count_U i
  omega

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathArea_add (p q : DyckWord) :
    dyckPathArea (p+q)=dyckPathArea p+dyckPathArea q := by
  have hlen : (p+q).toList.length=p.toList.length+q.toList.length:=List.length_append
  unfold dyckPathArea
  rw [hlen,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    exact dyckPathHeight_add_left p q i (Finset.mem_range.mp hi).le
  · apply Finset.sum_congr rfl
    intro i _
    exact dyckPathHeight_add_right p q i

/-- Nesting elevates exactly the whole internal word by one plus its terminal down-step. Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathArea_nest (p : DyckWord) :
    dyckPathArea p.nest=dyckPathArea p+2*p.semilength+1 := by
  have hlen : p.nest.toList.length=(p.toList.length+1)+1:=by
    change (U::(p.toList++[D])).length=_
    simp
  have hz : boundedDyckHeight p.nest 0=0:=rfl
  have hend : boundedDyckHeight p.nest (p.toList.length+1)=1:=by
    rw [dyckPathHeight_nest p _ le_rfl]
    unfold boundedDyckHeight
    rw [List.take_of_length_le le_rfl,p.count_U_eq_count_D,Nat.sub_self,zero_add]
  unfold dyckPathArea
  rw [hlen,Finset.sum_range_succ',hz,add_zero,Finset.sum_range_succ,hend]
  have he : (∑ i∈range p.toList.length,boundedDyckHeight p.nest (i+1)) =
      ∑ i∈range p.toList.length,(boundedDyckHeight p i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact dyckPathHeight_nest p i (Finset.mem_range.mp hi).le
  rw [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    ←p.two_mul_semilength_eq_length]
  simp

/-- The actual height sum is nonnegative, and exceeds the semilength by an even natural. Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathArea_parity (p : DyckWord) : ∃ b:ℕ,dyckPathArea p=p.semilength+2*b := by
  have H : ∀ n:ℕ,∀ p:DyckWord,p.semilength=n→∃ b:ℕ,dyckPathArea p=p.semilength+2*b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro p hp
      by_cases h:p=0
      · subst p
        exact ⟨0,by rw [dyckPathArea_zero,DyckWord.semilength_zero]⟩
      · have hl:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h
        obtain ⟨a,ha⟩:=ih p.insidePart.semilength (by omega) p.insidePart rfl
        obtain ⟨b,hb⟩:=ih p.outsidePart.semilength (by omega) p.outsidePart rfl
        refine ⟨a+b+p.insidePart.semilength,?_⟩
        conv_lhs => rw [←DyckWord.nest_insidePart_add_outsidePart h,dyckPathArea_add,dyckPathArea_nest,ha,hb]
        omega
  exact H _ p rfl

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathArea_exactNormalization (p : DyckWord) :
    dyckPathArea p=p.semilength+2*dyckPathReducedArea p := by
  obtain ⟨b,hb⟩:=dyckPathArea_parity p
  unfold dyckPathReducedArea
  omega

/-- Reduced area under the first-return decomposition, for arbitrary actual words. Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckPathReducedArea_firstReturn (p q : DyckWord) :
    dyckPathReducedArea (p.nest+q)=dyckPathReducedArea p+dyckPathReducedArea q+p.semilength := by
  have hp:=dyckPathArea_exactNormalization p
  have hq:=dyckPathArea_exactNormalization q
  have hw:=dyckPathArea_exactNormalization (p.nest+q)
  rw [dyckPathArea_add,dyckPathArea_nest,DyckWord.semilength_add,DyckWord.semilength_nest] at hw
  omega

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
def dyckAreaUD : DyckWord := (0:DyckWord).nest

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
def dyckAreaUDUD : DyckWord := dyckAreaUD+dyckAreaUD

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
def dyckAreaUUDUDD : DyckWord := dyckAreaUDUD.nest

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckAreaUUDUDD_word : dyckAreaUUDUDD.toList=[U,U,D,U,D,D] := by decide

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckAreaUUDUDD_heights :
    (List.range dyckAreaUUDUDD.toList.length).map (boundedDyckHeight dyckAreaUUDUDD)=[0,1,2,1,2,1] := by decide

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckAreaUUDUDD_direct : dyckAreaUUDUDD.semilength=3 ∧
    dyckPathArea dyckAreaUUDUDD=7 ∧ dyckPathReducedArea dyckAreaUUDUDD=2 := by decide

/-- Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckAreaUUDUDD_decomposition : dyckAreaUUDUDD.firstReturn+1=6 ∧
    dyckAreaUUDUDD.insidePart=dyckAreaUDUD ∧ dyckAreaUUDUDD.outsidePart=0 := by
  refine ⟨?_,?_,?_⟩
  · rw [dyckAreaUUDUDD,DyckWord.firstReturn_nest]
    decide
  · exact DyckWord.insidePart_nest
  · exact DyckWord.outsidePart_nest

/-- Independent recalculation through the general first-return identity. Math Workspace anchor: h-15390e3e7aef4764 -/
theorem dyckAreaUUDUDD_firstReturn : dyckPathReducedArea dyckAreaUUDUDD=2 := by
  have hi : dyckPathReducedArea dyckAreaUDUD=0:=by decide
  have ho : dyckPathReducedArea 0=0:=by decide
  have hk : dyckAreaUDUD.semilength=2:=by decide
  rw [dyckAreaUUDUDD,←add_zero dyckAreaUDUD.nest,dyckPathReducedArea_firstReturn,hi,ho,hk]

end MathLibrary.AnalyticCombinatorics
