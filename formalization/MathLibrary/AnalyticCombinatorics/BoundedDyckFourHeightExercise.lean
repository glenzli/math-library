import MathLibrary.AnalyticCombinatorics.BoundedDyckFibonacciExercise
import Mathlib.Data.Int.Interval

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv DyckStep
open scoped Classical
noncomputable section

/-- Every actual path of semilength m has height at most m. Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckCap_semilength (p : DyckWord) :
    boundedDyckCap p p.semilength := by
  intro i
  have he := congrArg (List.count U) (List.take_append_drop i p.toList)
  rw [List.count_append] at he
  change (p.toList.take i).count U+(p.toList.drop i).count U=p.semilength at he
  omega

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckCap_mono (p : DyckWord) {a b : ℕ} (hab : a≤b)
    (ha : boundedDyckCap p a) : boundedDyckCap p b := by
  intro i
  have hh:=ha i
  omega

/-- Math Workspace anchor: h-b4e1175d84092429 -/
def boundedDyckFullCapEquiv (n : ℕ) :
    BoundedDyckWord n n ≃ {p : DyckWord // p.semilength=n} where
  toFun p:=⟨p.val,p.prop.1⟩
  invFun p:=⟨p.val,p.prop,boundedDyckCap_mono p.val p.prop.le (boundedDyckCap_semilength p.val)⟩
  left_inv p:=by apply Subtype.ext; rfl
  right_inv p:=by apply Subtype.ext; rfl

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckCount_full_cap (n : ℕ) :
    boundedDyckCount n n=catalan n := by
  unfold boundedDyckCount
  rw [Fintype.card_congr (boundedDyckFullCapEquiv n),DyckWord.card_dyckWord_semilength_eq_catalan]

/-- The actual mountain path of n consecutive ups followed by n downs. Math Workspace anchor: h-b4e1175d84092429 -/
def dyckMountain : ℕ → DyckWord
  | 0 => 0
  | n+1 => (dyckMountain n).nest

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem dyckMountain_steps (n : ℕ) :
    (dyckMountain n).toList=List.replicate n U++List.replicate n D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [U]++(dyckMountain n).toList++[D]=
      List.replicate (n+1) U++List.replicate (n+1) D
    rw [ih,List.replicate_succ (n:=n) (a:=U),List.replicate_succ' (n:=n) (a:=D)]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem dyckMountain_semilength (n : ℕ) : (dyckMountain n).semilength=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dyckMountain,DyckWord.semilength_nest,ih]

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem dyckMountain_not_cap (n : ℕ) : ¬boundedDyckCap (dyckMountain (n+1)) n := by
  induction n with
  | zero =>
    intro h
    exact DyckWord.nest_ne_zero ((boundedDyckCap_height_zero _).1 h)
  | succ n ih =>
    intro h
    exact ih ((boundedDyckCap_nest _ n).1 h)

/-- Independent combinatorial uniqueness of the forbidden highest
path, directly using actual nested first-return segments. Math Workspace anchor: h-b4e1175d84092429 -/
theorem dyckMountain_unique_of_not_cap (n : ℕ) (p : DyckWord)
    (hp : p.semilength=n+1) (hc : ¬boundedDyckCap p n) :
    p=dyckMountain (n+1) := by
  induction n generalizing p with
  | zero =>
    have hn : p≠0:=by intro he; rw [he,DyckWord.semilength_zero] at hp; omega
    have hL:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hn
    have hi : p.insidePart=0:=(boundedDyck_semilength_zero _).1 (by omega)
    have ho : p.outsidePart=0:=(boundedDyck_semilength_zero _).1 (by omega)
    have he:=DyckWord.nest_insidePart_add_outsidePart hn
    rw [hi,ho,add_zero] at he
    exact he.symm
  | succ n ih =>
    have hn : p≠0:=by intro he; rw [he,DyckWord.semilength_zero] at hp; omega
    have hL:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hn
    have he:=DyckWord.nest_insidePart_add_outsidePart hn
    have ho : p.outsidePart=0:=by
      by_contra hne
      have hpos : p.outsidePart.semilength≠0:=fun h=>hne ((boundedDyck_semilength_zero _).1 h)
      have hi : p.insidePart.nest.semilength≤n+1:=by rw [DyckWord.semilength_nest]; omega
      have hj : p.outsidePart.semilength≤n+1:=by omega
      apply hc
      rw [←he,boundedDyckCap_add]
      exact ⟨boundedDyckCap_mono _ hi (boundedDyckCap_semilength _),
        boundedDyckCap_mono _ hj (boundedDyckCap_semilength _)⟩
    have hOL : p.outsidePart.semilength=0:=by rw [ho,DyckWord.semilength_zero]
    have hI : p.insidePart.semilength=n+1:=by omega
    rw [ho,add_zero] at he
    have hIc : ¬boundedDyckCap p.insidePart n:=by
      intro h
      apply hc
      rw [←he,boundedDyckCap_nest]
      exact h
    rw [←he,ih _ hI hIc]
    rfl

/-- Actual exact-height h+1 paths, defined by the upper cap and failure
of the immediately smaller upper cap. Math Workspace anchor: h-b4e1175d84092429 -/
def BoundedDyckExactHeight (n h : ℕ) :=
    {p : BoundedDyckWord n (h+1) // ¬boundedDyckCap p.val h}

/-- Math Workspace anchor: h-b4e1175d84092429 -/
instance instFintypeBoundedDyckExactHeight (n h : ℕ) :
    Fintype (BoundedDyckExactHeight n h) := by
  unfold BoundedDyckExactHeight
  infer_instance

/-- Math Workspace anchor: h-b4e1175d84092429 -/
def boundedDyckNestedCapEquiv (n h : ℕ) :
    {p : BoundedDyckWord n (h+1) // boundedDyckCap p.val h} ≃ BoundedDyckWord n h where
  toFun p:=⟨p.val.val,p.val.prop.1,p.prop⟩
  invFun p:=⟨⟨p.val,p.prop.1,boundedDyckCap_mono _ (by omega) p.prop.2⟩,p.prop.2⟩
  left_inv p:=by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv p:=by apply Subtype.ext; rfl

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckExactHeight_card (n h : ℕ) :
    Fintype.card (BoundedDyckExactHeight n h)=
      boundedDyckCount n (h+1)-boundedDyckCount n h := by
  unfold BoundedDyckExactHeight
  rw [Fintype.card_subtype_compl]
  unfold boundedDyckCount
  rw [Fintype.card_congr (boundedDyckNestedCapEquiv n h)]

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckExactHeight_mountain_card (n : ℕ) :
    Fintype.card (BoundedDyckExactHeight (n+1) n)=1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨⟨dyckMountain (n+1),dyckMountain_semilength _,
    boundedDyckCap_mono _ (dyckMountain_semilength (n+1)).le (boundedDyckCap_semilength _)⟩,
    dyckMountain_not_cap n⟩,?_⟩
  intro p
  apply Subtype.ext
  apply Subtype.ext
  exact dyckMountain_unique_of_not_cap n p.val.val p.val.prop.1 p.prop

/-- Independent highest forbidden path count (no Fibonacci formula). Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckCount_almost_full_cap (n : ℕ) :
    boundedDyckCount (n+1) n=catalan (n+1)-1 := by
  have h:=boundedDyckExactHeight_mountain_card n
  rw [boundedDyckExactHeight_card,boundedDyckCount_full_cap] at h
  omega

/-- Counts with caps one through four, from three earlier verified
first-return and Catalan formulas. Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckFour_cap_counts :
    boundedDyckCount 4 1=1 ∧ boundedDyckCount 4 2=8 ∧
      boundedDyckCount 4 3=13 ∧ boundedDyckCount 4 4=14 := by
  refine ⟨boundedDyckCount_one_cap 4,?_,?_,?_⟩
  · rw [boundedDyckCount_two_cap 3]; norm_num
  · rw [boundedDyckCount_three_cap_fib 4 (by norm_num)]
    decide
  · rw [boundedDyckCount_full_cap,catalan_eq_centralBinom_div]
    decide

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckFour_exact_counts :
    Fintype.card (BoundedDyckExactHeight 4 0)=1 ∧
    Fintype.card (BoundedDyckExactHeight 4 1)=7 ∧
    Fintype.card (BoundedDyckExactHeight 4 2)=5 ∧
    Fintype.card (BoundedDyckExactHeight 4 3)=1 := by
  obtain ⟨h1,h2,h3,h4⟩:=boundedDyckFour_cap_counts
  simp only [boundedDyckExactHeight_card,h1,h2,h3,h4,boundedDyckCount_height_zero_succ]
  decide

/-- A second genuine count of D_{4,3}: count all actual length-eight
Dyck words and remove the unique mountain path. Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckFour_cap_three_direct :
    boundedDyckCount 4 3=13 := by
  rw [boundedDyckCount_almost_full_cap 3,catalan_eq_centralBinom_div]
  decide

/-- Zero extension of the ordinary binomial coefficient to integer
lower indices, exactly as used in the source's image expression. Math Workspace anchor: h-b4e1175d84092429 -/
def boundedDyckIntChoose (n : ℕ) (k : ℤ) : ℤ :=
    if k<0 then 0 else (n.choose k.toNat : ℤ)

/-- Math Workspace anchor: h-b4e1175d84092429 -/
def boundedDyckFourImageTerm (k : ℤ) : ℤ :=
    boundedDyckIntChoose 8 (4+5*k)-boundedDyckIntChoose 8 (5+5*k)

/-- Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckFourImageTerm_zero (k : ℤ) (h1 : k≠ -1) (h0 : k≠0) :
    boundedDyckFourImageTerm k=0 := by
  by_cases hk:k≤ -2
  · unfold boundedDyckFourImageTerm boundedDyckIntChoose
    rw [if_pos (by omega),if_pos (by omega),sub_zero]
  · have hk1 : 1≤k:=by omega
    unfold boundedDyckFourImageTerm boundedDyckIntChoose
    rw [if_neg (by omega),if_neg (by omega),
      Nat.choose_eq_zero_of_lt (by omega : 8<(4+5*k).toNat),
      Nat.choose_eq_zero_of_lt (by omega : 8<(5+5*k).toNat)]
    simp

/-- The exact finite image sum at n=4, M=5. All omitted integer
terms vanish; both surviving terms evaluated by the actual choose. Math Workspace anchor: h-b4e1175d84092429 -/
theorem boundedDyckFour_image_sum (B : ℕ) (hB : 1≤B) :
    (∑ k∈Finset.Icc (-(B:ℤ)) (B:ℤ),boundedDyckFourImageTerm k)=
      (boundedDyckCount 4 3:ℤ) := by
  have hh :
      (∑ k∈({-1,0}:Finset ℤ),boundedDyckFourImageTerm k)=
      ∑ k∈Finset.Icc (-(B:ℤ)) (B:ℤ),boundedDyckFourImageTerm k := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      rcases hk with rfl|rfl <;> omega
    · intro k _ hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact boundedDyckFourImageTerm_zero k hk.1 hk.2
  rw [←hh,boundedDyckFour_cap_three_direct]
  rw [Finset.sum_insert (by decide),Finset.sum_singleton]
  decide

end
end MathLibrary.AnalyticCombinatorics
