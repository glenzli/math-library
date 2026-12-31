import MathLibrary.AnalyticCombinatorics.DyckAreaFirstReturnExercise
import MathLibrary.AnalyticCombinatorics.BoundedDyckFourHeightExercise

namespace MathLibrary.AnalyticCombinatorics
open DyckStep

/-- The first-return sum of the actual path's prefix heights. Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckPathArea_decomposition (p:DyckWord) (hp:p≠0) :
    dyckPathArea p=dyckPathArea p.insidePart+2*p.insidePart.semilength+1+dyckPathArea p.outsidePart := by
  conv_lhs => rw [←DyckWord.nest_insidePart_add_outsidePart hp,dyckPathArea_add,dyckPathArea_nest]

/-- Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckPathArea_lower (p:DyckWord) : p.semilength≤dyckPathArea p := by
  have h:=dyckPathArea_exactNormalization p
  omega

/-- Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckPathArea_upper (p:DyckWord) : dyckPathArea p≤p.semilength^2 := by
  have H : ∀ n:ℕ,∀ p:DyckWord,p.semilength=n→dyckPathArea p≤p.semilength^2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro p hp
      by_cases hz:p=0
      · subst p
        rw [dyckPathArea_zero,DyckWord.semilength_zero]; exact Nat.zero_le _
      · let k:=p.insidePart.semilength
        let l:=p.outsidePart.semilength
        have hsz : k+l+1=p.semilength:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hz
        have hi : dyckPathArea p.insidePart≤k^2:=ih k (by omega) p.insidePart rfl
        have ho : dyckPathArea p.outsidePart≤l^2:=ih l (by omega) p.outsidePart rfl
        have ha : dyckPathArea p=dyckPathArea p.insidePart+2*k+1+dyckPathArea p.outsidePart:=
          dyckPathArea_decomposition p hz
        have he : k^2+2*k+1+l^2+2*(k+1)*l=p.semilength^2:=by rw [←hsz]; ring
        omega
  exact H _ p rfl

/-- The previous cap-one path is exactly the consecutive UD blocks. Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem capOneDyckWord_area_steps (n:ℕ) :
    (capOneDyckWord n).toList=(List.replicate n [U,D]).flatten := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change [U,D]++(capOneDyckWord n).toList=(List.replicate (n+1) [U,D]).flatten
    rw [ih,List.replicate_succ,List.flatten_cons]

/-- Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem capOneDyckWord_area (n:ℕ) : dyckPathArea (capOneDyckWord n)=n := by
  induction n with
  | zero=>exact dyckPathArea_zero
  | succ n ih=>
    rw [capOneDyckWord,dyckPathArea_add,dyckPathArea_nest,dyckPathArea_zero,DyckWord.semilength_zero,ih]; omega

/-- Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckMountain_area (n:ℕ) : dyckPathArea (dyckMountain n)=n^2 := by
  induction n with
  | zero=>exact dyckPathArea_zero
  | succ n ih=>rw [dyckMountain,dyckPathArea_nest,ih,dyckMountain_semilength]; ring

/-- Equality in the lower area bound: the first-return left word must be empty,
then the outside word must itself be a minimizing walk. Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckPathArea_min_unique (n:ℕ) (p:DyckWord) (hp:p.semilength=n)
    (ha:dyckPathArea p=n) : p=capOneDyckWord n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih=>
    cases n with
    | zero=>exact (boundedDyck_semilength_zero _).1 hp
    | succ n=>
      have hz : p≠0:=by intro he; rw [he,DyckWord.semilength_zero] at hp; omega
      have hsz:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hz
      have hs:=dyckPathArea_decomposition p hz
      have hi:=dyckPathArea_lower p.insidePart
      have ho:=dyckPathArea_lower p.outsidePart
      have hk : p.insidePart.semilength=0:=by omega
      have hn : p.outsidePart.semilength=n:=by omega
      have hb : dyckPathArea p.outsidePart=n:=by omega
      have hinside : p.insidePart=0:=(boundedDyck_semilength_zero _).1 hk
      have houtside : p.outsidePart=capOneDyckWord n:=ih n (by omega) _ hn hb
      rw [←DyckWord.nest_insidePart_add_outsidePart hz,hinside,houtside,capOneDyckWord]

/-- Equality in the upper bound forces the cross-term 2(k+1)l to vanish,
so the first return is the last step and the inner word is itself maximal. Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckPathArea_max_unique (n:ℕ) (p:DyckWord) (hp:p.semilength=n)
    (ha:dyckPathArea p=n^2) : p=dyckMountain n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih=>
    cases n with
    | zero=>exact (boundedDyck_semilength_zero _).1 hp
    | succ n=>
      have hz : p≠0:=by intro he; rw [he,DyckWord.semilength_zero] at hp; omega
      let k:=p.insidePart.semilength
      let l:=p.outsidePart.semilength
      have hsz : k+l+1=n+1:=by rw [←hp]; exact DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hz
      have hA : dyckPathArea p=dyckPathArea p.insidePart+2*k+1+dyckPathArea p.outsidePart:=dyckPathArea_decomposition p hz
      have hI : dyckPathArea p.insidePart≤k^2:=dyckPathArea_upper p.insidePart
      have hO : dyckPathArea p.outsidePart≤l^2:=dyckPathArea_upper p.outsidePart
      have he : k^2+2*k+1+l^2+2*(k+1)*l=(n+1)^2:=by rw [←hsz]; ring
      have hprod : 2*(k+1)*l=0:=by omega
      have hl : l=0:=by
        rcases Nat.mul_eq_zero.mp hprod with h|h
        · rcases Nat.mul_eq_zero.mp h with h|h <;> omega
        · exact h
      have hk : k=n:=by omega
      have hzero : p.outsidePart=0:=(boundedDyck_semilength_zero _).1 hl
      have hAO : dyckPathArea p.outsidePart=0:=by rw [hzero,dyckPathArea_zero]
      have hAI : dyckPathArea p.insidePart=n^2:=by
        rw [hk] at hA
        have e:(n+1)^2=n^2+2*n+1:=by ring
        omega
      have hinside := ih n (by omega) p.insidePart hk hAI
      rw [←DyckWord.nest_insidePart_add_outsidePart hz,hinside,hzero,add_zero,dyckMountain]

/-- Original Ex28.4, including both exact step-list equality cases and n=0. Math Workspace anchor: h-a0f2bda76698ef36 -/
theorem dyckPathArea_extrema (p:DyckWord) (n:ℕ) (hp:p.semilength=n) :
    n≤dyckPathArea p ∧ dyckPathArea p≤n^2 ∧
    (dyckPathArea p=n↔p.toList=(List.replicate n [U,D]).flatten) ∧
    (dyckPathArea p=n^2↔p.toList=List.replicate n U++List.replicate n D) := by
  have hlo : n≤dyckPathArea p:=by simpa only [hp] using dyckPathArea_lower p
  have hhi : dyckPathArea p≤n^2:=by simpa only [hp] using dyckPathArea_upper p
  refine ⟨hlo,hhi,?_,?_⟩
  · constructor
    · intro h
      rw [dyckPathArea_min_unique n p hp h,capOneDyckWord_area_steps]
    · intro h
      have he : p=capOneDyckWord n:=by
        apply DyckWord.ext
        rw [capOneDyckWord_area_steps]
        exact h
      rw [he,capOneDyckWord_area]
  · constructor
    · intro h
      rw [dyckPathArea_max_unique n p hp h,dyckMountain_steps]
    · intro h
      have he : p=dyckMountain n:=by
        apply DyckWord.ext
        rw [dyckMountain_steps]
        exact h
      rw [he,dyckMountain_area]

end MathLibrary.AnalyticCombinatorics
