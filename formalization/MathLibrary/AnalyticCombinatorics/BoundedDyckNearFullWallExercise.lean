import MathLibrary.AnalyticCombinatorics.BoundedDyckFourHeightExercise

namespace MathLibrary.AnalyticCombinatorics
open Finset DyckStep
open scoped Classical
noncomputable section

/-- Actual integer-indexed image term for the specific roof h=n−1,
so that M=n+1. Binomial coefficients use the original zero extension. Math Workspace anchor: h-73f02d3e99e14ce1 -/
def boundedDyckNearFullImageTerm (n : ℕ) (k : ℤ) : ℤ :=
    boundedDyckIntChoose (2*n) ((n:ℤ)+k*((n:ℤ)+1)) -
      boundedDyckIntChoose (2*n) ((n:ℤ)+1+k*((n:ℤ)+1))

/-- Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckNearFullImageTerm_neg_one (n : ℕ) :
    boundedDyckNearFullImageTerm n (-1)= -1 := by
  unfold boundedDyckNearFullImageTerm
  rw [show (n:ℤ)+(-1)*((n:ℤ)+1)= -1 by ring,
    show (n:ℤ)+1+(-1)*((n:ℤ)+1)=0 by ring]
  norm_num [boundedDyckIntChoose]

/-- The ordinary central-binomial difference exactly equals Catalan. Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckCatalan_choose_difference (n : ℕ) :
    ((2*n).choose n:ℤ)-((2*n).choose (n+1):ℤ)=(catalan n:ℤ) := by
  have h0:=succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h0
  have h1:=Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n=n by omega] at h1
  have hC : ((n:ℤ)+1)*(catalan n:ℤ)=((2*n).choose n:ℤ):=by exact_mod_cast h0
  have hN : ((2*n).choose (n+1):ℤ)*((n:ℤ)+1)=((2*n).choose n:ℤ)*(n:ℤ):=by exact_mod_cast h1
  apply mul_left_cancel₀ (show (n:ℤ)+1≠0 by omega)
  nlinarith only [hC,hN]

/-- Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckNearFullImageTerm_zero_index (n : ℕ) :
    boundedDyckNearFullImageTerm n 0=(catalan n:ℤ) := by
  unfold boundedDyckNearFullImageTerm boundedDyckIntChoose
  have ha : ¬ (n:ℤ)<0:=by omega
  have hb : ¬ (n:ℤ)+1<0:=by omega
  simp only [zero_mul,add_zero,if_neg ha,if_neg hb]
  have ht0 : (n:ℤ).toNat=n:=by omega
  have ht1 : ((n:ℤ)+1).toNat=n+1:=by omega
  rw [ht0,ht1]
  exact boundedDyckCatalan_choose_difference n

/-- Every other actual integer image index contributes zero. Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckNearFullImageTerm_vanish (n : ℕ) (k : ℤ)
    (hm : k≠ -1) (hz : k≠0) :
    boundedDyckNearFullImageTerm n k=0 := by
  have hn : 0≤(n:ℤ):=by omega
  by_cases hk:k≤ -2
  · have hprod:=mul_le_mul_of_nonneg_right hk (show 0≤(n:ℤ)+1 by omega)
    have h1 : (n:ℤ)+k*((n:ℤ)+1)<0:=by nlinarith
    have h2 : (n:ℤ)+1+k*((n:ℤ)+1)<0:=by nlinarith
    unfold boundedDyckNearFullImageTerm boundedDyckIntChoose
    rw [if_pos h1,if_pos h2,sub_zero]
  · have hk1 : 1≤k:=by omega
    have hprod:=mul_le_mul_of_nonneg_right hk1 (show 0≤(n:ℤ)+1 by omega)
    have h1 : (2*n:ℕ) < ((n:ℤ)+k*((n:ℤ)+1)).toNat := by
      have hh : (2*n:ℤ)<(n:ℤ)+k*((n:ℤ)+1):=by nlinarith
      omega
    have h2 : (2*n:ℕ) < ((n:ℤ)+1+k*((n:ℤ)+1)).toNat := by
      have hh : (2*n:ℤ)<(n:ℤ)+1+k*((n:ℤ)+1):=by nlinarith
      omega
    have h3 : ¬ (n:ℤ)+k*((n:ℤ)+1)<0:=by
      have hh : (2*n:ℤ)<(n:ℤ)+k*((n:ℤ)+1):=by nlinarith
      omega
    have h4 : ¬ (n:ℤ)+1+k*((n:ℤ)+1)<0:=by
      have hh : (2*n:ℤ)<(n:ℤ)+1+k*((n:ℤ)+1):=by nlinarith
      omega
    unfold boundedDyckNearFullImageTerm boundedDyckIntChoose
    rw [if_neg h3,if_neg h4,Nat.choose_eq_zero_of_lt h1,Nat.choose_eq_zero_of_lt h2]
    simp

/-- The complete finite image sum at this roof, exactly the two terms
in the original proof; valid on every interval containing both. Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckNearFullImage_sum (n B : ℕ) (hB : 1≤B) :
    (∑ k∈Finset.Icc (-(B:ℤ)) (B:ℤ),boundedDyckNearFullImageTerm n k)=
      (catalan n:ℤ)-1 := by
  have hh : (∑ k∈({-1,0}:Finset ℤ),boundedDyckNearFullImageTerm n k)=
      ∑ k∈Finset.Icc (-(B:ℤ)) (B:ℤ),boundedDyckNearFullImageTerm n k := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      rcases hk with rfl|rfl <;> omega
    · intro k _ hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact boundedDyckNearFullImageTerm_vanish n k hk.1 hk.2
  rw [←hh,Finset.sum_insert (by decide),Finset.sum_singleton,
    boundedDyckNearFullImageTerm_neg_one,boundedDyckNearFullImageTerm_zero_index]
  ring

/-- Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckCatalan_positive (n : ℕ) : 1≤catalan n := by
  have h:=succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hc:=Nat.choose_pos (show n≤2*n by omega)
  by_contra hh
  have h0 : catalan n=0:=by omega
  rw [h0,mul_zero] at h
  omega

/-- The actual count agrees with the evaluated image sum for this
roof. No unproved general image theorem is used. Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckNearFullImage_count (n B : ℕ) (hn : 1≤n) (hB : 1≤B) :
    (boundedDyckCount n (n-1):ℤ)=
      ∑ k∈Finset.Icc (-(B:ℤ)) (B:ℤ),boundedDyckNearFullImageTerm n k := by
  rw [boundedDyckNearFullImage_sum n B hB]
  have h : boundedDyckCount n (n-1)=catalan n-1:=by
    cases n with
    | zero => omega
    | succ n => exact boundedDyckCount_almost_full_cap n
  rw [h,Nat.cast_sub (boundedDyckCatalan_positive n)]
  norm_num

/-- The true forbidden profile is uniquely all n ups followed by n
downs, with no assumptions about the free image recurrence. Math Workspace anchor: h-73f02d3e99e14ce1 -/
theorem boundedDyckNearFullForbidden_iff (n : ℕ) (hn : 1≤n)
    (p : DyckWord) (hp : p.semilength=n) :
    ¬boundedDyckCap p (n-1) ↔
      p.toList=List.replicate n U++List.replicate n D := by
  constructor
  · intro hc
    have he : p=dyckMountain n:=by
      cases n with
      | zero => omega
      | succ n => exact dyckMountain_unique_of_not_cap n p hp hc
    rw [he,dyckMountain_steps]
  · intro he
    have hm : p=dyckMountain n:=by apply DyckWord.ext; rw [dyckMountain_steps]; exact he
    rw [hm]
    cases n with
    | zero => omega
    | succ n => exact dyckMountain_not_cap n

end
end MathLibrary.AnalyticCombinatorics
