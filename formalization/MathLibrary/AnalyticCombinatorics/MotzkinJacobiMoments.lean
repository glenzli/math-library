import MathLibrary.AnalyticCombinatorics.MotzkinJFraction
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace MathLibrary.AnalyticCombinatorics
open Finset Matrix MotzkinStep
open scoped BigOperators Matrix
noncomputable section

/-- Actual path step weights corresponding to the symmetric Jacobi matrix:
the two directions on the same edge both carry its square-root weight. Math Workspace anchor: h-38cf1056b6696977 -/
def motzkinSymWeight (a b:ℕ→ℝ) : ℕ→List MotzkinStep→ℝ
  | _,[]=>1
  | k,up::w=>Real.sqrt (b (k+1))*motzkinSymWeight a b (k+1) w
  | k,flat::w=>a k*motzkinSymWeight a b k w
  | k,down::w=>Real.sqrt (b k)*motzkinSymWeight a b (k-1) w

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymWeight_append_shift (a b:ℕ→ℝ) (k r:ℕ)
    (p q:List MotzkinStep) (hp:motzkinValid k p=true) :
    motzkinSymWeight a b (r+k) (p++q)=
      motzkinSymWeight a b (r+k) p*motzkinSymWeight a b r q := by
  induction p generalizing k with
  | nil=>
    have hk:k=0:=by simpa [motzkinValid] using hp
    subst k
    simp [motzkinSymWeight]
  | cons s p ih=>
    cases s with
    | up=>
      have hp':motzkinValid (k+1) p=true:=hp
      change Real.sqrt (b (r+(k+1)))*motzkinSymWeight a b (r+(k+1)) (p++q)=
        (Real.sqrt (b (r+(k+1)))*motzkinSymWeight a b (r+(k+1)) p)*motzkinSymWeight a b r q
      rw [ih (k+1) hp',mul_assoc]
    | flat=>
      change motzkinValid k p=true at hp
      simp only [List.cons_append,motzkinSymWeight,ih k hp,mul_assoc]
    | down=>
      cases k with
      | zero=>simp [motzkinValid] at hp
      | succ k=>
        have hp':motzkinValid k p=true:=hp
        change Real.sqrt (b (r+k.succ))*motzkinSymWeight a b (r+k) (p++q)=
          (Real.sqrt (b (r+k.succ))*motzkinSymWeight a b (r+k) p)*motzkinSymWeight a b r q
        rw [ih k hp',mul_assoc]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymWeight_arch (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (p q:List MotzkinStep) (hp:motzkinValid 0 p=true) :
    motzkinSymWeight a b h (up::(p++down::q))=
      b (h+1)*motzkinSymWeight a b (h+1) p*motzkinSymWeight a b h q := by
  have hh:=motzkinSymWeight_append_shift a b 0 (h+1) p (down::q) hp
  simp [motzkinSymWeight] at hh
  simp only [motzkinSymWeight]
  rw [hh]
  calc
    _ = (Real.sqrt (b (h+1)))^2*motzkinSymWeight a b (h+1) p*motzkinSymWeight a b h q:=by ring
    _ = _:=by rw [Real.sq_sqrt (hb h).le]

/-- True returning paths have identical symmetric square-root weights and
original directed weights, by exact first-return pairing of the two edges. Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymWeight_excursion (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (w:List MotzkinStep) (hw:motzkinValid 0 w=true) (h:ℕ) :
    motzkinSymWeight a b h w=motzkinWordWeight a b h w := by
  induction hn:w.length using Nat.strong_induction_on generalizing w h with
  | h n ih=>
    cases w with
    | nil=>rfl
    | cons s w=>
      cases s with
      | down=>simp [motzkinValid] at hw
      | flat=>
        have hw':motzkinValid 0 w=true:=hw
        simp only [motzkinSymWeight,motzkinWordWeight]
        rw [ih w.length (by simp at hn; omega) w hw' h rfl]
      | up=>
        have hw':motzkinValid 1 w=true:=hw
        obtain ⟨p,q,e,hp,hq⟩:=motzkinValid_firstDown_exists 0 w hw'
        have hlen:p.length+q.length+1=w.length:=by
          rw [e]
          simp only [List.length_append,List.length_cons]
          omega
        rw [e,motzkinSymWeight_arch a b hb h p q hp,motzkinFirstReturn_arch_weight a b h p q hp]
        have hl:(up::w).length=n:=hn
        rw [List.length_cons] at hl
        rw [ih p.length (by omega) p hp (h+1) rfl,ih q.length (by omega) q hq h rfl]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinWords_cons_disjoint (n:ℕ) (s t:MotzkinStep) (hst:s≠t) :
    Disjoint ((motzkinWords n).image (fun w=>s::w))
      ((motzkinWords n).image (fun w=>t::w)) := by
  rw [Finset.disjoint_left]
  intro w hw hz
  obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hw
  obtain ⟨q,_,he⟩:=Finset.mem_image.mp hz
  exact hst (List.cons.inj he).1.symm

/-- Every word is obtained by exactly one first-step image, so its weighted
sum is the three disjoint contributions. Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinWords_sum_succ {R:Type*} [AddCommMonoid R] (n:ℕ)
    (f:List MotzkinStep→R) :
    (∑ w∈motzkinWords (n+1),f w)=
      (∑ w∈motzkinWords n,f (up::w))+
      (∑ w∈motzkinWords n,f (flat::w))+
      (∑ w∈motzkinWords n,f (down::w)) := by
  rw [motzkinWords,Finset.sum_union,Finset.sum_union]
  · rw [Finset.sum_image,Finset.sum_image,Finset.sum_image]
    all_goals
      intro p _ q _ hh
      exact (List.cons.inj hh).2
  · exact motzkinWords_cons_disjoint n up flat (by decide)
  · rw [Finset.disjoint_union_left]
    exact ⟨motzkinWords_cons_disjoint n up down (by decide),
      motzkinWords_cons_disjoint n flat down (by decide)⟩

/-- Actual weighted paths from current height k to zero staying in
0,...,N−1, using the symmetric edge weights. Math Workspace anchor: h-38cf1056b6696977 -/
def motzkinSymToZero (a b:ℕ→ℝ) (N n k:ℕ) : ℝ :=
  ∑ w∈motzkinWords n,if motzkinValid k w=true ∧ motzkinPeak k w<N then
      motzkinSymWeight a b k w else 0

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymToZero_outside (a b:ℕ→ℝ) (N n k:ℕ) (hk:N≤k) :
    motzkinSymToZero a b N n k=0 := by
  unfold motzkinSymToZero
  apply Finset.sum_eq_zero
  intro w _
  have he:¬motzkinPeak k w<N:=not_lt.mpr (hk.trans (motzkinPeak_ge_start k w))
  simp [he]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymToZero_empty (a b:ℕ→ℝ) (N k:ℕ) (hk:k<N) :
    motzkinSymToZero a b N 0 k=if k=0 then 1 else 0 := by
  simp [motzkinSymToZero,motzkinWords,motzkinValid,motzkinPeak,motzkinSymWeight,hk]

/-- First-step partition of actual bounded weighted paths, including the
both-wall boundary and all values of a. Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymToZero_succ (a b:ℕ→ℝ) (N n k:ℕ) (hk:k<N) :
    motzkinSymToZero a b N (n+1) k=
      Real.sqrt (b (k+1))*motzkinSymToZero a b N n (k+1)+
      a k*motzkinSymToZero a b N n k+
      (if 0<k then Real.sqrt (b k)*motzkinSymToZero a b N n (k-1) else 0) := by
  unfold motzkinSymToZero
  rw [motzkinWords_sum_succ]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [motzkinValid,motzkinPeak,max_lt_iff,hk,true_and,motzkinSymWeight]
      split <;> simp
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [motzkinValid,motzkinPeak,max_lt_iff,hk,true_and,motzkinSymWeight]
      split <;> simp
  · cases k with
    | zero=>
      simp [motzkinValid]
    | succ k=>
      rw [if_pos (Nat.succ_pos k),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [motzkinValid,motzkinPeak,max_lt_iff,hk,true_and,motzkinSymWeight,Nat.succ_sub_one]
      split <;> simp

/-- Exact real symmetric N×N Jacobi matrix, with N=h+1 legal sites. Math Workspace anchor: h-38cf1056b6696977 -/
def motzkinJacobi (a b:ℕ→ℝ) (h:ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℝ :=
  fun i j=>(if j.val=i.val then a i.val else 0)+
    (if j.val=i.val+1 then Real.sqrt (b (i.val+1)) else 0)+
    (if j.val+1=i.val then Real.sqrt (b i.val) else 0)

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_apply (a b:ℕ→ℝ) (h:ℕ) (i j:Fin (h+1)) :
    motzkinJacobi a b h i j=
      if i.val=j.val then a i.val else
      if i.val+1=j.val then Real.sqrt (b j.val) else
      if j.val+1=i.val then Real.sqrt (b i.val) else 0 := by
  unfold motzkinJacobi
  by_cases he:i.val=j.val
  · simp [he]
  · by_cases hu:i.val+1=j.val
    · have h₁:j.val≠i.val:=by omega
      have h₂:j.val+1≠i.val:=by omega
      rw [if_neg h₁,if_pos hu.symm,if_neg h₂,if_neg he,if_pos hu,←hu]
      simp
    · by_cases hd:j.val+1=i.val
      · have h₁:j.val≠i.val:=by omega
        have h₂:j.val≠i.val+1:=by omega
        rw [if_neg h₁,if_neg h₂,if_pos hd,if_neg he,if_neg hu]
        simp
      · have h₁:j.val≠i.val:=by omega
        have h₂:j.val≠i.val+1:=by omega
        rw [if_neg h₁,if_neg h₂,if_neg hd,if_neg he,if_neg hu]
        simp

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_transpose (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinJacobi a b h)ᵀ=motzkinJacobi a b h := by
  ext i j
  simp only [Matrix.transpose_apply,motzkinJacobi_apply]
  by_cases he:i.val=j.val
  · simp [he]
  · have he':j.val≠i.val:=Ne.symm he
    by_cases hu:i.val+1=j.val
    · have hn:j.val+1≠i.val:=by omega
      simp [he,he',hu,hn]
    · by_cases hd:j.val+1=i.val <;> simp [he,he',hu,hd]

/-- Sum at exactly one legal natural-number site, or zero outside. Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_site (h:ℕ) (f:ℕ→ℝ) (k:ℕ) :
    (∑ i:Fin (h+1),if i.val=k then f i.val else 0)=
      if k<h+1 then f k else 0 := by
  by_cases hk:k<h+1
  · rw [if_pos hk]
    let i:Fin (h+1):=⟨k,hk⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hji
      have hne:j.val≠k:=fun he=>hji (Fin.ext he)
      rw [if_neg hne]
    · simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j _
    have hne:j.val≠k:=by have :=j.isLt; omega
    rw [if_neg hne]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_mulVec (a b:ℕ→ℝ) (h:ℕ) (f:ℕ→ℝ)
    (hout:∀ k≥h+1,f k=0) (i:Fin (h+1)) :
    (motzkinJacobi a b h *ᵥ fun j=>f j.val) i=
      Real.sqrt (b (i.val+1))*f (i.val+1)+a i.val*f i.val+
        (if 0 < i.val then Real.sqrt (b i.val)*f (i.val-1) else 0) := by
  unfold Matrix.mulVec dotProduct
  have he:∀ j:Fin (h+1),motzkinJacobi a b h i j*f j.val=
      a i.val*(if j.val=i.val then f j.val else 0)+
      Real.sqrt (b (i.val+1))*(if j.val=i.val+1 then f j.val else 0)+
      (if 0 < i.val then Real.sqrt (b i.val)*(if j.val=i.val-1 then f j.val else 0) else 0):=by
    intro j
    by_cases hi:0 < i.val
    · have hiff:j.val+1=i.val ↔ j.val=i.val-1:=by omega
      simp only [motzkinJacobi,add_mul,ite_mul,mul_ite,zero_mul,mul_zero,if_pos hi,hiff]
    · have hn:j.val+1≠i.val:=by omega
      simp only [motzkinJacobi,add_mul,ite_mul,mul_ite,zero_mul,mul_zero,if_neg hi,if_neg hn]
  simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,motzkinJacobi_site,if_pos i.isLt]
  have hu:(if i.val+1<h+1 then f (i.val+1) else 0)=f (i.val+1):=by
    split
    · rfl
    · symm
      apply hout
      omega
  rw [hu]
  by_cases hi:0 < i.val
  · have hd:i.val-1<h+1:=by have :=i.isLt; omega
    simp only [if_pos hi,←Finset.mul_sum,motzkinJacobi_site,if_pos hd]
    ring
  · simp [hi]
    ring

/-- Actual state vector of the symmetric weighted bounded excursions. Math Workspace anchor: h-38cf1056b6696977 -/
def motzkinJacobiState (a b:ℕ→ℝ) (h n:ℕ) (i:Fin (h+1)) : ℝ :=
  motzkinSymToZero a b (h+1) n i.val

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobiState_zero (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) :
    motzkinJacobiState a b h 0 i=if i=0 then 1 else 0 := by
  unfold motzkinJacobiState
  rw [motzkinSymToZero_empty a b _ _ i.isLt]
  by_cases he:i=0
  · subst i
    simp
  · have hn:i.val≠0:=fun hv=>he (Fin.ext hv)
    simp [he,hn]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobiState_succ (a b:ℕ→ℝ) (h n:ℕ) :
    motzkinJacobi a b h *ᵥ motzkinJacobiState a b h n=
      motzkinJacobiState a b h (n+1) := by
  funext i
  change (motzkinJacobi a b h *ᵥ
    fun j=>motzkinSymToZero a b (h+1) n j.val) i=
      motzkinSymToZero a b (h+1) (n+1) i.val
  rw [motzkinJacobi_mulVec a b h _ (fun k hk=>motzkinSymToZero_outside a b (h+1) n k hk),
    motzkinSymToZero_succ a b _ _ _ i.isLt]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobiState_pow (a b:ℕ→ℝ) (h n:ℕ) :
    motzkinJacobiState a b h n=motzkinJacobi a b h^n *ᵥ motzkinJacobiState a b h 0 := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [←motzkinJacobiState_succ,ih,pow_succ',Matrix.mulVec_mulVec]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_pow_entry (a b:ℕ→ℝ) (h n:ℕ) :
    (motzkinJacobi a b h^n) 0 0=motzkinSymToZero a b (h+1) n 0 := by
  have he:=congrFun (motzkinJacobiState_pow a b h n) (0:Fin (h+1))
  change motzkinSymToZero a b (h+1) n 0=_ at he
  rw [he]
  unfold Matrix.mulVec dotProduct
  simp only [motzkinJacobiState_zero]
  rw [Finset.sum_eq_single (0:Fin (h+1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinSymToZero_moment (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (N n:ℕ) (hn:n<2*N) :
    motzkinSymToZero a b N n 0=motzkinMoment a b 0 n := by
  unfold motzkinSymToZero motzkinMoment motzkinExcursions
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hv:motzkinValid 0 w=true
  · have hl: w.length=n:=(mem_motzkinWords _ _).mp hw
    have hpeak:=motzkinPeak_twice_le_length_add_start 0 w hv
    have hp:motzkinPeak 0 w<N:=by omega
    simp [hv,hp,motzkinSymWeight_excursion a b hb w hv 0]
  · simp [hv]

/-- Formula (30.5): the exact (0,0) entry of the real symmetric finite
Jacobi matrix equals the original weighted moment for m<2N. Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_moment (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h n:ℕ) (hn:n<2*(h+1)) :
    (motzkinJacobi a b h^n) 0 0=motzkinMoment a b 0 n := by
  rw [motzkinJacobi_pow_entry,motzkinSymToZero_moment a b hb _ _ hn]

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_moment_coeff (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h n:ℕ) (hn:n<2*(h+1)) :
    (motzkinJacobi a b h^n) 0 0=PowerSeries.coeff n (motzkinSeries a b 0) := by
  rw [motzkinSeries_coeff,motzkinJacobi_moment a b hb h n hn]

/-- Actual standard basis vector e₀ in R^(h+1). Math Workspace anchor: h-38cf1056b6696977 -/
def motzkinJacobiE0 (h:ℕ) : Fin (h+1)→ℝ :=
  fun i=>if i=0 then 1 else 0

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_e0_entry (a b:ℕ→ℝ) (h n:ℕ) :
    dotProduct (motzkinJacobiE0 h) (motzkinJacobi a b h^n *ᵥ motzkinJacobiE0 h)=
      (motzkinJacobi a b h^n) 0 0 := by
  unfold dotProduct
  rw [Finset.sum_eq_single (0:Fin (h+1))]
  · simp only [motzkinJacobiE0,Matrix.mulVec,dotProduct]
    rw [Finset.sum_eq_single (0:Fin (h+1))]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · intro i _ hi
    simp [motzkinJacobiE0,hi]
  · simp

/-- Math Workspace anchor: h-38cf1056b6696977 -/
theorem motzkinJacobi_e0_moment (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h n:ℕ) (hn:n<2*(h+1)) :
    dotProduct (motzkinJacobiE0 h) (motzkinJacobi a b h^n *ᵥ motzkinJacobiE0 h)=
      PowerSeries.coeff n (motzkinSeries a b 0) := by
  rw [motzkinJacobi_e0_entry,motzkinJacobi_moment_coeff a b hb h n hn]

end
end MathLibrary.AnalyticCombinatorics
