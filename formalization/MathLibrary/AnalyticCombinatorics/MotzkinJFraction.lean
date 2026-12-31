import MathLibrary.AnalyticCombinatorics.MotzkinFirstMomentsExercise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.PowerSeries.Inverse

namespace MathLibrary.AnalyticCombinatorics
open Finset MotzkinStep PowerSeries
open scoped BigOperators
noncomputable section

/-- If p returns from relative k to zero legally, then with r added
to all heights, the remaining walk starts exactly at r. Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinValid_append_shift (k r:ℕ) (p q:List MotzkinStep)
    (hp:motzkinValid k p=true) :
    motzkinValid (r+k) (p++q)=motzkinValid r q := by
  induction p generalizing k with
  | nil =>
    have hk:k=0:=by simpa [motzkinValid] using hp
    subst k
    simp
  | cons s p ih =>
    cases s with
    | up =>
      have hp':motzkinValid (k+1) p=true:=hp
      simpa [motzkinValid,Nat.add_assoc] using ih (k+1) hp'
    | flat =>
      simpa [motzkinValid] using ih k hp
    | down =>
      cases k with
      | zero => simp [motzkinValid] at hp
      | succ k =>
        have hp':motzkinValid k p=true:=hp
        change motzkinValid (r+k) (p++q)=motzkinValid r q
        exact ih k hp'

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinWeight_append_shift {R:Type*} [CommSemiring R] (a b:ℕ→R)
    (k r:ℕ) (p q:List MotzkinStep) (hp:motzkinValid k p=true) :
    motzkinWordWeight a b (r+k) (p++q) =
      motzkinWordWeight a b (r+k) p * motzkinWordWeight a b r q := by
  induction p generalizing k with
  | nil =>
    have hk:k=0:=by simpa [motzkinValid] using hp
    subst k
    simp [motzkinWordWeight]
  | cons s p ih =>
    cases s with
    | up =>
      have hp':motzkinValid (k+1) p=true:=hp
      simpa [motzkinWordWeight,Nat.add_assoc] using ih (k+1) hp'
    | flat =>
      change motzkinValid k p=true at hp
      simp only [List.cons_append,motzkinWordWeight,ih k hp,mul_assoc]
    | down =>
      cases k with
      | zero => simp [motzkinValid] at hp
      | succ k =>
        have hp':motzkinValid k p=true:=hp
        change b (r+k.succ)*motzkinWordWeight a b (r+k) (p++q)=
          (b (r+k.succ)*motzkinWordWeight a b (r+k) p)*motzkinWordWeight a b r q
        rw [ih k hp',mul_assoc]

/-- Find the first down-step crossing from the relative baseline to the
level below; return its preceding word and following suffix. Math Workspace anchor: h-a365f6f929ae13b6 -/
def motzkinFirstDown : ℕ→List MotzkinStep→Option (List MotzkinStep×List MotzkinStep)
  | _,[]=>none
  | k,up::w=>(motzkinFirstDown (k+1) w).map (fun p=>(up::p.1,p.2))
  | k,flat::w=>(motzkinFirstDown k w).map (fun p=>(flat::p.1,p.2))
  | 0,down::w=>some ([],w)
  | k+1,down::w=>(motzkinFirstDown k w).map (fun p=>(down::p.1,p.2))

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinFirstDown_append (k:ℕ) (p q:List MotzkinStep)
    (hp:motzkinValid k p=true) :
    motzkinFirstDown k (p++down::q)=some (p,q) := by
  induction p generalizing k with
  | nil =>
    have hk:k=0:=by simpa [motzkinValid] using hp
    subst k
    rfl
  | cons s p ih =>
    cases s with
    | up =>
      have hp':motzkinValid (k+1) p=true:=hp
      simp [motzkinFirstDown,ih (k+1) hp']
    | flat =>
      have hp':motzkinValid k p=true:=hp
      simp [motzkinFirstDown,ih k hp']
    | down =>
      cases k with
      | zero => simp [motzkinValid] at hp
      | succ k =>
        have hp':motzkinValid k p=true:=hp
        simp [motzkinFirstDown,ih k hp']

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinValid_firstDown_exists (k:ℕ) (w:List MotzkinStep)
    (hw:motzkinValid (k+1) w=true) :
    ∃ p q:List MotzkinStep,w=p++down::q ∧ motzkinValid k p=true ∧
      motzkinValid 0 q=true := by
  induction w generalizing k with
  | nil => simp [motzkinValid] at hw
  | cons s w ih =>
    cases s with
    | up =>
      have hw':motzkinValid ((k+1)+1) w=true:=hw
      obtain ⟨p,q,e,hp,hq⟩:=ih (k+1) hw'
      exact ⟨up::p,q,by simp [e],hp,hq⟩
    | flat =>
      have hw':motzkinValid (k+1) w=true:=hw
      obtain ⟨p,q,e,hp,hq⟩:=ih k hw'
      exact ⟨flat::p,q,by simp [e],hp,hq⟩
    | down =>
      cases k with
      | zero =>
        exact ⟨[],w,rfl,rfl,hw⟩
      | succ k =>
        have hw':motzkinValid (k+1) w=true:=hw
        obtain ⟨p,q,e,hp,hq⟩:=ih k hw'
        exact ⟨down::p,q,by simp [e],hp,hq⟩

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
abbrev MotzkinSized (n:ℕ) := {w:List MotzkinStep // w∈motzkinExcursions n}
/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
abbrev MotzkinFirstReturnPieces (m:ℕ) :=
  MotzkinSized (m+1) ⊕ (Σ j:Fin (m+1),MotzkinSized j.val × MotzkinSized (m-j.val))

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
def motzkinFirstReturnMake (m:ℕ) :
    MotzkinFirstReturnPieces m → MotzkinSized (m+2)
  | Sum.inl p => ⟨flat::p.val,by
      rw [mem_motzkinExcursions]
      have hp:=(mem_motzkinExcursions _ _).mp p.prop
      exact ⟨by simp only [List.length_cons,hp.1],hp.2⟩⟩
  | Sum.inr ⟨j,p,q⟩ => ⟨up::(p.val++down::q.val),by
      rw [mem_motzkinExcursions]
      have hp:=(mem_motzkinExcursions _ _).mp p.prop
      have hq:=(mem_motzkinExcursions _ _).mp q.prop
      constructor
      · simp only [List.length_cons,List.length_append,hp.1,hq.1]
        have hj:=j.isLt
        omega
      · change motzkinValid (1+0) (p.val++down::q.val)=true
        rw [motzkinValid_append_shift 0 1 _ _ hp.2]
        exact hq.2⟩

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinFirstReturnMake_injective (m:ℕ) :
    Function.Injective (motzkinFirstReturnMake m) := by
  intro f g h
  have e:=congrArg Subtype.val h
  cases f with
  | inl p =>
    cases g with
    | inl q =>
      change flat::p.val=flat::q.val at e
      exact congrArg Sum.inl (Subtype.ext (List.cons.inj e).2)
    | inr q =>
      rcases q with ⟨j,q₁,q₂⟩
      change flat::p.val=up::(q₁.val++down::q₂.val) at e
      cases e
  | inr p =>
    rcases p with ⟨i,p₁,p₂⟩
    cases g with
    | inl q =>
      change up::(p₁.val++down::p₂.val)=flat::q.val at e
      cases e
    | inr q =>
      rcases q with ⟨j,q₁,q₂⟩
      change up::(p₁.val++down::p₂.val)=up::(q₁.val++down::q₂.val) at e
      have hsplit:=congrArg (motzkinFirstDown 0) (List.cons.inj e).2
      rw [motzkinFirstDown_append 0 _ _ ((mem_motzkinExcursions _ _).mp p₁.prop).2,
        motzkinFirstDown_append 0 _ _ ((mem_motzkinExcursions _ _).mp q₁.prop).2] at hsplit
      have hpq:=Option.some.inj hsplit
      have hij:i=j:=by
        apply Fin.ext
        have hf:=(mem_motzkinExcursions _ _).mp p₁.prop
        have hg:=(mem_motzkinExcursions _ _).mp q₁.prop
        exact hf.1.symm.trans ((congrArg List.length (congrArg Prod.fst hpq)).trans hg.1)
      subst j
      have h1:p₁=q₁:=Subtype.ext (congrArg Prod.fst hpq)
      have h2:p₂=q₂:=Subtype.ext (congrArg Prod.snd hpq)
      subst q₁
      subst q₂
      rfl

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinFirstReturnMake_surjective (m:ℕ) :
    Function.Surjective (motzkinFirstReturnMake m) := by
  rintro ⟨w,hw⟩
  have hs:=(mem_motzkinExcursions _ _).mp hw
  cases w with
  | nil => simp at hs
  | cons s w =>
    cases s with
    | flat =>
      have hlen:w.length=m+1:=by simpa using hs.1
      have hw':motzkinValid 0 w=true:=hs.2
      exact ⟨Sum.inl ⟨w,(mem_motzkinExcursions _ _).mpr ⟨hlen,hw'⟩⟩,Subtype.ext rfl⟩
    | down => simp [motzkinValid] at hs
    | up =>
      have hw':motzkinValid 1 w=true:=hs.2
      obtain ⟨p,q,e,hp,hq⟩:=motzkinValid_firstDown_exists 0 w hw'
      have hlen:p.length+q.length=m:=by
        have hh:=hs.1
        rw [e] at hh
        simp only [List.length_cons,List.length_append] at hh
        omega
      let j:Fin (m+1):=⟨p.length,by omega⟩
      have hqLen:q.length=m-j.val:=by
        change q.length=m-p.length
        omega
      exact ⟨Sum.inr ⟨j,⟨p,(mem_motzkinExcursions _ _).mpr ⟨rfl,hp⟩⟩,
        ⟨q,(mem_motzkinExcursions _ _).mpr ⟨hqLen,hq⟩⟩⟩,Subtype.ext (by
          change up::(p++down::q)=up::w
          rw [e])⟩

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
def motzkinFirstReturnEquiv (m:ℕ) :
    MotzkinFirstReturnPieces m ≃ MotzkinSized (m+2) :=
  Equiv.ofBijective (motzkinFirstReturnMake m)
    ⟨motzkinFirstReturnMake_injective m,motzkinFirstReturnMake_surjective m⟩

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinMoment_sum_sized {R:Type*} [CommSemiring R]
    (a b:ℕ→R) (h n:ℕ) :
    motzkinMoment a b h n=∑ p:MotzkinSized n,motzkinWordWeight a b h p.val := by
  unfold motzkinMoment
  rw [Finset.univ_eq_attach,Finset.sum_attach]

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinFirstReturn_arch_weight {R:Type*} [CommSemiring R]
    (a b:ℕ→R) (h:ℕ) (p q:List MotzkinStep) (hp:motzkinValid 0 p=true) :
    motzkinWordWeight a b h (up::(p++down::q)) =
      b (h+1)*motzkinWordWeight a b (h+1) p*motzkinWordWeight a b h q := by
  simp only [motzkinWordWeight]
  have hh:=motzkinWeight_append_shift a b 0 (h+1) p (down::q) hp
  simp [motzkinWordWeight] at hh
  rw [hh]
  ac_rfl

/-- All degrees, genuine first-return decomposition of finite weighted excursion sets. Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinMoment_firstReturn {R:Type*} [CommSemiring R] (a b:ℕ→R)
    (h m:ℕ) :
    motzkinMoment a b h (m+2)=a h * motzkinMoment a b h (m+1)+
      b (h+1) * ∑ j∈range (m+1),motzkinMoment a b (h+1) j *
        motzkinMoment a b h (m-j) := by
  classical
  let W:MotzkinFirstReturnPieces m→R:=Sum.elim
    (fun p=>a h*motzkinWordWeight a b h p.val)
    (fun p=>b (h+1)*motzkinWordWeight a b (h+1) p.2.1.val*
      motzkinWordWeight a b h p.2.2.val)
  calc
    _ = ∑ p:MotzkinSized (m+2),motzkinWordWeight a b h p.val :=
      motzkinMoment_sum_sized a b h (m+2)
    _ = ∑ p:MotzkinFirstReturnPieces m,W p := by
      symm
      apply Fintype.sum_equiv (motzkinFirstReturnEquiv m)
      intro p
      cases p with
      | inl p=>rfl
      | inr p=>
        rcases p with ⟨j,p,q⟩
        exact (motzkinFirstReturn_arch_weight a b h p.val q.val
          ((mem_motzkinExcursions _ _).mp p.prop).2).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [W,Sum.elim_inl,Sum.elim_inr]
      congr 1
      · rw [motzkinMoment_sum_sized,Finset.mul_sum]
      · rw [Fintype.sum_sigma,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ p:MotzkinSized j.val,(b (h+1)*motzkinWordWeight a b (h+1) p.val)*
                (∑ q:MotzkinSized (m-j.val),motzkinWordWeight a b h q.val) := by
              simp only [Finset.mul_sum]
          _ = (b (h+1)*(∑ p:MotzkinSized j.val,motzkinWordWeight a b (h+1) p.val))*
                (∑ q:MotzkinSized (m-j.val),motzkinWordWeight a b h q.val) := by
              rw [←Finset.sum_mul,←Finset.mul_sum]
          _ = _ := by
              rw [←motzkinMoment_sum_sized,←motzkinMoment_sum_sized]
              ac_rfl

/-- Actual formal generating series in a completely general commutative ring. Math Workspace anchor: h-a365f6f929ae13b6 -/
def motzkinSeries {R:Type*} [CommRing R] (a b:ℕ→R) (h:ℕ) : PowerSeries R :=
  PowerSeries.mk (motzkinMoment a b h)

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinSeries_coeff {R:Type*} [CommRing R] (a b:ℕ→R) (h n:ℕ) :
    PowerSeries.coeff n (motzkinSeries a b h)=motzkinMoment a b h n := by
  rw [motzkinSeries,PowerSeries.coeff_mk]

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinSeries_equation {R:Type*} [CommRing R] (a b:ℕ→R) (h:ℕ) :
    motzkinSeries a b h=1+C (a h)*(X*motzkinSeries a b h)+
      C (b (h+1))*(X^2*(motzkinSeries a b (h+1)*motzkinSeries a b h)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [motzkinSeries_coeff,motzkinMoment_zero]
  | succ n =>
    cases n with
    | zero =>
      simp [motzkinSeries_coeff,motzkinMoment_zero,motzkinMoment_one,
        PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
    | succ m =>
      simp only [map_add,motzkinSeries_coeff,PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_one]
      have hm:2≤m+1+1:=by omega
      rw [if_pos hm,if_neg (by omega : m+1+1≠0)]
      simp only [zero_add,show m+1+1-2=m by omega,PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,motzkinSeries_coeff]
      exact motzkinMoment_firstReturn a b h m

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinSeries_inverse {R:Type*} [CommRing R] (a b:ℕ→R) (h:ℕ) :
    motzkinSeries a b h=
      PowerSeries.invOfUnit (1-C (a h)*X-C (b (h+1))*X^2*motzkinSeries a b (h+1)) 1 := by
  let D:PowerSeries R:=1-C (a h)*X-C (b (h+1))*X^2*motzkinSeries a b (h+1)
  have hD:PowerSeries.constantCoeff D=(1:Rˣ):=by simp [D]
  have hmul:D*motzkinSeries a b h=1:=by
    unfold D
    rw [sub_mul,sub_mul,one_mul]
    calc
      _ = motzkinSeries a b h-(C (a h)*(X*motzkinSeries a b h))-
          (C (b (h+1))*(X^2*(motzkinSeries a b (h+1)*motzkinSeries a b h))) := by ac_rfl
      _ = 1 := by
        apply (sub_eq_iff_eq_add).2
        apply (sub_eq_iff_eq_add).2
        simpa [add_comm,add_left_comm,add_assoc] using motzkinSeries_equation a b h
  change motzkinSeries a b h=PowerSeries.invOfUnit D 1
  calc
    _ = (PowerSeries.invOfUnit D 1*D)*motzkinSeries a b h := by
      rw [PowerSeries.invOfUnit_mul D 1 hD,one_mul]
    _ = _ := by rw [mul_assoc,hmul,mul_one]

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinPeak_ge_start (k:ℕ) (w:List MotzkinStep) : k≤motzkinPeak k w := by
  cases w with
  | nil=>rfl
  | cons s w=>cases s <;> simp [motzkinPeak]

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinValid_start_le_length (k:ℕ) (w:List MotzkinStep)
    (hw:motzkinValid k w=true) : k≤w.length := by
  induction w generalizing k with
  | nil =>
    have hk:k=0:=by simpa [motzkinValid] using hw
    simp [hk]
  | cons s w ih =>
    cases s with
    | up=>have h:=ih (k+1) hw; simp only [List.length_cons]; omega
    | flat=>have h:=ih k hw; simp only [List.length_cons]; omega
    | down=>
      cases k with
      | zero=>simp [motzkinValid] at hw
      | succ k=>have h:=ih k hw; simp only [List.length_cons]; omega

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinPeak_twice_le_length_add_start (k:ℕ) (w:List MotzkinStep)
    (hw:motzkinValid k w=true) : 2*motzkinPeak k w≤w.length+k := by
  induction w generalizing k with
  | nil =>
    have hk:k=0:=by simpa [motzkinValid] using hw
    simp [hk,motzkinPeak]
  | cons s w ih =>
    have hk:=motzkinValid_start_le_length k (s::w) hw
    cases s with
    | up =>
      have hn:=ih (k+1) hw
      simp only [motzkinPeak,List.length_cons,mul_max,max_le_iff]
      constructor <;> simp only [List.length_cons] at hk <;> omega
    | flat =>
      have hn:=ih k hw
      simp only [motzkinPeak,List.length_cons,mul_max,max_le_iff]
      constructor <;> simp only [List.length_cons] at hk <;> omega
    | down =>
      cases k with
      | zero=>simp [motzkinValid] at hw
      | succ k =>
        have hn:=ih k hw
        simp only [motzkinPeak,List.length_cons,mul_max,max_le_iff,Nat.succ_sub_one]
        constructor <;> simp only [List.length_cons] at hk <;> omega

/-- Delete precisely the downward weights from levels N or higher. Math Workspace anchor: h-a365f6f929ae13b6 -/
def motzkinCutDown {R:Type*} [Zero R] (b:ℕ→R) (N:ℕ) (k:ℕ) : R :=
  if k<N then b k else 0

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinWeight_cutDown {R:Type*} [CommSemiring R] (a b:ℕ→R)
    (N k:ℕ) (hN:0<N) (w:List MotzkinStep) (hw:motzkinValid k w=true) :
    motzkinWordWeight a (motzkinCutDown b N) k w =
      if motzkinPeak k w<N then motzkinWordWeight a b k w else 0 := by
  induction w generalizing k with
  | nil =>
    have hk:k=0:=by simpa [motzkinValid] using hw
    simp [hk,motzkinPeak,motzkinWordWeight,hN]
  | cons s w ih =>
    cases s with
    | up =>
      have hpk:k≤motzkinPeak (k+1) w:=by
        exact (Nat.le_succ k).trans (motzkinPeak_ge_start _ _)
      simp [motzkinWordWeight,motzkinPeak,max_eq_right hpk,ih (k+1) hw]
    | flat =>
      simp only [motzkinWordWeight,motzkinPeak,max_eq_right (motzkinPeak_ge_start k w),ih k hw]
      split <;> simp
    | down =>
      cases k with
      | zero=>simp [motzkinValid] at hw
      | succ k =>
        simp only [motzkinWordWeight,motzkinPeak,Nat.succ_sub_one,ih k hw,motzkinCutDown,max_lt_iff]
        by_cases h₁:k.succ<N <;> by_cases h₂:motzkinPeak k w<N <;> simp [h₁,h₂]

/-- Finite truncation, number of extra levels is depth; depth=0 permits only flat steps. Math Workspace anchor: h-a365f6f929ae13b6 -/
def motzkinJFinite {R:Type*} [CommRing R] (a b:ℕ→R) (h:ℕ) : ℕ→PowerSeries R
  | 0=>PowerSeries.invOfUnit (1-C (a h)*X) 1
  | n+1=>PowerSeries.invOfUnit (1-C (a h)*X-C (b (h+1))*X^2*motzkinJFinite a b (h+1) n) 1

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinJFinite_eq_cutDownSeries {R:Type*} [CommRing R]
    (a b:ℕ→R) (h depth:ℕ) :
    motzkinJFinite a b h depth=motzkinSeries a (motzkinCutDown b (h+depth+1)) h := by
  induction depth generalizing h with
  | zero =>
    rw [motzkinJFinite,motzkinSeries_inverse]
    simp [motzkinCutDown]
  | succ d ih =>
    rw [motzkinJFinite,motzkinSeries_inverse,ih (h+1)]
    have he:(h+1)+d+1=h+(d+1)+1:=by omega
    have hh:h+1<h+(d+1)+1:=by omega
    simp [he,motzkinCutDown,hh]

/-- The finite fraction with N levels is precisely the genuine weighted sum
over excursions whose actual peak is less than N. Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinJFinite_coeff {R:Type*} [CommRing R] (a b:ℕ→R) (d n:ℕ) :
    PowerSeries.coeff n (motzkinJFinite a b 0 d)=
      ∑ w∈(motzkinExcursions n).filter (fun w=>motzkinPeak 0 w<d+1),
        motzkinWordWeight a b 0 w := by
  rw [motzkinJFinite_eq_cutDownSeries,motzkinSeries_coeff]
  unfold motzkinMoment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  simpa using motzkinWeight_cutDown a b (d+1) 0 (Nat.succ_pos d) w
    ((mem_motzkinExcursions _ _).mp hw).2

/-- True coefficientwise stabilization, including the entire sharp range m<2N. Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinJFinite_stable {R:Type*} [CommRing R] (a b:ℕ→R)
    (d n:ℕ) (hn:n<2*(d+1)) :
    PowerSeries.coeff n (motzkinJFinite a b 0 d)=
      PowerSeries.coeff n (motzkinSeries a b 0) := by
  rw [motzkinJFinite_coeff,motzkinSeries_coeff]
  unfold motzkinMoment
  have hf:(motzkinExcursions n).filter (fun w=>motzkinPeak 0 w<d+1)=motzkinExcursions n:=by
    apply Finset.filter_true_of_mem
    intro w hw
    have hs:=(mem_motzkinExcursions _ _).mp hw
    have hp:=motzkinPeak_twice_le_length_add_start 0 w hs.2
    omega
  rw [hf]

/-- Math Workspace anchor: h-a365f6f929ae13b6 -/
theorem motzkinJFinite_eventually {R:Type*} [CommRing R] (a b:ℕ→R) (n:ℕ) :
    ∃ D:ℕ,∀ d≥D,PowerSeries.coeff n (motzkinJFinite a b 0 d)=
      PowerSeries.coeff n (motzkinSeries a b 0) :=
  ⟨n,fun d hd=>motzkinJFinite_stable a b d n (by omega)⟩

end
end MathLibrary.AnalyticCombinatorics
