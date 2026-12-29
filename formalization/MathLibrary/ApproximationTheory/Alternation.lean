import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Infinite
import MathLibrary.ApproximationTheory.BestPolynomial

/-! # Arbitrary-node alternation and certified best polynomial approximations -/

namespace MathLibrary.ApproximationTheory
open Polynomial ContinuousMap
open scoped BigOperators
noncomputable section

private theorem alternation_denom {n : ℕ} (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (i : Fin (n+2)) :
    (∏ j ∈ Finset.univ.erase i, (v i-v j)) =
      (-1:ℝ)^(n+1-i.val) * (∏ j ∈ Finset.univ.erase i, |v i-v j|) := by
  classical
  calc
    _ = ∏ j ∈ Finset.univ.erase i, ((if i<j then (-1:ℝ) else 1) * |v i-v j|) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : i < j
      · rw [if_pos h,abs_of_neg (sub_neg.mpr (hv h))]
        ring
      · have h' : j < i := lt_of_le_of_ne (le_of_not_gt h) (Finset.mem_erase.mp hj).1
        rw [if_neg h,abs_of_pos (sub_pos.mpr (hv h')),one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite]
      simp only [Finset.prod_const_one,mul_one,Finset.prod_const]
      have hs : ((Finset.univ.erase i).filter (fun j => i<j)) = Finset.Ioi i := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi]
        exact ⟨fun h => h.2,fun h => ⟨ne_of_gt h,h⟩⟩
      rw [hs,Fin.card_Ioi]
      congr 2

private theorem alternation_abs_denom_pos {n : ℕ} (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (i : Fin (n+2)) :
    0 < ∏ j ∈ Finset.univ.erase i, |v i-v j| := by
  apply Finset.prod_pos
  intro j hj
  exact abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 ((hv.injective h).symm)))

private theorem weak_alternating_zero {n : ℕ} (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (P : ℝ[X]) (hP : P.natDegree ≤ n)
    (hs : ∀ i, 0 ≤ (-1:ℝ)^i.val * P.eval (v i)) : P = 0 := by
  classical
  let w (i : Fin (n+2)) := ∏ j ∈ Finset.univ.erase i, |v i-v j|
  have hw (i) : 0 < w i := alternation_abs_denom_pos v hv i
  have hcard : P.degree < (Finset.univ : Finset (Fin (n+2))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hP) (by exact_mod_cast (show n<n+2 by omega))
  have hc := Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=v) hv.injective.injOn hcard
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  have hzero : P.coeff (n+2-1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hzero] at hc
  have eqTerm (i : Fin (n+2)) :
      (-1:ℝ)^(n+1) * (P.eval (v i) / (∏ j ∈ Finset.univ.erase i, (v i-v j))) =
        ((-1:ℝ)^i.val * P.eval (v i)) / w i := by
    rw [alternation_denom v hv i]
    change (-1:ℝ)^(n+1) * (P.eval (v i) / ((-1:ℝ)^(n+1-i.val)*w i)) = _
    have hone : (-1:ℝ)^(n+1) = (-1:ℝ)^i.val * (-1:ℝ)^(n+1-i.val) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hone]
    field_simp
  have hsum : ∑ i : Fin (n+2), ((-1:ℝ)^i.val * P.eval (v i)) / w i = 0 := by
    calc
      _ = ∑ i : Fin (n+2), (-1:ℝ)^(n+1) * (P.eval (v i) / (∏ j ∈ Finset.univ.erase i, (v i-v j))) := by simp only [eqTerm]
      _ = 0 := by rw [← Finset.mul_sum,← hc,mul_zero]
  have hi (i : Fin (n+2)) : ((-1:ℝ)^i.val * P.eval (v i)) / w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (hs i) (hw i).le)).mp hsum i (Finset.mem_univ _)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hv.injective
  · intro i
    rcases (div_eq_zero_iff.mp (hi i)) with hnum|hd
    · exact (mul_eq_zero.mp hnum).resolve_left (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0))
    · exact ((hw i).ne' hd).elim
  · simpa using show P.natDegree<n+2 by omega

def intervalError {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (p : ℝ[X]) : ℝ :=
  ‖f-p.toContinuousMapOn (Set.Icc a b)‖

/-- Actual extrema of the residual at n+2 increasing points.
The points are elements of the entire closed approximation interval. -/
def ResidualAlternation {a b : ℝ} (n : ℕ) (r : C(Set.Icc a b,ℝ)) : Prop :=
  0 < ‖r‖ ∧
  ∃ nodes : Fin (n+2) → Set.Icc a b, StrictMono (fun i => (nodes i).val) ∧
    ∃ σ : ℝ, (σ=1 ∨ σ = -1) ∧
    ∀ i, r (nodes i) = σ*(-1:ℝ)^i.val * ‖r‖

def HasPolynomialAlternation {a b : ℝ} (n : ℕ) (f : C(Set.Icc a b,ℝ)) (p : ℝ[X]) : Prop :=
  ResidualAlternation n (f-p.toContinuousMapOn (Set.Icc a b))


private theorem sign_sq (σ : ℝ) (hσ : σ=1 ∨ σ = -1) (k : ℕ) :
    (σ*(-1:ℝ)^k)^2=1 := by
  rcases hσ with rfl|rfl <;> rw [mul_pow,← pow_mul] <;> norm_num [mul_comm k 2,pow_mul]

/-- Math Workspace anchor: h-cc498ef1be6482e3
The sufficient alternation criterion, strengthened to uniqueness amongst all
polynomials of at most the prescribed degree. No strictness is assumed for
the competing error. -/
theorem polynomial_alternation_sufficient_unique {a b : ℝ} {n : ℕ}
    (f : C(Set.Icc a b, ℝ)) (p : ℝ[X]) (hp : p.natDegree ≤ n)
    (halt : HasPolynomialAlternation n f p) :
    ∀ q : ℝ[X], q.natDegree ≤ n →
      intervalError f p ≤ intervalError f q ∧
      (intervalError f q = intervalError f p ↔ q=p) := by
  obtain ⟨hE,nodes,hnodes,σ,hσ,heq⟩ := halt
  intro q hq
  have hle : intervalError f q ≤ intervalError f p → q=p := by
    intro hcomp
    let P := C σ * (q-p)
    have hdeg : P.natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hq hp))
    have hs (i : Fin (n+2)) : 0 ≤ (-1:ℝ)^i.val * P.eval (nodes i).val := by
      let t := σ*(-1:ℝ)^i.val
      have ht : t^2=1 := sign_sq σ hσ i.val
      have habs : |t|=1 := by
        have hv := sq_abs t
        have hnonneg := abs_nonneg t
        nlinarith
      have hbound := ContinuousMap.norm_coe_le_norm (f-q.toContinuousMapOn (Set.Icc a b)) (nodes i)
      change |f (nodes i)-q.eval (nodes i).val| ≤ intervalError f q at hbound
      have hprod : |t*(f (nodes i)-q.eval (nodes i).val)| ≤ intervalError f p := by
        rw [abs_mul,habs,one_mul]
        exact hbound.trans hcomp
      have herr : f (nodes i)-p.eval (nodes i).val = t*intervalError f p := heq i
      have hmul : t*(f (nodes i)-p.eval (nodes i).val)=intervalError f p := by
        rw [herr,← mul_assoc,← pow_two,ht,one_mul]
      have hp' := le_trans (le_abs_self (t*(f (nodes i)-q.eval (nodes i).val))) hprod
      have H : 0 ≤ t * (q.eval (nodes i).val-p.eval (nodes i).val) := by
        rw [mul_sub]
        linarith
      change 0 ≤ (-1:ℝ)^i.val * (C σ*(q-p)).eval (nodes i).val
      simpa only [t,eval_mul,eval_C,eval_sub,mul_assoc,mul_left_comm σ _] using H
    have hzero : P=0 := weak_alternating_zero (fun i => (nodes i).val) hnodes P hdeg hs
    have hσnz : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (C_ne_zero.mpr hσnz))
  exact ⟨le_of_not_gt (fun h => by rw [hle h.le] at h; exact lt_irrefl _ h),fun h => hle h.le,fun h => by rw [h]⟩


private def orderedSigns (P N : Set ℝ) (m : ℕ) : Prop :=
  ∃ v : Fin m → ℝ, StrictMono v ∧
    ∀ i, (i.val%2=0 → v i∈P) ∧ (i.val%2=1 → v i∈N)

private theorem orderedSigns_prepend {m : ℕ} {P N : Set ℝ} {s : ℝ}
    (hs : s ∈ P) (v : Fin m → ℝ) (hv : StrictMono v)
    (hlt : ∀ i, s < v i)
    (hmem : ∀ i, (i.val%2=0 → v i∈N) ∧ (i.val%2=1 → v i∈P)) :
    orderedSigns P N (m+1) := by
  refine ⟨Fin.cons s v,?_,?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simpa only [Fin.cons_zero,Fin.cons_succ] using hlt j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa only [Fin.cons_succ] using hv (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨fun _ => hs,fun h => by simp at h⟩
    · simp only [Fin.val_succ,Fin.cons_succ]
      exact ⟨fun hj => (hmem j).2 (by omega),fun hj => (hmem j).1 (by omega)⟩

private theorem compact_sign_separator_left (n : ℕ) (P N : Set ℝ)
    (hP : IsCompact P) (hN : IsCompact N) (hd : Disjoint P N)
    (s : ℝ) (hs : s∈P) (hsmin : ∀ x∈P∪N, s≤x)
    (hno : ¬ orderedSigns P N (n+2)) :
    ∃ h : ℝ[X], h.natDegree≤n ∧
      (∀ x∈P, 0<h.eval x) ∧ (∀ x∈N, h.eval x<0) ∧ (∀ x≤s, 0<h.eval x) := by
  induction n generalizing P N s with
  | zero =>
    have hn : N=∅ := by
      by_contra hn
      obtain ⟨t,ht⟩ := Set.nonempty_iff_ne_empty.mpr hn
      have hst : s<t := lt_of_le_of_ne (hsmin t (Or.inr ht))
        (fun he => Set.disjoint_left.mp hd hs (he ▸ ht))
      have ho : orderedSigns P N (0+2) := by
        apply orderedSigns_prepend hs (fun _ : Fin 1 => t)
        · intro i j hij
          have he : i=j := Subsingleton.elim _ _
          exact (lt_irrefl _ (he ▸ hij)).elim
        · exact fun _ => hst
        · intro i
          exact ⟨fun _ => ht,fun h => by omega⟩
      exact hno ho
    refine ⟨1,by simp,fun x hx => by simp,fun x hx => ?_,fun x hx => by simp⟩
    rw [hn] at hx
    exact hx.elim
  | succ n ih =>
    by_cases hne : N.Nonempty
    · obtain ⟨t,ht,htmin⟩ := hN.exists_isMinOn hne continuousOn_id
      have hst : s<t := lt_of_le_of_ne (hsmin t (Or.inr ht))
        (fun he => Set.disjoint_left.mp hd hs (he ▸ ht))
      have htail : ¬ orderedSigns N (P ∩ Set.Ici t) (n+2) := by
        rintro ⟨v,hv,hm⟩
        apply hno
        refine orderedSigns_prepend hs v hv ?_ ?_
        · intro i
          have hi : i.val%2=0 ∨ i.val%2=1 := by omega
          rcases hi with hi|hi
          · exact hst.trans_le (htmin ((hm i).1 hi))
          · exact hst.trans_le ((hm i).2 hi).2
        · intro i
          exact ⟨(hm i).1,fun hi => ((hm i).2 hi).1⟩
      have hDis : Disjoint N (P∩Set.Ici t) :=
        Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hd hy.1 hx)
      obtain ⟨q,hq,hqN,hqP,hqLeft⟩ := ih N (P∩Set.Ici t) hN
        (hP.inter_right isClosed_Ici) hDis t ht
        (fun x hx => hx.elim (fun hn => htmin hn) (fun hp => hp.2)) htail
      have hlNonempty : (P∩Set.Iic t).Nonempty := ⟨s,hs,hst.le⟩
      obtain ⟨l,hl,hlmax⟩ := (hP.inter_right isClosed_Iic).exists_isMaxOn hlNonempty continuousOn_id
      have hlt : l<t := lt_of_le_of_ne hl.2 (fun he => Set.disjoint_left.mp hd hl.1 (he ▸ ht))
      let ξ := (l+t)/2
      have hlξ : l<ξ := by dsimp [ξ]; linarith
      have hξt : ξ<t := by dsimp [ξ]; linarith
      have hξs : s<ξ := (hlmax ⟨hs,hst.le⟩).trans_lt hlξ
      let h := (C ξ-X)*q
      refine ⟨h,?_,?_,?_,?_⟩
      · have hd1 : (C ξ-X : ℝ[X]).natDegree≤1 :=
          (natDegree_sub_le _ _).trans (by simp)
        exact (natDegree_mul_le.trans (add_le_add hd1 hq)).trans (by omega)
      · intro x hx
        change 0 < ((C ξ-X)*q).eval x
        rw [eval_mul,eval_sub,eval_C,eval_X]
        by_cases hxt : x≤t
        · have hxl : x≤l := hlmax ⟨hx,hxt⟩
          exact mul_pos (sub_pos.mpr (hxl.trans_lt hlξ)) (hqLeft x hxt)
        · have htx : t<x := lt_of_not_ge hxt
          exact mul_pos_of_neg_of_neg (sub_neg.mpr (hξt.trans htx)) (hqP x ⟨hx,htx.le⟩)
      · intro x hx
        change ((C ξ-X)*q).eval x < 0
        rw [eval_mul,eval_sub,eval_C,eval_X]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr (hξt.trans_le (htmin hx))) (hqN x hx)
      · intro x hx
        change 0 < ((C ξ-X)*q).eval x
        rw [eval_mul,eval_sub,eval_C,eval_X]
        exact mul_pos (sub_pos.mpr (hx.trans_lt hξs)) (hqLeft x (hx.trans hst.le))
    · have hnil := Set.not_nonempty_iff_eq_empty.mp hne
      refine ⟨1,by simp,fun x hx => by simp,fun x hx => ?_,fun x hx => by simp⟩
      rw [hnil] at hx
      exact hx.elim


private def extremeSet {a b : ℝ} (r : C(Set.Icc a b,ℝ)) (c : ℝ) : Set ℝ :=
  Subtype.val '' {x | r x=c}

private theorem extremeSet_compact {a b : ℝ} (r : C(Set.Icc a b,ℝ)) (c : ℝ) :
    IsCompact (extremeSet r c) := by
  have hcl : IsClosed {x : Set.Icc a b | r x=c} := isClosed_eq r.continuous continuous_const
  exact hcl.isCompact.image continuous_subtype_val

private theorem extremeSet_disjoint {a b : ℝ} (r : C(Set.Icc a b,ℝ)) (E : ℝ) (hE : 0<E) :
    Disjoint (extremeSet r E) (extremeSet r (-E)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxeq⟩ ⟨y,hy,hyeq⟩
  have he : x=y := Subtype.ext (hxeq.trans hyeq.symm)
  change r x=E at hx
  change r y= -E at hy
  rw [← he] at hy
  linarith

private theorem signs_imply_residual_alternation {a b : ℝ} {n : ℕ} (r : C(Set.Icc a b,ℝ))
    (hE : 0<‖r‖) (σ : ℝ) (hσ : σ=1 ∨ σ = -1)
    (ho : orderedSigns (extremeSet r (σ*‖r‖)) (extremeSet r (-(σ*‖r‖))) (n+2)) :
    ResidualAlternation n r := by
  obtain ⟨v,hv,hm⟩ := ho
  have hval (i : Fin (n+2)) :
      ∃ x : Set.Icc a b, x.val=v i ∧ r x=σ*(-1:ℝ)^i.val*‖r‖ := by
    by_cases he : i.val%2=0
    · obtain ⟨x,hx,hv⟩ := (hm i).1 he
      refine ⟨x,hv,?_⟩
      rw [Even.neg_one_pow (Nat.even_iff.mpr he),mul_one]
      exact hx
    · have ho : i.val%2=1 := by omega
      obtain ⟨x,hx,hv⟩ := (hm i).2 ho
      change r x = -(σ*‖r‖) at hx
      refine ⟨x,hv,?_⟩
      rw [Odd.neg_one_pow (Nat.odd_iff.mpr ho),hx]
      ring
  choose x hx hr using hval
  refine ⟨hE,x,?_,σ,hσ,hr⟩
  intro i j hij
  exact (by simpa only [hx] using hv hij)

/-- Math Workspace anchor: h-c37c40a2a6f01c78
If the actual nonzero residual has no n+2 alternating extremal points, a
degree-at-most-n polynomial strictly separates both whole extremal sets.
The construction works with compact extremal sets, not sampled points. -/
theorem residual_extrema_sign_separator {a b : ℝ} {n : ℕ} (hab : a<b)
    (r : C(Set.Icc a b,ℝ)) (hE : 0<‖r‖) (hno : ¬ ResidualAlternation n r) :
    ∃ h : ℝ[X], h.natDegree≤n ∧
      (∀ x : Set.Icc a b, r x=‖r‖ → 0<h.eval x.val) ∧
      (∀ x : Set.Icc a b, r x= -‖r‖ → h.eval x.val<0) := by
  letI : Nonempty (Set.Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  let P := extremeSet r ‖r‖
  let N := extremeSet r (-‖r‖)
  have hP : IsCompact P := extremeSet_compact r _
  have hN : IsCompact N := extremeSet_compact r _
  have hd : Disjoint P N := extremeSet_disjoint r _ hE
  have hPN : (P∪N).Nonempty := by
    obtain ⟨x,hx,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set (Set.Icc a b)).Nonempty)
      ((continuous_abs.comp r.continuous).continuousOn)
    have hle : ‖r‖ ≤ |r x| := (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
      (fun y => by simpa [Real.norm_eq_abs] using hmax (Set.mem_univ y))
    have heq : |r x|=‖r‖ := le_antisymm (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r x) hle
    by_cases hsign : 0 ≤ r x
    · rw [abs_of_nonneg hsign] at heq
      exact ⟨x.val,Or.inl ⟨x,heq,rfl⟩⟩
    · rw [abs_of_neg (lt_of_not_ge hsign)] at heq
      have hneg : r x = -‖r‖ := by linarith
      exact ⟨x.val,Or.inr ⟨x,hneg,rfl⟩⟩
  have hnoPN : ¬ orderedSigns P N (n+2) := by
    intro h
    apply hno
    exact signs_imply_residual_alternation r hE 1 (Or.inl rfl) (by simpa [P,N] using h)
  have hnoNP : ¬ orderedSigns N P (n+2) := by
    intro h
    apply hno
    exact signs_imply_residual_alternation r hE (-1) (Or.inr rfl) (by simpa [P,N,neg_one_mul] using h)
  obtain ⟨s,hs,hmin⟩ := (hP.union hN).exists_isMinOn hPN continuousOn_id
  rcases hs with hs|hs
  · obtain ⟨h,hh,hp,hn,_⟩ := compact_sign_separator_left n P N hP hN hd s hs hmin hnoPN
    exact ⟨h,hh,fun x hx => hp x.val ⟨x,hx,rfl⟩,fun x hx => hn x.val ⟨x,hx,rfl⟩⟩
  · obtain ⟨h,hh,hn,hp,_⟩ := compact_sign_separator_left n N P hN hP hd.symm s hs
      (fun x hx => hmin (Or.symm hx)) hnoNP
    refine ⟨-h,by simpa using hh,?_,?_⟩
    · intro x hx
      simpa using hp x.val ⟨x,hx,rfl⟩
    · intro x hx
      simpa using hn x.val ⟨x,hx,rfl⟩


private theorem compact_uniform_descent {a b : ℝ} (hab : a<b) (r h : C(Set.Icc a b,ℝ))
    (hE : 0<‖r‖) (hs : ∀ x, |r x|=‖r‖ → 0<r x*h x) :
    ∃ t : ℝ, 0<t ∧ ‖r-t•h‖<‖r‖ := by
  letI : Nonempty (Set.Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  let E := ‖r‖
  let M := ‖h‖
  have hM : 0≤M := norm_nonneg _
  have hr (x : Set.Icc a b) : |r x|≤E := by
    simpa [E,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r x
  have hh (x : Set.Icc a b) : |h x|≤M := by
    simpa [M,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h x
  let g (x : Set.Icc a b) := max (E^2-(r x)^2) (r x*h x)
  have gpos (x : Set.Icc a b) : 0<g x := by
    by_cases hlt : |r x|<E
    · have habs : (r x)^2<E^2 := by
        nlinarith [sq_abs (r x),abs_nonneg (r x)]
      exact lt_of_lt_of_le (sub_pos.mpr habs) (le_max_left _ _)
    · have hEq : |r x|=E := le_antisymm (hr x) (le_of_not_gt hlt)
      exact lt_of_lt_of_le (hs x hEq) (le_max_right _ _)
  obtain ⟨x0,hx0,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set (Set.Icc a b)).Nonempty)
    (f:=g) (by
      apply Continuous.continuousOn
      dsimp [g]
      fun_prop)
  let δ := g x0
  have hδ : 0<δ := gpos x0
  have hδle (x : Set.Icc a b) : δ≤g x := hmin (Set.mem_univ x)
  let A := 2*E*M+M^2+1
  have hA : 0<A := by dsimp [A]; positivity
  let t := min 1 (δ/(2*A))
  have ht : 0<t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t≤1 := min_le_left _ _
  have htA : t*A ≤ δ/2 := by
    have hle := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (δ/(2*A))) hA.le
    change t*A≤_ at hle
    have hhA : δ/(2*A)*A=δ/2 := by field_simp
    rwa [hhA] at hle
  refine ⟨t,ht,(ContinuousMap.norm_lt_iff _ hE).mpr (fun x => ?_)⟩
  change |r x-t*h x| < E
  have hrsq : (r x)^2≤E^2 := by nlinarith [hr x,sq_abs (r x),abs_nonneg (r x)]
  have hhsq : (h x)^2≤M^2 := by nlinarith [hh x,sq_abs (h x),abs_nonneg (h x)]
  have hprd : -(E*M) ≤ r x*h x := by
    have habs : |r x*h x|≤E*M := by
      rw [abs_mul]
      exact mul_le_mul (hr x) (hh x) (abs_nonneg _) hE.le
    exact neg_le_of_abs_le habs
  have hMul : -2*(t*(r x*h x)) ≤ 2*(t*(E*M)) := by
    have hb := mul_le_mul_of_nonneg_left hprd ht.le
    linarith
  have hSq : t^2*(h x)^2 ≤ t*M^2 := by
    calc
      _ ≤ t^2*M^2 := mul_le_mul_of_nonneg_left hhsq (sq_nonneg t)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith : t^2≤t) (sq_nonneg M)
  have hAM : M^2≤A := by
    dsimp [A]
    have hh : 0≤E*M := mul_nonneg hE.le hM
    linarith
  have htMs : t*M^2≤δ/2 := (mul_le_mul_of_nonneg_left hAM ht.le).trans htA
  have hsq : (r x-t*h x)^2<E^2 := by
    have hcase := hδle x
    change δ≤max (E^2-(r x)^2) (r x*h x) at hcase
    rcases le_max_iff.mp hcase with hslack|hprod
    · have hpert : 2*(t*(E*M))+t*M^2 ≤ t*A := by
        dsimp [A]
        nlinarith
      nlinarith [hMul,hSq,hpert,htA,hslack]
    · have hhprod := mul_le_mul_of_nonneg_left hprod ht.le
      have his : 0<t*δ := mul_pos ht hδ
      have hts : t^2*(h x)^2≤t*(δ/2) := by
        calc
          _ ≤ t^2*M^2 := mul_le_mul_of_nonneg_left hhsq (sq_nonneg t)
          _ = t*(t*M^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htMs ht.le
      nlinarith [hhprod,hrsq,hts,his]
  have hsabs := sq_abs (r x-t*h x)
  have hnonneg := abs_nonneg (r x-t*h x)
  nlinarith


/-- Best approximation in the actual uniform norm, amongst all permitted real polynomials. -/
def IsBestPolynomial {a b : ℝ} (n : ℕ) (f : C(Set.Icc a b,ℝ)) (p : ℝ[X]) : Prop :=
  p.natDegree≤n ∧ ∀ q : ℝ[X], q.natDegree≤n → intervalError f p ≤ intervalError f q

private theorem best_positive_alternation {a b : ℝ} {n : ℕ} (hab : a<b)
    (f : C(Set.Icc a b,ℝ)) (p : ℝ[X]) (hp : IsBestPolynomial n f p)
    (hE : 0 < intervalError f p) : HasPolynomialAlternation n f p := by
  by_contra hno
  let r := f-p.toContinuousMapOn (Set.Icc a b)
  obtain ⟨h,hd,hpi,hni⟩ := residual_extrema_sign_separator hab r hE hno
  have hSign (x : Set.Icc a b) (hx : |r x|=‖r‖) :
      0<r x*(h.toContinuousMapOn (Set.Icc a b)) x := by
    change 0<r x*h.eval x.val
    by_cases hs : 0≤r x
    · rw [abs_of_nonneg hs] at hx
      have hpos : 0 < r x := by rw [hx]; exact hE
      exact mul_pos hpos (hpi x hx)
    · rw [abs_of_neg (lt_of_not_ge hs)] at hx
      have hr : r x= -‖r‖ := by linarith
      exact mul_pos_of_neg_of_neg (lt_of_not_ge hs) (hni x hr)
  obtain ⟨t,ht,him⟩ := compact_uniform_descent hab r (h.toContinuousMapOn _) hE hSign
  let q := p+Polynomial.C t*h
  have hq : q.natDegree≤n := (natDegree_add_le _ _).trans
    (max_le hp.1 ((natDegree_C_mul_le _ _).trans hd))
  have hmap : q.toContinuousMapOn (Set.Icc a b) =
      p.toContinuousMapOn (Set.Icc a b)+t•h.toContinuousMapOn (Set.Icc a b) := by
    ext x
    simp [q,Polynomial.toContinuousMapOn_apply,Polynomial.eval_add,eval_mul,eval_C]
  have hlt : intervalError f q < intervalError f p := by
    unfold intervalError
    rw [hmap,sub_add_eq_sub_sub]
    exact him
  exact not_lt_of_ge (hp.2 q hq) hlt

/-- Math Workspace anchor: h-c3490c23a23e26ef
Full Chebyshev alternation theorem on a nondegenerate real interval:
there exists exactly one best degree-constrained real polynomial; when the
target is not already in that space, the polynomial is best if and only if
the residual has n+2 alternating extreme points. -/
theorem best_polynomial_alternation {a b : ℝ} (hab : a<b) (n : ℕ)
    (f : C(Set.Icc a b,ℝ)) :
    (∃! p : ℝ[X], IsBestPolynomial n f p) ∧
    ((∀ q : ℝ[X], q.natDegree≤n → f ≠ q.toContinuousMapOn (Set.Icc a b)) →
      ∀ p : ℝ[X], p.natDegree≤n →
        (IsBestPolynomial n f p ↔ HasPolynomialAlternation n f p)) := by
  constructor
  · obtain ⟨p,hp,_,hb⟩ := best_polynomial a b n f
    refine ⟨p,⟨hp,hb⟩,fun q hq => ?_⟩
    have hEq : intervalError f q = intervalError f p :=
      le_antisymm (hq.2 p hp) (hb q hq.1)
    by_cases hz : intervalError f p=0
    · have hp0 : f=p.toContinuousMapOn (Set.Icc a b) :=
        sub_eq_zero.mp (norm_eq_zero.mp hz)
      have hq0 : f=q.toContinuousMapOn (Set.Icc a b) :=
        sub_eq_zero.mp (norm_eq_zero.mp (hEq.trans hz))
      apply eq_of_infinite_eval_eq
      apply (Set.Icc_infinite hab).mono
      intro x hx
      have he := congrArg (fun g : C(Set.Icc a b, ℝ) => g ⟨x,hx⟩) (hq0.symm.trans hp0)
      exact he
    · have hE : 0 < intervalError f p := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have ha := best_positive_alternation hab f p ⟨hp,hb⟩ hE
      exact (polynomial_alternation_sufficient_unique f p hp ha q hq.1).2.mp hEq
  · intro hf p hp
    constructor
    · intro hb
      exact best_positive_alternation hab f p hb (norm_pos_iff.mpr (sub_ne_zero.mpr (hf p hp)))
    · intro ha
      exact ⟨hp,fun q hq => (polynomial_alternation_sufficient_unique f p hp ha q hq).1⟩


/-- The actual piecewise-linear target with a displaced corner. -/
def cornerTarget (c : ℝ) : C(Set.Icc (-1:ℝ) 1,ℝ) :=
  ⟨fun x => |x.val-c|,continuous_abs.comp (continuous_subtype_val.sub continuous_const)⟩

def cornerCandidate (c : ℝ) : ℝ[X] :=
  Polynomial.C (1-(1-c^2)/2) - Polynomial.C c*X

/-- Math Workspace anchor: h-eac26a8c8742c81d
The displaced corner example: 1-cx-(1-c²)/2 is the unique best affine
polynomial for |x-c| on [-1,1]; its error equals (1-c²)/2. The three
extrema -1,c,1 need not be equally spaced. -/
theorem shifted_corner_best_linear (c : ℝ) (hc1 : -1<c) (hc2 : c<1) :
    (cornerCandidate c).natDegree≤1 ∧
    intervalError (cornerTarget c) (cornerCandidate c)=(1-c^2)/2 ∧
    ∀ q : ℝ[X], q.natDegree≤1 →
      (1-c^2)/2 ≤ intervalError (cornerTarget c) q ∧
      (intervalError (cornerTarget c) q=(1-c^2)/2 ↔ q=cornerCandidate c) := by
  let p := cornerCandidate c
  let f := cornerTarget c
  let L := 1-c^2
  have hL : 0<L := by
    have hp := mul_pos (show 0<1-c by linarith) (show 0<1+c by linarith)
    dsimp [L]
    nlinarith
  have hp : p.natDegree≤1 := by
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have evalp (x : ℝ) : p.eval x = 1-c*x-L/2 := by
    simp [p,cornerCandidate,L]
    ring
  have pointbound (x : Set.Icc (-1:ℝ) 1) : 0 ≤ 1-c*x.val-f x ∧ 1-c*x.val-f x≤L := by
    have hx1 := x.property.1
    have hx2 := x.property.2
    change 0≤1-c*x.val-|x.val-c| ∧ 1-c*x.val-|x.val-c|≤L
    by_cases hx : x.val≤c
    · rw [abs_of_nonpos (sub_nonpos.mpr hx)]
      have he : 1-c*x.val-( -(x.val-c)) = (1-c)*(1+x.val) := by ring
      rw [he]
      constructor
      · exact mul_nonneg (by linarith) (by linarith)
      · calc
          _ ≤ (1-c)*(1+c) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = L := by dsimp [L]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
      have he : 1-c*x.val-(x.val-c) = (1+c)*(1-x.val) := by ring
      rw [he]
      constructor
      · exact mul_nonneg (by linarith) (by linarith)
      · calc
          _ ≤ (1+c)*(1-c) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = L := by dsimp [L]; ring
  let left : Set.Icc (-1:ℝ) 1 := ⟨-1,le_rfl,by norm_num⟩
  let middle : Set.Icc (-1:ℝ) 1 := ⟨c,hc1.le,hc2.le⟩
  let right : Set.Icc (-1:ℝ) 1 := ⟨1,by norm_num,le_rfl⟩
  have hleft : f left-p.eval left.val=L/2 := by
    rw [evalp]
    change |(-1:ℝ)-c|-(1-c*(-1)-L/2)=L/2
    rw [abs_of_neg (by linarith)]
    ring
  have hmid : f middle-p.eval middle.val= -(L/2) := by
    rw [evalp]
    change |c-c|-(1-c*c-L/2)= -(L/2)
    simp [L]
    ring
  have hright : f right-p.eval right.val=L/2 := by
    rw [evalp]
    change |1-c|-(1-c*1-L/2)=L/2
    rw [abs_of_pos (by linarith)]
    ring
  have hnorm : intervalError f p=L/2 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by linarith : 0≤L/2)).mpr
      intro x
      change |f x-p.eval x.val|≤L/2
      rw [evalp,abs_le]
      obtain ⟨hlo,hhi⟩ := pointbound x
      constructor <;> linarith
    · have hh := ContinuousMap.norm_coe_le_norm (f-p.toContinuousMapOn _) left
      change |f left-p.eval left.val|≤ intervalError f p at hh
      rw [hleft,abs_of_nonneg (by linarith)] at hh
      exact hh
  have halt : HasPolynomialAlternation 1 f p := by
    change 0< intervalError f p ∧ _
    refine ⟨by rw [hnorm]; linarith,![left,middle,right],?_,1,Or.inl rfl,?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      · exact hc1
      · exact hc2
    · intro i
      change f (![left,middle,right] i)-p.eval (![left,middle,right] i).val=
        1*(-1:ℝ)^i.val*intervalError f p
      rw [hnorm]
      fin_cases i
      · simpa using hleft
      · simpa using hmid
      · simpa using hright
  refine ⟨hp,hnorm,fun q hq => ?_⟩
  have he := polynomial_alternation_sufficient_unique f p hp halt q hq
  rwa [hnorm] at he

end
end MathLibrary.ApproximationTheory
