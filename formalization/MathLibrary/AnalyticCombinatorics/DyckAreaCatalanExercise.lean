import MathLibrary.AnalyticCombinatorics.DyckAreaFirstReturnExercise
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace MathLibrary.AnalyticCombinatorics
open Finset DyckStep
open scoped BigOperators
noncomputable section

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
abbrev DyckAreaSized (n : ℕ) := {p : DyckWord // p.semilength=n}

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
def DyckAreaPair (n : ℕ) := {p : DyckWord×DyckWord // p.1.semilength+p.2.semilength=n}

/-- The first-return decomposition of a genuine Dyck word, with actual inside and outside words. Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaFirstReturnEquiv (n : ℕ) : DyckAreaSized (n+1) ≃ DyckAreaPair n where
  toFun p := by
    have hn : p.val≠0:=by
      intro h
      have hp:=p.prop
      rw [h,DyckWord.semilength_zero] at hp
      omega
    have hh:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hn
    exact ⟨(p.val.insidePart,p.val.outsidePart),by change p.val.insidePart.semilength+p.val.outsidePart.semilength=n; have hp:=p.prop; omega⟩
  invFun p := ⟨p.val.1.nest+p.val.2,by
    rw [DyckWord.semilength_add,DyckWord.semilength_nest]
    have hp:=p.prop
    omega⟩
  left_inv p := by
    apply Subtype.ext
    have hn : p.val≠0:=by
      intro h
      have hp:=p.prop
      rw [h,DyckWord.semilength_zero] at hp
      omega
    exact DyckWord.nest_insidePart_add_outsidePart hn
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change (p.val.1.nest+p.val.2).insidePart=p.val.1
      rw [DyckWord.insidePart_add DyckWord.nest_ne_zero,DyckWord.insidePart_nest]
    · change (p.val.1.nest+p.val.2).outsidePart=p.val.2
      rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero,DyckWord.outsidePart_nest,zero_add]

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaPairIndex (n : ℕ) (p : DyckAreaPair n) : Fin (n+1) :=
  ⟨p.val.1.semilength,by have hp:=p.prop; omega⟩

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaPairFiberEquiv (n : ℕ) (k : Fin (n+1)) :
    {p : DyckAreaPair n // dyckAreaPairIndex n p=k} ≃
      DyckAreaSized k.val×DyckAreaSized (n-k.val) where
  toFun p := by
    have hk : p.val.val.1.semilength=k.val:=congrArg Fin.val p.prop
    have hp:=p.val.prop
    exact (⟨p.val.val.1,hk⟩,⟨p.val.val.2,by omega⟩)
  invFun p := ⟨⟨(p.1.val,p.2.val),by
    have h1:=p.1.prop
    have h2:=p.2.prop
    have hk:=k.isLt
    change p.1.val.semilength+p.2.val.semilength=n
    omega⟩,by apply Fin.ext; exact p.1.prop⟩
  left_inv p:=by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv p:=by apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
abbrev DyckAreaSplit (n : ℕ) := Σ k : Fin (n+1),DyckAreaSized k.val×DyckAreaSized (n-k.val)

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaSplitEquiv (n : ℕ) : DyckAreaSized (n+1) ≃ DyckAreaSplit n :=
  (dyckAreaFirstReturnEquiv n).trans
    ((Equiv.sigmaFiberEquiv (dyckAreaPairIndex n)).symm.trans
      (Equiv.sigmaCongrRight (dyckAreaPairFiberEquiv n)))

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaSplitEquiv_symm_val (n:ℕ) (p : DyckAreaSplit n) :
    ((dyckAreaSplitEquiv n).symm p).val=p.2.1.val.nest+p.2.2.val:=rfl

/-- Weighted sum over the actual finite set of Dyck words, including the polynomial ring specialization. Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaWeight {R : Type*} [CommSemiring R] (q : R) (n : ℕ) : R :=
  ∑ p : DyckAreaSized n,q^dyckPathReducedArea p.val

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_zero {R : Type*} [CommSemiring R] (q:R) : dyckAreaWeight q 0=1 := by
  classical
  let z : DyckAreaSized 0 := ⟨0,DyckWord.semilength_zero⟩
  unfold dyckAreaWeight
  rw [Finset.sum_eq_single z]
  · change q^dyckPathReducedArea 0=1
    rw [show dyckPathReducedArea 0=0 by decide,pow_zero]
  · intro p _ hp
    exact False.elim (hp (Subtype.ext ((boundedDyck_semilength_zero p.val).1 p.prop)))
  · simp

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_succ {R : Type*} [CommSemiring R] (q:R) (n:ℕ) :
    dyckAreaWeight q (n+1)=∑ k∈range (n+1),q^k*dyckAreaWeight q k*dyckAreaWeight q (n-k) := by
  classical
  calc
    _ = ∑ p:DyckAreaSplit n,q^p.1.val*q^dyckPathReducedArea p.2.1.val*q^dyckPathReducedArea p.2.2.val := by
      unfold dyckAreaWeight
      symm
      apply Fintype.sum_equiv (dyckAreaSplitEquiv n).symm
      intro p
      rw [dyckAreaSplitEquiv_symm_val,dyckPathReducedArea_firstReturn,p.2.1.prop,pow_add,pow_add]
      ac_rfl
    _ = ∑ k:Fin (n+1),q^k.val*dyckAreaWeight q k.val*dyckAreaWeight q (n-k.val) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type]
      simp_rw [←Finset.mul_sum]
      unfold dyckAreaWeight
      rw [←Finset.sum_mul,←Finset.mul_sum]
    _ = _:=Fin.sum_univ_eq_sum_range (fun k=>q^k*dyckAreaWeight q k*dyckAreaWeight q (n-k)) _

/-- Actual Carlitz--Riordan polynomial. Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaPolynomial (n:ℕ) : Polynomial ℕ := dyckAreaWeight Polynomial.X n

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaPolynomial_eval (n q : ℕ) : (dyckAreaPolynomial n).eval q=dyckAreaWeight q n := by
  unfold dyckAreaPolynomial dyckAreaWeight
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_X_pow]

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_one {R : Type*} [CommSemiring R] (q:R) : dyckAreaWeight q 1=1 := by
  rw [show (1:ℕ)=0+1 by rfl,dyckAreaWeight_succ]
  simp [dyckAreaWeight_zero]

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_two {R : Type*} [CommSemiring R] (q:R) : dyckAreaWeight q 2=1+q := by
  rw [show (2:ℕ)=1+1 by rfl,dyckAreaWeight_succ]
  norm_num [Finset.sum_range_succ,dyckAreaWeight_zero,dyckAreaWeight_one]

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_three {R : Type*} [CommSemiring R] (q:R) : dyckAreaWeight q 3=1+2*q+q^2+q^3 := by
  rw [show (3:ℕ)=2+1 by rfl,dyckAreaWeight_succ]
  norm_num [Finset.sum_range_succ,dyckAreaWeight_zero,dyckAreaWeight_one,dyckAreaWeight_two]
  ring

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_four {R : Type*} [CommSemiring R] (q:R) :
    dyckAreaWeight q 4=1+3*q+3*q^2+3*q^3+2*q^4+q^5+q^6 := by
  rw [show (4:ℕ)=3+1 by rfl,dyckAreaWeight_succ]
  norm_num [Finset.sum_range_succ,dyckAreaWeight_zero,dyckAreaWeight_one,dyckAreaWeight_two,dyckAreaWeight_three]
  ring

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaPolynomial_four : dyckAreaPolynomial 4=
    1+3*Polynomial.X+3*Polynomial.X^2+3*Polynomial.X^3+
      2*Polynomial.X^4+Polynomial.X^5+Polynomial.X^6 := dyckAreaWeight_four Polynomial.X

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_at_one (n:ℕ) : dyckAreaWeight (1:ℕ) n=catalan n := by
  unfold dyckAreaWeight
  simp only [one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact DyckWord.card_dyckWord_semilength_eq_catalan n

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_four_at_one : dyckAreaWeight (1:ℕ) 4=14 ∧
    Fintype.card (DyckAreaSized 4)=14 := by
  have h : dyckAreaWeight (1:ℕ) 4=14:=by rw [dyckAreaWeight_four]; norm_num
  exact ⟨h,(DyckWord.card_dyckWord_semilength_eq_catalan 4).trans ((dyckAreaWeight_at_one 4).symm.trans h)⟩

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
def dyckAreaAlternating : ℕ→DyckWord
  | 0=>0
  | n+1=>(0:DyckWord).nest+dyckAreaAlternating n

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaAlternating_size (n:ℕ) : (dyckAreaAlternating n).semilength=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [dyckAreaAlternating,DyckWord.semilength_add,DyckWord.semilength_nest,DyckWord.semilength_zero,ih]; omega

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaAlternating_reduced (n:ℕ) : dyckPathReducedArea (dyckAreaAlternating n)=0 := by
  induction n with
  | zero=>decide
  | succ n ih=>rw [dyckAreaAlternating,dyckPathReducedArea_firstReturn,ih,DyckWord.semilength_zero,show dyckPathReducedArea 0=0 by decide]

/-- A genuine Dyck word has zero reduced area only for the alternating walk. Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaReduced_zero_unique (n:ℕ) (p:DyckWord) (hp:p.semilength=n)
    (hB:dyckPathReducedArea p=0) : p=dyckAreaAlternating n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih=>
    cases n with
    | zero=>exact (boundedDyck_semilength_zero p).1 hp
    | succ n=>
      have hne : p≠0:=by intro he; rw [he,DyckWord.semilength_zero] at hp; omega
      have hsplit:=DyckWord.nest_insidePart_add_outsidePart hne
      have hL:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hne
      have hrec : dyckPathReducedArea p.insidePart+dyckPathReducedArea p.outsidePart+p.insidePart.semilength=0:=by
        rw [←dyckPathReducedArea_firstReturn,hsplit,hB]
      have hi : p.insidePart.semilength=0:=by omega
      have ho : p.outsidePart.semilength=n:=by omega
      have hzi : p.insidePart=0:=(boundedDyck_semilength_zero _).1 hi
      have hzo : p.outsidePart=dyckAreaAlternating n:=ih n (by omega) _ ho (by omega)
      rw [←hsplit,hzi,hzo,dyckAreaAlternating]

/-- Math Workspace anchor: h-9573e3b0683ceab4 -/
theorem dyckAreaWeight_four_at_zero : dyckAreaWeight (0:ℕ) 4=1 ∧
    (dyckAreaAlternating 4).toList=[U,D,U,D,U,D,U,D] ∧
    (dyckAreaAlternating 4).semilength=4 ∧
    (∀ p:DyckAreaSized 4,dyckPathReducedArea p.val=0↔p.val=dyckAreaAlternating 4) := by
  refine ⟨?_,by decide,dyckAreaAlternating_size 4,?_⟩
  · rw [dyckAreaWeight_four]; norm_num
  · intro p
    constructor
    · exact dyckAreaReduced_zero_unique 4 p.val p.prop
    · intro h; rw [h,dyckAreaAlternating_reduced]

end
end MathLibrary.AnalyticCombinatorics
