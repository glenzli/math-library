import Mathlib.Data.Rat.Encodable
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MathLibrary.Logic.CountabilityExamples

open Set
open scoped Classical

def triangle (n : ℕ) : ℕ := n*(n+1)/2

def cantorNumber (a b : ℕ) : ℕ := triangle (a+b)+a

theorem triangle_succ (n : ℕ) : triangle (n+1) = triangle n+n+1 := by
  unfold triangle
  have h : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  rw [h]
  omega

theorem triangle_strict : StrictMono triangle := strictMono_nat_of_lt_succ fun n => by
  rw [triangle_succ]
  omega

theorem number_bounds (a b : ℕ) :
    triangle (a+b) ≤ cantorNumber a b ∧ cantorNumber a b < triangle (a+b+1) := by
  unfold cantorNumber
  rw [triangle_succ]
  omega

theorem number_injective : Function.Injective (fun p : ℕ × ℕ => cantorNumber p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change cantorNumber a b = cantorNumber c d at he
  have h1 := number_bounds a b
  have h2 := number_bounds c d
  have hs : a+b = c+d := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have ht := triangle_strict.monotone (show a+b+1 ≤ c+d by omega)
      omega
    · have ht := triangle_strict.monotone (show c+d+1 ≤ a+b by omega)
      omega
  have h : a=c := by
    change triangle (a+b)+a = triangle (c+d)+c at he
    rw [hs] at he
    omega
  exact Prod.ext h (by omega)

theorem no_row_before_point (g : ℕ × ℕ → ℕ) (hg : Function.Injective g) :
    ¬ ∀ j : ℕ, g (0,j) < g (1,0) := by
  intro h
  let m := g (1,0)
  let f (j : Fin (m+1)) : Fin m := ⟨g (0,j.val),h j.val⟩
  have hf : Function.Injective f := by
    intro a b he
    have ha : (0,a.val) = (0,b.val) := hg (congrArg Fin.val he)
    exact Fin.ext (congrArg Prod.snd ha)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

/-- Math Workspace anchor: h-9020fcb917967bb9

 Actual triangular pairing values, a genuinely unique inverse at 47,
and the finite pigeonhole obstruction to row-first numbering. -/
theorem cantor_number_example :
    cantorNumber 3 4 = 31 ∧
    (∃! p : ℕ × ℕ, cantorNumber p.1 p.2 = 47) ∧ cantorNumber 2 7 = 47 ∧
    (∀ p : ℕ × ℕ, cantorNumber p.1 p.2 = 47 → p = (2,7)) ∧
    (∀ g : ℕ × ℕ → ℕ, Function.Injective g → ¬ ∀ j : ℕ, g (0,j) < g (1,0)) := by
  have hpair : cantorNumber 2 7 = 47 := by decide
  refine ⟨by decide,⟨(2,7),hpair,?_⟩,hpair,?_,no_row_before_point⟩
  · intro p hp
    exact number_injective (hp.trans hpair.symm)
  · intro p hp
    exact number_injective (hp.trans hpair.symm)

abbrev RationalInterval (a b : ℚ) := {x : ℚ // a < x ∧ x < b}

noncomputable def rationalPoint (a b : ℚ) (h : a < b) (n : ℕ) : RationalInterval a b :=
    ⟨a+(b-a)/((n:ℚ)+2),by
      constructor
      · have hp : 0 < (b-a)/((n:ℚ)+2) := div_pos (sub_pos.mpr h) (by positivity)
        linarith
      · have hp : (b-a)/((n:ℚ)+2) < b-a := by
          apply div_lt_self (sub_pos.mpr h)
          have hn : (0 : ℚ) ≤ (n:ℚ) := by positivity
          linarith
        linarith⟩

theorem rationalPoint_injective (a b : ℚ) (h : a < b) :
    Function.Injective (rationalPoint a b h) := by
  have han : StrictAnti (fun n : ℕ => a+(b-a)/((n:ℚ)+2)) := by
    intro n m hnm
    change a+(b-a)/((m:ℚ)+2) < a+(b-a)/((n:ℚ)+2)
    apply add_lt_add_right
    apply div_lt_div_of_pos_left (sub_pos.mpr h) (by positivity)
    exact add_lt_add_left (by exact_mod_cast hnm) 2
  intro n m he
  exact han.injective (congrArg Subtype.val he)

theorem rationalInterval_no_mono (a b : ℚ) :
    ¬ ∃ f : ℕ → RationalInterval a b, StrictMono f ∧ Function.Surjective f := by
  rintro ⟨f,hm,hs⟩
  let x := (f 0).1
  have hax : a < x := (f 0).2.1
  have hxb : x < b := (f 0).2.2
  let y : RationalInterval a b := ⟨(a+x)/2,by constructor <;> linarith⟩
  obtain ⟨n,hn⟩ := hs y
  have hl : (f 0).1 ≤ (f n).1 := hm.monotone (Nat.zero_le n)
  rw [hn] at hl
  change x ≤ (a+x)/2 at hl
  linarith

/-- Math Workspace anchor: h-41760c490770a0ac

 Actual open rational intervals: empty exactly in the nonpositive case,
otherwise countably infinite, but never strictly increasingly enumerated. -/
theorem rational_interval_example (a b : ℚ) :
    (IsEmpty (RationalInterval a b) ↔ b ≤ a) ∧
    (Finite (RationalInterval a b) ↔ b ≤ a) ∧
    (Nonempty (ℕ ≃ RationalInterval a b) ↔ a < b) ∧
    (∀ h : a < b, Function.Injective (rationalPoint a b h)) ∧
    ¬ ∃ f : ℕ → RationalInterval a b, StrictMono f ∧ Function.Surjective f := by
  have hfinite (h : b ≤ a) : IsEmpty (RationalInterval a b) :=
    ⟨fun x => (not_lt_of_ge h) (x.2.1.trans x.2.2)⟩
  have hinfinite (h : a < b) : Infinite (RationalInterval a b) :=
    Infinite.of_injective (rationalPoint a b h) (rationalPoint_injective a b h)
  refine ⟨?_,?_,?_,rationalPoint_injective a b,rationalInterval_no_mono a b⟩
  · constructor
    · intro h
      by_contra hh
      exact h.false (rationalPoint a b (lt_of_not_ge hh) 0)
    · exact hfinite
  · constructor
    · intro h
      by_contra hh
      letI := hinfinite (lt_of_not_ge hh)
      exact h.false
    · intro h
      letI : IsEmpty (RationalInterval a b) := hfinite h
      infer_instance
  · constructor
    · rintro ⟨e⟩
      exact (e 0).2.1.trans (e 0).2.2
    · intro h
      obtain ⟨g,hg⟩ := exists_injective_nat (RationalInterval a b)
      exact Function.Embedding.antisymm ⟨rationalPoint a b h,rationalPoint_injective a b h⟩ ⟨g,hg⟩

/-- The exact three-residue diagonal set, with dedicated infinitely many
members and nonmembers. No assumption that the list is injective. -/
def thickDiagonal (S : ℕ → Set ℕ) : Set ℕ :=
  {x | (∃ n : ℕ, x=3*n) ∨ ∃ n : ℕ, x=3*n+1 ∧ 3*n+1 ∉ S n}

theorem diagonal_mod0 (S : ℕ → Set ℕ) (n : ℕ) : 3*n ∈ thickDiagonal S :=
  Or.inl ⟨n,rfl⟩

theorem diagonal_mod1 (S : ℕ → Set ℕ) (n : ℕ) :
    3*n+1 ∈ thickDiagonal S ↔ 3*n+1 ∉ S n := by
  constructor
  · rintro (⟨m,hm⟩|⟨m,hm,hs⟩)
    · omega
    · have he : n=m := by omega
      simpa [he] using hs
  · intro h
    exact Or.inr ⟨n,rfl,h⟩

theorem diagonal_mod2 (S : ℕ → Set ℕ) (n : ℕ) : 3*n+2 ∉ thickDiagonal S := by
  rintro (⟨m,hm⟩|⟨m,hm,_⟩) <;> omega

theorem diagonal_avoids (S : ℕ → Set ℕ) (n : ℕ) : thickDiagonal S ≠ S n := by
  intro h
  have hh := diagonal_mod1 S n
  rw [h] at hh
  tauto

def diagonalEmbedding (S : ℕ → Set ℕ) : ℕ ↪ ↥(thickDiagonal S) where
  toFun n := ⟨3*n,diagonal_mod0 S n⟩
  inj' := by intro n m h; have he := congrArg Subtype.val h; change 3*n = 3*m at he; omega

def complementEmbedding (S : ℕ → Set ℕ) : ℕ ↪ ↥(thickDiagonal S)ᶜ where
  toFun n := ⟨3*n+2,diagonal_mod2 S n⟩
  inj' := by intro n m h; have he := congrArg Subtype.val h; change 3*n+2 = 3*m+2 at he; omega

/-- Math Workspace anchor: h-5b934c6d0c43a9f7

 Every listed subset is missed, and both genuine subsets are countably
infinite, by reciprocal embeddings and Cantor–Bernstein. -/
theorem thick_diagonal_example (S : ℕ → Set ℕ) :
    (∀ n, 3*n ∈ thickDiagonal S) ∧
    (∀ n, 3*n+1 ∈ thickDiagonal S ↔ 3*n+1 ∉ S n) ∧
    (∀ n, 3*n+2 ∉ thickDiagonal S) ∧
    (∀ n, thickDiagonal S ≠ S n) ∧
    Nonempty (ℕ ≃ ↥(thickDiagonal S)) ∧
    Nonempty (ℕ ≃ ↥(thickDiagonal S)ᶜ) := by
  exact ⟨diagonal_mod0 S,diagonal_mod1 S,diagonal_mod2 S,diagonal_avoids S,
    Function.Embedding.antisymm (diagonalEmbedding S) ⟨Subtype.val,Subtype.val_injective⟩,
    Function.Embedding.antisymm (complementEmbedding S) ⟨Subtype.val,Subtype.val_injective⟩⟩

end MathLibrary.Logic.CountabilityExamples

#print axioms MathLibrary.Logic.CountabilityExamples.cantor_number_example
#print axioms MathLibrary.Logic.CountabilityExamples.rational_interval_example
#print axioms MathLibrary.Logic.CountabilityExamples.thick_diagonal_example
