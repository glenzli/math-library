import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Data.Finset.Basic

namespace MathLibrary.Logic.BoundedAbsoluteness

universe u

/-- The bounded set-theoretic language. Variables are names in ℕ; the two
atomic relations are actual equality and membership. Each bounded quantifier
requires its bound variable to differ from the bound-set variable. -/
inductive Formula where
  | equal : ℕ → ℕ → Formula
  | member : ℕ → ℕ → Formula
  | top : Formula
  | bot : Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  | existsIn (z y : ℕ) (different : z ≠ y) : Formula → Formula
  | forallIn (z y : ℕ) (different : z ≠ y) : Formula → Formula

/-- Free names of a finite formula: the bounding set name is free at that
quantifier, and occurrences of the bound name in its body are removed. -/
def freeVars : Formula → Finset ℕ
  | .equal x y | .member x y => {x,y}
  | .top | .bot => ∅
  | .neg p => freeVars p
  | .conj p q | .disj p q | .impl p q | .iff p q => freeVars p ∪ freeVars q
  | .existsIn z y _ p | .forallIn z y _ p => insert y ((freeVars p).erase z)

/-- Actual realization in a domain D, restricting each quantifier to D;
atomic membership is always the membership relation of Mathlib's ZFSet. -/
def Realize (D : ZFSet.{u} → Prop) (s : ℕ → ZFSet.{u}) : Formula → Prop
  | .equal x y => s x = s y
  | .member x y => s x ∈ s y
  | .top => True
  | .bot => False
  | .neg p => ¬ Realize D s p
  | .conj p q => Realize D s p ∧ Realize D s q
  | .disj p q => Realize D s p ∨ Realize D s q
  | .impl p q => Realize D s p → Realize D s q
  | .iff p q => Realize D s p ↔ Realize D s q
  | .existsIn z y _ p => ∃ a : ZFSet.{u}, D a ∧ a ∈ s y ∧ Realize D (Function.update s z a) p
  | .forallIn z y _ p => ∀ a : ZFSet.{u}, D a → a ∈ s y → Realize D (Function.update s z a) p

/-- Ambient realization, with no restriction on the bound elements of sets. -/
def Ambient (s : ℕ → ZFSet.{u}) (p : Formula) : Prop := Realize (fun _ => True) s p

/-- Realization in M, restricting every quantified witness to M. -/
def Relativized (M : ZFSet.{u}) (s : ℕ → ZFSet.{u}) (p : Formula) : Prop :=
  Realize (fun a => a ∈ M) s p

/-- All free parameters lie in M; names not free in the formula are unrestricted. -/
def Admissible (M : ZFSet.{u}) (s : ℕ → ZFSet.{u}) (p : Formula) : Prop :=
  ∀ x ∈ freeVars p, s x ∈ M

private theorem update_admissible {M : ZFSet.{u}} {s : ℕ → ZFSet.{u}}
    {p : Formula} {z y : ℕ} {a : ZFSet.{u}}
    (hs : ∀ x ∈ insert y ((freeVars p).erase z), s x ∈ M) (ha : a ∈ M) :
    Admissible M (Function.update s z a) p := by
  intro x hx
  by_cases he : x = z
  · subst x
    simpa using ha
  · rw [Function.update_of_ne he]
    exact hs x (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he,hx⟩)))

/-- Math Workspace anchor: h-2e7fb99bb78f5664
For any bounded formula and transitive set M, with precisely the free
parameters in M, ambient and relativized realization are equivalent. -/
theorem bounded_absoluteness (M : ZFSet.{u}) (hM : M.IsTransitive)
    (p : Formula) (s : ℕ → ZFSet.{u}) (hs : Admissible M s p) :
    Ambient s p ↔ Relativized M s p := by
  induction p generalizing s with
  | equal x y => rfl
  | member x y => rfl
  | top => rfl
  | bot => rfl
  | neg p ih =>
    change ¬ Ambient s p ↔ ¬ Relativized M s p
    exact not_congr (ih s hs)
  | conj p q ihp ihq =>
    change (Ambient s p ∧ Ambient s q) ↔ (Relativized M s p ∧ Relativized M s q)
    exact and_congr (ihp s (fun x hx => hs x (Finset.mem_union.mpr (Or.inl hx))))
      (ihq s (fun x hx => hs x (Finset.mem_union.mpr (Or.inr hx))))
  | disj p q ihp ihq =>
    change (Ambient s p ∨ Ambient s q) ↔ (Relativized M s p ∨ Relativized M s q)
    exact or_congr (ihp s (fun x hx => hs x (Finset.mem_union.mpr (Or.inl hx))))
      (ihq s (fun x hx => hs x (Finset.mem_union.mpr (Or.inr hx))))
  | impl p q ihp ihq =>
    change (Ambient s p → Ambient s q) ↔ (Relativized M s p → Relativized M s q)
    exact imp_congr (ihp s (fun x hx => hs x (Finset.mem_union.mpr (Or.inl hx))))
      (ihq s (fun x hx => hs x (Finset.mem_union.mpr (Or.inr hx))))
  | iff p q ihp ihq =>
    change (Ambient s p ↔ Ambient s q) ↔ (Relativized M s p ↔ Relativized M s q)
    exact iff_congr (ihp s (fun x hx => hs x (Finset.mem_union.mpr (Or.inl hx))))
      (ihq s (fun x hx => hs x (Finset.mem_union.mpr (Or.inr hx))))
  | existsIn z y different p ih =>
    have hy : s y ∈ M := hs y (Finset.mem_insert_self _ _)
    change (∃ a : ZFSet.{u}, True ∧ a ∈ s y ∧ Ambient (Function.update s z a) p) ↔
      (∃ a : ZFSet.{u}, a ∈ M ∧ a ∈ s y ∧ Relativized M (Function.update s z a) p)
    constructor
    · rintro ⟨a, _, ha, hp⟩
      have hMa : a ∈ M := hM.mem_trans ha hy
      exact ⟨a,hMa,ha,(ih _ (update_admissible hs hMa)).mp hp⟩
    · rintro ⟨a,hMa,ha,hp⟩
      exact ⟨a,trivial,ha,(ih _ (update_admissible hs hMa)).mpr hp⟩
  | forallIn z y different p ih =>
    have hy : s y ∈ M := hs y (Finset.mem_insert_self _ _)
    change (∀ a : ZFSet.{u}, True → a ∈ s y → Ambient (Function.update s z a) p) ↔
      (∀ a : ZFSet.{u}, a ∈ M → a ∈ s y → Relativized M (Function.update s z a) p)
    constructor
    · intro h a hMa ha
      exact (ih _ (update_admissible hs hMa)).mp (h a trivial ha)
    · intro h a _ ha
      have hMa : a ∈ M := hM.mem_trans ha hy
      exact (ih _ (update_admissible hs hMa)).mpr (h a hMa ha)

end MathLibrary.Logic.BoundedAbsoluteness
