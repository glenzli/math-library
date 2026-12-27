import MathLibrary.Combinatorics.LatinSquares.OrthogonalArrays
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite affine incidence from a saturated orthogonal array

A line is an actual set of rows defined by fixing one column and one symbol.
The equality case of the column bound supplies the unique line through two points.
-/

namespace MathLibrary.Combinatorics.LatinSquares.AffineIncidence

/-- Abstract incidence axioms for a plane of order `n`, on the indicated set of points. -/
structure IsAffinePlaneOfOrder {P : Type*} (lines : Set (Set P)) (n : ℕ) : Prop where
  order_ge_two : 2 ≤ n
  line_card : ∀ ℓ ∈ lines, Nat.card ℓ = n
  pair_unique : ∀ p q : P, p ≠ q → ∃! ℓ : Set P, ℓ ∈ lines ∧ p ∈ ℓ ∧ q ∈ ℓ
  parallel_unique : ∀ ℓ ∈ lines, ∀ p : P, p ∉ ℓ →
    ∃! m : Set P, m ∈ lines ∧ p ∈ m ∧ Disjoint ℓ m
  noncollinear : ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    ∀ ℓ ∈ lines, ¬ (p ∈ ℓ ∧ q ∈ ℓ ∧ r ∈ ℓ)

variable {R C S : Type*}

/-- The line with column `c` and symbol `s` consists of the corresponding rows. -/
def array_line (A : R → C → S) (label : C × S) : Set R :=
  {r | A r label.1 = label.2}

/-- The actual lines of the array, viewed as subsets of its rows. -/
def array_lines (A : R → C → S) : Set (Set R) := Set.range (array_line A)

/-- The lines in a single column partition all the rows. -/
theorem column_partition (A : R → C → S) (c : C) (r : R) :
    ∃! s : S, r ∈ array_line A (c, s) := by
  exact ⟨A r c, rfl, fun _ hs => hs.symm⟩

theorem same_column_disjoint (A : R → C → S) (c : C) {s t : S} (hst : s ≠ t) :
    Disjoint (array_line A (c, s)) (array_line A (c, t)) := by
  apply Set.disjoint_left.mpr
  intro r hrs hrt
  exact hst (hrs.symm.trans hrt)

/-- The intersection of two different column fibers consists of a single row. -/
theorem different_column_intersection (A : R → C → S) (hA : IsOrthogonalArray A)
    (c d : C) (hcd : c ≠ d) (s t : S) :
    ∃! r : R, r ∈ array_line A (c, s) ∧ r ∈ array_line A (d, t) := by
  obtain ⟨r, hr⟩ := (hA c d hcd).surjective (s, t)
  refine ⟨r, ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩, ?_⟩
  rintro u ⟨hu₁, hu₂⟩
  have hu : (A u c, A u d) = (s, t) := Prod.ext hu₁ hu₂
  exact (hA c d hcd).injective (hu.trans hr.symm)

/-- Reading another column is a bijection from a fixed line to the symbol set. -/
noncomputable def line_symbols (A : R → C → S) (hA : IsOrthogonalArray A)
    (c d : C) (hcd : c ≠ d) (s : S) : array_line A (c, s) ≃ S := by
  apply Equiv.ofBijective (fun r : array_line A (c, s) => A r.val d)
  constructor
  · intro x y heq
    apply Subtype.ext
    exact (hA c d hcd).injective (Prod.ext (x.property.trans y.property.symm) heq)
  · intro t
    obtain ⟨r, hr, -⟩ := different_column_intersection A hA c d hcd s t
    exact ⟨⟨r, hr.1⟩, hr.2⟩

variable [Fintype C] [Fintype S]

theorem array_line_card (A : R → C → S) (hA : IsOrthogonalArray A)
    (hC : 2 ≤ Fintype.card C) (c : C) (s : S) :
    Nat.card (array_line A (c, s)) = Fintype.card S := by
  obtain ⟨d, hd⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
  calc
    Nat.card (array_line A (c, s)) = Nat.card S := Nat.card_congr (line_symbols A hA c d hd.symm s)
    _ = Fintype.card S := Nat.card_eq_fintype_card

/-- With at least two columns and symbols, different labels give different actual lines. -/
theorem array_line_injective (A : R → C → S) (hA : IsOrthogonalArray A)
    (hC : 2 ≤ Fintype.card C) (hS : 2 ≤ Fintype.card S) :
    Function.Injective (array_line A) := by
  have hC' : 1 < Fintype.card C := by omega
  have hS' : 1 < Fintype.card S := by omega
  rintro ⟨c, s⟩ ⟨d, t⟩ heq
  by_cases hcd : c = d
  · subst d
    obtain ⟨e, he⟩ := Fintype.exists_ne_of_one_lt_card hC' c
    obtain ⟨r, hr, -⟩ := different_column_intersection A hA c e he.symm s s
    have hrt : A r c = t := show r ∈ array_line A (c, t) from heq ▸ hr.1
    exact Prod.ext rfl (hr.1.symm.trans hrt)
  · obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card hS' t
    obtain ⟨r, hr, -⟩ := different_column_intersection A hA c d hcd s u
    have hrt : A r d = t := show r ∈ array_line A (d, t) from heq ▸ hr.1
    exact (hu (hr.2.symm.trans hrt)).elim

variable [Fintype R]

theorem array_row_card (A : R → C → S) (hA : IsOrthogonalArray A)
    (hC : 2 ≤ Fintype.card C) : Fintype.card R = Fintype.card S ^ 2 := by
  obtain ⟨c, d, hne⟩ := (Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card C)).exists_pair_ne
  simpa only [Fintype.card_prod, pow_two] using Fintype.card_of_bijective (hA c d hne)

/-- A saturated strength-two, index-one orthogonal array gives an affine plane on its rows. -/
theorem affine_plane_of_orthogonal_array (A : R → C → S) (hA : IsOrthogonalArray A)
    (hS : 2 ≤ Fintype.card S) (full : Fintype.card C = Fintype.card S + 1) :
    IsAffinePlaneOfOrder (array_lines A) (Fintype.card S) := by
  have hC : 2 ≤ Fintype.card C := by omega
  have agreement := (orthogonal_array_column_bound A hA hC hS).2 full
  have unique_through (p q : R) (hpq : p ≠ q) :
      ∃! ℓ : Set R, ℓ ∈ array_lines A ∧ p ∈ ℓ ∧ q ∈ ℓ := by
    obtain ⟨c, hc, only_c⟩ := agreement p q hpq
    let ℓ := array_line A (c, A p c)
    refine ⟨ℓ, ⟨⟨(c, A p c), rfl⟩, rfl, hc.symm⟩, ?_⟩
    rintro _ ⟨⟨⟨d, t⟩, rfl⟩, hp, hq⟩
    have hd : d = c := only_c d (hp.trans hq.symm)
    subst d
    have ht : t = A p c := hp.symm
    subst t
    rfl
  refine ⟨hS, ?_, unique_through, ?_, ?_⟩
  · rintro _ ⟨⟨c, s⟩, rfl⟩
    exact array_line_card A hA hC c s
  · rintro _ ⟨⟨c, s⟩, rfl⟩ p hp
    have hne : s ≠ A p c := fun eq => hp eq.symm
    let ℓ := array_line A (c, A p c)
    refine ⟨ℓ, ⟨⟨(c, A p c), rfl⟩, rfl, same_column_disjoint A c hne⟩, ?_⟩
    rintro _ ⟨⟨⟨d, t⟩, rfl⟩, hm, hdis⟩
    have hd : c = d := by
      by_contra hcd
      obtain ⟨r, hr, -⟩ := different_column_intersection A hA c d hcd s t
      exact Set.disjoint_left.mp hdis hr.1 hr.2
    subst d
    have ht : t = A p c := hm.symm
    subst t
    rfl
  · obtain ⟨c, d, hcd⟩ := (Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card C)).exists_pair_ne
    obtain ⟨s, t, hst⟩ := (Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card S)).exists_pair_ne
    obtain ⟨p, hp, -⟩ := different_column_intersection A hA c d hcd s s
    obtain ⟨q, hq, -⟩ := different_column_intersection A hA c d hcd s t
    obtain ⟨r, hr, -⟩ := different_column_intersection A hA c d hcd t s
    have hpq : p ≠ q := by
      rintro rfl
      exact hst (hp.2.symm.trans hq.2)
    have hpr : p ≠ r := by
      rintro rfl
      exact hst (hp.1.symm.trans hr.1)
    have hqr : q ≠ r := by
      rintro rfl
      exact hst (hq.1.symm.trans hr.1)
    refine ⟨p, q, r, hpq, hpr, hqr, ?_⟩
    rintro ℓ hℓ ⟨hpℓ, hqℓ, hrℓ⟩
    have eq : ℓ = array_line A (c, s) := (unique_through p q hpq).unique
      ⟨hℓ, hpℓ, hqℓ⟩ ⟨⟨(c, s), rfl⟩, hp.1, hq.1⟩
    have hrs : A r c = s := show r ∈ array_line A (c, s) from eq ▸ hrℓ
    exact hst (hrs.symm.trans hr.1)

end MathLibrary.Combinatorics.LatinSquares.AffineIncidence
