import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Tactic.Linarith

/-!
# Finite bottleneck budgets and composition

An indexed family of intervals records multiplicities by keeping distinct labels for equal
endpoints. These definitions work for any indexing type. A finite type gives a finite barcode.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability

/-- A nonempty real half-open interval, possibly with infinite death. -/
structure Interval where
  birth : ℝ
  death : WithTop ℝ
  nonempty : (birth : WithTop ℝ) < death

universe u v w

variable {ι : Type u} {κ : Type v} {τ : Type w}

/-- Retain the labels of the nonempty intervals from a family of raw endpoints. -/
def NonemptyLabels (birth : ι → ℝ) (death : ι → WithTop ℝ) :=
  {i : ι // (birth i : WithTop ℝ) < death i}

/-- The interval associated with a retained label. -/
def intervalAt {birth : ι → ℝ} {death : ι → WithTop ℝ} (i : NonemptyLabels birth death) :
    Interval :=
  ⟨birth i.val, death i.val, i.property⟩

namespace Interval

/-- Finite pairs use the maximum endpoint change; mixed pairs have infinite cost.

Math Workspace anchor: h-485c5ec1314e5c08 -/
noncomputable def pairCost (I J : Interval) : WithTop ℝ :=
  WithTop.recTopCoe
    (WithTop.recTopCoe ((|I.birth - J.birth| : ℝ) : WithTop ℝ) (fun _ => ⊤) J.death)
    (fun d => WithTop.recTopCoe ⊤
      (fun e => ((max |I.birth - J.birth| |d - e| : ℝ) : WithTop ℝ)) J.death)
    I.death

/-- Discarding a finite interval costs half its length; discarding an infinite one costs infinity.

Math Workspace anchor: h-485c5ec1314e5c08 -/
noncomputable def diagonalCost (I : Interval) : WithTop ℝ :=
  WithTop.recTopCoe ⊤ (fun d => (((d - I.birth) / 2 : ℝ) : WithTop ℝ)) I.death

theorem pairCost_comm (I J : Interval) : I.pairCost J = J.pairCost I := by
  cases hI : I.death using WithTop.recTopCoe <;> cases hJ : J.death using WithTop.recTopCoe <;>
    simp [pairCost, hI, hJ, abs_sub_comm]

/-- If both endpoints move at most `a`, then half the length changes by at most `a`. -/
theorem halfLength_sub_abs_le {b d b' d' a : ℝ}
    (hb : |b - b'| ≤ a) (hd : |d - d'| ≤ a) :
    |(d - b) / 2 - (d' - b') / 2| ≤ a := by
  rw [abs_le] at hb hd ⊢
  constructor <;> linarith [hb.1, hb.2, hd.1, hd.2]

/-- The distance to every diagonal point is at least half the interval length.

Math Workspace anchor: h-485c5ec1314e5c08 -/
theorem halfLength_le_diagonal_distance (b d t : ℝ) :
    (d - b) / 2 ≤ max |b - t| |d - t| := by
  have h := halfLength_sub_abs_le (le_max_left |b - t| |d - t|) (le_max_right |b - t| |d - t|)
  exact (le_abs_self ((d - b) / 2)).trans (by simpa using h)

/-- The midpoint attains the cost of discarding a finite interval.

Math Workspace anchor: h-485c5ec1314e5c08 -/
theorem midpoint_diagonal_distance {b d : ℝ} (h : b ≤ d) :
    max |b - (b + d) / 2| |d - (b + d) / 2| = (d - b) / 2 := by
  have h_left : b - (b + d) / 2 = -((d - b) / 2) := by linarith
  have h_right : d - (b + d) / 2 = (d - b) / 2 := by linarith
  rw [h_left, h_right, abs_neg, abs_of_nonneg (by linarith), max_self]

/-- Math Workspace anchor: h-fc77e6f3eae32c8c -/
theorem pairCost_le_add {I J K : Interval} {a b : ℝ}
    (first : I.pairCost J ≤ (a : WithTop ℝ)) (second : J.pairCost K ≤ (b : WithTop ℝ)) :
    I.pairCost K ≤ ((a + b : ℝ) : WithTop ℝ) := by
  cases hI : I.death using WithTop.recTopCoe <;>
    cases hJ : J.death using WithTop.recTopCoe <;>
    cases hK : K.death using WithTop.recTopCoe <;>
    simp_all [pairCost, -WithTop.coe_add]
  · exact (abs_sub_le _ _ _).trans (add_le_add first second)
  · exact ⟨(abs_sub_le _ _ _).trans (add_le_add first.1 second.1),
      (abs_sub_le _ _ _).trans (add_le_add first.2 second.2)⟩

/-- A matched interval can be discarded if its partner can be, at the sum of the two budgets.

Math Workspace anchor: h-fc77e6f3eae32c8c -/
theorem diagonalCost_le_add_of_pair {I J : Interval} {a b : ℝ}
    (paired : I.pairCost J ≤ (a : WithTop ℝ)) (discarded : J.diagonalCost ≤ (b : WithTop ℝ)) :
    I.diagonalCost ≤ ((a + b : ℝ) : WithTop ℝ) := by
  cases hI : I.death using WithTop.recTopCoe <;>
    cases hJ : J.death using WithTop.recTopCoe <;>
    simp_all [pairCost, diagonalCost, -WithTop.coe_add]
  have length := (abs_le.mp (halfLength_sub_abs_le paired.1 paired.2)).2
  linarith

/-- A pair at a finite budget has either two finite deaths or two infinite deaths. -/
theorem top_iff_of_pairCost_le {I J : Interval} {a : ℝ}
    (h : I.pairCost J ≤ (a : WithTop ℝ)) : I.death = ⊤ ↔ J.death = ⊤ := by
  cases hI : I.death using WithTop.recTopCoe <;>
    cases hJ : J.death using WithTop.recTopCoe <;> simp_all [pairCost]

theorem death_ne_top_of_diagonalCost_le {I : Interval} {a : ℝ}
    (h : I.diagonalCost ≤ (a : WithTop ℝ)) : I.death ≠ ⊤ := by
  intro e
  simp [diagonalCost, e] at h

end Interval

/-- A partial bijection on labels, expressed by a relation that is single-valued in both directions.

Math Workspace anchor: h-485c5ec1314e5c08 -/
structure PartialMatching (ι κ : Type*) where
  pairs : ι → κ → Prop
  left_unique : ∀ ⦃i i' j⦄, pairs i j → pairs i' j → i = i'
  right_unique : ∀ ⦃i j j'⦄, pairs i j → pairs i j' → j = j'

namespace PartialMatching

/-- Reverse the two sides of a matching. -/
def symm (M : PartialMatching ι κ) : PartialMatching κ ι where
  pairs j i := M.pairs i j
  left_unique := by
    intro _ _ _ h h'
    exact M.right_unique h h'
  right_unique := by
    intro _ _ _ h h'
    exact M.left_unique h h'

/-- Compose matchings through a common middle label. -/
def trans (M : PartialMatching ι κ) (N : PartialMatching κ τ) : PartialMatching ι τ where
  pairs i l := ∃ j, M.pairs i j ∧ N.pairs j l
  left_unique := by
    rintro i i' l ⟨j, hM, hN⟩ ⟨j', hM', hN'⟩
    have e := N.left_unique hN hN'
    subst j'
    exact M.left_unique hM hM'
  right_unique := by
    rintro i l l' ⟨j, hM, hN⟩ ⟨j', hM', hN'⟩
    have e := M.right_unique hM hM'
    subst j'
    exact N.right_unique hN hN'

/-- Match equal labels surviving in two subfamilies of the same indexing type. -/
def onLabels (left right : ι → Prop) :
    PartialMatching (Subtype left) (Subtype right) where
  pairs i j := i.val = j.val
  left_unique := by
    intro i i' j h h'
    exact Subtype.ext (Eq.trans h (Eq.symm h'))
  right_unique := by
    intro i j j' h h'
    exact Subtype.ext (Eq.trans (Eq.symm h) h')

/-- A left label is matched precisely when that label survives on the right. -/
theorem onLabels_exists_right (left right : ι → Prop) (i : Subtype left) :
    (∃ j, (onLabels left right).pairs i j) ↔ right i.val := by
  constructor
  · rintro ⟨j, h⟩
    change i.val = j.val at h
    rw [h]
    exact j.property
  · intro h
    exact ⟨⟨i.val, h⟩, rfl⟩

/-- A right label is matched precisely when that label survives on the left. -/
theorem onLabels_exists_left (left right : ι → Prop) (j : Subtype right) :
    (∃ i, (onLabels left right).pairs i j) ↔ left j.val := by
  constructor
  · rintro ⟨i, h⟩
    change i.val = j.val at h
    rw [← h]
    exact i.property
  · intro h
    exact ⟨⟨j.val, h⟩, rfl⟩

/-- A nonnegative real budget bounds every matched cost and every unmatched diagonal cost. -/
structure WithinBudget (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval)
    (a : ℝ) : Prop where
  nonnegative : 0 ≤ a
  matched : ∀ ⦃i j⦄, M.pairs i j → (A i).pairCost (B j) ≤ (a : WithTop ℝ)
  left_unmatched : ∀ i, (¬ ∃ j, M.pairs i j) → (A i).diagonalCost ≤ (a : WithTop ℝ)
  right_unmatched : ∀ j, (¬ ∃ i, M.pairs i j) → (B j).diagonalCost ≤ (a : WithTop ℝ)

namespace WithinBudget

variable {A : ι → Interval} {B : κ → Interval} {C : τ → Interval}
variable {M : PartialMatching ι κ} {N : PartialMatching κ τ} {a b : ℝ}

/-- Reversing a matching preserves its finite budget. -/
theorem symm (h : M.WithinBudget A B a) : M.symm.WithinBudget B A a := by
  refine ⟨h.nonnegative, ?_, h.right_unmatched, h.left_unmatched⟩
  intro j i paired
  rw [Interval.pairCost_comm]
  exact h.matched paired

/-- An infinite bar on the left must match an infinite bar on the right. -/
theorem match_infinite_left (h : M.WithinBudget A B a) (i : ι) (hi : (A i).death = ⊤) :
    ∃ j, M.pairs i j ∧ (B j).death = ⊤ := by
  have exists_partner : ∃ j, M.pairs i j := by
    by_contra absent
    exact Interval.death_ne_top_of_diagonalCost_le (h.left_unmatched i absent) hi
  obtain ⟨j, paired⟩ := exists_partner
  exact ⟨j, paired, (Interval.top_iff_of_pairCost_le (h.matched paired)).mp hi⟩

/-- The same prohibition on discarding infinite bars holds on the right. -/
theorem match_infinite_right (h : M.WithinBudget A B a) (j : κ) (hj : (B j).death = ⊤) :
    ∃ i, M.pairs i j ∧ (A i).death = ⊤ :=
  h.symm.match_infinite_left j hj

/-- Composing two finite-budget matchings costs at most the sum of their budgets.

Math Workspace anchor: h-fc77e6f3eae32c8c -/
theorem trans (first : M.WithinBudget A B a) (second : N.WithinBudget B C b) :
    (M.trans N).WithinBudget A C (a + b) := by
  refine ⟨add_nonneg first.nonnegative second.nonnegative, ?_, ?_, ?_⟩
  · rintro i l ⟨j, hM, hN⟩
    exact Interval.pairCost_le_add (first.matched hM) (second.matched hN)
  · intro i absent
    by_cases exists_partner : ∃ j, M.pairs i j
    · obtain ⟨j, paired⟩ := exists_partner
      have middle_absent : ¬ ∃ l, N.pairs j l := by
        rintro ⟨l, next⟩
        exact absent ⟨l, j, paired, next⟩
      exact Interval.diagonalCost_le_add_of_pair (first.matched paired)
        (second.left_unmatched j middle_absent)
    · exact (first.left_unmatched i exists_partner).trans
        (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right second.nonnegative))
  · intro l absent
    by_cases exists_partner : ∃ j, N.pairs j l
    · obtain ⟨j, paired⟩ := exists_partner
      have middle_absent : ¬ ∃ i, M.pairs i j := by
        rintro ⟨i, prev⟩
        exact absent ⟨i, j, prev, paired⟩
      have reverse := second.symm.matched paired
      have cost := Interval.diagonalCost_le_add_of_pair reverse
        (first.right_unmatched j middle_absent)
      simpa only [add_comm b a] using cost
    · exact (second.right_unmatched l exists_partner).trans
        (WithTop.coe_le_coe.mpr (le_add_of_nonneg_left first.nonnegative))

end WithinBudget

end PartialMatching

/-- Existence of a matching at a specified finite budget. -/
def HasMatching (A : ι → Interval) (B : κ → Interval) (a : ℝ) : Prop :=
  ∃ M : PartialMatching ι κ, M.WithinBudget A B a

/-- A finite budget is attainable in either direction. -/
theorem HasMatching.symm {A : ι → Interval} {B : κ → Interval} {a : ℝ}
    (h : HasMatching A B a) : HasMatching B A a := by
  obtain ⟨M, bound⟩ := h
  exact ⟨M.symm, bound.symm⟩

/-- The triangle inequality at the level of finite matching budgets.

Math Workspace anchor: h-fc77e6f3eae32c8c -/
theorem HasMatching.trans {A : ι → Interval} {B : κ → Interval} {C : τ → Interval}
    {a b : ℝ} (first : HasMatching A B a) (second : HasMatching B C b) :
    HasMatching A C (a + b) := by
  obtain ⟨M, hM⟩ := first
  obtain ⟨N, hN⟩ := second
  exact ⟨M.trans N, hM.trans hN⟩

end MathLibrary.Topology.PersistenceStability
