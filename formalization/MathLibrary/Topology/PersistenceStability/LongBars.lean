import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long finite bars under a bounded bottleneck matching

The subtype of long labels retains multiplicities, including distinct labels
with identical endpoints. A bar strictly longer than twice the budget must
survive the matching. Equality with twice the budget permits a discard.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability

variable {ι κ : Type*}

/-- Labels of finite bars whose lengths are at least the given threshold.

Math Workspace anchor: h-0c128b5e96d47f8b -/
abbrev LongFiniteLabels (A : ι → Interval) (L : ℝ) :=
  {i : ι // ∃ d : ℝ, (A i).death = (d : WithTop ℝ) ∧ L ≤ d - (A i).birth}

variable {A : ι → Interval} {B : κ → Interval}
variable {M : PartialMatching ι κ} {ε L : ℝ}

private theorem long_label_has_partner (budget : M.WithinBudget A B ε) (strict : 2 * ε < L)
    (i : LongFiniteLabels A L) : ∃ j, M.pairs i.val j := by
  obtain ⟨d, death, length⟩ := i.property
  by_contra absent
  have cost := budget.left_unmatched i.val absent
  have half_length : (d - (A i.val).birth) / 2 ≤ ε := by
    simpa [Interval.diagonalCost, death] using cost
  linarith

private theorem long_partner_length (budget : M.WithinBudget A B ε)
    (i : LongFiniteLabels A L) {j : κ} (paired : M.pairs i.val j) :
    ∃ d : ℝ, (B j).death = (d : WithTop ℝ) ∧ L - 2 * ε ≤ d - (B j).birth := by
  obtain ⟨d, left_death, length⟩ := i.property
  have cost := budget.matched paired
  have right_finite : (B j).death ≠ ⊤ := by
    intro infinite
    have impossible : (d : WithTop ℝ) = ⊤ :=
      left_death.symm.trans ((Interval.top_iff_of_pairCost_le cost).mpr infinite)
    exact WithTop.coe_ne_top impossible
  obtain ⟨e, right_death⟩ := WithTop.ne_top_iff_exists.mp right_finite
  have endpoints : |(A i.val).birth - (B j).birth| ≤ ε ∧ |d - e| ≤ ε := by
    simpa [Interval.pairCost, left_death, ← right_death] using cost
  have half_length := (abs_le.mp (Interval.halfLength_sub_abs_le endpoints.1 endpoints.2)).2
  refine ⟨e, right_death.symm, ?_⟩
  linarith

private noncomputable def long_partner (budget : M.WithinBudget A B ε) (strict : 2 * ε < L)
    (i : LongFiniteLabels A L) :
    {j : LongFiniteLabels B (L - 2 * ε) // M.pairs i.val j.val} := by
  let exists_partner := long_label_has_partner budget strict i
  let j := Classical.choose exists_partner
  have paired : M.pairs i.val j := Classical.choose_spec exists_partner
  exact ⟨⟨j, long_partner_length budget i paired⟩, paired⟩

/-- A finite-budget matching injects the left long finite labels into the right long finite labels.

Math Workspace anchor: h-0c128b5e96d47f8b -/
noncomputable def long_finite_label_embedding (budget : M.WithinBudget A B ε) (strict : 2 * ε < L) :
    LongFiniteLabels A L ↪ LongFiniteLabels B (L - 2 * ε) where
  toFun i := (long_partner budget strict i).val
  inj' := by
    intro i i' equal
    apply Subtype.ext
    change (long_partner budget strict i).val = (long_partner budget strict i').val at equal
    have other := (long_partner budget strict i').property
    rw [← equal] at other
    exact M.left_unique (long_partner budget strict i).property other

/-- The embedding follows the pairs of the given matching.

Math Workspace anchor: h-0c128b5e96d47f8b -/
theorem long_finite_label_embedding_pairs (budget : M.WithinBudget A B ε) (strict : 2 * ε < L)
    (i : LongFiniteLabels A L) :
    M.pairs i.val (long_finite_label_embedding budget strict i).val :=
  (long_partner budget strict i).property

/-- Existence of a matching at budget `ε` supplies an embedding of the long finite labels. -/
theorem exists_long_finite_label_embedding_of_hasMatching (matching : HasMatching A B ε)
    (strict : 2 * ε < L) :
    Nonempty (LongFiniteLabels A L ↪ LongFiniteLabels B (L - 2 * ε)) := by
  obtain ⟨M, budget⟩ := matching
  exact ⟨long_finite_label_embedding budget strict⟩

/-- The same injection exists when the actual bottleneck distance is at most `ε`. -/
theorem exists_long_finite_label_embedding_of_bottleneck_le [Fintype ι] [Fintype κ]
    (bound : bottleneck A B ≤ (ε : WithTop ℝ)) (strict : 2 * ε < L) :
    Nonempty (LongFiniteLabels A L ↪ LongFiniteLabels B (L - 2 * ε)) :=
  exists_long_finite_label_embedding_of_hasMatching ((bottleneck_le_iff A B ε).mp bound) strict

/-- At least `k` finite bars of length at least `L` give at least `k` distinct partners. -/
theorem card_long_finite_labels_ge_of_hasMatching [Finite κ] {k : ℕ}
    (matching : HasMatching A B ε) (strict : 2 * ε < L)
    (left_count : k ≤ Nat.card (LongFiniteLabels A L)) :
    k ≤ Nat.card (LongFiniteLabels B (L - 2 * ε)) := by
  obtain ⟨embedding⟩ := exists_long_finite_label_embedding_of_hasMatching matching strict
  exact left_count.trans (Nat.card_le_card_of_injective embedding embedding.injective)

/-- The count lower bound expressed with the actual bottleneck distance.

Math Workspace anchor: h-0c128b5e96d47f8b -/
theorem card_long_finite_labels_ge_of_bottleneck_le [Fintype ι] [Fintype κ] {k : ℕ}
    (bound : bottleneck A B ≤ (ε : WithTop ℝ)) (strict : 2 * ε < L)
    (left_count : k ≤ Nat.card (LongFiniteLabels A L)) :
    k ≤ Nat.card (LongFiniteLabels B (L - 2 * ε)) :=
  card_long_finite_labels_ge_of_hasMatching ((bottleneck_le_iff A B ε).mp bound) strict left_count

/-- The singleton barcode consisting of the interval from zero to twice the positive budget. -/
def critical_finite_barcode (ε : ℝ) (positive : 0 < ε) : Unit → Interval :=
  fun _ => ⟨0, ((2 * ε : ℝ) : WithTop ℝ),
    WithTop.coe_lt_coe.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) positive)⟩

/-- A critical-length bar has diagonal cost exactly its budget. -/
theorem critical_bar_diagonal_cost (ε : ℝ) (positive : 0 < ε) :
    (critical_finite_barcode ε positive ()).diagonalCost = (ε : WithTop ℝ) :=
  congrArg (fun x : ℝ => (x : WithTop ℝ)) (show (2 * ε - 0) / 2 = ε by ring)

/-- The critical-length bar can be discarded at the stated finite budget. -/
theorem critical_bar_hasMatching_empty (ε : ℝ) (positive : 0 < ε) :
    HasMatching (critical_finite_barcode ε positive) (Empty.elim : Empty → Interval) ε := by
  refine ⟨PartialMatching.empty, ⟨positive.le, ?_, ?_, ?_⟩⟩
  · intro _ j
    exact j.elim
  · intro i _
    cases i
    exact (critical_bar_diagonal_cost ε positive).le
  · intro j
    exact j.elim

/-- Matching the critical-length singleton to the empty barcode costs exactly `ε`. -/
theorem critical_bar_bottleneck_empty (ε : ℝ) (positive : 0 < ε) :
    bottleneck (critical_finite_barcode ε positive) (Empty.elim : Empty → Interval) =
      (ε : WithTop ℝ) := by
  apply le_antisymm
  · exact (bottleneck_le_iff _ _ ε).mpr (critical_bar_hasMatching_empty ε positive)
  · cases h : bottleneck (critical_finite_barcode ε positive) (Empty.elim : Empty → Interval)
      using WithTop.recTopCoe with
    | top => exact le_top
    | coe c =>
        obtain ⟨M, budget⟩ := (bottleneck_le_iff _ _ c).mp h.le
        have absent : ¬ ∃ j, M.pairs () j := by
          rintro ⟨j, _⟩
          exact j.elim
        have cost := budget.left_unmatched () absent
        rw [critical_bar_diagonal_cost ε positive] at cost
        exact cost

/-- At the threshold `L = 2 * ε`, one qualifying left label can have no surviving partner.

Math Workspace anchor: h-0c128b5e96d47f8b -/
theorem critical_bar_disappearance (ε : ℝ) (positive : 0 < ε) :
    HasMatching (critical_finite_barcode ε positive) (Empty.elim : Empty → Interval) ε ∧
      1 ≤ Nat.card (LongFiniteLabels (critical_finite_barcode ε positive) (2 * ε)) ∧
      Nat.card (LongFiniteLabels (Empty.elim : Empty → Interval) (2 * ε - 2 * ε)) = 0 := by
  refine ⟨critical_bar_hasMatching_empty ε positive, ?_, ?_⟩
  · have label : LongFiniteLabels (critical_finite_barcode ε positive) (2 * ε) :=
      ⟨(), 2 * ε, rfl, by change 2 * ε ≤ 2 * ε - 0; rw [sub_zero]⟩
    letI : Nonempty (LongFiniteLabels (critical_finite_barcode ε positive) (2 * ε)) := ⟨label⟩
    exact Nat.succ_le_iff.mpr Nat.card_pos
  · letI : IsEmpty (LongFiniteLabels (Empty.elim : Empty → Interval) (2 * ε - 2 * ε)) :=
      ⟨fun i => i.val.elim⟩
    exact Nat.card_of_isEmpty

end MathLibrary.Topology.PersistenceStability
