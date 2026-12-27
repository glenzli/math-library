import Mathlib.ModelTheory.Complexity
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Back-and-forth relations and countable stabilization

A rank requires the quantifier-free agreement of the current tuples and
matching one-point extensions at every lower rank. This presents the limit
stage as well as the successor stage in a single well-founded recursion.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Ordinal

namespace MathLibrary.ModelTheory

universe u v

variable {L : Language.{u,v}}
variable {A B : Type} [L.Structure A] [L.Structure B]

/-- The two assignments have the same truth values for all quantifier-free formulas. -/
def QuantifierFreeTupleAgreement {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize a ↔ φ.Realize b)

private def backAndForthStep (rank : Ordinal.{0})
    (lower : ∀ β, β < rank → ∀ n : ℕ, (Fin n → A) → (Fin n → B) → Prop)
    (n : ℕ) (a : Fin n → A) (b : Fin n → B) : Prop :=
  QuantifierFreeTupleAgreement (L := L) a b ∧
    ∀ β (less : β < rank),
      (∀ x : A, ∃ y : B, lower β less (n + 1) (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, lower β less (n + 1) (Fin.snoc a x) (Fin.snoc b y))

/-- The transfinite back-and-forth relation at a given rank. -/
noncomputable def BackAndForthMatches (rank : Ordinal.{0}) {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) : Prop :=
  Ordinal.lt_wf.fix (backAndForthStep (L := L)) rank n a b

theorem back_and_forth_unfold (rank : Ordinal.{0}) {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := L) rank a b ↔
      QuantifierFreeTupleAgreement (L := L) a b ∧
      ∀ β < rank,
        (∀ x : A, ∃ y : B, BackAndForthMatches (L := L) β (Fin.snoc a x) (Fin.snoc b y)) ∧
        (∀ y : B, ∃ x : A, BackAndForthMatches (L := L) β (Fin.snoc a x) (Fin.snoc b y)) := by
  unfold BackAndForthMatches
  rw [WellFounded.fix_eq]
  rfl

theorem BackAndForthMatches.quantifierFree {rank : Ordinal.{0}} {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} (agreement : BackAndForthMatches (L := L) rank a b) :
    QuantifierFreeTupleAgreement (L := L) a b :=
  ((back_and_forth_unfold rank a b).mp agreement).1

theorem BackAndForthMatches.mono {α β : Ordinal.{0}} {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} (agreement : BackAndForthMatches (L := L) α a b) (le : β ≤ α) :
    BackAndForthMatches (L := L) β a b := by
  have data := (back_and_forth_unfold α a b).mp agreement
  exact (back_and_forth_unfold β a b).mpr ⟨data.1, fun γ less => data.2 γ (less.trans_le le)⟩

theorem back_and_forth_zero_iff {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := L) 0 a b ↔ QuantifierFreeTupleAgreement (L := L) a b := by
  refine ⟨BackAndForthMatches.quantifierFree, fun agrees => (back_and_forth_unfold 0 a b).mpr ⟨agrees,?_⟩⟩
  intro β less
  exact (not_lt_of_ge ((bot_le : (⊥ : Ordinal.{0}) ≤ β)) less).elim

theorem back_and_forth_successor_iff (rank : Ordinal.{0}) {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) :
    BackAndForthMatches (L := L) (Order.succ rank) a b ↔
      QuantifierFreeTupleAgreement (L := L) a b ∧
        (∀ x : A, ∃ y : B, BackAndForthMatches (L := L) rank (Fin.snoc a x) (Fin.snoc b y)) ∧
        (∀ y : B, ∃ x : A, BackAndForthMatches (L := L) rank (Fin.snoc a x) (Fin.snoc b y)) := by
  constructor
  · intro agreement
    have stages := (back_and_forth_unfold (Order.succ rank) a b).mp agreement
    exact ⟨stages.1, stages.2 rank (Order.lt_succ_iff.mpr le_rfl)⟩
  · rintro ⟨data, left, right⟩
    apply (back_and_forth_unfold (Order.succ rank) a b).mpr
    refine ⟨data, fun β less => ?_⟩
    have le : β ≤ rank := Order.lt_succ_iff.mp less
    exact ⟨fun x => (left x).imp (fun _ agreement => agreement.mono le),
      fun y => (right y).imp (fun _ agreement => agreement.mono le)⟩

/-- Isomorphisms preserve every transfinite back-and-forth rank. -/
theorem back_and_forth_of_equiv (e : A ≃[L] B) (rank : Ordinal.{0}) {n : ℕ} (a : Fin n → A) :
    BackAndForthMatches (L := L) rank a (e ∘ a) := by
  induction rank using Ordinal.lt_wf.induction generalizing n with
  | h rank ih =>
    refine (back_and_forth_unfold rank a (e ∘ a)).mpr ⟨?_, ?_⟩
    · exact fun φ _ => (e.toElementaryEmbedding.map_formula φ a).symm
    · intro β less
      constructor
      · intro x
        exact ⟨e x, by rw [← Fin.comp_snoc]; exact ih β less _⟩
      · intro y
        refine ⟨e.symm y, ?_⟩
        have fact := ih β less (Fin.snoc a (e.symm y))
        rw [Fin.comp_snoc, e.apply_symm_apply] at fact
        exact fact

open scoped Ordinal Cardinal in
/-- Math Workspace anchor: h-ead11f1da606330b (往返层的可数稳定).
A countable structure has one countable rank at which the relation
stabilizes simultaneously on every finite tuple length. -/
theorem countable_back_and_forth_stabilizes (M : Type) [L.Structure M] [Countable M] :
    ∃ rank : Ordinal.{0}, rank < ω₁ ∧
      ∀ {n : ℕ} (a b : Fin n → M),
        BackAndForthMatches (L := L) rank a b ↔
          BackAndForthMatches (L := L) (Order.succ rank) a b := by
  classical
  let P := Σ n : ℕ, (Fin n → M) × (Fin n → M)
  let drops (p : P) : Prop :=
    ∃ β : Ordinal.{0}, β < ω₁ ∧ ¬ BackAndForthMatches (L := L) β p.2.1 p.2.2
  let chosen (p : P) : Ordinal.{0} := if h : drops p then Classical.choose h else 0
  have chosen_below (p : P) : chosen p < ω₁ := by
    by_cases h : drops p
    · simpa [chosen, h] using (Classical.choose_spec h).1
    · simpa [chosen, h] using Ordinal.omega_pos (1 : Ordinal.{0})
  let rank := ⨆ p, chosen p
  have card_bound : Cardinal.mk P < Ordinal.cof (ω₁ : Ordinal.{0}) := by
    rw [Cardinal.cof_omega_one]
    exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one
  have rank_below : rank < ω₁ := Ordinal.iSup_lt_of_lt_cof card_bound chosen_below
  refine ⟨rank, rank_below, fun {n} a b => ⟨?_, ?_⟩⟩
  · intro remains
    by_contra failed
    let p : P := ⟨n, a, b⟩
    have dropped : drops p := ⟨Order.succ rank, (Cardinal.isSuccLimit_omega 1).succ_lt rank_below, failed⟩
    have false_at_chosen : ¬ BackAndForthMatches (L := L) (chosen p) a b := by
      simpa [chosen, dropped, p] using (Classical.choose_spec dropped).2
    exact false_at_chosen (remains.mono (Ordinal.le_iSup chosen p))
  · intro remains
    exact remains.mono (Order.le_succ rank)

end MathLibrary.ModelTheory
