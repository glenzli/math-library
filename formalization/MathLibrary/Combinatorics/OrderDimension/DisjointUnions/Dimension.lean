import MathLibrary.Combinatorics.OrderDimension.Existence.FiniteRealizers
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Sigma.Order

/-!
# Order dimension of finite disjoint unions

The carrier is the dependent sum, with Mathlib's disjoint-sum partial order.
Each global extension keeps the prescribed order inside every block.
-/

namespace MathLibrary.Combinatorics.OrderDimension.DisjointUnions

universe u v w

variable {ι : Type u} {P : ι → Type v} [∀ i, PartialOrder (P i)]

/-- The order on the dependent sum makes points in different blocks incomparable. -/
theorem different_blocks_incomparable {i j : ι} (different : i ≠ j) (x : P i) (y : P j) :
    Incomparable (⟨i, x⟩ : Sigma P) ⟨j, y⟩ :=
  ⟨fun h => different (Sigma.le_def.mp h).choose,
    fun h => different ((Sigma.le_def.mp h).choose.symm)⟩

/-- Restrict a global linear extension to one tagged block. -/
def restrict (E : ExtensionOrder (Sigma P)) (i : ι) : ExtensionOrder (P i) where
  rel x y := E.rel ⟨i, x⟩ ⟨i, y⟩
  extends_le h := E.extends_le (Sigma.mk_le_mk_iff.mpr h)
  trans h h' := E.trans h h'
  antisymm h h' := eq_of_heq (Sigma.mk.inj_iff.mp (E.antisymm h h')).2
  total x y := E.total ⟨i, x⟩ ⟨i, y⟩

theorem restrict_realizer {I : Type w} {family : I → ExtensionOrder (Sigma P)}
    (agrees : Realizes family) (i : ι) : Realizes (fun j => restrict (family j) i) := by
  intro x y
  exact Sigma.mk_le_mk_iff.symm.trans (agrees ⟨i, x⟩ ⟨i, y⟩)

/-- Two different nonempty blocks require at least two extensions in a realizer. -/
theorem two_le_realizer_card {I : Type w} [Fintype I]
    {family : I → ExtensionOrder (Sigma P)} (agrees : Realizes family)
    {i j : ι} (different : i ≠ j) (x : P i) (y : P j) : 2 ≤ Fintype.card I := by
  classical
  have incomparable := different_blocks_incomparable different x y
  let a : Sigma P := ⟨i, x⟩
  let b : Sigma P := ⟨j, y⟩
  have exists_reverser {a b : Sigma P} (absent : ¬ a ≤ b) :
      ∃ k, (family k).Reverses a b := by
    have notAll : ¬ ∀ k, (family k).rel a b := fun all => absent ((agrees a b).mpr all)
    obtain ⟨k, h⟩ := not_forall.mp notAll
    exact ⟨k, ((family k).total a b).resolve_left h, h⟩
  obtain ⟨k, hk⟩ := exists_reverser (a := a) (b := b) incomparable.1
  obtain ⟨l, hl⟩ := exists_reverser (a := b) (b := a) incomparable.2
  have distinct : k ≠ l := fun equal => hk.2 (equal.symm ▸ hl.1)
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨k, l, distinct⟩⟩

/-- Repeat the first extension once every original index has been used. -/
def repeatIndex {d k : ℕ} (positive : 0 < d) (j : Fin k) : Fin d :=
  if fits : j.val < d then ⟨j.val, fits⟩ else ⟨0, positive⟩

theorem repeatIndex_castLE {d k : ℕ} (positive : 0 < d) (bound : d ≤ k) (j : Fin d) :
    repeatIndex positive (j.castLE bound) = j := by
  ext
  simp [repeatIndex, j.isLt]

/-- Padding a positive-length family by repeats does not alter its intersection. -/
theorem pad_realizer {Q : Type*} [PartialOrder Q] {d k : ℕ} (positive : 0 < d) (bound : d ≤ k)
    {family : Fin d → ExtensionOrder Q} (agrees : Realizes family) :
    Realizes (fun j => family (repeatIndex (k := k) positive j)) := by
  intro x y
  refine ⟨fun h j => (agrees x y).mp h _, fun all => (agrees x y).mpr ?_⟩
  intro j
  simpa only [repeatIndex_castLE] using all (j.castLE bound)

/-- Concatenate the given block extensions using a strict linear order on the tags. -/
private def concatenate (r : ι → ι → Prop) [IsTrans ι r] [Std.Asymm r] [Std.Trichotomous r]
    (orders : ∀ i, ExtensionOrder (P i)) : ExtensionOrder (Sigma P) where
  rel := Sigma.Lex r (fun i => (orders i).rel)
  extends_le := by
    rintro _ _ ⟨i, x, y, h⟩
    exact Sigma.Lex.right x y ((orders i).extends_le h)
  trans := by
    letI : ∀ i, IsTrans (P i) (orders i).rel := fun i => ⟨fun _ _ _ => (orders i).trans⟩
    intro x y z h h'
    exact _root_.trans h h'
  antisymm := by
    letI : ∀ i, Std.Antisymm (orders i).rel := fun i => ⟨fun _ _ => (orders i).antisymm⟩
    intro x y h h'
    exact _root_.antisymm h h'
  total := by
    letI : ∀ i, Std.Total (orders i).rel := fun i => ⟨(orders i).total⟩
    exact total_of _

private theorem concatenate_same (r : ι → ι → Prop) [IsTrans ι r]
    [Std.Asymm r] [Std.Trichotomous r] (orders : ∀ i, ExtensionOrder (P i))
    (i : ι) (x y : P i) :
    (concatenate r orders).rel ⟨i, x⟩ ⟨i, y⟩ ↔ (orders i).rel x y := by
  change Sigma.Lex r (fun i => (orders i).rel) ⟨i, x⟩ ⟨i, y⟩ ↔ _
  rw [Sigma.lex_iff]
  refine ⟨?_, fun h => Or.inr ⟨rfl, h⟩⟩
  rintro (impossible | ⟨_, h⟩)
  · exact (asymm impossible impossible).elim
  · exact h

private theorem concatenate_cross (r : ι → ι → Prop) [IsTrans ι r]
    [Std.Asymm r] [Std.Trichotomous r] (orders : ∀ i, ExtensionOrder (P i))
    {i j : ι} (different : i ≠ j) (x : P i) (y : P j) :
    (concatenate r orders).rel ⟨i, x⟩ ⟨j, y⟩ ↔ r i j := by
  change Sigma.Lex r (fun i => (orders i).rel) ⟨i, x⟩ ⟨j, y⟩ ↔ _
  simp [Sigma.lex_iff, different]

section FiniteBlocks

variable {r d : ℕ} {Q : Fin r → Type v} [∀ i, PartialOrder (Q i)]

private def backwards (orders : ∀ i, ExtensionOrder (Q i)) : ExtensionOrder (Sigma Q) :=
  letI := IsTrans.swap ((· < ·) : Fin r → Fin r → Prop)
  letI := Std.Asymm.swap ((· < ·) : Fin r → Fin r → Prop)
  letI := Std.Trichotomous.swap ((· < ·) : Fin r → Fin r → Prop)
  concatenate (Function.swap (· < ·)) orders

/-- At index one use the reverse block order, and at every other index use the forward order. -/
def combined (families : ∀ i, Fin d → ExtensionOrder (Q i))
    (k : Fin d) : ExtensionOrder (Sigma Q) :=
  if k.val = 1 then backwards (fun i => families i k)
  else concatenate (· < ·) (fun i => families i k)

theorem combined_same (families : ∀ i, Fin d → ExtensionOrder (Q i))
    (k : Fin d) (i : Fin r) (x y : Q i) :
    (combined families k).rel ⟨i, x⟩ ⟨i, y⟩ ↔ (families i k).rel x y := by
  unfold combined
  split
  · exact concatenate_same (Function.swap (· < ·)) _ i x y
  · exact concatenate_same (· < ·) _ i x y

theorem combined_cross_blocks (bound : 2 ≤ d)
    (families : ∀ i, Fin d → ExtensionOrder (Q i)) {i j : Fin r}
    (different : i ≠ j) (x : Q i) (y : Q j) :
    ((combined families ⟨0, by omega⟩).rel ⟨i, x⟩ ⟨j, y⟩ ↔ i < j) ∧
    ((combined families ⟨1, by omega⟩).rel ⟨i, x⟩ ⟨j, y⟩ ↔ j < i) := by
  constructor
  · simpa [combined] using
      concatenate_cross ((· < ·) : Fin r → Fin r → Prop) (fun i => families i ⟨0, by omega⟩) different x y
  · have reverse := concatenate_cross (Function.swap ((· < ·) : Fin r → Fin r → Prop))
      (fun i => families i ⟨1, by omega⟩) different x y
    simpa [combined, backwards] using reverse

/-- The two opposite block orders remove every cross-block comparison in the intersection. -/
theorem combined_realizer (bound : 2 ≤ d)
    (families : ∀ i, Fin d → ExtensionOrder (Q i))
    (agrees : ∀ i, Realizes (families i)) : Realizes (combined families) := by
  intro a b
  refine ⟨fun h k => (combined families k).extends_le h, ?_⟩
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  intro all
  by_cases same : i = j
  · subst j
    exact Sigma.mk_le_mk_iff.mpr ((agrees i x y).mpr
      (fun k => (combined_same families k i x y).mp (all k)))
  · obtain ⟨normal, reverse⟩ := combined_cross_blocks bound families same x y
    exact (lt_asymm (normal.mp (all ⟨0, by omega⟩)) (reverse.mp (all ⟨1, by omega⟩))).elim

/-- The least positive size of a realizer, using finite-poset existence. -/
noncomputable def dimension (A : Type*) [PartialOrder A] [Finite A] : ℕ :=
  Classical.choose (exists_order_dimension A)

theorem dimension_spec (A : Type*) [PartialOrder A] [Finite A] :
    0 < dimension A ∧ (∃ family : Fin (dimension A) → ExtensionOrder A, Realizes family) ∧
    ∀ k : ℕ, 0 < k → (∃ family : Fin k → ExtensionOrder A, Realizes family) → dimension A ≤ k :=
  Classical.choose_spec (exists_order_dimension A)

variable [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]

/-- The dependent disjoint union of at least two nonempty finite blocks has the
maximum of two and the order dimensions of its blocks. -/
theorem dimension_exact (blocks : 2 ≤ r) :
    dimension (Sigma Q) = max 2 (Finset.univ.sup (fun i => dimension (Q i))) := by
  classical
  let d := max 2 (Finset.univ.sup (fun i => dimension (Q i)))
  have two : 2 ≤ d := le_max_left _ _
  have enough (i : Fin r) : dimension (Q i) ≤ d :=
    (Finset.le_sup (f := fun j => dimension (Q j)) (Finset.mem_univ i)).trans (le_max_right _ _)
  have padded (i : Fin r) : ∃ family : Fin d → ExtensionOrder (Q i), Realizes family := by
    obtain ⟨positive, ⟨family, agrees⟩, _⟩ := dimension_spec (Q i)
    exact ⟨_, pad_realizer positive (enough i) agrees⟩
  choose family agrees using padded
  obtain ⟨unionPositive, ⟨unionFamily, unionAgrees⟩, unionMinimal⟩ := dimension_spec (Sigma Q)
  refine le_antisymm (unionMinimal d (by omega) ⟨_, combined_realizer two family agrees⟩) ?_
  have each (i : Fin r) : dimension (Q i) ≤ dimension (Sigma Q) :=
    (dimension_spec (Q i)).2.2 _ unionPositive ⟨_, restrict_realizer unionAgrees i⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have different : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let x : Q i := Classical.choice inferInstance
  let y : Q j := Classical.choice inferInstance
  have unionTwo : 2 ≤ dimension (Sigma Q) := by
    simpa only [Fintype.card_fin] using two_le_realizer_card unionAgrees different x y
  exact max_le unionTwo (Finset.sup_le (fun i _ => each i))

end FiniteBlocks

end MathLibrary.Combinatorics.OrderDimension.DisjointUnions
