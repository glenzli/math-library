import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Closure

/-! # Anti-exchange and unique inclusion-minimal generators -/

namespace MathLibrary.Combinatorics.FiniteClosures.ExtremeGenerators

variable {α : Type*} [DecidableEq α]

/-- Both additions take place over the same closed background and start outside it. -/
def AntiExchange (c : ClosureOperator (Finset α)) : Prop :=
  ∀ C, c.IsClosed C → ∀ x y, x ≠ y → x ∉ C → y ∉ C →
    x ∈ c (insert y C) → y ∉ c (insert x C)

/-- Points that cannot be regenerated after their removal from a closed set. -/
noncomputable def extremePoints (c : ClosureOperator (Finset α)) (C : Finset α) : Finset α := by
  classical
  exact C.filter (fun x => x ∉ c (C.erase x))

theorem mem_extremePoints (c : ClosureOperator (Finset α)) (C : Finset α) (x : α) :
    x ∈ extremePoints c C ↔ x ∈ C ∧ x ∉ c (C.erase x) := by
  classical
  simp [extremePoints]

theorem extreme_iff_erase_closed (c : ClosureOperator (Finset α)) {C : Finset α}
    (closed : c.IsClosed C) {x : α} (inC : x ∈ C) :
    x ∈ extremePoints c C ↔ c.IsClosed (C.erase x) := by
  rw [mem_extremePoints, and_iff_right inC]
  constructor
  · intro outside
    apply c.isClosed_iff.mpr
    apply Finset.Subset.antisymm _ (c.le_closure _)
    intro y inside
    exact Finset.mem_erase.mpr ⟨fun equal => outside (equal ▸ inside),
      c.closure_min (Finset.erase_subset _ _) closed inside⟩
  · intro smallClosed
    rw [smallClosed.closure_eq]
    exact Finset.notMem_erase _ _

/-- Inclusion minimality among actual generating sets. -/
def IsMinimalGenerator (c : ClosureOperator (Finset α)) (C A : Finset α) : Prop :=
  c A = C ∧ ∀ B ⊂ A, c B ≠ C

theorem extreme_subset_generator (c : ClosureOperator (Finset α)) {C A : Finset α}
    (generates : c A = C) : extremePoints c C ⊆ A := by
  intro x extreme
  obtain ⟨inside, unavailable⟩ := (mem_extremePoints c C x).mp extreme
  by_contra missing
  have included : A ⊆ C := generates ▸ c.le_closure A
  have smaller : A ⊆ C.erase x := fun y inA =>
    Finset.mem_erase.mpr ⟨fun equal => missing (equal ▸ inA), included inA⟩
  exact unavailable (c.monotone smaller (generates.symm ▸ inside))

/-- Under anti-exchange, the extreme points actually generate the entire closed set. -/
theorem extreme_generates (c : ClosureOperator (Finset α)) (exchange : AntiExchange c)
    {C : Finset α} (closed : c.IsClosed C) : c (extremePoints c C) = C := by
  classical
  let X := c (extremePoints c C)
  have inside : X ⊆ C := c.closure_min (extreme_subset_generator c closed.closure_eq) closed
  change X = C
  by_contra short
  let candidates := C.powerset.filter (fun D => c.IsClosed D ∧ D ≠ C ∧ X ⊆ D)
  have nonempty : candidates.Nonempty := ⟨X, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr inside, c.isClosed_closure _, short, fun _ h => h⟩⟩
  obtain ⟨D, member, maximal⟩ := Finset.exists_max_image candidates Finset.card nonempty
  obtain ⟨inPower, closedD, properD, hasX⟩ := Finset.mem_filter.mp member
  have inC := Finset.mem_powerset.mp inPower
  have add_generates (x : α) (hx : x ∈ C) (outside : x ∉ D) : c (insert x D) = C := by
    have contained := c.closure_min (Finset.insert_subset_iff.mpr ⟨hx, inC⟩) closed
    by_contra stillProper
    have larger : D ⊆ c (insert x D) :=
      (Finset.subset_insert _ _).trans (c.le_closure _)
    have strict : D ⊂ c (insert x D) := Finset.ssubset_iff_subset_ne.mpr ⟨larger, fun equal =>
      outside (equal.symm ▸ c.le_closure (insert x D) (Finset.mem_insert_self _ _))⟩
    have belongs : c (insert x D) ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr contained, c.isClosed_closure _, stillProper, hasX.trans larger⟩
    exact (Nat.not_lt_of_ge (maximal _ belongs)) (Finset.card_lt_card strict)
  have absent : ¬ C ⊆ D := fun included => properD (Finset.Subset.antisymm inC included)
  obtain ⟨x, hx, outside⟩ := Finset.not_subset.mp absent
  have unique (y : α) (hy : y ∈ C) (hyOut : y ∉ D) : y = x := by
    by_contra distinct
    have yFromX : y ∈ c (insert x D) := (add_generates x hx outside).symm ▸ hy
    have xFromY : x ∈ c (insert y D) := (add_generates y hy hyOut).symm ▸ hx
    exact exchange D closedD y x distinct hyOut outside yFromX xFromY
  have removal : D = C.erase x := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_erase.mpr ⟨fun equal => outside (equal ▸ hy), inC hy⟩
    · intro hy
      obtain ⟨different, included⟩ := Finset.mem_erase.mp hy
      by_contra out
      exact different (unique y included out)
  have extreme : x ∈ extremePoints c C :=
    (extreme_iff_erase_closed c closed hx).mpr (removal ▸ closedD)
  exact outside (hasX (c.le_closure _ extreme))

theorem exists_minimal_within (c : ClosureOperator (Finset α)) {C A : Finset α}
    (generates : c A = C) : ∃ B ⊆ A, IsMinimalGenerator c C B := by
  classical
  let candidates := A.powerset.filter (fun B => c B = C)
  have nonempty : candidates.Nonempty := ⟨A, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset_self _, generates⟩⟩
  obtain ⟨B, member, smallest⟩ := Finset.exists_min_image candidates Finset.card nonempty
  obtain ⟨within, closedByB⟩ := Finset.mem_filter.mp member
  have inside := Finset.mem_powerset.mp within
  refine ⟨B, inside, closedByB, ?_⟩
  intro E strict same
  have belongs : E ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (strict.subset.trans inside), same⟩
  exact (Nat.not_lt_of_ge (smallest _ belongs)) (Finset.card_lt_card strict)

theorem unique_minimal_of_antiExchange (c : ClosureOperator (Finset α))
    (exchange : AntiExchange c) {C : Finset α} (closed : c.IsClosed C) :
    ∃! A, IsMinimalGenerator c C A := by
  have generates := extreme_generates c exchange closed
  refine ⟨extremePoints c C, ⟨generates, ?_⟩, ?_⟩
  · intro B smaller hB
    exact smaller.2 (extreme_subset_generator c hB)
  · rintro A ⟨hA, minimal⟩
    by_contra different
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨extreme_subset_generator c hA, Ne.symm different⟩
    exact minimal _ strict generates

/-- The converse recovers anti-exchange from uniqueness of minimal generators. -/
theorem antiExchange_of_unique_minimal (c : ClosureOperator (Finset α))
    (unique : ∀ C, c.IsClosed C → ∃! A, IsMinimalGenerator c C A) : AntiExchange c := by
  intro D closed x y distinct xOut yOut xFromY yFromX
  let C := c (insert x D)
  have same : c (insert y D) = C := by
    apply Finset.Subset.antisymm
    · exact c.closure_min (Finset.insert_subset_iff.mpr
        ⟨yFromX, (Finset.subset_insert _ _).trans (c.le_closure _)⟩) (c.isClosed_closure _)
    · exact c.closure_min (Finset.insert_subset_iff.mpr
        ⟨xFromY, (Finset.subset_insert _ _).trans (c.le_closure _)⟩) (c.isClosed_closure _)
  obtain ⟨B, minimal, only⟩ := unique C (c.isClosed_closure _)
  obtain ⟨Bx, xSubset, xMinimal⟩ := exists_minimal_within c (rfl : c (insert x D) = C)
  obtain ⟨By, ySubset, yMinimal⟩ := exists_minimal_within c same
  rw [only _ xMinimal] at xSubset
  rw [only _ yMinimal] at ySubset
  have inside : B ⊆ D := by
    intro z member
    by_contra out
    have zx := (Finset.mem_insert.mp (xSubset member)).resolve_right out
    have zy := (Finset.mem_insert.mp (ySubset member)).resolve_right out
    exact distinct (zx.symm.trans zy)
  have hasX : x ∈ c B := minimal.1.symm ▸ c.le_closure (insert x D) (Finset.mem_insert_self _ _)
  exact xOut (c.closure_min inside closed hasX)

theorem antiExchange_iff_unique_minimal (c : ClosureOperator (Finset α)) :
    AntiExchange c ↔ ∀ C, c.IsClosed C → ∃! A, IsMinimalGenerator c C A :=
  ⟨fun exchange _ closed => unique_minimal_of_antiExchange c exchange closed,
    antiExchange_of_unique_minimal c⟩

end MathLibrary.Combinatorics.FiniteClosures.ExtremeGenerators
