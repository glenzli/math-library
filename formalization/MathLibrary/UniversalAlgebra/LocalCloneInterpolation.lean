import MathLibrary.UniversalAlgebra.CloneInvariants

/-! The exact bounded-arity Pol–Inv correspondence: preserving all invariant
relations of arity at most m is the same as interpolating every set of at most
m actual input tuples by a clone member. The interpolating member may vary with
the test set. -/

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u}

/-- Math Workspace anchor: h-0e775abcdd0c7f0e PreservesSmallInvariants. -/
def PreservesSmallInvariants (C : OperationFamily A) (m : ℕ) {n : ℕ}
    (f : PositiveOperation A n) : Prop :=
  ∀ r, 0 < r → r ≤ m → ∀ R : Set (Fin r → A),
    InvariantRelation C R → PreservesRelation f R

/-- Math Workspace anchor: h-0e775abcdd0c7f0e LocallyInterpolates. -/
def LocallyInterpolates (C : OperationFamily A) (m : ℕ) {n : ℕ}
    (f : PositiveOperation A n) : Prop :=
  ∀ D : Finset (Fin (n+1) → A), D.card ≤ m →
    ∃ g ∈ C n, ∀ x ∈ D, f x = g x

/-- Math Workspace anchor: h-0e775abcdd0c7f0e preserves_small_invariants_implies_local_interpolation. -/
theorem preserves_small_invariants_implies_local_interpolation
    {C : OperationFamily A} (hC : IsClone C) {m n : ℕ}
    (f : PositiveOperation A n) (hf : PreservesSmallInvariants C m f) :
    LocallyInterpolates C m f := by
  classical
  intro D hD
  by_cases hD0 : D.card = 0
  · refine ⟨projection 0, hC.projection_mem n 0, ?_⟩
    intro x hx
    rw [Finset.card_eq_zero.mp hD0] at hx
    exact False.elim (Finset.notMem_empty x hx)
  · let e : Fin D.card ≃ ↥D :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
    let rows : Fin D.card → Fin (n+1) → A := fun j => (e j).val
    have hR := evaluation_relation_invariant hC n rows
    have hp := hf D.card (Nat.pos_of_ne_zero hD0) hD _ hR
    obtain ⟨g, hg, heq⟩ :=
      preserves_evaluation_relation_implies_interpolates hC f rows hp
    refine ⟨g, hg, ?_⟩
    intro x hx
    obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
    simpa [rows, hj] using heq j

/-- Math Workspace anchor: h-0e775abcdd0c7f0e local_interpolation_implies_preserves_small_invariants. -/
theorem local_interpolation_implies_preserves_small_invariants
    {C : OperationFamily A} {m n : ℕ} (f : PositiveOperation A n)
    (hf : LocallyInterpolates C m f) : PreservesSmallInvariants C m f := by
  classical
  intro r _ hr R hR x hx
  let rows : Fin r → Fin (n+1) → A := fun j i => x i j
  let D : Finset (Fin (n+1) → A) := Finset.univ.image rows
  have hD : D.card ≤ m := by
    calc
      D.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
      _ ≤ m := hr
  obtain ⟨g, hg, heq⟩ := hf D hD
  have himage : relation_image f x = relation_image g x := by
    funext j
    apply heq (rows j)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  rw [himage]
  exact hR n g hg x hx

/-- Math Workspace anchor: h-0e775abcdd0c7f0e preserves_small_invariants_iff_local_interpolation. -/
theorem preserves_small_invariants_iff_local_interpolation
    {C : OperationFamily A} (hC : IsClone C) {m n : ℕ}
    (f : PositiveOperation A n) :
    PreservesSmallInvariants C m f ↔ LocallyInterpolates C m f :=
  ⟨preserves_small_invariants_implies_local_interpolation hC f,
    local_interpolation_implies_preserves_small_invariants f⟩


/-- Math Workspace anchor: h-13246d9724d0e0b1 projection_clone. -/
def projection_clone (A : Type u) : OperationFamily A :=
  fun n => {f | ∃ i : Fin (n+1), f = projection i}

/-- Math Workspace anchor: h-13246d9724d0e0b1 projection_clone_is_clone. -/
theorem projection_clone_is_clone (A : Type u) : IsClone (projection_clone A) := by
  constructor
  · intro n i
    exact ⟨i,rfl⟩
  · intro m k f h hf hh
    obtain ⟨i, rfl⟩ := hf
    change h i ∈ projection_clone A k
    exact hh i

/-- Math Workspace anchor: h-13246d9724d0e0b1 projection_clone_all_relations. -/
theorem projection_clone_all_relations (A : Type u) {r : ℕ} (R : Set (Fin r → A)) :
    InvariantRelation (projection_clone A) R := by
  intro n f hf x hx
  obtain ⟨i, rfl⟩ := hf
  exact hx i

/-- Math Workspace anchor: h-13246d9724d0e0b1 bool_majority. -/
def bool_majority (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

-- Exhausting the 64 pairs of actual Boolean rows in the kernel verifies the
-- common agreeing coordinate (equivalently, two subsets of size >=2 among 3 intersect).
/-- Math Workspace anchor: h-13246d9724d0e0b1 bool_majority_pair_projection. -/
theorem bool_majority_pair_projection :
    ∀ x y : Fin 3 → Bool, ∃ i : Fin 3, bool_majority x = x i ∧ bool_majority y = y i := by
  decide

/-- Math Workspace anchor: h-13246d9724d0e0b1 bool_majority_two_local. -/
theorem bool_majority_two_local :
    LocallyInterpolates (projection_clone Bool) 2 (n := 2) bool_majority := by
  classical
  intro D hD
  by_cases h1 : D.card ≤ 1
  · obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
    obtain ⟨i, hi, _⟩ := bool_majority_pair_projection x x
    refine ⟨projection i, ⟨i, rfl⟩, ?_⟩
    intro y hy
    have heq := Finset.mem_singleton.mp (hx hy)
    subst y
    exact hi
  · have hc : D.card = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    obtain ⟨i, hix, hiy⟩ := bool_majority_pair_projection x y
    refine ⟨projection i, ⟨i, rfl⟩, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hix
    · obtain rfl := Finset.mem_singleton.mp hz
      exact hiy

/-- Math Workspace anchor: h-13246d9724d0e0b1 majority_three_rows. -/
def majority_three_rows (j : Fin 3) (i : Fin 3) : Bool := decide (i ≠ j)

/-- Math Workspace anchor: h-13246d9724d0e0b1 majority_three_rows_all_true. -/
theorem majority_three_rows_all_true : ∀ j : Fin 3, bool_majority (majority_three_rows j) = true := by
  decide

/-- Math Workspace anchor: h-13246d9724d0e0b1 bool_majority_three_rows_no_projection. -/
theorem bool_majority_three_rows_no_projection :
    ¬ ∃ g ∈ projection_clone Bool 2, ∀ j : Fin 3, bool_majority (majority_three_rows j) = g (majority_three_rows j) := by
  rintro ⟨g, ⟨i,rfl⟩, h⟩
  have hi := h i
  rw [majority_three_rows_all_true] at hi
  simp [projection, majority_three_rows] at hi

/-- Math Workspace anchor: h-13246d9724d0e0b1 bool_majority_preserves_unary_binary. -/
theorem bool_majority_preserves_unary_binary :
    ∀ r, 0 < r → r ≤ 2 → ∀ R : Set (Fin r → Bool), PreservesRelation bool_majority R := by
  intro r hr h2 R
  exact (preserves_small_invariants_iff_local_interpolation (projection_clone_is_clone Bool)
    bool_majority).2 bool_majority_two_local r hr h2 R (projection_clone_all_relations Bool R)

/-- Math Workspace anchor: h-13246d9724d0e0b1 bool_majority_fails_ternary. -/
theorem bool_majority_fails_ternary :
    ∃ R : Set (Fin 3 → Bool), InvariantRelation (projection_clone Bool) R ∧
      ¬ PreservesRelation bool_majority R := by
  refine ⟨evaluation_relation (projection_clone Bool) 2 majority_three_rows,
    evaluation_relation_invariant (projection_clone_is_clone Bool) 2 majority_three_rows, ?_⟩
  intro h
  exact bool_majority_three_rows_no_projection
    (preserves_evaluation_relation_implies_interpolates (projection_clone_is_clone Bool) bool_majority majority_three_rows h)

end MathLibrary.UniversalAlgebra

