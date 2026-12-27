import MathLibrary.Combinatorics.LatinSquares.ArrayFromPlane.ParallelClasses

/-!
# Recovery under the array and affine-plane correspondence

Recovering the lines of the array attached to a plane gives the original point sets.
A full array recovered from its plane has the original entries after labelling its
parallel classes by the original columns and its lines by the original symbols.
-/

namespace MathLibrary.Combinatorics.LatinSquares.IncidenceCorrespondence

open AffineIncidence ArrayFromPlane

noncomputable section

/-- An entry in the reconstructed array recovers precisely its labelled line. -/
theorem plane_array_line {P : Type*} {lines : Set (Set P)} {n : ℕ}
    (h : IsAffinePlaneOfOrder lines n) (labels : ∀ d : Direction h, ClassLine h d ≃ Fin n)
    (d : Direction h) (s : Fin n) :
    array_line (array h labels) (d, s) = ((labels d).symm s).val.val := by
  ext p
  change labels d (lineAt h d p) = s ↔ p ∈ ((labels d).symm s).val.val
  constructor
  · intro heq
    have at_line : lineAt h d p = (labels d).symm s :=
      (labels d).injective (heq.trans ((labels d).apply_symm_apply s).symm)
    simpa only [at_line] using mem_lineAt h d p
  · intro hp
    rw [lineAt_eq_of_mem h ((labels d).symm s) hp, Equiv.apply_symm_apply]

/-- Constructing the line family from the recovered array returns the original plane lines. -/
theorem plane_lines_recovered {P : Type*} {lines : Set (Set P)} {n : ℕ}
    (h : IsAffinePlaneOfOrder lines n) (labels : ∀ d : Direction h, ClassLine h d ≃ Fin n) :
    array_lines (array h labels) = lines := by
  ext L
  constructor
  · rintro ⟨⟨d, s⟩, rfl⟩
    rw [plane_array_line]
    exact ((labels d).symm s).val.property
  · intro hL
    let l : Line lines := ⟨L, hL⟩
    let d := direction h l
    let member : ClassLine h d := ⟨l, rfl⟩
    refine ⟨(d, labels d member), ?_⟩
    rw [plane_array_line, Equiv.symm_apply_apply]

section FromFullArray

variable {R C S : Type*} [Fintype R] [Fintype C] [Fintype S]
variable (A : R → C → S) (hA : IsOrthogonalArray A)
variable (hS : 2 ≤ Fintype.card S) (full : Fintype.card C = Fintype.card S + 1)

local notation "plane" => affine_plane_of_orthogonal_array A hA hS full

/-- Each actual line has a unique original column and symbol. -/
def line_labels : (C × S) ≃ Line (array_lines A) :=
  Equiv.ofInjective (array_line A) (array_line_injective A hA (by omega) hS)

theorem directions_eq_iff_column_eq (x y : C × S) :
    direction plane (line_labels A hA hS full x) = direction plane (line_labels A hA hS full y) ↔
      x.1 = y.1 := by
  rcases x with ⟨c, s⟩
  rcases y with ⟨d, t⟩
  rw [direction_eq_iff_parallel]
  constructor
  · rintro (same | disj)
    · exact congrArg Prod.fst ((line_labels A hA hS full).injective same)
    · by_contra unequal
      obtain ⟨r, hr, -⟩ := different_column_intersection A hA c d unequal s t
      exact Set.disjoint_left.mp disj hr.1 hr.2
  · intro same_col
    change c = d at same_col
    subst d
    by_cases same_symbol : s = t
    · subst t
      exact Or.inl rfl
    · exact Or.inr (same_column_disjoint A c same_symbol)

/-- Original columns label the actual parallel classes. -/
def column_directions (symbol : S) : C ≃ Direction plane := by
  let e := line_labels A hA hS full
  refine Equiv.ofBijective (fun c => direction plane (e (c, symbol))) ⟨?_, ?_⟩
  · intro c d h
    exact (directions_eq_iff_column_eq A hA hS full (c, symbol) (d, symbol)).mp h
  · intro d
    obtain ⟨l, rfl⟩ := Quotient.exists_rep d
    let label := e.symm l
    have represented : e label = l := e.apply_symm_apply l
    refine ⟨label.1, ?_⟩
    calc
      direction plane (e (label.1, symbol)) = direction plane (e label) :=
        (directions_eq_iff_column_eq A hA hS full _ _).mpr rfl
      _ = direction plane l := congrArg (direction plane) represented

/-- Within any parallel class the original symbol determines the actual line. -/
def class_symbols (d : Direction plane) : ClassLine plane d ≃ S := by
  let e := line_labels A hA hS full
  refine Equiv.ofBijective (fun l : ClassLine plane d => (e.symm l.val).2) ⟨?_, ?_⟩
  · intro l m same_symbol
    have same_direction : direction plane (e (e.symm l.val)) = direction plane (e (e.symm m.val)) := by
      rw [e.apply_symm_apply, e.apply_symm_apply, l.property, m.property]
    have same_column := (directions_eq_iff_column_eq A hA hS full _ _).mp same_direction
    apply Subtype.ext
    exact e.symm.injective (Prod.ext same_column same_symbol)
  · intro symbol
    obtain ⟨l, rfl⟩ := Quotient.exists_rep d
    let label := e.symm l
    let next := e (label.1, symbol)
    have same_direction : direction plane next = direction plane l := by
      calc
        direction plane next = direction plane (e label) :=
          (directions_eq_iff_column_eq A hA hS full _ _).mpr rfl
        _ = direction plane l := congrArg (direction plane) (e.apply_symm_apply l)
    refine ⟨⟨next, same_direction⟩, ?_⟩
    change (e.symm (e (label.1, symbol))).2 = symbol
    rw [e.symm_apply_apply]

/-- Under the original column and symbol labels, recovering the array preserves each entry. -/
theorem array_entries_recovered (symbol : S) (number : S ≃ Fin (Fintype.card S))
    (r : R) (c : C) :
    array plane (fun d => (class_symbols A hA hS full d).trans number) r
      (column_directions A hA hS full symbol c) = number (A r c) := by
  let e := line_labels A hA hS full
  let d := column_directions A hA hS full symbol c
  have hdir : direction plane (e (c, A r c)) = d :=
    (directions_eq_iff_column_eq A hA hS full (c, A r c) (c, symbol)).mpr rfl
  let target : ClassLine plane d := ⟨e (c, A r c), hdir⟩
  have ht : r ∈ target.val.val := rfl
  change number ((e.symm (lineAt plane d r).val).2) = number (A r c)
  rw [lineAt_eq_of_mem plane target ht]
  change number ((e.symm (e (c, A r c))).2) = number (A r c)
  rw [e.symm_apply_apply]

end FromFullArray

end

end MathLibrary.Combinatorics.LatinSquares.IncidenceCorrespondence
