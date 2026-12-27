import MathLibrary.Topology.PersistenceStability.CommonOrderBarcodes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Coefficients change the barcode of a two-cell filtered boundary

The earlier generator is q in degree n, and the later generator is p
in degree n + 1. Both fields read the same integral differential.
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory Matrix

namespace MathLibrary.Topology.Persistence.Stability.TwoCellCoefficient

open BoundaryIntervals RipsStages PersistenceStability

universe u w

/-- The integer differential in the ordered basis q, p.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
def two_cell_integral_boundary : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 2;
     0, 0]

variable (F : Type u) [Field F]

/-- Read every entry of the same integer matrix in the coefficient field. -/
def two_cell_base_change : Matrix (Fin 2) (Fin 2) F :=
  two_cell_integral_boundary.map (Int.castRingHom F)

/-- Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
theorem two_cell_base_change_entry (i j : Fin 2) :
    two_cell_base_change F i j = if i = 0 ∧ j = 1 then ((2 : ℤ) : F) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [two_cell_base_change, two_cell_integral_boundary, Fin.ext_iff]

/-- The real grades of q and p, unchanged under base change. -/
def two_cell_grades (i : Fin 2) : ℝ := (2 : ℝ) * i.val

theorem two_cell_grades_monotone : Monotone two_cell_grades := by
  intro i j le
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)

/-- The actual ordinary boundary, with the two degrees and filtration grades. -/
def two_cell_boundary (n : ℕ) : FilteredBoundary F 2 where
  boundary := two_cell_base_change F
  degree i := n + i.val
  grade i := 2 * i.val
  square_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, two_cell_base_change, two_cell_integral_boundary]
  boundary_degree := by
    intro i j nonzero
    have both : i = 0 ∧ j = 1 := by
      by_contra other
      exact nonzero (by rw [two_cell_base_change_entry, if_neg other])
    obtain ⟨rfl, rfl⟩ := both
    rfl
  boundary_upper := by
    intro i j ordered
    rw [two_cell_base_change_entry]
    apply if_neg
    rintro ⟨rfl, rfl⟩
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) ordered
  monotone_grade := fun _ _ le => Nat.mul_le_mul_left 2 le

variable {F}

private theorem only_second_column_can_lead {n : ℕ} {i j : Fin 2}
    (leading : LeadingAt (fun r => (two_cell_boundary F n).boundary r j) i) : j = 1 := by
  fin_cases j
  · have entry := leading.1
    change two_cell_base_change F i 0 ≠ 0 at entry
    rw [two_cell_base_change_entry, if_neg (by simp)] at entry
    exact (entry rfl).elim
  · rfl

private theorem trace_unchanged {n s : ℕ} {P R : Matrix (Fin 2) (Fin 2) F}
    (trace : ColumnReductionTrace (two_cell_boundary F n).boundary s P R) :
    R = (two_cell_boundary F n).boundary := by
  induction trace with
  | start => rfl
  | @cancel _ _ _ _ _ _ _ earlier first second _ ih =>
      rw [ih] at first second
      exact (earlier.ne ((only_second_column_can_lead second).trans
        (only_second_column_can_lead first).symm)).elim

/-- At most one column can be nonzero, so no legal reduction uses a cancellation.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
theorem two_cell_reduction_unchanged {n : ℕ} (out : (two_cell_boundary F n).Reduction) :
    out.reduction.reduced = (two_cell_boundary F n).boundary :=
  trace_unchanged out.reduction.history

/-- Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
theorem rational_two_nonzero : ((2 : ℤ) : ℚ) ≠ 0 := by norm_num

/-- Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
theorem mod_two_two_zero : ((2 : ℤ) : ZMod 2) = 0 := by
  change (2 : ZMod 2) = 0
  exact ZMod.natCast_self 2

theorem two_cell_reduced_zero_of_coefficient_zero {n : ℕ} (out : (two_cell_boundary F n).Reduction)
    (zero : ((2 : ℤ) : F) = 0) : out.reduction.reduced = 0 := by
  rw [two_cell_reduction_unchanged]
  ext i j
  change two_cell_base_change F i j = 0
  rw [two_cell_base_change_entry, zero]
  split <;> rfl

noncomputable section

variable {n : ℕ} (out : (two_cell_boundary F n).Reduction)

private def q_birth : out.Births n := by
  refine ⟨0, ?_, rfl⟩
  funext i
  change out.reduction.reduced i 0 = 0
  rw [two_cell_reduction_unchanged]
  change two_cell_base_change F i 0 = 0
  rw [two_cell_base_change_entry, if_neg (by simp)]

private theorem lower_index (i : out.Births n) : i.val = 0 := by
  have degree : n + i.val.val = n := i.property.2
  exact Fin.ext (Nat.add_left_cancel (show n + i.val.val = n + 0 from degree))

private theorem upper_index (i : out.Births (n + 1)) : i.val = 1 := by
  have degree : n + i.val.val = n + 1 := i.property.2
  exact Fin.ext (Nat.add_left_cancel degree)

private def p_birth_of_coefficient_zero (zero : ((2 : ℤ) : F) = 0) : out.Births (n + 1) := by
  refine ⟨1, ?_, rfl⟩
  rw [two_cell_reduced_zero_of_coefficient_zero out zero]
  rfl

private theorem no_upper_birth_of_nonzero (nonzero : ((2 : ℤ) : F) ≠ 0)
    (i : out.Births (n + 1)) : False := by
  have entry := congrFun i.property.1 0
  change out.reduction.reduced 0 i.val = 0 at entry
  rw [upper_index out i, two_cell_reduction_unchanged] at entry
  change two_cell_base_change F 0 1 = 0 at entry
  exact nonzero (by simpa [two_cell_base_change_entry] using entry)

private theorem q_pivot (nonzero : ((2 : ℤ) : F) ≠ 0) :
    LeadingAt (fun r => out.reduction.reduced r 1) 0 := by
  rw [two_cell_reduction_unchanged]
  constructor
  · change two_cell_base_change F 0 1 ≠ 0
    simpa [two_cell_base_change_entry] using nonzero
  · intro row later
    have different : row ≠ 0 := later.ne.symm
    change two_cell_base_change F row 1 = 0
    simp [two_cell_base_change_entry, different]

private theorem all_deaths_infinite_of_zero (zero : ((2 : ℤ) : F) = 0)
    (k : ℕ) (i : out.Births k) : realDeath out two_cell_grades k i = ⊤ := by
  classical
  have unpaired : ¬ ∃ j, LeadingAt (fun r => out.reduction.reduced r j) i.val := by
    rintro ⟨j, pivot⟩
    have zero_entry : out.reduction.reduced i.val j = 0 :=
      congrFun (congrFun (two_cell_reduced_zero_of_coefficient_zero out zero) i.val) j
    exact pivot.1 zero_entry
  simp only [realDeath, dif_neg unpaired]

/-- A nonzero coefficient pairs q to p and gives the interval from zero to two. -/
theorem lower_endpoints_of_nonzero (nonzero : ((2 : ℤ) : F) ≠ 0) (i : out.Births n) :
    realBirth out two_cell_grades n i = 0 ∧
      realDeath out two_cell_grades n i = ((2 : ℝ) : WithTop ℝ) := by
  constructor
  · simp [realBirth, two_cell_grades, lower_index out i]
  · classical
    have pivot : LeadingAt (fun r => out.reduction.reduced r 1) i.val := by
      rw [lower_index out i]
      exact q_pivot out nonzero
    have occurs : ∃ j, LeadingAt (fun r => out.reduction.reduced r j) i.val := ⟨1, pivot⟩
    have chosen := out.distinct (Classical.choose_spec occurs) pivot
    simp [realDeath, occurs, chosen, two_cell_grades]

/-- A zero coefficient leaves the lower cell alive from grade zero. -/
theorem lower_endpoints_of_zero (zero : ((2 : ℤ) : F) = 0) (i : out.Births n) :
    realBirth out two_cell_grades n i = 0 ∧ realDeath out two_cell_grades n i = ⊤ := by
  exact ⟨by simp [realBirth, two_cell_grades, lower_index out i], all_deaths_infinite_of_zero out zero n i⟩

/-- A zero coefficient leaves the upper cell alive from grade two. -/
theorem upper_endpoints_of_zero (zero : ((2 : ℤ) : F) = 0) (i : out.Births (n + 1)) :
    realBirth out two_cell_grades (n + 1) i = 2 ∧ realDeath out two_cell_grades (n + 1) i = ⊤ := by
  exact ⟨by simp [realBirth, two_cell_grades, upper_index out i],
    all_deaths_infinite_of_zero out zero (n + 1) i⟩


private def lower_labels_equiv : out.Births n ≃ Unit where
  toFun _ := ()
  invFun _ := q_birth out
  left_inv i := Subtype.ext (lower_index out i).symm
  right_inv _ := rfl

private def upper_labels_equiv_of_zero (zero : ((2 : ℤ) : F) = 0) : out.Births (n + 1) ≃ Unit where
  toFun _ := ()
  invFun _ := p_birth_of_coefficient_zero out zero
  left_inv i := Subtype.ext (upper_index out i).symm
  right_inv _ := rfl

section Relabeling

variable {ι κ : Type w} (e : ι ≃ κ)
variable {b₀ : ι → ℝ} {d₀ : ι → WithTop ℝ} {b₁ : κ → ℝ} {d₁ : κ → WithTop ℝ}
variable (births : ∀ i, b₀ i = b₁ (e i)) (deaths : ∀ i, d₀ i = d₁ (e i))

include births deaths in
private theorem alive_relabel (t : ℝ) (i : ι) :
    realAlive b₀ d₀ t i ↔ realAlive b₁ d₁ t (e i) := by
  simp only [realAlive, births i, deaths i]

private def live_label_equiv (t : ℝ) :
    {i // realAlive b₀ d₀ t i} ≃ {j // realAlive b₁ d₁ t j} where
  toFun i := ⟨e i.val, (alive_relabel e births deaths t i.val).mp i.property⟩
  invFun j := ⟨e.symm j.val, (alive_relabel e births deaths t (e.symm j.val)).mpr
    (by simpa only [Equiv.apply_symm_apply] using j.property)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv j := Subtype.ext (e.apply_symm_apply j.val)

private def interval_diagram_relabel :
    realIntervalDiagram F b₀ d₀ ≅ realIntervalDiagram F b₁ d₁ := by
  classical
  let L (t : ℝ) := live_label_equiv e births deaths t
  refine NatIso.ofComponents
    (fun t => (LinearEquiv.piCongrLeft' F (fun _ => F) (L t)).toModuleIso) ?_
  intro r s arrow
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j
  change realTransition b₀ d₀ r s x ((L s).symm j) =
    realTransition b₁ d₁ r s (fun i => x ((L r).symm i)) j
  have same : realAlive b₀ d₀ r (e.symm j.val) ↔ realAlive b₁ d₁ r j.val := by
    simpa only [Equiv.apply_symm_apply] using alive_relabel e births deaths r (e.symm j.val)
  by_cases live : realAlive b₁ d₁ r j.val
  · have source := same.mpr live
    simp [realTransition, L, live_label_equiv, source, live]
  · have source : ¬ realAlive b₀ d₀ r (e.symm j.val) := fun h => live (same.mp h)
    simp [realTransition, L, live_label_equiv, source, live]

end Relabeling

private def empty_homology_of_no_birth (k : ℕ) (no_birth : out.Births k → False) :
    realFilteredHomology (two_cell_boundary F n) two_cell_grades two_cell_grades_monotone k ≅
      realIntervalDiagram F (Empty.elim : Empty → ℝ) (Empty.elim : Empty → WithTop ℝ) := by
  let e : out.Births k ≃ Empty :=
    { toFun := fun i => (no_birth i).elim
      invFun := Empty.elim
      left_inv := fun i => (no_birth i).elim
      right_inv := fun j => j.elim }
  exact realFilteredBarcodeIso out _ two_cell_grades_monotone k ≪≫
    interval_diagram_relabel e (fun i => (no_birth i).elim) (fun i => (no_birth i).elim)

/-- Over the rationals, the actual ordinary persistence in degree n has one bar from zero to two.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
def rational_lower_two_cell_homology_iso (n : ℕ) (output : (two_cell_boundary ℚ n).Reduction) :
    realFilteredHomology (two_cell_boundary ℚ n) two_cell_grades two_cell_grades_monotone n ≅
      realIntervalDiagram ℚ (fun _ : Unit => 0) (fun _ => ((2 : ℝ) : WithTop ℝ)) :=
  realFilteredBarcodeIso output _ two_cell_grades_monotone n ≪≫
    interval_diagram_relabel (lower_labels_equiv output)
      (fun i => (lower_endpoints_of_nonzero output rational_two_nonzero i).1)
      (fun i => (lower_endpoints_of_nonzero output rational_two_nonzero i).2)

/-- Over the rationals, the actual ordinary persistence in degree n + 1 has no bars.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
def rational_upper_two_cell_homology_iso (n : ℕ) (output : (two_cell_boundary ℚ n).Reduction) :
    realFilteredHomology (two_cell_boundary ℚ n) two_cell_grades two_cell_grades_monotone (n + 1) ≅
      realIntervalDiagram ℚ (Empty.elim : Empty → ℝ) (Empty.elim : Empty → WithTop ℝ) :=
  empty_homology_of_no_birth output (n + 1) (no_upper_birth_of_nonzero output rational_two_nonzero)

/-- Over the field of two elements, the actual degree n bar never dies.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
def mod_two_lower_two_cell_homology_iso (n : ℕ) (output : (two_cell_boundary (ZMod 2) n).Reduction) :
    realFilteredHomology (two_cell_boundary (ZMod 2) n) two_cell_grades two_cell_grades_monotone n ≅
      realIntervalDiagram (ZMod 2) (fun _ : Unit => 0) (fun _ => ⊤) :=
  realFilteredBarcodeIso output _ two_cell_grades_monotone n ≪≫
    interval_diagram_relabel (lower_labels_equiv output)
      (fun i => (lower_endpoints_of_zero output mod_two_two_zero i).1)
      (fun i => (lower_endpoints_of_zero output mod_two_two_zero i).2)

/-- Over the field of two elements, the actual degree n + 1 bar is born at two and never dies.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
def mod_two_upper_two_cell_homology_iso (n : ℕ) (output : (two_cell_boundary (ZMod 2) n).Reduction) :
    realFilteredHomology (two_cell_boundary (ZMod 2) n) two_cell_grades two_cell_grades_monotone (n + 1) ≅
      realIntervalDiagram (ZMod 2) (fun _ : Unit => 2) (fun _ => ⊤) :=
  realFilteredBarcodeIso output _ two_cell_grades_monotone (n + 1) ≪≫
    interval_diagram_relabel (upper_labels_equiv_of_zero output mod_two_two_zero)
      (fun i => (upper_endpoints_of_zero output mod_two_two_zero i).1)
      (fun i => (upper_endpoints_of_zero output mod_two_two_zero i).2)

/-- Ordinary persistence outside the two cell degrees has no bars over any field.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
def two_cell_other_degree_homology_iso (k : ℕ) (lower : k ≠ n) (upper : k ≠ n + 1) :
    realFilteredHomology (two_cell_boundary F n) two_cell_grades two_cell_grades_monotone k ≅
      realIntervalDiagram F (Empty.elim : Empty → ℝ) (Empty.elim : Empty → WithTop ℝ) := by
  apply empty_homology_of_no_birth out k
  intro i
  have index_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have degree : n + i.val.val = k := i.property.2
  rcases index_cases i.val with q | p
  · have equal : n = k := by simpa only [q, Fin.val_zero, add_zero] using degree
    exact lower equal.symm
  · exact upper (by simpa only [p, Fin.val_one] using degree.symm)

/-- Both fields use the same generator degrees and grades.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
theorem two_cell_degrees_and_grades_agree (n : ℕ) :
    (two_cell_boundary ℚ n).degree = (two_cell_boundary (ZMod 2) n).degree ∧
    (two_cell_boundary ℚ n).grade = (two_cell_boundary (ZMod 2) n).grade :=
  ⟨rfl, rfl⟩

/-- At grade two, the rational chain p/2 gives q as an actual incoming boundary.

Math Workspace anchor: h-6a7e5f1940dcf9e9 -/
theorem rational_p_half_bounds_q_at_two (n : ℕ) :
    ∃ x : (two_cell_boundary ℚ n).chains (n + 1) 2,
      ((two_cell_boundary ℚ n).incoming n 2 x).val = (![1, 0] : Fin 2 → ℚ) := by
  let coeff : Fin 2 → ℚ := ![0, 1 / 2]
  have chain : coeff ∈ (two_cell_boundary ℚ n).chains (n + 1) 2 := by
    constructor
    · intro i different
      fin_cases i
      · rfl
      · exact (different rfl).elim
    · intro i outside
      fin_cases i <;> norm_num [two_cell_boundary] at outside
  refine ⟨⟨coeff, chain⟩, ?_⟩
  funext i
  change (two_cell_base_change ℚ *ᵥ coeff) i = _
  fin_cases i <;>
    norm_num [coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, two_cell_base_change,
      two_cell_integral_boundary]

end

end MathLibrary.Topology.Persistence.Stability.TwoCellCoefficient
