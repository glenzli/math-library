import MathLibrary.Topology.Rips.DuplicatedVertex
import MathLibrary.Topology.PersistenceStability.RipsStability
import MathLibrary.Topology.PersistenceStability.TwoPointRipsBarcode
import Mathlib.Tactic.NormNum

/-!
# Ordinary Rips intervals after duplicating one of two vertices
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence.Stability

open Persistence PersistenceStability RipsStages

private def original_vertex : Fin 3 → Fin 2 :=
  finTwoEquiv.symm ∘ Rips.duplicate_projection

private theorem original_vertex_surjective : Function.Surjective original_vertex := by
  apply finTwoEquiv.symm.surjective.comp
  intro j
  cases j with
  | false => exact ⟨0, by decide⟩
  | true => exact ⟨2, by decide⟩

private theorem duplicate_dist_is_pullback :
    Rips.duplicate_dist = Rips.pullback (twoPointDist 1) original_vertex := by
  funext i j
  simp [Rips.duplicate_dist, Rips.pullback, twoPointDist, original_vertex,
    finTwoEquiv.symm.injective.eq_iff]

/-- Duplicating the first vertex gives the same two nonempty ordinary H0 intervals as
the original two points at distance one.

Math Workspace anchor: h-dd781d2bdeed507f -/
theorem duplicated_rips_barcode_matching_zero {F : Type} [Field F]
    (output : (ripsFilteredBoundary Rips.duplicate_dist F).Reduction) :
    HasMatching (rips_barcode output 0) (twoPointBarcode 1 (by norm_num)) 0 := by
  suffices pullback_result : ∀ (d : Fin 3 → Fin 3 → ℝ),
      d = Rips.pullback (twoPointDist 1) original_vertex → ∀ out : (ripsFilteredBoundary d F).Reduction,
        HasMatching (rips_barcode out 0) (twoPointBarcode 1 (by norm_num)) 0 from
    pullback_result _ duplicate_dist_is_pullback output
  intro d equal out
  subst d
  let base := (ripsFilteredBoundary (twoPointDist 1) F).chooseReduction
  have matching := pullback_rips_barcode_matching_zero (twoPointDist 1)
    original_vertex_surjective 0 out base
  simpa only [zero_add] using matching.trans (twoPoint_rips_barcode_matching_zero 1 (by norm_num) base)


noncomputable section

variable {F : Type} [Field F]
variable (output : (ripsFilteredBoundary Rips.duplicate_dist F).Reduction)

private def vertex_face (v : Fin 3) : FaceLabel (Fin 3) :=
  ⟨[v], by simp⟩

private theorem face_degree_zero_is_vertex (face : FaceLabel (Fin 3)) (degree : face.degree = 0) :
    ∃ v, face = vertex_face v := by
  rcases face with ⟨word, valid⟩
  cases word with
  | nil => exact (valid.1 rfl).elim
  | cons v tail =>
      cases tail with
      | nil => exact ⟨v, rfl⟩
      | cons w rest =>
          change (v :: w :: rest).length - 1 = 0 at degree
          simp at degree

private def vertex_birth (v : Fin 3) : output.Births 0 := by
  let column := (enumerateFaces Rips.duplicate_dist).symm (vertex_face v)
  have degree_zero : (ripsFilteredBoundary Rips.duplicate_dist F).degree column = 0 := by
    change ((enumerateFaces Rips.duplicate_dist)
      ((enumerateFaces Rips.duplicate_dist).symm (vertex_face v))).degree = 0
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨column, ?_, degree_zero⟩
  funext row
  change output.reduction.reduced row column = 0
  by_contra nonzero
  have impossible := output.reduction.reduced_degree row column nonzero
  omega

private def vertex_birth_equiv : Fin 3 ≃ output.Births 0 :=
  Equiv.ofBijective (vertex_birth output) ⟨by
    intro v w equal
    have same := congrArg
      (fun i : output.Births 0 => (enumerateFaces Rips.duplicate_dist) i.val) equal
    have faces : vertex_face v = vertex_face w := by
      simpa only [vertex_birth, Equiv.apply_symm_apply] using same
    have words := congrArg (fun f : FaceLabel (Fin 3) => f.val) faces
    simpa [vertex_face] using words, by
    intro i
    obtain ⟨v, same⟩ := face_degree_zero_is_vertex _ i.property.2
    refine ⟨v, Subtype.ext ?_⟩
    apply (enumerateFaces Rips.duplicate_dist).injective
    change (enumerateFaces Rips.duplicate_dist)
      ((enumerateFaces Rips.duplicate_dist).symm (vertex_face v)) = _
    rw [Equiv.apply_symm_apply, ← same]⟩

private theorem vertex_threshold_zero (v : Fin 3) :
    FaceLabel.threshold Rips.duplicate_dist (vertex_face v) = 0 := by
  apply le_antisymm
  · apply (FaceLabel.mem_rips_iff_threshold_le Rips.duplicate_dist (vertex_face v) 0).mp
    rw [Rips.duplicate_zero_faces]
    fin_cases v <;> decide
  · have member : v ∈ (vertex_face v).vertices := by
      simp [vertex_face, FaceLabel.vertices]
    have diagonal := (FaceLabel.threshold_le_iff Rips.duplicate_dist (vertex_face v) _).mp
      le_rfl v member v member
    simpa [Rips.duplicate_dist, Rips.pullback] using diagonal

private theorem birth_zero (i : output.Births 0) : intervalBirth output 0 i = 0 := by
  obtain ⟨v, same⟩ := face_degree_zero_is_vertex _ i.property.2
  change (ordered_levels Rips.duplicate_dist
    ((enumerateFaces Rips.duplicate_dist i.val).grade Rips.duplicate_dist)).val = 0
  rw [FaceLabel.grade_level, same]
  exact vertex_threshold_zero v

private theorem diagonal_cost_not_le_zero (I : Interval) :
    ¬ I.diagonalCost ≤ ((0 : ℝ) : WithTop ℝ) := by
  intro cost
  cases death : I.death using WithTop.recTopCoe with
  | top => exact Interval.death_ne_top_of_diagonalCost_le cost death
  | coe d =>
      have strict : I.birth < d := WithTop.coe_lt_coe.mp (death ▸ I.nonempty)
      have real_cost : (d - I.birth) / 2 ≤ 0 := by
        simpa [Interval.diagonalCost, death] using cost
      linarith

/-- Every genuine bar is paired at zero budget, so the two surviving labels form a bijection.

Math Workspace anchor: h-dd781d2bdeed507f -/
def duplicated_rips_nonempty_label_equiv : RipsBarcodeLabels output 0 ≃ Fin 2 := by
  classical
  let matching := Classical.choose (duplicated_rips_barcode_matching_zero output)
  have budget := Classical.choose_spec (duplicated_rips_barcode_matching_zero output)
  change matching.WithinBudget (rips_barcode output 0) (twoPointBarcode 1 (by norm_num)) 0 at budget
  have left_total (i : RipsBarcodeLabels output 0) : ∃ j, matching.pairs i j := by
    by_contra absent
    exact diagonal_cost_not_le_zero _ (budget.left_unmatched i absent)
  let partner (i : RipsBarcodeLabels output 0) := Classical.choose (left_total i)
  have paired (i : RipsBarcodeLabels output 0) : matching.pairs i (partner i) :=
    Classical.choose_spec (left_total i)
  refine Equiv.ofBijective partner ⟨?_, ?_⟩
  · intro i j equal
    have other := paired j
    rw [← equal] at other
    exact matching.left_unique (paired i) other
  · intro j
    have right_total : ∃ i, matching.pairs i j := by
      by_contra absent
      exact diagonal_cost_not_le_zero _ (budget.right_unmatched j absent)
    obtain ⟨i, pair⟩ := right_total
    exact ⟨i, matching.right_unique (paired i) pair⟩

private theorem pivot_of_death_zero (i : output.Births 0)
    (death : intervalDeath output 0 i = ((0 : ℝ) : WithTop ℝ)) :
    ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val := by
  classical
  by_contra absent
  have impossible : intervalDeath output 0 i = ⊤ := by
    simp [intervalDeath, intervalDeathStage, absent]
  simp [death] at impossible

/-- Exactly one raw degree-zero birth dies at its birth threshold zero, at an actual
pivot of the given legal reduction. It is removed when retaining nonempty bars.

Math Workspace anchor: h-dd781d2bdeed507f -/
theorem duplicated_rips_unique_empty_h0_birth :
    ∃! i : output.Births 0, intervalBirth output 0 i = 0 ∧
      intervalDeath output 0 i = ((0 : ℝ) : WithTop ℝ) ∧
        ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val := by
  classical
  let active (i : output.Births 0) :=
    (intervalBirth output 0 i : WithTop ℝ) < intervalDeath output 0 i
  have raw_count : Fintype.card (output.Births 0) = 3 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (vertex_birth_equiv output).symm
  have active_count : Fintype.card {i // active i} = 2 := by
    let labels : {i // active i} ≃ Fin 2 := duplicated_rips_nonempty_label_equiv output
    exact (Fintype.card_congr labels).trans (Fintype.card_fin 2)
  have empty_count : Fintype.card {i // ¬ active i} = 1 := by
    rw [Fintype.card_subtype_compl, raw_count, active_count]
  obtain ⟨chosen, only⟩ := Fintype.card_eq_one_iff.mp empty_count
  have empty_iff (i : output.Births 0) :
      (¬ active i) ↔ intervalBirth output 0 i = 0 ∧
        intervalDeath output 0 i = ((0 : ℝ) : WithTop ℝ) := by
    constructor
    · intro inactive
      have birth := birth_zero output i
      have death := le_antisymm (le_of_not_gt inactive) (intervalBirth_le_death output 0 i)
      rw [birth] at death
      exact ⟨birth, death⟩
    · rintro ⟨birth, death⟩
      change ¬ (intervalBirth output 0 i : WithTop ℝ) < intervalDeath output 0 i
      rw [birth, death]
      exact lt_irrefl _
  have endpoints := (empty_iff chosen.val).mp chosen.property
  refine ⟨chosen.val, ⟨endpoints.1, endpoints.2, pivot_of_death_zero output _ endpoints.2⟩, ?_⟩
  intro i facts
  exact congrArg Subtype.val (only ⟨i, (empty_iff i).mpr ⟨facts.1, facts.2.1⟩⟩)

/-- At zero the Rips faces form one edge and an isolated vertex, and at one they form
the full simplex. The two ordinary H0 bars survive and the single zero-length
raw birth has an actual pivot.

Math Workspace anchor: h-dd781d2bdeed507f -/
theorem duplicated_rips_faces_and_barcode :
    (∀ σ : Finset (Fin 3), σ ∈ (Rips.rips Rips.duplicate_dist 0).faces ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2})) ∧
    Rips.rips Rips.duplicate_dist 1 = ⊤ ∧
    HasMatching (rips_barcode output 0) (twoPointBarcode 1 (by norm_num)) 0 ∧
    (∃! i : output.Births 0, intervalBirth output 0 i = 0 ∧
      intervalDeath output 0 i = ((0 : ℝ) : WithTop ℝ) ∧
        ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val) :=
  ⟨Rips.duplicate_zero_faces, Rips.duplicate_one_full, duplicated_rips_barcode_matching_zero output,
    duplicated_rips_unique_empty_h0_birth output⟩

end

end MathLibrary.Topology.Persistence.Stability
