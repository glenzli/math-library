import MathLibrary.Topology.PersistenceStability.CriticalEdgeFiltration
import MathLibrary.Topology.PersistenceStability.FixedComplexStability
import MathLibrary.Topology.PersistenceStability.LongBars
import MathLibrary.Topology.PersistenceStability.RipsGradePerturbation
import MathLibrary.Topology.PersistenceStability.TwoPointStabilityExamples

/-!
# Exact stability and the sharp long-bar threshold on one filtered edge
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

noncomputable section

private theorem twice_pos (ε : ℝ) (positive : 0 < ε) : 0 < 2 * ε := by
  linarith

private def edgeMatching : PartialMatching (Fin 2) Unit where
  pairs i _ := i = 0
  left_unique := by
    intro i j i' first second
    exact first.trans second.symm
  right_unique := by
    intro i j j' first second
    exact Subsingleton.elim j j'

private theorem finite_edge_diagonal_cost (ε : ℝ) (positive : 0 < ε) :
    (twoPointBarcode (2 * ε) (twice_pos ε positive) 1).diagonalCost = (ε : WithTop ℝ) := by
  change (((2 * ε - 0) / 2 : ℝ) : WithTop ℝ) = ↑ε
  congr 1
  ring

private theorem exact_edge_barcode_cost (ε : ℝ) (positive : 0 < ε) :
    bottleneck (twoPointBarcode (2 * ε) (twice_pos ε positive)) criticalEdgeInfiniteBarcode =
      (ε : WithTop ℝ) := by
  let first := twoPointBarcode (2 * ε) (twice_pos ε positive)
  let second := criticalEdgeInfiniteBarcode
  apply le_antisymm
  · apply (bottleneck_le_iff _ _ ε).mpr
    refine ⟨edgeMatching, ⟨positive.le, ?_, ?_, ?_⟩⟩
    · intro i j paired
      change i = 0 at paired
      subst i
      change (↑|(0 : ℝ) - 0| : WithTop ℝ) ≤ ↑ε
      simpa using positive.le
    · intro i absent
      fin_cases i
      · exact (absent ⟨(), rfl⟩).elim
      · exact (finite_edge_diagonal_cost ε positive).le
    · intro j absent
      exact (absent ⟨0, rfl⟩).elim
  · change (ε : WithTop ℝ) ≤ bottleneck first second
    cases distance : bottleneck first second using WithTop.recTopCoe with
    | top => exact le_top
    | coe c =>
        obtain ⟨matching, budget⟩ := (bottleneck_le_iff first second c).mp distance.le
        have absent : ¬ ∃ j, matching.pairs 1 j := by
          rintro ⟨j, paired⟩
          have death := (Interval.top_iff_of_pairCost_le (budget.matched paired)).mpr
            (show (second j).death = ⊤ from rfl)
          exact WithTop.coe_ne_top
            (show ((2 * ε : ℝ) : WithTop ℝ) = ⊤ from death)
        exact (finite_edge_diagonal_cost ε positive).ge.trans (budget.left_unmatched 1 absent)

/-- The actual optimum H0 bottleneck distance of the two edge filtrations is the perturbation.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_h0_bottleneck (ε : ℝ) (positive : 0 < ε) (F : Type) [Field F]
    (left : (ripsFilteredBoundary (criticalEdgeFirst ε) F).Reduction)
    (right : (ripsFilteredBoundary (criticalEdgeSecond ε) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) = (ε : WithTop ℝ) := by
  rw [bottleneck_eq_of_zero_matching (criticalEdge_first_h0_matching_zero ε positive left)
    (criticalEdge_second_h0_matching_zero ε positive right)]
  exact exact_edge_barcode_cost ε positive

private theorem pairwise_edge_grade_change (ε : ℝ) (positive : 0 < ε) (i j : Fin 2) :
    |criticalEdgeFirst ε i j - criticalEdgeSecond ε i j| ≤ ε := by
  have arithmetic : 2 * ε - ε = ε := by ring
  fin_cases i <;> fin_cases j <;>
    norm_num [criticalEdgeFirst, criticalEdgeSecond, twoPointDist, arithmetic,
      abs_of_nonneg positive.le, positive.le]

private def laterVertex : FaceLabel (Fin 2) := ⟨[1], by simp⟩

private theorem later_vertex_grade (d : Fin 2 → Fin 2 → ℝ) :
    FaceLabel.threshold d laterVertex = d 1 1 := by
  have vertices : laterVertex.vertices = {1} := by simp [FaceLabel.vertices, laterVertex]
  apply le_antisymm
  · apply (FaceLabel.threshold_le_iff d laterVertex _).mpr
    intro u hu v hv
    rw [vertices, Finset.mem_singleton] at hu hv
    rw [hu, hv]
  · have member : 1 ∈ laterVertex.vertices := by simp [vertices]
    exact (FaceLabel.threshold_le_iff d laterVertex _).mp le_rfl 1 member 1 member

/-- The canonical simplex grades differ by exactly the same amount: the later vertex attains it.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_max_grade_change (ε : ℝ) (positive : 0 < ε) :
    maxGradeChange (FaceLabel.threshold (criticalEdgeFirst ε))
      (FaceLabel.threshold (criticalEdgeSecond ε)) = ε := by
  apply le_antisymm
  · rw [maxGradeChange, Finset.max'_le_iff]
    intro r member
    rcases Finset.mem_insert.mp member with rfl | m
    · exact positive.le
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp m
      exact face_threshold_abs_sub_le _ _ s (pairwise_edge_grade_change ε positive)
  · have bound := abs_grade_diff_le_max (FaceLabel.threshold (criticalEdgeFirst ε))
      (FaceLabel.threshold (criticalEdgeSecond ε)) laterVertex
    rw [later_vertex_grade, later_vertex_grade] at bound
    simpa [criticalEdgeFirst, criticalEdgeSecond, twoPointDist, abs_of_nonneg positive.le] using bound

/-- The actual barcodes of a common finite boundary retain distinct long finite labels under a
uniform perturbation smaller than half the length threshold.

Math Workspace anchor: h-0c128b5e96d47f8b -/
theorem FixedBoundary.card_long_finite_labels_of_grade_bound {ι F : Type*}
    [Fintype ι] [LinearOrder ι] [Field F] (P : FixedBoundary ι F)
    (f g : ι → ℝ) (validF : P.Admissible f) (validG : P.Admissible g) (k n : ℕ)
    (ε L : ℝ) (nonnegative : 0 ≤ ε) (bound : ∀ i, |f i - g i| ≤ ε) (strict : 2 * ε < L)
    (left_count : n ≤ Nat.card (LongFiniteLabels (P.barcode f validF k) L)) :
    n ≤ Nat.card (LongFiniteLabels (P.barcode g validG k) (L - 2 * ε)) :=
  card_long_finite_labels_ge_of_bottleneck_le
    (P.bottleneck_le_of_grade_bound f g validF validG k nonnegative bound) strict left_count

private theorem no_finite_label_of_zero_match {ι : Type*} (A : ι → Interval) {L : ℝ}
    (matched : HasMatching A criticalEdgeInfiniteBarcode 0) : IsEmpty (LongFiniteLabels A L) := by
  obtain ⟨matching, cost⟩ := matched
  refine ⟨?_⟩
  rintro ⟨i, d, finite_death, _⟩
  have absent : ¬ ∃ j, matching.pairs i j := by
    rintro ⟨j, paired⟩
    have infinite := (Interval.top_iff_of_pairCost_le (cost.matched paired)).mpr
      (show (criticalEdgeInfiniteBarcode j).death = ⊤ from rfl)
    exact WithTop.coe_ne_top (finite_death.symm.trans infinite)
  have half : (d - (A i).birth) / 2 ≤ 0 := by
    simpa [Interval.diagonalCost, finite_death] using cost.left_unmatched i absent
  have nonempty := (A i).nonempty
  rw [finite_death, WithTop.coe_lt_coe] at nonempty
  linarith

/-- At the critical length there is at least one long finite bar before the grade change and
no nonempty finite bar afterwards, even for arbitrary legal reductions.

Math Workspace anchor: h-0c128b5e96d47f8b -/
theorem criticalEdge_long_bar_disappears (ε : ℝ) (positive : 0 < ε) (F : Type) [Field F]
    (left : (ripsFilteredBoundary (criticalEdgeFirst ε) F).Reduction)
    (right : (ripsFilteredBoundary (criticalEdgeSecond ε) F).Reduction) :
    1 ≤ Nat.card (LongFiniteLabels (rips_barcode left 0) (2 * ε)) ∧
      Nat.card (LongFiniteLabels (rips_barcode right 0) (2 * ε - 2 * ε)) = 0 := by
  constructor
  · let explicit := twoPointBarcode (2 * ε) (twice_pos ε positive)
    letI : Nonempty (LongFiniteLabels explicit (2 * ε)) :=
      ⟨⟨1, 2 * ε, rfl, by change 2 * ε ≤ 2 * ε - 0; rw [sub_zero]⟩⟩
    have count : 1 ≤ Nat.card (LongFiniteLabels explicit (2 * ε)) :=
      Nat.succ_le_iff.mpr Nat.card_pos
    have kept := card_long_finite_labels_ge_of_hasMatching
      (criticalEdge_first_h0_matching_zero ε positive left).symm
      (show 2 * (0 : ℝ) < 2 * ε by linarith) count
    simpa only [mul_zero, sub_zero] using kept
  · letI : IsEmpty (LongFiniteLabels (rips_barcode right 0) (2 * ε - 2 * ε)) :=
      no_finite_label_of_zero_match _ (criticalEdge_second_h0_matching_zero ε positive right)
    exact Nat.card_of_isEmpty

end

end MathLibrary.Topology.Persistence.Stability
