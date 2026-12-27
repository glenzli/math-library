import MathLibrary.Topology.PersistenceStability.TwoPointCorrespondence
import MathLibrary.Topology.PersistenceStability.TwoPointRipsBarcode
import MathLibrary.Topology.PersistenceStability.TwoIntervalBottleneck
import Mathlib.Tactic.FinCases

/-!
# Exact zero-dimensional bottleneck distances for two-point Rips filtrations
-/

open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

universe u

private theorem bottleneck_le_of_zero_matching {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {A : ι → Interval} {A' : ι' → Interval} {B : κ → Interval} {B' : κ' → Interval}
    (left : HasMatching A A' 0) (right : HasMatching B B' 0) :
    bottleneck A B ≤ bottleneck A' B' := by
  have zeroLeft : bottleneck A A' ≤ 0 := by
    simpa only [WithTop.coe_zero] using (bottleneck_le_iff _ _ 0).mpr left
  have zeroRight : bottleneck B' B ≤ 0 := by
    simpa only [WithTop.coe_zero] using (bottleneck_le_iff _ _ 0).mpr right.symm
  calc
    bottleneck A B ≤ bottleneck A A' + bottleneck A' B := bottleneck_triangle A A' B
    _ ≤ 0 + (bottleneck A' B' + 0) :=
      add_le_add zeroLeft ((bottleneck_triangle A' B' B).trans (add_le_add_right zeroRight _))
    _ = bottleneck A' B' := by simp

/-- Replacing either barcode by a zero-budget equivalent barcode preserves its distance
to the other barcode.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem bottleneck_eq_of_zero_matching {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {A : ι → Interval} {A' : ι' → Interval} {B : κ → Interval} {B' : κ' → Interval}
    (left : HasMatching A A' 0) (right : HasMatching B B' 0) :
    bottleneck A B = bottleneck A' B' :=
  le_antisymm (bottleneck_le_of_zero_matching left right)
    (bottleneck_le_of_zero_matching left.symm right.symm)

private theorem match_two_labels (a : ℝ) (ha : 0 < a) :
    HasMatching (twoPointBarcode a ha) (two_interval_barcode a ha) 0 := by
  have preserves (i : Fin 2) : twoPointBarcode a ha i = two_interval_barcode a ha (finTwoEquiv i) := by
    fin_cases i <;> rfl
  let relabel : PartialMatching (Fin 2) Bool :=
    { pairs := fun i j => finTwoEquiv i = j
      left_unique := by
        intro i j label first second
        exact finTwoEquiv.injective (first.trans second.symm)
      right_unique := by
        intro i j label first second
        exact first.symm.trans second }
  refine ⟨relabel, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change finTwoEquiv i = j at paired
    rw [← paired, ← preserves i]
    cases endpoint : (twoPointBarcode a ha i).death using WithTop.recTopCoe <;>
      simp [Interval.pairCost, endpoint]
  · intro i absent
    exact (absent ⟨finTwoEquiv i, rfl⟩).elim
  · intro j absent
    exact (absent ⟨finTwoEquiv.symm j, finTwoEquiv.apply_symm_apply j⟩).elim

variable {V F : Type u} [PseudoMetricSpace V] [LinearOrder V] [Fintype V] [Field F]

omit [Fintype V] in
private theorem two_point_distance_representation (e : Fin 2 ≃o V) (a : ℝ)
    (values : ∀ x y : V, dist x y = if x = y then 0 else a) :
    (dist : V → V → ℝ) = Rips.pullback (twoPointDist a) e.symm := by
  funext x y
  rw [values]
  change (if x = y then 0 else a) = if e.symm x = e.symm y then 0 else a
  simp [e.symm.injective.eq_iff]

/-- Identify the actual ordinary Rips barcode with the two intervals in the cost formula.

Math Workspace anchor: h-444c2634b7197ad4 -/
theorem metric_two_point_rips_matching (e : Fin 2 ≃o V) (a : ℝ) (ha : 0 < a)
    (values : ∀ x y : V, dist x y = if x = y then 0 else a)
    (output : (ripsFilteredBoundary (dist : V → V → ℝ) F).Reduction) :
    HasMatching (rips_barcode output 0) (two_interval_barcode a ha) 0 := by
  suffices exact_model : ∀ (d : V → V → ℝ),
      d = Rips.pullback (twoPointDist a) e.symm → ∀ (out : (ripsFilteredBoundary d F).Reduction),
        HasMatching (rips_barcode out 0) (two_interval_barcode a ha) 0 from
    exact_model _ (two_point_distance_representation e a values) output
  intro d model out
  subst d
  simpa only [add_zero] using
    (relabeled_twoPoint_rips_barcode_matching_zero e a ha out).trans (match_two_labels a ha)

variable {W : Type u} [PseudoMetricSpace W] [LinearOrder W] [Fintype W]

/-- The two possible finite-interval matches give the exact bottleneck distance between
the actual H0 barcodes of the two spaces.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem two_point_rips_bottleneck_eq (e : Fin 2 ≃o V) (f : Fin 2 ≃o W)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (valuesV : ∀ x y : V, dist x y = if x = y then 0 else a)
    (valuesW : ∀ x y : W, dist x y = if x = y then 0 else b)
    (left : (ripsFilteredBoundary (dist : V → V → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : W → W → ℝ) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) =
      ((min |a - b| (max a b / 2) : ℝ) : WithTop ℝ) := by
  rw [bottleneck_eq_of_zero_matching (metric_two_point_rips_matching e a ha valuesV left)
    (metric_two_point_rips_matching f b hb valuesW right)]
  exact bottleneck_two_interval_barcodes a b ha hb

variable [Nonempty V] [Nonempty W]

/-- Equality in the finite GH stability bound occurs precisely when pairing the
finite intervals is at least as good as discarding both.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem two_point_rips_gh_equality_iff (e : Fin 2 ≃o V) (f : Fin 2 ≃o W)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (valuesV : ∀ x y : V, dist x y = if x = y then 0 else a)
    (valuesW : ∀ x y : W, dist x y = if x = y then 0 else b)
    (left : (ripsFilteredBoundary (dist : V → V → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : W → W → ℝ) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) =
      ((2 * Rips.Correspondence.finiteGH (X := V) (Y := W) : ℝ) : WithTop ℝ) ↔
      |a - b| ≤ max a b / 2 := by
  rw [Rips.Correspondence.twice_finiteGH_eq_abs_two_point_distances e.toEquiv f.toEquiv ha hb valuesV valuesW,
    bottleneck_eq_of_zero_matching (metric_two_point_rips_matching e a ha valuesV left)
      (metric_two_point_rips_matching f b hb valuesW right)]
  exact bottleneck_two_intervals_eq_abs_iff a b ha hb

/-- The spacings four and five attain the factor two for the actual Rips barcodes.

Math Workspace anchor: h-444c2634b7197ad4 -/
theorem two_point_rips_four_five_sharp (e : Fin 2 ≃o V) (f : Fin 2 ≃o W)
    (valuesV : ∀ x y : V, dist x y = if x = y then 0 else 4)
    (valuesW : ∀ x y : W, dist x y = if x = y then 0 else 5)
    (left : (ripsFilteredBoundary (dist : V → V → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : W → W → ℝ) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) = 1 ∧
      Rips.Correspondence.finiteGH (X := V) (Y := W) = 1 / 2 := by
  constructor
  · rw [bottleneck_eq_of_zero_matching (metric_two_point_rips_matching e 4 (by norm_num) valuesV left)
      (metric_two_point_rips_matching f 5 (by norm_num) valuesW right)]
    exact bottleneck_four_five
  · have value := Rips.Correspondence.twice_finiteGH_eq_abs_two_point_distances
      e.toEquiv f.toEquiv (by norm_num : 0 < (4 : ℝ)) (by norm_num : 0 < (5 : ℝ)) valuesV valuesW
    have scalar : |(4 : ℝ) - 5| = 1 := by norm_num
    rw [scalar] at value
    linarith

end MathLibrary.Topology.Persistence.Stability
