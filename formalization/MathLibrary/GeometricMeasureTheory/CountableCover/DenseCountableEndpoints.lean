import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric MeasureTheory MathLibrary.Analysis.Whitney
open scoped Topology ENNReal NNReal MeasureTheory

/-- The rational points of the actual closed unit interval.

Math Workspace anchor: h-40c3cbc83eb9ae2e
-/
def rationalPointsInUnitInterval : Set ℝ :=
  Set.range (fun q : ℚ => (q : ℝ)) ∩ Icc 0 1

theorem rationalPointsInUnitInterval_countable :
    rationalPointsInUnitInterval.Countable :=
  (Set.countable_range (fun q : ℚ => (q : ℝ))).mono inter_subset_left

/-- The closed unit interval is the closure of its rational points.

Math Workspace anchor: h-40c3cbc83eb9ae2e
-/
theorem closure_rationalPointsInUnitInterval :
    closure rationalPointsInUnitInterval = Icc 0 1 := by
  refine le_antisymm (closure_minimal inter_subset_right isClosed_Icc) ?_
  have hInterior : Ioo (0 : ℝ) 1 ⊆ closure rationalPointsInUnitInterval := by
    intro x hx
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hLeft : max 0 (x - ε) < x := max_lt hx.1 (sub_lt_self x hε)
    have hRight : x < min 1 (x + ε) := lt_min hx.2 (lt_add_of_pos_right x hε)
    obtain ⟨q, hqL, hqR⟩ := exists_rat_btwn (hLeft.trans hRight)
    have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hqL.le
    have hq1 : (q : ℝ) ≤ 1 := hqR.le.trans (min_le_left _ _)
    have hql : x - ε < q := (le_max_right _ _).trans_lt hqL
    have hqr : (q : ℝ) < x + ε := hqR.trans_le (min_le_right _ _)
    refine ⟨q, ⟨mem_range_self q, hq0, hq1⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  calc
    Icc (0 : ℝ) 1 = closure (Ioo 0 1) := (closure_Ioo (by norm_num)).symm
    _ ⊆ closure (closure rationalPointsInUnitInterval) := closure_mono hInterior
    _ = closure rationalPointsInUnitInterval := closure_closure

/-- All endpoints of actual ternary word intervals. The Boolean coordinate
selects the left or right endpoint of the interval indexed by the word.

Math Workspace anchor: h-2bd5e8d4c9744105
-/
noncomputable def cantorCylinderEndpoints : Set ℝ :=
  Set.range fun w : List Bool × Bool => cantorPrefixValue 3 w.1 (cond w.2 1 0)

/-- The finite-word endpoints form a countable set.

Math Workspace anchor: h-2bd5e8d4c9744105
-/
theorem cantorCylinderEndpoints_countable : cantorCylinderEndpoints.Countable :=
  Set.countable_range _

/-- All word endpoints belong to the standard Cantor set.

Math Workspace anchor: h-2bd5e8d4c9744105
-/
theorem cantorCylinderEndpoints_subset :
    cantorCylinderEndpoints ⊆ cantorSet := by
  rintro x ⟨⟨w, b⟩, rfl⟩
  cases b
  · exact (cantor_cylinder_endpoints_mem w).1.1
  · exact (cantor_cylinder_endpoints_mem w).2.1

/-- The Cantor set is exactly the closure of its word endpoints. Every point
is within one level length of a genuine endpoint at any prescribed level.

Math Workspace anchor: h-2bd5e8d4c9744105
-/
theorem closure_cantorCylinderEndpoints : closure cantorCylinderEndpoints = cantorSet := by
  refine le_antisymm (closure_minimal cantorCylinderEndpoints_subset isClosed_cantorSet) ?_
  intro x hx
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3⁻¹ : ℝ) < 1)
  have hlevel : x ∈ preCantorSet n := mem_iInter.1 hx n
  rw [preCantorSet_eq_word_intervals] at hlevel
  obtain ⟨p, hpn, hxp⟩ := hlevel
  have hwidth : cantorPrefixValue 3 p 1 - cantorPrefixValue 3 p 0 = (3⁻¹ : ℝ)^p.length := by
    rw [cantor_prefix_three_eq_digit_sum p 1, cantor_prefix_three_eq_digit_sum p 0]
    ring
  have hclose : dist x (cantorPrefixValue 3 p 0) < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxp.1)]
    calc
      _ ≤ cantorPrefixValue 3 p 1 - cantorPrefixValue 3 p 0 := sub_le_sub_right hxp.2 _
      _ = (3⁻¹ : ℝ)^n := by rw [hwidth, hpn]
      _ < ε := hn
  exact ⟨cantorPrefixValue 3 p 0, ⟨(p, false), rfl⟩, hclose⟩

end MathLibrary.GeometricMeasureTheory
