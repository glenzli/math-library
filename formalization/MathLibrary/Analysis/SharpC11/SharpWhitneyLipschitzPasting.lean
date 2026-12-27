import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyGapGeometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set MathLibrary.Analysis.Whitney
open scoped NNReal

/-- A segment whose open interior misses the compact set is contained in one
closed bounded gap or one of the two closed exterior rays. -/
theorem closed_gap_or_exterior_of_disjoint_Ioo {E : Set ℝ} (hE : IsCompact E)
    {a b x y : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b)
    (hxy : x < y) (hAvoid : Disjoint (Ioo x y) E) :
    (∃ gap : Gap E, x ∈ Icc gap.left gap.right ∧ y ∈ Icc gap.left gap.right) ∨
      (x ∈ Iic a ∧ y ∈ Iic a) ∨ (x ∈ Ici b ∧ y ∈ Ici b) := by
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have hNo := Set.disjoint_left.mp hAvoid
  have hz : z ∉ E := hNo ⟨hxz, hzy⟩
  rcases compact_complement_gap_cases hE ha hb hz with hLeft | hRight | ⟨gap, hGap⟩
  · have hya : y ≤ a :=
      le_of_not_gt fun hay => hNo ⟨(hxz.trans hLeft), hay⟩ ha.1
    exact Or.inr (Or.inl ⟨hxy.le.trans hya, hya⟩)
  · have hbx : b ≤ x :=
      le_of_not_gt fun hxb => hNo ⟨hxb, hRight.trans hzy⟩ hb.1
    exact Or.inr (Or.inr ⟨hbx, hbx.trans hxy.le⟩)
  · have hL : gap.left ≤ x :=
      le_of_not_gt fun hxL => hNo ⟨hxL, hGap.1.trans hzy⟩ gap.left_mem
    have hR : y ≤ gap.right :=
      le_of_not_gt fun hRy => hNo ⟨hxz.trans hGap.2, hRy⟩ gap.right_mem
    exact Or.inl ⟨gap, ⟨hL, hxy.le.trans hR⟩, ⟨hL.trans hxy.le, hR⟩⟩

private theorem real_dist_eq_y_sub_x_of_ordered {x y : ℝ} (hxy : x ≤ y) : dist x y = y - x := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]

/-- Lipschitz bounds with the same constant on the compact set, every closed
bounded gap, and the closed exterior rays give that exact global constant. -/
theorem lipschitzWith_of_compact_gap_pieces {E : Set ℝ} (hE : IsCompact E)
    {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) {M : ℝ≥0} {g : ℝ → ℝ}
    (hOnE : LipschitzOnWith M g E)
    (hOnGap : ∀ gap : Gap E, LipschitzOnWith M g (Icc gap.left gap.right))
    (hOnLeft : LipschitzOnWith M g (Iic a)) (hOnRight : LipschitzOnWith M g (Ici b)) :
    LipschitzWith M g := by
  have hSinglePiece (x y : ℝ) (hxy : x ≤ y) (hAvoid : Disjoint (Ioo x y) E) :
      dist (g x) (g y) ≤ (M : ℝ) * dist x y := by
    rcases eq_or_lt_of_le hxy with rfl | hxy'
    · simp
    · rcases closed_gap_or_exterior_of_disjoint_Ioo hE ha hb hxy' hAvoid with
        ⟨gap, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact lipschitzOnWith_iff_dist_le_mul.mp (hOnGap gap) x hx y hy
      · exact lipschitzOnWith_iff_dist_le_mul.mp hOnLeft x hx y hy
      · exact lipschitzOnWith_iff_dist_le_mul.mp hOnRight x hx y hy
  have hOrdered (x y : ℝ) (hxy : x ≤ y) :
      dist (g x) (g y) ≤ (M : ℝ) * dist x y := by
    by_cases hMeet : (E ∩ Icc x y).Nonempty
    · have hSegment : IsCompact (E ∩ Icc x y) := hE.inter_right isClosed_Icc
      obtain ⟨p, hp⟩ := hSegment.exists_isLeast hMeet
      obtain ⟨q, hq⟩ := hSegment.exists_isGreatest hMeet
      have hxp : x ≤ p := hp.1.2.1
      have hpq : p ≤ q := hp.2 hq.1
      have hqy : q ≤ y := hq.1.2.2
      have hBefore : Disjoint (Ioo x p) E := by
        apply Set.disjoint_left.mpr
        intro z hz hzE
        exact hz.2.not_ge (hp.2 ⟨hzE, hz.1.le, hz.2.le.trans hp.1.2.2⟩)
      have hAfter : Disjoint (Ioo q y) E := by
        apply Set.disjoint_left.mpr
        intro z hz hzE
        exact hz.1.not_ge (hq.2 ⟨hzE, hq.1.2.1.trans hz.1.le, hz.2.le⟩)
      calc
        _ ≤ dist (g x) (g p) + dist (g p) (g y) := dist_triangle _ _ _
        _ ≤ dist (g x) (g p) + (dist (g p) (g q) + dist (g q) (g y)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
        _ ≤ (M : ℝ) * dist x p + ((M : ℝ) * dist p q + (M : ℝ) * dist q y) :=
          add_le_add (hSinglePiece x p hxp hBefore)
            (add_le_add (lipschitzOnWith_iff_dist_le_mul.mp hOnE p hp.1.1 q hq.1.1)
              (hSinglePiece q y hqy hAfter))
        _ = _ := by
          rw [real_dist_eq_y_sub_x_of_ordered hxp, real_dist_eq_y_sub_x_of_ordered hpq,
            real_dist_eq_y_sub_x_of_ordered hqy, real_dist_eq_y_sub_x_of_ordered hxy]
          ring
    · apply hSinglePiece x y hxy
      apply Set.disjoint_left.mpr
      intro z hz hzE
      exact hMeet ⟨z, hzE, hz.1.le, hz.2.le⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hOrdered x y hxy
  · rw [dist_comm (g x) (g y), dist_comm x y]
    exact hOrdered y x hyx

/-- The last point of the compact set on the way from `p` to `x` is
the side endpoint of the piece containing `x`. -/
theorem exists_compact_complement_side_endpoint {E : Set ℝ} (hE : IsCompact E)
    {a b p x : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (hp : p ∈ E) (hx : x ∉ E) :
    ∃ q ∈ E, q ∈ uIcc p x ∧ Disjoint (uIoo q x) E ∧
      ((x < a ∧ q = a) ∨ (b < x ∧ q = b) ∨
        ∃ gap : Gap E, x ∈ Ioo gap.left gap.right ∧ (q = gap.left ∨ q = gap.right)) := by
  rcases compact_complement_gap_cases hE ha hb hx with hLeft | hRight | ⟨gap, hGap⟩
  · refine ⟨a, ha.1, mem_uIcc_of_ge hLeft.le (ha.2 hp), ?_, Or.inl ⟨hLeft, rfl⟩⟩
    rw [uIoo_of_gt hLeft]
    exact Set.disjoint_left.mpr fun t ht htE => ht.2.not_ge (ha.2 htE)
  · refine ⟨b, hb.1, mem_uIcc_of_le (hb.2 hp) hRight.le, ?_, Or.inr (Or.inl ⟨hRight, rfl⟩)⟩
    rw [uIoo_of_lt hRight]
    exact Set.disjoint_left.mpr fun t ht htE => ht.1.not_ge (hb.2 htE)
  · rcases le_total p x with hpx | hxp
    · have hSide : p ≤ gap.left := by
        by_contra! hpLeft
        exact Set.disjoint_left.mp gap.disjoint ⟨hpLeft, hpx.trans_lt hGap.2⟩ hp
      refine ⟨gap.left, gap.left_mem, mem_uIcc_of_le hSide hGap.1.le, ?_,
        Or.inr (Or.inr ⟨gap, hGap, Or.inl rfl⟩)⟩
      rw [uIoo_of_lt hGap.1]
      exact gap.disjoint.mono_left (Ioo_subset_Ioo_right hGap.2.le)
    · have hSide : gap.right ≤ p := by
        by_contra! hpRight
        exact Set.disjoint_left.mp gap.disjoint ⟨hGap.1.trans_le hxp, hpRight⟩ hp
      refine ⟨gap.right, gap.right_mem, mem_uIcc_of_ge hGap.2.le hSide, ?_,
        Or.inr (Or.inr ⟨gap, hGap, Or.inr rfl⟩)⟩
      rw [uIoo_of_gt hGap.2]
      exact gap.disjoint.mono_left (Ioo_subset_Ioo_left hGap.1.le)

end MathLibrary.Analysis.WhitneyFiniteOrder
