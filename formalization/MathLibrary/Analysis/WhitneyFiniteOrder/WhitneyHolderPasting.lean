import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyGapGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set MathLibrary.Analysis.Whitney

/-- A closed segment avoids the compact set exactly when both endpoints
belong to one bounded gap or to the same exterior interval. -/
theorem disjoint_Icc_iff_same_gap_or_exterior {E : Set ℝ} (hE : IsCompact E)
    {a b x y : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (hxy : x ≤ y) :
    Disjoint (Icc x y) E ↔
      (∃ g : Gap E, x ∈ Ioo g.left g.right ∧ y ∈ Ioo g.left g.right) ∨
        (x < a ∧ y < a) ∨ (b < x ∧ b < y) := by
  constructor
  · intro hAvoid
    have hNone := Set.disjoint_left.mp hAvoid
    have hx : x ∉ E := hNone ⟨le_rfl, hxy⟩
    rcases compact_complement_gap_cases hE ha hb hx with hLeft | hRight | ⟨g, hGap⟩
    · exact Or.inr (Or.inl ⟨hLeft, lt_of_not_ge fun hya => hNone ⟨hLeft.le, hya⟩ ha.1⟩)
    · exact Or.inr (Or.inr ⟨hRight, hRight.trans_le hxy⟩)
    · have hUpper : y < g.right :=
        lt_of_not_ge fun hyRight => hNone ⟨hGap.2.le, hyRight⟩ g.right_mem
      exact Or.inl ⟨g, hGap, hGap.1.trans_le hxy, hUpper⟩
  · intro hEither
    refine Set.disjoint_left.mpr ?_
    intro p hp hpE
    rcases hEither with ⟨g, hxGap, hyGap⟩ | ⟨_, hyLeft⟩ | ⟨hxRight, _⟩
    · exact Set.disjoint_left.mp g.disjoint
        ⟨hxGap.1.trans_le hp.1, hp.2.trans_lt hyGap.2⟩ hpE
    · exact (hp.2.trans_lt hyLeft).not_ge (ha.2 hpE)
    · exact (hxRight.trans_le hp.1).not_ge (hb.2 hpE)

/-- Either the compact set meets the closed segment, or both endpoints
lie in one complementary interval. The minimum and maximum may coincide. -/
theorem compact_Icc_meets_or_same_gap_or_exterior {E : Set ℝ} (hE : IsCompact E)
    {a b x y : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b) (hxy : x ≤ y) :
    (E ∩ Icc x y).Nonempty ∨
      (∃ g : Gap E, x ∈ Ioo g.left g.right ∧ y ∈ Ioo g.left g.right) ∨
        (x < a ∧ y < a) ∨ (b < x ∧ b < y) := by
  by_cases hMeet : (E ∩ Icc x y).Nonempty
  · exact Or.inl hMeet
  · have hAvoid : Disjoint (Icc x y) E :=
      Set.disjoint_left.mpr (fun p hp hpE => hMeet ⟨p, hpE, hp⟩)
    exact Or.inr ((disjoint_Icc_iff_same_gap_or_exterior hE ha hb hxy).mp hAvoid)

/-- Hölder comparison with the compact set, Hölder estimates on the bounded
gaps, and constancy on the exterior intervals give a uniform global estimate. -/
theorem abs_sub_le_rpow_of_whitney_pasting {E : Set ℝ} (hE : IsCompact E)
    {a b : ℝ} (ha : IsLeast E a) (hb : IsGreatest E b)
    {G : ℝ → ℝ} {γ K L : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hAtSet : ∀ (x : ℝ) (p : ℝ), p ∈ E → |G x - G p| ≤ K * |x - p| ^ γ)
    (hOnGap : ∀ (g : Gap E) (x y : ℝ), x ∈ Ioo g.left g.right → y ∈ Ioo g.left g.right →
      |G x - G y| ≤ L * |x - y| ^ γ)
    (hLeft : ∀ x y : ℝ, x < a → y < a → G x = G y)
    (hRight : ∀ x y : ℝ, b < x → b < y → G x = G y) (x y : ℝ) :
    |G x - G y| ≤ max (2 * K) L * |x - y| ^ γ := by
  have hUniform : 0 ≤ max (2 * K) L :=
    (mul_nonneg (by norm_num) hK).trans (le_max_left _ _)
  have hOrdered (u v : ℝ) (huv : u ≤ v) :
      |G u - G v| ≤ max (2 * K) L * |u - v| ^ γ := by
    rcases compact_Icc_meets_or_same_gap_or_exterior hE ha hb huv with
      ⟨p, hpE, hp⟩ | ⟨g, huGap, hvGap⟩ | ⟨huLeft, hvLeft⟩ | ⟨huRight, hvRight⟩
    · have huDist : |u - p| ≤ |u - v| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hp.1), abs_of_nonpos (sub_nonpos.mpr huv)]
        linarith only [hp.2]
      have hvDist : |v - p| ≤ |u - v| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.2), abs_of_nonpos (sub_nonpos.mpr huv)]
        linarith only [hp.1]
      have huBound : |G u - G p| ≤ K * |u - v| ^ γ :=
        (hAtSet u p hpE).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) huDist hγ) hK)
      have hvBound : |G v - G p| ≤ K * |u - v| ^ γ :=
        (hAtSet v p hpE).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hvDist hγ) hK)
      calc
        |G u - G v| ≤ |G u - G p| + |G p - G v| := abs_sub_le _ _ _
        _ = |G u - G p| + |G v - G p| := by rw [abs_sub_comm (G p) (G v)]
        _ ≤ K * |u - v| ^ γ + K * |u - v| ^ γ := add_le_add huBound hvBound
        _ = (2 * K) * |u - v| ^ γ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
    · exact (hOnGap g u v huGap hvGap).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [hLeft u v huLeft hvLeft, sub_self, abs_zero]
      exact mul_nonneg hUniform (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [hRight u v huRight hvRight, sub_self, abs_zero]
      exact mul_nonneg hUniform (Real.rpow_nonneg (abs_nonneg _) _)
  rcases le_total x y with hxy | hyx
  · exact hOrdered x y hxy
  · rw [abs_sub_comm (G x) (G y), abs_sub_comm x y]
    exact hOrdered y x hyx

end MathLibrary.Analysis.WhitneyFiniteOrder
