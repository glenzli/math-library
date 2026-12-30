import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

noncomputable section

/--
The starting points `(1/n, 0)` for positive integers `n`.
Math Workspace anchor: h-2556ffdae234c437
-/
def reciprocalAxis : Set (ℝ × ℝ) := range fun n : ℕ => (1 / ((n : ℝ) + 1), 0)

/--
The reciprocal points generate the half-open unit interval on the axis.
Math Workspace anchor: h-2556ffdae234c437
-/
theorem reciprocal_axis_hull : convexHull ℝ reciprocalAxis = Ioc 0 1 ×ˢ ({0} : Set ℝ) := by
  apply Subset.antisymm (convexHull_min ?_ ((convex_Ioc _ _).prod (convex_singleton _))) ?_
  · rintro _ ⟨n, rfl⟩
    refine ⟨⟨by positivity, (div_le_one (by positivity)).2 ?_⟩, by simp⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  · rintro ⟨x, y⟩ ⟨⟨hx, hx₁⟩, hy⟩
    change y = 0 at hy
    subst y
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hrx : r < x := by
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have h := (div_lt_iff₀ hx).1 hn
      nlinarith
    have hr : (r, (0 : ℝ)) ∈ reciprocalAxis := mem_range_self n
    have h₁ : ((1, 0) : ℝ × ℝ) ∈ reciprocalAxis := ⟨0, by norm_num⟩
    let t : ℝ := (x - r) / (1 - r)
    have hd : 0 < 1 - r := by linarith
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hrx.le) hd.le
    have ht₁ : t ≤ 1 := (div_le_one hd).2 (by linarith)
    apply segment_subset_convexHull hr h₁
    refine ⟨1 - t, t, sub_nonneg.mpr ht₁, ht, by ring, ?_⟩
    have heq : t * (1 - r) = x - r := div_mul_cancel₀ _ hd.ne'
    ext
    · change (1 - t) * r + t * 1 = x
      linarith
    · simp

/--
The generating set is bounded even though its convex hull is noncompact.
Math Workspace anchor: h-2556ffdae234c437
-/
theorem reciprocal_axis_bounded : Bornology.IsBounded reciprocalAxis := by
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  apply hcompact.isBounded.subset
  intro p hp
  have hh := subset_convexHull ℝ reciprocalAxis hp
  rw [reciprocal_axis_hull] at hh
  exact ⟨⟨hh.1.1.le, hh.1.2⟩, hh.2⟩

/--
The nonclosed hull omits the limit of its generating sequence.
Math Workspace anchor: h-2556ffdae234c437
-/
theorem reciprocal_axis_hull_not_closed : ¬ IsClosed (convexHull ℝ reciprocalAxis) := by
  intro hclosed
  have hlimit : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1), (0 : ℝ)))
      Filter.atTop (nhds ((0, 0) : ℝ × ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have hmem := hclosed.mem_of_tendsto hlimit
    (Filter.Eventually.of_forall fun n => subset_convexHull ℝ reciprocalAxis (mem_range_self n))
  rw [reciprocal_axis_hull] at hmem
  exact lt_irrefl (0 : ℝ) hmem.1.1

/--
The convex hull of the bounded reciprocal points is noncompact.
Math Workspace anchor: h-2556ffdae234c437
-/
theorem reciprocal_axis_hull_not_compact : ¬ IsCompact (convexHull ℝ reciprocalAxis) :=
  fun h => reciprocal_axis_hull_not_closed h.isClosed

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
