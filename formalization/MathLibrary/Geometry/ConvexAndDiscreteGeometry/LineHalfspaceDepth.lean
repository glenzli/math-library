import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepthRegion
import Mathlib.Order.Interval.Finset.Fin

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

/--
On the real line a positive normal gives the closed right ray through x.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem upperHalfspace_real_pos {a : ℝ} (x : ℝ) (ha : 0 < a) :
    upperHalfspace a ⟪a, x⟫ = Ici x := by
  ext y
  change x * a ≤ y * a ↔ x ≤ y
  exact mul_le_mul_iff_left₀ ha

/--
On the real line a negative normal gives the closed left ray through x.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem upperHalfspace_real_neg {a : ℝ} (x : ℝ) (ha : a < 0) :
    upperHalfspace a ⟪a, x⟫ = Iic x := by
  ext y
  change x * a ≤ y * a ↔ y ≤ x
  calc
    x * a ≤ y * a ↔ -(y * a) ≤ -(x * a) := neg_le_neg_iff.symm
    _ ↔ y ≤ x := by simp only [← mul_neg, mul_le_mul_iff_left₀ (neg_pos.mpr ha)]

namespace WeightedPointFamily

variable {ι : Type*} [Fintype ι] (μ : WeightedPointFamily ι ℝ)

/--
Depth on the line is the smaller of the masses of the two closed rays through x.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem halfspaceDepth_real_eq_min (x : ℝ) :
    μ.halfspaceDepth x = min (μ.massOf (Iic x)) (μ.massOf (Ici x)) := by
  have hleast := μ.halfspaceDepth_isLeast_boundary x
  apply le_antisymm
  · refine le_min ?_ ?_
    · apply hleast.2
      refine ⟨-1, by norm_num, ?_⟩
      rw [upperHalfspace_real_neg x (by norm_num : (-1 : ℝ) < 0)]
    · apply hleast.2
      refine ⟨1, by norm_num, ?_⟩
      rw [upperHalfspace_real_pos x (by norm_num : (0 : ℝ) < 1)]
  · obtain ⟨a, ha, hmass⟩ := hleast.1
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [hmass, upperHalfspace_real_neg x hneg]
      exact min_le_left _ _
    · rw [hmass, upperHalfspace_real_pos x hpos]
      exact min_le_right _ _

variable {n : ℕ} (ν : WeightedPointFamily (Fin n) ℝ)

private theorem uniform_massOf (hw : ∀ i, ν.weight i = 1 / (n : ℝ)) (H : Set ℝ) :
    ν.massOf H = ((ν.indicesIn H).card : ℝ) / (n : ℝ) := by
  simp [massOf, indexWeight, hw, nsmul_eq_mul, div_eq_mul_inv]

/--
At the equal-weight threshold corresponding to the zero-based index k, each
closed ray through x must contain at least k + 1 indices.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem uniform_depth_real_iff_counts (hw : ∀ i, ν.weight i = 1 / (n : ℝ)) (k : Fin n) (x : ℝ) :
    (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ν.halfspaceDepth x ↔
      k.val + 1 ≤ (ν.indicesIn (Iic x)).card ∧ k.val + 1 ≤ (ν.indicesIn (Ici x)).card := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  simp only [halfspaceDepth_real_eq_min, le_min_iff, uniform_massOf ν hw,
    div_le_div_iff_of_pos_right hn, Nat.cast_le]

private theorem left_count_iff (hmono : Monotone ν.point) (k : Fin n) (x : ℝ) :
    k.val + 1 ≤ (ν.indicesIn (Iic x)).card ↔ ν.point k ≤ x := by
  constructor
  · intro hcard
    by_contra! hx
    have hsubset : ν.indicesIn (Iic x) ⊆ Finset.Iio k := by
      intro i hi
      have hix : ν.point i ≤ x := ν.mem_indicesIn.mp hi
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hki => hx.not_ge ((hmono hki).trans hix))
    have hbound := Finset.card_le_card hsubset
    rw [Fin.card_Iio] at hbound
    omega
  · intro hx
    have hsubset : Finset.Iic k ⊆ ν.indicesIn (Iic x) := by
      intro i hi
      exact ν.mem_indicesIn.mpr ((hmono (Finset.mem_Iic.mp hi)).trans hx)
    simpa only [Fin.card_Iic] using Finset.card_le_card hsubset

private theorem right_count_iff (hmono : Monotone ν.point) (k : Fin n) (x : ℝ) :
    k.val + 1 ≤ (ν.indicesIn (Ici x)).card ↔ x ≤ ν.point k.rev := by
  have hk := k.isLt
  constructor
  · intro hcard
    by_contra! hx
    have hsubset : ν.indicesIn (Ici x) ⊆ Finset.Ioi k.rev := by
      intro i hi
      have hxi : x ≤ ν.point i := ν.mem_indicesIn.mp hi
      exact Finset.mem_Ioi.mpr (lt_of_not_ge fun hik => hx.not_ge (hxi.trans (hmono hik)))
    have hbound := Finset.card_le_card hsubset
    rw [Fin.card_Ioi, Fin.val_rev] at hbound
    omega
  · intro hx
    have hsubset : Finset.Ici k.rev ⊆ ν.indicesIn (Ici x) := by
      intro i hi
      exact ν.mem_indicesIn.mpr (hx.trans (hmono (Finset.mem_Ici.mp hi)))
    have hbound := Finset.card_le_card hsubset
    rw [Fin.card_Ici, Fin.val_rev] at hbound
    omega

/--
For nondecreasing equal-weight data, the depth region is the interval from the
order statistic indexed by k to the one indexed by its reverse.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem uniform_depthRegion_real_eq_interval (hmono : Monotone ν.point)
    (hw : ∀ i, ν.weight i = 1 / (n : ℝ)) (k : Fin n) :
    ν.depthRegion (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) = Icc (ν.point k) (ν.point k.rev) := by
  ext x
  exact (ν.uniform_depth_real_iff_counts hw k x).trans
    (and_congr (ν.left_count_iff hmono k x) (ν.right_count_iff hmono k x))

/--
When the two endpoint statistics are in reverse order, the depth region is empty.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem uniform_depthRegion_real_eq_empty_of_reversed (hmono : Monotone ν.point)
    (hw : ∀ i, ν.weight i = 1 / (n : ℝ)) (k : Fin n)
    (hreversed : ν.point k.rev < ν.point k) :
    ν.depthRegion (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) = ∅ := by
  rw [ν.uniform_depthRegion_real_eq_interval hmono hw k]
  exact Icc_eq_empty_of_lt hreversed

end WeightedPointFamily

/--
The equal-weight distribution at the two stated real positions.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
def twoPointLineFamily (a b : ℝ) : WeightedPointFamily (Fin 2) ℝ where
  point := ![a, b]
  weight := fun _ => 1 / 2
  weight_nonneg := fun _ => by norm_num
  weight_sum := by norm_num [Fin.sum_univ_two]

private theorem twoPoint_massOf_le_half_of_missing (a b : ℝ) (H : Set ℝ) {j : Fin 2}
    (hj : (twoPointLineFamily a b).point j ∉ H) :
    (twoPointLineFamily a b).massOf H ≤ 1 / 2 := by
  let μ := twoPointLineFamily a b
  have hsubset : μ.indicesIn H ⊆ ({j} : Finset (Fin 2))ᶜ := by
    intro i hi
    refine Finset.mem_compl.mpr ?_
    intro hij
    have he : i = j := Finset.mem_singleton.mp hij
    exact hj (he ▸ μ.mem_indicesIn.mp hi)
  have hcard : (μ.indicesIn H).card ≤ 1 := by
    simpa [Finset.card_compl] using Finset.card_le_card hsubset
  change μ.massOf H ≤ 1 / 2
  rw [μ.uniform_massOf (fun _ => rfl)]
  have hratio : ((μ.indicesIn H).card : ℝ) / 2 ≤ 1 / 2 :=
    (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast hcard)
  simpa only [Nat.cast_ofNat] using hratio

/--
Two distinct equal-weight real points have maximum depth one half, attained
at every point of the interval between them.
Math Workspace anchor: h-7b5b261da03aa3fb
-/
theorem twoPointLineFamily_max_depth (a b : ℝ) (hab : a < b) :
    (∀ x, (twoPointLineFamily a b).halfspaceDepth x ≤ 1 / 2) ∧
      {x | (twoPointLineFamily a b).halfspaceDepth x = 1 / 2} = Icc a b := by
  let μ := twoPointLineFamily a b
  have hupper (x : ℝ) : μ.halfspaceDepth x ≤ 1 / 2 := by
    rw [μ.halfspaceDepth_real_eq_min]
    by_cases hx : x < b
    · exact (min_le_left _ _).trans
        (twoPoint_massOf_le_half_of_missing a b (Iic x) (j := 1)
          (show ¬ b ≤ x from hx.not_ge))
    · exact (min_le_right _ _).trans
        (twoPoint_massOf_le_half_of_missing a b (Ici x) (j := 0)
          (show ¬ x ≤ a from (hab.trans_le (le_of_not_gt hx)).not_ge))
  have hmono : Monotone μ.point := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab.le
    · exact ((show ¬ (1 : Fin 2) ≤ 0 by decide) hij).elim
    · exact le_rfl
  have hregion : μ.depthRegion (1 / 2) = Icc a b := by
    have hrev : (0 : Fin 2).rev = 1 := by decide
    simpa [μ, twoPointLineFamily, hrev] using
      μ.uniform_depthRegion_real_eq_interval hmono (fun _ => rfl) 0
  refine ⟨hupper, ?_⟩
  ext x
  have hx : (1 / 2 : ℝ) ≤ μ.halfspaceDepth x ↔ x ∈ Icc a b :=
    show x ∈ μ.depthRegion (1 / 2) ↔ x ∈ Icc a b by rw [hregion]
  change μ.halfspaceDepth x = 1 / 2 ↔ _
  exact ⟨fun he => hx.mp (ge_of_eq he), fun hi => le_antisymm (hupper x) (hx.mpr hi)⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
