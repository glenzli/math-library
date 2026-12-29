import MathLibrary.GeometricMeasureTheory.FourCornerCantorDust.FourCornerCantorDust
import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorHalfDimension
import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry

/-! # The exact Euclidean square covers of the four-corner Cantor dust -/

open Filter MeasureTheory Metric Set MathLibrary.Analysis.Whitney
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

private abbrev Word (n : ℕ) := Fin n → Bool

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem quarter_positive : (0 : ℝ) < 1 / 4 := by norm_num

/-- The closed Euclidean square indexed by a pair of actual quarter-retention words. -/
noncomputable def fourCornerCantorLevelSquare {n : ℕ} (w : Word n × Word n) : Set Plane :=
  {p | p 0 ∈ retentionCantorInterval (1 / 4 : ℝ) (List.ofFn w.1) ∧
    p 1 ∈ retentionCantorInterval (1 / 4 : ℝ) (List.ofFn w.2)}

/-- At every generation the actual four-corner dust lies in the union of its
level squares. -/
theorem four_corner_cantor_level_square_cover (n : ℕ) :
    fourCornerCantorDust ⊆ ⋃ w : Word n × Word n, fourCornerCantorLevelSquare w := by
  intro p hp
  obtain ⟨u, hu⟩ := mem_iUnion.1 (four_corner_cantor_half_level_cover n hp.1)
  obtain ⟨v, hv⟩ := mem_iUnion.1 (four_corner_cantor_half_level_cover n hp.2)
  exact mem_iUnion.2 ⟨(u, v), hu, hv⟩

private theorem ediam_axis_square (a b q : ℝ) (hq : 0 ≤ q) :
    ediam {p : Plane | p 0 ∈ Icc a (a + q) ∧ p 1 ∈ Icc b (b + q)} =
      ENNReal.ofReal (Real.sqrt 2 * q) := by
  have hRoot : Real.sqrt (q ^ 2 + q ^ 2) = Real.sqrt 2 * q := by
    rw [show q ^ 2 + q ^ 2 = 2 * q ^ 2 by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hq]
  have hLine {l x y : ℝ} (hx : x ∈ Icc l (l + q)) (hy : y ∈ Icc l (l + q)) :
      dist x y ≤ q := by simpa only [add_sub_cancel_left] using Real.dist_le_of_mem_Icc hx hy
  apply le_antisymm
  · apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← hRoot]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ dist_nonneg (hLine hx.1 hy.1) 2)
      (pow_le_pow_left₀ dist_nonneg (hLine hx.2 hy.2) 2))
  · let u := euclideanPlaneOfPair (a + q, b + q)
    let v := euclideanPlaneOfPair (a, b)
    have hu : u ∈ {p : Plane | p 0 ∈ Icc a (a + q) ∧ p 1 ∈ Icc b (b + q)} :=
      ⟨⟨le_add_of_nonneg_right hq, le_rfl⟩, ⟨le_add_of_nonneg_right hq, le_rfl⟩⟩
    have hv : v ∈ {p : Plane | p 0 ∈ Icc a (a + q) ∧ p 1 ∈ Icc b (b + q)} :=
      ⟨⟨le_rfl, le_add_of_nonneg_right hq⟩, ⟨le_rfl, le_add_of_nonneg_right hq⟩⟩
    have hAxis (c : ℝ) : dist (c + q) c = q := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hq]
    have hDiag : dist u v = Real.sqrt 2 * q := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      change Real.sqrt (dist (a + q) a ^ 2 + dist (b + q) b ^ 2) = _
      rw [hAxis, hAxis, hRoot]
    have h := edist_le_ediam_of_mem hu hv
    rwa [edist_dist, hDiag] at h

/-- The two opposite corners of each level square attain its Euclidean
diagonal length. -/
theorem ediam_fourCornerCantorLevelSquare {n : ℕ} (w : Word n × Word n) :
    ediam (fourCornerCantorLevelSquare w) =
      ENNReal.ofReal (Real.sqrt 2 * (1 / 4 : ℝ) ^ n) := by
  simpa only [fourCornerCantorLevelSquare, retentionCantorInterval_eq_Icc quarter_positive,
    List.length_ofFn] using
    ediam_axis_square (cantorPrefixValue (1 / 4 : ℝ)⁻¹ (List.ofFn w.1) 0)
      (cantorPrefixValue (1 / 4 : ℝ)⁻¹ (List.ofFn w.2) 0) ((1 / 4 : ℝ) ^ n)
      (pow_nonneg quarter_positive.le n)

private theorem four_corner_level_square_index_card (n : ℕ) :
    Fintype.card (Word n × Word n) = 4 ^ n := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
  norm_num

/-- Distinct word pairs give disjoint closed squares at the same generation. -/
theorem four_corner_cantor_level_squares_pairwise_disjoint (n : ℕ) :
    Pairwise fun w v : Word n × Word n =>
      Disjoint (fourCornerCantorLevelSquare w) (fourCornerCantorLevelSquare v) := by
  intro w v hwv
  refine Set.disjoint_left.2 fun p hw hv => hwv ?_
  have hWord {u₁ u₂ : Word n} {x : ℝ}
      (h₁ : x ∈ retentionCantorInterval (1 / 4 : ℝ) (List.ofFn u₁))
      (h₂ : x ∈ retentionCantorInterval (1 / 4 : ℝ) (List.ofFn u₂)) : u₁ = u₂ := by
    by_contra hne
    have hList : List.ofFn u₁ ≠ List.ofFn u₂ := fun h => hne (List.ofFn_injective h)
    have hGap := retentionCantorInterval_separation quarter_positive (by norm_num) (by simp)
      hList h₁ h₂
    rw [dist_self] at hGap
    exact (not_le_of_gt (mul_pos (by norm_num) (pow_pos quarter_positive _))) hGap
  exact Prod.ext (hWord hw.1 hv.1) (hWord hw.2 hv.2)

/-- The actual collection of level squares, with repetitions removed, has
exactly four to the power n members. -/
theorem four_corner_cantor_level_square_count (n : ℕ) :
    (Set.range (@fourCornerCantorLevelSquare n)).ncard = 4 ^ n := by
  have hInj : Function.Injective (@fourCornerCantorLevelSquare n) := by
    intro w v h
    by_contra hne
    obtain ⟨x, hx⟩ := retentionCantorInterval_nonempty quarter_positive (List.ofFn w.1)
    obtain ⟨y, hy⟩ := retentionCantorInterval_nonempty quarter_positive (List.ofFn w.2)
    have hp : euclideanPlaneOfPair (x, y) ∈ fourCornerCantorLevelSquare w := ⟨hx, hy⟩
    exact Set.disjoint_left.1 (four_corner_cantor_level_squares_pairwise_disjoint n hne)
      hp (h ▸ hp)
  rw [Set.ncard_range_of_injective hInj, Nat.card_eq_fintype_card,
    four_corner_level_square_index_card]

/-- Every level has the same true one-dimensional covering cost. -/
theorem four_corner_cantor_level_square_cost (n : ℕ) :
    (∑ w : Word n × Word n, ediam (fourCornerCantorLevelSquare w)) =
      ENNReal.ofReal (Real.sqrt 2) := by
  have hCount : ENNReal.ofReal ((4 : ℝ) ^ n) = (4 : ℝ≥0∞) ^ n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ENNReal.ofReal_natCast (4 ^ n)
  have hScale :
      (4 : ℝ) ^ n * (Real.sqrt 2 * (1 / 4 : ℝ) ^ n) = Real.sqrt 2 := by
    calc
      _ = Real.sqrt 2 * ((4 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = _ := by norm_num
  rw [← hScale, ENNReal.ofReal_mul (by positivity), hCount]
  simp only [ediam_fourCornerCantorLevelSquare, Finset.sum_const, Finset.card_univ,
    four_corner_level_square_index_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The square cover diameters tend to zero, yielding the claimed upper
bound for the actual first-dimensional Hausdorff measure. -/
theorem four_corner_cantor_dust_hausdorffMeasure_one_le :
    (Measure.hausdorffMeasure 1 : Measure Plane) fourCornerCantorDust ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  let r (n : ℕ) := ENNReal.ofReal (Real.sqrt 2 * (1 / 4 : ℝ) ^ n)
  have hDecay : Tendsto (fun n : ℕ => Real.sqrt 2 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one quarter_positive.le (by norm_num : (1 / 4 : ℝ) < 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hDecay
  have hBound := Measure.hausdorffMeasure_le_liminf_sum (1 : ℝ) fourCornerCantorDust r hr
    (fun _ w => fourCornerCantorLevelSquare w)
    (Eventually.of_forall fun _ w => le_of_eq (ediam_fourCornerCantorLevelSquare w))
    (Eventually.of_forall four_corner_cantor_level_square_cover)
  simpa only [ENNReal.rpow_one, four_corner_cantor_level_square_cost, liminf_const] using hBound

end MathLibrary.GeometricMeasureTheory
