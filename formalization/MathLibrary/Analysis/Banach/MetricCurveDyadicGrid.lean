import MathLibrary.Analysis.MetricCurveSampling
import Mathlib.Topology.Algebra.Order.Field

namespace MathLibrary.Analysis.MetricCurveGrid

open Filter Set
open scoped NNReal Topology

noncomputable section

variable {a b : ℝ}

/-- The closed-interval grid obtained by dividing a nontrivial interval into
`2^k` subintervals of equal size. -/
def dyadic (hab : a < b) (k : ℕ) : MetricCurveGrid a b := by
  let n : ℕ := 2 ^ k
  have npos : 0 < (n : ℝ) := by
    exact_mod_cast (pow_pos (by decide : (0 : ℕ) < 2) k)
  let u (i : ℕ) : ℝ := a + (b - a) * (i : ℝ) / n
  refine ⟨n, u, ?_, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact add_lt_add_right
      (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (by exact_mod_cast hij) (sub_pos.mpr hab)) npos) a
  · intro i hi
    have hi' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i ≤ n from hi)
    have hterm : (b - a) * (i : ℝ) / n ≤ b - a :=
      (div_le_iff₀ npos).mpr (mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hab.le))
    exact ⟨le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg i)) npos.le),
      (add_le_add_right hterm a).trans_eq (by ring)⟩
  · simp [u]
  · simp [u, mul_div_cancel_right₀, npos.ne']

/-- The exact mesh of a dyadic grid. -/
theorem dyadic_mesh (hab : a < b) (k : ℕ) :
    (dyadic hab k).mesh = (b - a) / (2 : ℝ) ^ k := by
  have hpos : 0 < (2 : ℝ) ^ k := by positivity
  let gap : ℝ≥0 := ⟨(b - a) / (2 : ℝ) ^ k, div_nonneg (sub_nonneg.mpr hab.le) hpos.le⟩
  have hgap (i : ℕ) : nndist ((dyadic hab k).node (i + 1)) ((dyadic hab k).node i) = gap := by
    apply NNReal.eq
    change dist ((dyadic hab k).node (i + 1)) ((dyadic hab k).node i) = (b - a) / (2 : ℝ) ^ k
    rw [Real.dist_eq]
    have hdiff : (dyadic hab k).node (i + 1) - (dyadic hab k).node i = (b - a) / (2 : ℝ) ^ k := by
      simp only [dyadic, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab.le) hpos.le)]
  have hNonempty : (Finset.range (dyadic hab k).segmentCount).Nonempty := by
    refine ⟨0, Finset.mem_range.mpr ?_⟩
    change 0 < (2 : ℕ) ^ k
    positivity
  unfold mesh
  change ↑((Finset.range (dyadic hab k).segmentCount).sup fun i =>
    nndist ((dyadic hab k).node (i + 1)) ((dyadic hab k).node i)) = (gap : ℝ)
  simp only [hgap, Finset.sup_const hNonempty]

/-- The dyadic grids have vanishing mesh. -/
theorem dyadic_mesh_tendsto_zero (hab : a < b) :
    Tendsto (fun k : ℕ => (dyadic hab k).mesh) atTop (𝓝 0) := by
  simp only [dyadic_mesh hab, div_eq_mul_inv]
  simpa only [mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num))).const_mul
      (b - a)

/-- The node with even index at stage `k+1` is the corresponding node at stage `k`. -/
theorem dyadic_refinement_node (hab : a < b) (k i : ℕ) :
    (dyadic hab (k + 1)).node (2 * i) = (dyadic hab k).node i := by
  simp only [dyadic, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  field_simp

/-- Rounding the normalized position upwards gives a dyadic node within one mesh. -/
theorem exists_dyadic_node_dist_le_mesh (hab : a < b) (k : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ i ≤ (dyadic hab k).segmentCount, dist ((dyadic hab k).node i) x ≤ (dyadic hab k).mesh := by
  let n : ℝ := 2 ^ k
  let z : ℝ := (x - a) / (b - a) * n
  let i : ℕ := Nat.ceil z
  have hn : 0 < n := by dsimp [n]; positivity
  have width : 0 < b - a := sub_pos.mpr hab
  have hz : 0 ≤ z := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) width.le) hn.le
  have hzBound : z ≤ n := by
    have fractionBound : (x - a) / (b - a) ≤ 1 :=
      (div_le_one₀ width).mpr (sub_le_sub_right hx.2 _)
    simpa [z] using mul_le_mul_of_nonneg_right fractionBound hn.le
  have iBound : i ≤ (dyadic hab k).segmentCount := by
    change Nat.ceil z ≤ 2 ^ k
    apply Nat.ceil_le.mpr
    simpa [n] using hzBound
  have hzLower : z ≤ (i : ℝ) := Nat.le_ceil z
  have hzUpper : (i : ℝ) - z ≤ 1 := by
    have hCeil : (i : ℝ) < z + 1 := Nat.ceil_lt_add_one hz
    linarith
  refine ⟨i, iBound, ?_⟩
  have scale : (b - a) * z / n = x - a := by
    dsimp [z]
    field_simp [width.ne', hn.ne']
  have difference : (dyadic hab k).node i - x = (b - a) * ((i : ℝ) - z) / n := by
    change a + (b - a) * (i : ℝ) / ↑((2 : ℕ) ^ k) - x = _
    rw [Nat.cast_pow, Nat.cast_ofNat]
    change a + (b - a) * (i : ℝ) / n - x = _
    rw [show x = a + (b - a) * z / n by linarith]
    ring
  rw [Real.dist_eq, difference, dyadic_mesh hab, abs_of_nonneg
    (div_nonneg (mul_nonneg width.le (sub_nonneg.mpr hzLower)) hn.le)]
  change (b - a) * ((i : ℝ) - z) / n ≤ (b - a) / n
  exact div_le_div_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hzUpper width.le) hn.le

/-- A node of each sufficiently fine dyadic grid approximates a prescribed
point of the closed interval. -/
theorem eventually_dyadic_node_dist_lt (hab : a < b) {x ε : ℝ} (hx : x ∈ Icc a b) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ i ≤ (dyadic hab k).segmentCount, dist ((dyadic hab k).node i) x < ε := by
  filter_upwards [(tendsto_order.mp (dyadic_mesh_tendsto_zero hab)).2 ε hε] with k hk
  obtain ⟨i, hi, hdist⟩ := exists_dyadic_node_dist_le_mesh hab k hx
  exact ⟨i, hi, hdist.trans_lt hk⟩

end
end MathLibrary.Analysis.MetricCurveGrid
