import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Filter MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

private def rectangle_endpoint_bump (c ε : ℝ) (hε : 0 < ε) : ContDiffBump c :=
  ⟨ε / 8, ε / 4, by linarith, by linarith⟩

/-- Opposite normal signs at the endpoints, realized by two smooth real bumps. -/
def rectangle_edge_normal (L ε : ℝ) (hε : 0 < ε) (x : ℝ) : ℝ :=
  rectangle_endpoint_bump L ε hε x - rectangle_endpoint_bump 0 ε hε x

/-- A genuine smooth cutoff equal to one on the central portion of an edge. -/
def rectangle_edge_interior (L ε : ℝ) (hε : 0 < ε) (hL : 2 * ε < L) : ContDiffBump (L / 2) :=
  ⟨L / 2 - ε, L / 2 - ε / 2, by linarith, by linarith⟩

theorem rectangle_edge_normal_contDiff (L ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 1 (rectangle_edge_normal L ε hε) :=
  (rectangle_endpoint_bump L ε hε).contDiff.sub (rectangle_endpoint_bump 0 ε hε).contDiff

theorem rectangle_edge_normal_hasCompactSupport (L ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (rectangle_edge_normal L ε hε) :=
  (rectangle_endpoint_bump L ε hε).hasCompactSupport.sub (rectangle_endpoint_bump 0 ε hε).hasCompactSupport

theorem rectangle_edge_normal_abs_le_one (L ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    |rectangle_edge_normal L ε hε x| ≤ 1 := by
  let f := rectangle_endpoint_bump 0 ε hε
  let g := rectangle_endpoint_bump L ε hε
  change |g x - f x| ≤ 1
  exact abs_le.mpr ⟨by linarith [g.nonneg' x, (f.le_one : f x ≤ 1)],
    by linarith [f.nonneg' x, (g.le_one : g x ≤ 1)]⟩

theorem rectangle_edge_normal_left {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L) :
    rectangle_edge_normal L ε hε 0 = -1 := by
  let f := rectangle_endpoint_bump 0 ε hε
  let g := rectangle_endpoint_bump L ε hε
  have hf : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)
  have hg : g 0 = 0 := g.zero_of_le_dist (by
    change ε / 4 ≤ dist (0 : ℝ) L
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < L)]
    linarith)
  change g 0 - f 0 = -1
  rw [hg, hf]
  norm_num

theorem rectangle_edge_normal_right {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L) :
    rectangle_edge_normal L ε hε L = 1 := by
  let f := rectangle_endpoint_bump 0 ε hε
  let g := rectangle_endpoint_bump L ε hε
  have hg : g L = 1 := g.one_of_mem_closedBall (mem_closedBall_self g.rIn_pos.le)
  have hf : f L = 0 := f.zero_of_le_dist (by
    change ε / 4 ≤ dist L (0 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < L)]
    linarith)
  change g L - f L = 1
  rw [hg, hf, sub_zero]

theorem rectangle_edge_interior_left {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L) :
    rectangle_edge_interior L ε hε hL 0 = 0 := by
  apply (rectangle_edge_interior L ε hε hL).zero_of_le_dist
  change L / 2 - ε / 2 ≤ dist (0 : ℝ) (L / 2)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
  linarith

theorem rectangle_edge_interior_right {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L) :
    rectangle_edge_interior L ε hε hL L = 0 := by
  apply (rectangle_edge_interior L ε hε hL).zero_of_le_dist
  change L / 2 - ε / 2 ≤ dist L (L / 2)
  rw [Real.dist_eq, abs_of_pos (by linarith : 0 < L - L / 2)]
  linarith

/-- The normal endpoint profile and the interior cutoff have disjoint
nonzero regions. This allows the two edge fields to be added with norm at most one. -/
theorem rectangle_edge_normal_eq_zero_of_interior_ne_zero {L ε x : ℝ}
    (hε : 0 < ε) (hL : 2 * ε < L) (hx : rectangle_edge_interior L ε hε hL x ≠ 0) :
    rectangle_edge_normal L ε hε x = 0 := by
  let c := rectangle_edge_interior L ε hε hL
  have hDist : dist x (L / 2) < c.rOut := lt_of_not_ge fun h => hx (c.zero_of_le_dist h)
  change dist x (L / 2) < L / 2 - ε / 2 at hDist
  rw [Real.dist_eq, abs_lt] at hDist
  let f := rectangle_endpoint_bump 0 ε hε
  let g := rectangle_endpoint_bump L ε hε
  have hf : f x = 0 := f.zero_of_le_dist (by
    change ε / 4 ≤ dist x (0 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hDist.1] : 0 ≤ x)]
    linarith [hDist.1])
  have hg : g x = 0 := g.zero_of_le_dist (by
    change ε / 4 ≤ dist x L
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hDist.2] : x - L ≤ 0)]
    linarith [hDist.2])
  change g x - f x = 0
  rw [hg, hf, sub_zero]

/-- The true edge integral keeps all but at most `2 ε` of the edge length. -/
theorem rectangle_edge_interior_integral_lower {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L) :
    L - 2 * ε ≤ ∫ x in Ioo (0 : ℝ) L, rectangle_edge_interior L ε hε hL x := by
  let c := rectangle_edge_interior L ε hε hL
  have hOne (x : ℝ) (hx : x ∈ Icc ε (L - ε)) : c x = 1 := by
    apply c.one_of_mem_closedBall
    change dist x (L / 2) ≤ L / 2 - ε
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hSubset : Icc ε (L - ε) ⊆ Ioo 0 L := fun x hx => ⟨hε.trans_le hx.1, by linarith [hx.2]⟩
  have hInt : Integrable (⇑c) volume :=
    (c.contDiff (n := 1)).continuous.integrable_of_hasCompactSupport c.hasCompactSupport
  calc
    L - 2 * ε = ∫ _ : ℝ in Icc ε (L - ε), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    _ = ∫ x in Icc ε (L - ε), c x := by
      exact setIntegral_congr_fun measurableSet_Icc (fun x hx => (hOne x hx).symm)
    _ ≤ _ := setIntegral_mono_set hInt.integrableOn (Eventually.of_forall c.nonneg') hSubset.eventuallyLE

end MathLibrary.GeometricMeasureTheory
