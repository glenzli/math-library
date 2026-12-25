import MathLibrary.Analysis.WhitneyCubePartitionBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A fixed smooth coordinate-product cutoff for each Whitney cube

The real-axis profile equals one on [-1/2, 1/2]. Its topological support
lies in [-17/32, 17/32], strictly inside the half-side of the 9/8 enlargement.
Translation and scaling use the actual Euclidean cube coordinates.
-/

namespace MathLibrary.Analysis.WhitneyCubeCutoff

open Filter Function Metric Set WhitneyCubePartitionBounds
open scoped BigOperators NNReal Topology

noncomputable section

local notation "Space" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

private def axisBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 17 / 32
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem exists_axisBump_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L (axisBump : ℝ → ℝ) :=
  ContDiff.lipschitzWith_of_hasCompactSupport axisBump.hasCompactSupport
    (axisBump.contDiff (n := (⊤ : ℕ∞))) (by simp)

private def axisBumpLipschitzConstant : ℝ≥0 := Classical.choose exists_axisBump_lipschitz

/-- A dimension-dependent constant for the derivative of the fixed cube profile. -/
def cubeCutoffGradientConstant (n : ℕ) : ℝ :=
  (n : ℝ) * (axisBumpLipschitzConstant : ℝ) + 1

theorem cubeCutoffGradientConstant_pos (n : ℕ) : 0 < cubeCutoffGradientConstant n := by
  unfold cubeCutoffGradientConstant
  positivity

private def axisArgument (q : Cube n) (i : Fin n) (x : Space n) : ℝ :=
  (x i - q.center i) / q.side

private def axisFactor (q : Cube n) (i : Fin n) (x : Space n) : ℝ :=
  axisBump (axisArgument q i x)

private theorem axisFactor_mem_Icc (q : Cube n) (i : Fin n) (x : Space n) :
    axisFactor q i x ∈ Icc (0 : ℝ) 1 :=
  ⟨axisBump.nonneg, axisBump.le_one⟩

private theorem contDiff_axisFactor (q : Cube n) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (axisFactor q i) := by
  have hProj : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => x i) :=
    (EuclideanSpace.proj i : (Space n) →L[ℝ] ℝ).contDiff
  exact axisBump.contDiff.comp ((hProj.sub contDiff_const).div_const q.side)

/-- The same fixed product profile, translated and scaled to the given cube. -/
def cubeCutoff (q : Cube n) (x : Space n) : ℝ :=
  ∏ i, axisFactor q i x

theorem contDiff_cubeCutoff (q : Cube n) : ContDiff ℝ (⊤ : ℕ∞) (cubeCutoff q) :=
  contDiff_prod fun i _ => contDiff_axisFactor q i

theorem cubeCutoff_mem_Icc (q : Cube n) (x : Space n) : cubeCutoff q x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (axisFactor_mem_Icc q i x).1,
    Finset.prod_le_one (fun i _ => (axisFactor_mem_Icc q i x).1)
      (fun i _ => (axisFactor_mem_Icc q i x).2)⟩

theorem cubeCutoff_eq_one_of_mem_closed {q : Cube n} {x : Space n} (hx : x ∈ q.closed) :
    cubeCutoff q x = 1 := by
  refine Finset.prod_eq_one fun i _ => axisBump.one_of_mem_closedBall ?_
  change dist ((x i - q.center i) / q.side) 0 ≤ 1 / 2
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos q.side_pos]
  exact (div_le_iff₀ q.side_pos).mpr (by linarith [hx i])

theorem tsupport_cubeCutoff_subset_inner (q : Cube n) :
    tsupport (cubeCutoff q) ⊆ {x | ∀ i, |x i - q.center i| ≤ (17 / 32 : ℝ) * q.side} := by
  apply closure_minimal
  · intro x hx i
    have hNonzero : axisFactor q i x ≠ 0 := fun hZero =>
      hx (Finset.prod_eq_zero (Finset.mem_univ i) hZero)
    have hSupport : axisArgument q i x ∈ support (axisBump : ℝ → ℝ) := hNonzero
    rw [axisBump.support_eq] at hSupport
    have hDist : |(x i - q.center i) / q.side| < (17 / 32 : ℝ) := by
      simpa only [axisArgument, Metric.mem_ball, Real.dist_eq, sub_zero, axisBump] using hSupport
    rw [abs_div, abs_of_pos q.side_pos] at hDist
    exact (div_le_iff₀ q.side_pos).mp hDist.le
  · rw [show {x : Space n | ∀ i, |x i - q.center i| ≤ (17 / 32 : ℝ) * q.side} =
        ⋂ i : Fin n, {x : Space n | |x i - q.center i| ≤ (17 / 32 : ℝ) * q.side} by
          ext x
          simp]
    exact isClosed_iInter fun i =>
      isClosed_le (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const

theorem tsupport_cubeCutoff_subset_enlarged (q : Cube n) :
    tsupport (cubeCutoff q) ⊆ q.enlarged := by
  refine (tsupport_cubeCutoff_subset_inner q).trans fun x hx i => (hx i).trans ?_
  linarith [q.side_pos]

/-- The cutoff support hypothesis in the locally finite normalization argument. -/
theorem support_cubeCutoff_subset_enlarged (q : Cube n) :
    support (cubeCutoff q) ⊆ q.enlarged :=
  (subset_tsupport _).trans (tsupport_cubeCutoff_subset_enlarged q)

private theorem norm_fderiv_axisFactor_le (q : Cube n) (i : Fin n) (x : Space n) :
    ‖fderiv ℝ (axisFactor q i) x‖ ≤ (axisBumpLipschitzConstant : ℝ) / q.side := by
  let side : ℝ≥0 := ⟨q.side, q.side_pos.le⟩
  have hAxis : LipschitzWith axisBumpLipschitzConstant (axisBump : ℝ → ℝ) :=
    Classical.choose_spec exists_axisBump_lipschitz
  have hArgument : LipschitzWith side⁻¹ (axisArgument q i) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    change dist ((y i - q.center i) / q.side) ((z i - q.center i) / q.side) ≤
      q.side⁻¹ * dist y z
    rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos q.side_pos, div_eq_inv_mul]
    have hCoord : |y i - z i| ≤ dist y z := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y z i
    exact mul_le_mul_of_nonneg_left hCoord (inv_nonneg.mpr q.side_pos.le)
  have hFactor : LipschitzWith (axisBumpLipschitzConstant * side⁻¹) (axisFactor q i) :=
    hAxis.comp hArgument
  simpa only [NNReal.coe_mul, NNReal.coe_inv, side, div_eq_mul_inv] using
    norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hFactor

/-- The same constant works for every center and every positive side length. -/
theorem norm_gradient_cubeCutoff_le (q : Cube n) (x : Space n) :
    ‖gradient (cubeCutoff q) x‖ ≤ cubeCutoffGradientConstant n / q.side := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  have hFormula : fderiv ℝ (cubeCutoff q) x =
      ∑ i : Fin n, (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, axisFactor q j x) •
        fderiv ℝ (axisFactor q i) x :=
    fderiv_finset_prod fun i _ => (contDiff_axisFactor q i).differentiable (by simp) x
  rw [hFormula]
  calc
    _ ≤ ∑ i : Fin n, ‖(∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, axisFactor q j x) •
        fderiv ℝ (axisFactor q i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (axisBumpLipschitzConstant : ℝ) / q.side := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hProdNonneg : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, axisFactor q j x :=
        Finset.prod_nonneg fun j _ => (axisFactor_mem_Icc q j x).1
      have hProdLe : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, axisFactor q j x) ≤ 1 :=
        Finset.prod_le_one (fun j _ => (axisFactor_mem_Icc q j x).1)
          (fun j _ => (axisFactor_mem_Icc q j x).2)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hProdNonneg]
      exact ((mul_le_mul_of_nonneg_right hProdLe (norm_nonneg _)).trans_eq (one_mul _)).trans
        (norm_fderiv_axisFactor_le q i x)
    _ = (n : ℝ) * ((axisBumpLipschitzConstant : ℝ) / q.side) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [cubeCutoffGradientConstant, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) q.side_pos.le

end

end MathLibrary.Analysis.WhitneyCubeCutoff
