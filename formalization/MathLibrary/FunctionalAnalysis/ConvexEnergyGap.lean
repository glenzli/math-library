import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- The original regularized least-squares objective. -/
def regularizedQuadraticEnergy (T : H →L[𝕜] K) (b : K) (lam : ℝ) (u : H) : ℝ :=
  ‖T u - b‖ ^ 2 + lam * ‖u‖ ^ 2

section Real
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The full, exact interpolation identity for the squared Hilbert norm. -/
theorem quadraticNorm_segment (x y : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(1-t) • x + t • y‖ ^ 2 =
      (1-t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t*(1-t)*‖y-x‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht,
    real_inner_comm]
  ring

/-- Sharp interpolation identity for the actual objective, including displacement
through the measurement operator, not just the strong convexity modulus.
Math Workspace anchor: h-16da8ab3f14639f5 二次能量沿线段的精确恒等式与极限 -/
theorem regularizedQuadraticEnergy_segment (T : E →L[ℝ] F) (b : F) (lam : ℝ)
    (x y : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    regularizedQuadraticEnergy T b lam ((1-t) • x + t • y) =
      (1-t)*regularizedQuadraticEnergy T b lam x + t*regularizedQuadraticEnergy T b lam y -
      t*(1-t)*(‖T (y-x)‖ ^ 2 + lam * ‖y-x‖ ^ 2) := by
  have he : T ((1-t) • x + t • y) - b = (1-t) • (T x-b) + t • (T y-b) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    have hb : (1-t) • b + t • b = b := by
      rw [← add_smul, sub_add_cancel, one_smul]
    nth_rw 1 [← hb]
    abel
  have hd : (T y-b) - (T x-b) = T (y-x) := by rw [map_sub]; abel
  unfold regularizedQuadraticEnergy
  rw [he, quadraticNorm_segment (T x-b) (T y-b) t ht ht', hd,
    quadraticNorm_segment x y t ht ht']
  ring

/-- A minimizer on a convex set satisfies the sharp lower bound of the original exercise.
Math Workspace anchor: h-e8137f55da0724cf 凸约束中，差一点最小意味着离解不远 -/
theorem regularizedQuadraticEnergy_gap_real (T : E →L[ℝ] F) (b : F) (lam : ℝ)
    (C : Set E) (hC : Convex ℝ C) (x : E) (hx : x ∈ C)
    (hmin : ∀ y ∈ C, regularizedQuadraticEnergy T b lam x ≤ regularizedQuadraticEnergy T b lam y)
    (y : E) (hy : y ∈ C) :
    ‖T (y-x)‖ ^ 2 + lam*‖y-x‖ ^ 2 ≤
      regularizedQuadraticEnergy T b lam y - regularizedQuadraticEnergy T b lam x := by
  let A := ‖T (y-x)‖ ^ 2 + lam*‖y-x‖ ^ 2
  let B := regularizedQuadraticEnergy T b lam y - regularizedQuadraticEnergy T b lam x
  have hstep (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : (1-t)*A ≤ B := by
    have hm := hmin _ (hC hx hy (sub_nonneg.mpr ht') ht.le (by ring : (1-t)+t=1))
    rw [regularizedQuadraticEnergy_segment T b lam x y t ht.le ht'] at hm
    refine le_of_mul_le_mul_left ?_ ht
    dsimp [A, B]
    nlinarith
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht' (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto (fun n => (1-t n)*A) atTop (𝓝 A) := by
    have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htlim).mul (tendsto_const_nhds (x := A))
  exact le_of_tendsto' hlim (fun n => hstep (t n) (ht n) (ht' n))
end Real

section General
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Realification is exact: convexity means real segments even in the complex Hilbert case.
Math Workspace anchor: h-e8137f55da0724cf 凸约束中，差一点最小意味着离解不远 -/
theorem regularizedQuadraticEnergy_gap (T : E →L[𝕜] F) (b : F) (lam : ℝ)
    (C : Set E) (x : E) (hx : x ∈ C)
    (hmin : ∀ y ∈ C, regularizedQuadraticEnergy T b lam x ≤ regularizedQuadraticEnergy T b lam y)
    (y : E) (hy : y ∈ C) :
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
    Convex ℝ C → ‖T (y-x)‖ ^ 2 + lam*‖y-x‖ ^ 2 ≤
      regularizedQuadraticEnergy T b lam y - regularizedQuadraticEnergy T b lam x := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal 𝕜 F
  intro hC
  let S : E →L[ℝ] F := T.restrictScalars ℝ
  exact regularizedQuadraticEnergy_gap_real S b lam C hC x hx hmin y hy

/-- A feasible minimizing sequence converges in norm under positive regularization.
Math Workspace anchor: h-16da8ab3f14639f5 二次能量沿线段的精确恒等式与极限 -/
theorem regularizedQuadraticEnergy_minimizingSeq_tendsto (T : E →L[𝕜] F) (b : F)
    (lam : ℝ) (hlam : 0 < lam) (C : Set E) (x : E) (hx : x ∈ C)
    (hmin : ∀ y ∈ C, regularizedQuadraticEnergy T b lam x ≤ regularizedQuadraticEnergy T b lam y)
    (u : ℕ → E) (hu : ∀ n, u n ∈ C)
    (hJ : Tendsto (fun n => regularizedQuadraticEnergy T b lam (u n)) atTop
      (𝓝 (regularizedQuadraticEnergy T b lam x))) :
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
    Convex ℝ C → Tendsto u atTop (𝓝 x) := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  intro hC
  have hg (n : ℕ) : ‖u n - x‖ ^ 2 ≤
      (regularizedQuadraticEnergy T b lam (u n) - regularizedQuadraticEnergy T b lam x)/lam := by
    apply (le_div_iff₀ hlam).mpr
    have h := regularizedQuadraticEnergy_gap T b lam C x hx hmin (u n) (hu n) hC
    linarith [sq_nonneg ‖T (u n - x)‖]
  have hdiff : Tendsto (fun n =>
      (regularizedQuadraticEnergy T b lam (u n) - regularizedQuadraticEnergy T b lam x)/lam) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using
      ((hJ.sub (tendsto_const_nhds (x := regularizedQuadraticEnergy T b lam x))).div_const lam)
  have hsq := squeeze_zero (fun n => sq_nonneg ‖u n-x‖) hg hdiff
  have hdist : Tendsto (fun n => ‖u n-x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hdist
end General
end MathLibrary.FunctionalAnalysis
