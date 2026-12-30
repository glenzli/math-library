import MathLibrary.FunctionalAnalysis.CompactWeakConvergence
import MathLibrary.FunctionalAnalysis.C0BidualLimit
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ZeroAtInfty
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Nonzero compact operators from reflexive Banach spaces actually attain
their norm at a unit vector, regardless of target completeness.
Math Workspace anchor: h-1bb55823bcb50570 紧性与算子范数的取到
Math Workspace anchor: h-967d54f3a5102d8a 紧性与算子范数的取到的解 -/
theorem compact_reflexive_attains_norm [CompleteSpace X] (K : X →L[𝕜] Y)
    (hX : BanachReflexive 𝕜 X) (hK : IsCompactOperator K) (h0 : K ≠ 0) :
    ∃ x : X, ‖x‖ = 1 ∧ ‖K x‖ = ‖K‖ := by
  have he (n : ℕ) : ∃ x : X, ‖x‖ < 1 ∧ ‖K‖ - 1/((n:ℝ)+1) < ‖K x‖ :=
    K.exists_lt_apply_of_lt_opNorm (sub_lt_self _ (by positivity))
  choose u hu hnorm using he
  have hu' (n : ℕ) : ‖u n‖ ≤ 1 := (hu n).le
  have ht : Tendsto (fun n : ℕ => ‖K‖ - 1/((n:ℝ)+1)) atTop (𝓝 ‖K‖) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := ‖K‖)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n => ‖K (u n)‖) atTop (𝓝 ‖K‖) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (hnorm n).le) (fun n => K.unit_le_opNorm (u n) (hu' n))
  obtain ⟨φ,x,hφ,_,hx,hw⟩ := reflexive_bounded_weak_subseq_closedSpan hX u 1 hu'
  have hc := compactOperator_completelyContinuous K hK (fun n => u (φ n)) x hw
  have hnx : ‖K x‖ = ‖K‖ := tendsto_nhds_unique hc.norm (hlim.comp hφ.tendsto_atTop)
  have hl := K.le_opNorm x
  rw [hnx] at hl
  have h1 : 1 ≤ ‖x‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
    simpa only [mul_one] using hl
  exact ⟨x,le_antisymm hx h1,hnx⟩

local notation "C0" => C₀(ℕ,𝕜)

/-- Zero-based form of the source's weights 2^{-j}, j≥1. -/
def c0GeomWeight (j : ℕ) : ℝ := ((1:ℝ)/2)^j / 2

theorem c0GeomWeight_pos (j : ℕ) : 0 < c0GeomWeight j := by
  unfold c0GeomWeight
  positivity

theorem c0GeomWeight_summable : Summable c0GeomWeight :=
  summable_geometric_two.div_const 2

theorem c0GeomWeight_tsum : ∑' j : ℕ, c0GeomWeight j = 1 := by
  unfold c0GeomWeight
  rw [tsum_div_const,tsum_geometric_two]
  norm_num

theorem c0GeomProduct_summable (x : C0) :
    Summable (fun j : ℕ => ‖(c0GeomWeight j : 𝕜) * x j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (c0GeomWeight_summable.mul_right ‖x‖)
  rw [norm_mul,RCLike.norm_ofReal,abs_of_pos (c0GeomWeight_pos j)]
  exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm j) (c0GeomWeight_pos j).le

theorem c0Geom_reading_bound (x : C0) :
    ‖∑' j : ℕ, (c0GeomWeight j : 𝕜)*x j‖ ≤ 1*‖x‖ := by
  apply (norm_tsum_le_tsum_norm (c0GeomProduct_summable x)).trans
  rw [one_mul, ← (show (∑' j : ℕ,c0GeomWeight j)*‖x‖ = ‖x‖ by rw [c0GeomWeight_tsum,one_mul]),
    ← tsum_mul_right]
  exact (c0GeomProduct_summable x).tsum_le_tsum
    (fun j => by rw [norm_mul,RCLike.norm_ofReal,abs_of_pos (c0GeomWeight_pos j)]; exact
      mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm j) (c0GeomWeight_pos j).le)
    (c0GeomWeight_summable.mul_right ‖x‖)

/-- The actual rank-one example is exactly the source's weighted sum. -/
def c0GeometricFunctional : C0 →L[𝕜] 𝕜 := by
  let A : C0 →ₗ[𝕜] 𝕜 :=
    { toFun := fun x => ∑' j : ℕ, (c0GeomWeight j : 𝕜) * x j
      map_add' := by
        intro x y
        change (∑' j : ℕ, (c0GeomWeight j : 𝕜)*(x j+y j)) =
          (∑' j : ℕ, (c0GeomWeight j : 𝕜)*x j)+(∑' j : ℕ, (c0GeomWeight j : 𝕜)*y j)
        simp only [mul_add]
        exact (c0GeomProduct_summable x).of_norm.tsum_add (c0GeomProduct_summable y).of_norm
      map_smul' := by
        intro c x
        change (∑' j : ℕ, (c0GeomWeight j : 𝕜)*(c*x j)) = c*(∑' j : ℕ, (c0GeomWeight j : 𝕜)*x j)
        have he (j : ℕ) : (c0GeomWeight j : 𝕜)*(c*x j) = c*((c0GeomWeight j : 𝕜)*x j) := by ring
        simp only [he,tsum_mul_left] }
  exact A.mkContinuous 1 (fun x => c0Geom_reading_bound x)

theorem c0GeometricFunctional_apply (x : C0) :
    c0GeometricFunctional x = ∑' j : ℕ, (c0GeomWeight j : 𝕜)*x j := rfl

theorem c0GeometricFunctional_coordinate (j : ℕ) :
    c0GeometricFunctional (𝕜 := 𝕜) (c0CoordinateVector j) = (c0GeomWeight j : 𝕜) := by
  rw [c0GeometricFunctional_apply,tsum_eq_single j]
  · simp [c0CoordinateVector_apply]
  · intro k hk
    simp [c0CoordinateVector_apply,hk]

theorem c0GeometricFunctional_norm : ‖c0GeometricFunctional (𝕜 := 𝕜)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [c0GeometricFunctional_apply]
    exact c0Geom_reading_bound x
  · have h := (c0Dual_tsum_norm_le (c0GeometricFunctional (𝕜 := 𝕜))).2
    have he (j : ℕ) : ‖(c0GeomWeight j : 𝕜)‖ = c0GeomWeight j := by
      rw [RCLike.norm_ofReal,abs_of_pos (c0GeomWeight_pos j)]
    simp_rw [c0GeometricFunctional_coordinate,he,c0GeomWeight_tsum] at h
    exact h

theorem c0GeometricFunctional_strict (x : C0) (hx : ‖x‖ ≤ 1) :
    ‖c0GeometricFunctional x‖ < 1 := by
  have hzero := (c0Sequences_complete_norm (𝕜 := 𝕜)).2.2 x
  obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp hzero 1 zero_lt_one
  have hj' : ‖x j‖ < 1 := by simpa only [dist_zero_right] using hj j le_rfl
  have hle (k : ℕ) : ‖(c0GeomWeight k : 𝕜)*x k‖ ≤ c0GeomWeight k := by
    rw [norm_mul,RCLike.norm_ofReal,abs_of_pos (c0GeomWeight_pos k)]
    exact mul_le_of_le_one_right (c0GeomWeight_pos k).le ((x.toBCF.norm_coe_le_norm k).trans hx)
  have hlt : ‖(c0GeomWeight j : 𝕜)*x j‖ < c0GeomWeight j := by
    rw [norm_mul,RCLike.norm_ofReal,abs_of_pos (c0GeomWeight_pos j)]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left hj' (c0GeomWeight_pos j))
  have hs := Summable.tsum_lt_tsum_of_nonneg (fun _ => norm_nonneg _) hle hlt c0GeomWeight_summable
  rw [c0GeomWeight_tsum] at hs
  rw [c0GeometricFunctional_apply]
  exact (norm_tsum_le_tsum_norm (c0GeomProduct_summable x)).trans_lt hs

/-- Exact nonreflexive c0 example, with norm one, rank exactly one,
genuine compactness, and no attainment anywhere in the closed unit ball.
Math Workspace anchor: h-1bb55823bcb50570 紧性与算子范数的取到
Math Workspace anchor: h-967d54f3a5102d8a 紧性与算子范数的取到的解 -/
theorem c0GeometricFunctional_counterexample :
    ¬ BanachReflexive 𝕜 C0 ∧
    IsCompactOperator (c0GeometricFunctional (𝕜 := 𝕜)) ∧
    Module.finrank 𝕜 (LinearMap.range (c0GeometricFunctional (𝕜 := 𝕜)).toLinearMap) = 1 ∧
    ‖c0GeometricFunctional (𝕜 := 𝕜)‖ = 1 ∧
    (∀ x : C0, ‖x‖ ≤ 1 → ‖c0GeometricFunctional x‖ < 1) := by
  have hnr : ¬ BanachReflexive 𝕜 C0 := by
    intro h
    exact c0BidualOnes_not_representable (𝕜 := 𝕜) (h (c0BidualOnes (𝕜 := 𝕜)))
  have hnorm := c0GeometricFunctional_norm (𝕜 := 𝕜)
  have hn : c0GeometricFunctional (𝕜 := 𝕜) ≠ 0 := by
    intro h
    have he := c0GeometricFunctional_coordinate (𝕜 := 𝕜) 0
    rw [h,ContinuousLinearMap.zero_apply] at he
    exact (RCLike.ofReal_ne_zero.mpr (c0GeomWeight_pos 0).ne') he.symm
  have hl : (c0GeometricFunctional (𝕜 := 𝕜)).toLinearMap ≠ 0 := by
    intro he
    apply hn
    ext x
    exact LinearMap.congr_fun he x
  have hr : Module.finrank 𝕜 (LinearMap.range (c0GeometricFunctional (𝕜 := 𝕜)).toLinearMap) = 1 := by
    rw [Module.Dual.range_eq_top_of_ne_zero hl,finrank_top,Module.finrank_self]
  exact ⟨hnr,finiteRank_isCompactOperator _ inferInstance,hr,hnorm,c0GeometricFunctional_strict⟩

end MathLibrary.FunctionalAnalysis
