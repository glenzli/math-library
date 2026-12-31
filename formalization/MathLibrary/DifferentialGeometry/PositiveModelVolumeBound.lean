import MathLibrary.DifferentialGeometry.WeightedBishopAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Bounded

namespace MathLibrary.DifferentialGeometry.PositiveModelVolumeBound
open Set MeasureTheory
open scoped ENNReal
open MathLibrary.DifferentialGeometry.WeightedBishopAverage
noncomputable section

/-- The actual real effective-dimensional model density for N=4, κ=1. -/
theorem weight_read (t : ℝ) : modelWeight 4 1 t=Real.sin t^3 := by
  unfold modelWeight modelS
  rw [if_pos (by norm_num : (0:ℝ)<1),Real.sqrt_one,one_mul,div_one,
    show (4:ℝ)-1=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem model_integral {R : ℝ} (hR : 0≤R) :
    modelVolume 4 1 R=(∫ t in 0..R,Real.sin t^3) := by
  unfold modelVolume acc
  rw [←intervalIntegral.integral_of_le hR]
  apply intervalIntegral.integral_congr
  intro t _
  exact weight_read t

/-- Exact standard Mathlib integral, specialized to the two source radii. -/
theorem model_values : modelVolume 4 1 Real.pi=4/3 ∧ modelVolume 4 1 (Real.pi/2)=2/3 := by
  constructor
  · rw [model_integral Real.pi_pos.le,integral_sin_pow_three]
    norm_num [Real.cos_zero,Real.cos_pi]
  · rw [model_integral (div_nonneg Real.pi_pos.le (by norm_num)),integral_sin_pow_three]
    norm_num [Real.cos_zero,Real.cos_pi_div_two]

theorem model_ratio : modelVolume 4 1 Real.pi/modelVolume 4 1 (Real.pi/2)=2 := by
  rw [model_values.1,model_values.2]
  norm_num

/-- Actual monotonicity of the integral before and at the model endpoint. -/
theorem model_mono {r R : ℝ} (hr : 0≤r) (hR : r≤R) (hπ : R≤Real.pi) :
    modelVolume 4 1 r≤modelVolume 4 1 R := by
  rw [model_integral hr,model_integral (hr.trans hR)]
  have hc : Continuous (fun t=>Real.sin t^3) := Real.continuous_sin.pow 3
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable (0:ℝ) r) (hc.intervalIntegrable r R)
  have hn : 0≤∫ t in r..R,Real.sin t^3 := by
    apply intervalIntegral.integral_nonneg hR
    intro t ht
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hr.trans ht.1) (ht.2.trans hπ)) _
  linarith

variable {M : Type*} [PseudoMetricSpace M]

/-- A genuine metric ball of radius strictly above the finite diameter
is all of the space, not a substitute abstract volume. -/
theorem full_ball (o : M) {r : ℝ} (hbound : Bornology.IsBounded (univ : Set M))
    (hr : Metric.diam (univ : Set M)<r) : Metric.ball o r=univ := by
  ext x
  simp only [Metric.mem_ball,mem_univ]
  exact iff_true_intro ((Metric.dist_le_diam_of_mem hbound (mem_univ x) (mem_univ o)).trans_lt hr)

variable [MeasurableSpace M] (μ : Measure M) (o : M)

/-- Establish the endpoint comparison directly from positive interior
radii: a radius above both the actual diameter and π/2 but below π
already fills M. This avoids assuming the required endpoint estimate. -/
theorem upper_from_interior {a : ℝ} (ha : 0<a)
    (hbound : Bornology.IsBounded (univ : Set M))
    (hdiam : Metric.diam (univ : Set M)<Real.pi)
    (hsmall : μ.real (Metric.ball o (Real.pi/2))=a)
    (hcompare : ∀ r R : ℝ, 0 < r → r < R → R < Real.pi →
      μ.real (Metric.ball o R)/modelVolume 4 1 R≤
      μ.real (Metric.ball o r)/modelVolume 4 1 r) :
    μ.real (univ : Set M)≤2*a := by
  have hhalf : 0<Real.pi/2 := div_pos Real.pi_pos (by norm_num)
  have hhalfπ : Real.pi/2<Real.pi := by linarith [Real.pi_pos]
  let R : ℝ := (max (Metric.diam (univ : Set M)) (Real.pi/2)+Real.pi)/2
  have hmax : max (Metric.diam (univ : Set M)) (Real.pi/2)<Real.pi := max_lt hdiam hhalfπ
  have hRdiam : Metric.diam (univ : Set M)<R := by
    dsimp [R]
    linarith [le_max_left (Metric.diam (univ : Set M)) (Real.pi/2)]
  have hhalfR : Real.pi/2<R := by
    dsimp [R]
    linarith [le_max_right (Metric.diam (univ : Set M)) (Real.pi/2)]
  have hRπ : R<Real.pi := by dsimp [R]; linarith
  have hVR : 0<modelVolume 4 1 R := by
    apply lt_of_lt_of_le (b:=modelVolume 4 1 (Real.pi/2))
    · rw [model_values.2]; norm_num
    · exact model_mono hhalf.le hhalfR.le hRπ.le
  have hVmax : modelVolume 4 1 R≤4/3 := by
    rw [←model_values.1]
    exact model_mono (hhalf.trans hhalfR).le hRπ.le le_rfl
  have H := hcompare (Real.pi/2) R hhalf hhalfR hRπ
  rw [full_ball o hbound hRdiam,hsmall,model_values.2] at H
  have hmul := (div_le_iff₀ hVR).mp H
  have hmul' := mul_le_mul_of_nonneg_left hVmax (div_nonneg ha.le (by norm_num : (0:ℝ)≤2/3))
  linarith

/-- Math Workspace anchor: h-34a35f277b4d12b9
Exact exercise 51.5. The explicit geometric antecedents are the
already stated strict diameter conclusion, the relative comparison
(50.9), and finite measure on the compact manifold. -/
theorem original_exercise {a : ℝ} (ha : 0<a)
    (hbound : Bornology.IsBounded (univ : Set M))
    (hdiam : Metric.diam (univ : Set M)<Real.pi)
    (hfinite : μ (univ : Set M)≠∞)
    (hsmall : μ.real (Metric.ball o (Real.pi/2))=a)
    (hcompare : ∀ r R : ℝ, 0 < r → r < R → R < Real.pi →
      μ.real (Metric.ball o R)/modelVolume 4 1 R≤
      μ.real (Metric.ball o r)/modelVolume 4 1 r) :
    modelVolume 4 1 Real.pi=4/3 ∧ modelVolume 4 1 (Real.pi/2)=2/3 ∧
    modelVolume 4 1 Real.pi/modelVolume 4 1 (Real.pi/2)=2 ∧
    Metric.ball o Real.pi=univ ∧ μ.real (univ : Set M)≤2*a ∧
    μ (univ : Set M)≤ENNReal.ofReal (2*a) := by
  have H := upper_from_interior μ o ha hbound hdiam hsmall hcompare
  refine ⟨model_values.1,model_values.2,model_ratio,full_ball o hbound hdiam,H,
    (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mp ?_⟩
  have hnon : 0 ≤ (2:ℝ)*a := mul_nonneg (by norm_num) ha.le
  rw [ENNReal.toReal_ofReal hnon]
  exact H

end
end MathLibrary.DifferentialGeometry.PositiveModelVolumeBound
