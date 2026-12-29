import MathLibrary.AnalyticCombinatorics.UnicyclicLinearTail

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory Set Asymptotics
open scoped Classical Topology ENNReal
noncomputable section

/-- True event 3≤L_n≤b. If b>n, the already verified PMF has zero mass
outside its legitimate support. Math Workspace anchor: h-75333252e1c6c85d -/
def unicyclicFixedShortMass (n b : ℕ) : ℝ :=
  ∑ k∈Finset.Icc 3 b, unicyclicActualLengthMass n k

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicConstantLength_scaled (k : ℕ) :
    Tendsto (fun n => unicyclicScaledLength n k) atTop (𝓝 0) := by
  unfold unicyclicScaledLength
  exact tendsto_const_nhds.div_atTop unicyclicSqrt_tendsto

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicConstantLength_weight (k : ℕ) (hk : 3≤k) :
    Tendsto (fun n => realUnicyclicWeight n k) atTop (𝓝 1) := by
  have h := unicyclicWeight_tendsto_scaled (fun _ => k) 0 (by norm_num)
    (Filter.Eventually.of_forall (fun _ => hk)) (unicyclicConstantLength_scaled k)
  simpa using h

/-- Finite summation of the actual product weights gives b−2, not just
the convergence of the limiting continuous law. Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicFixedShortWeight_sum_limit (b : ℕ) (hb : 3≤b) :
    Tendsto (fun n => ∑ k∈Finset.Icc 3 b,realUnicyclicWeight n k) atTop (𝓝 ((b:ℝ)-2)) := by
  have h := tendsto_finset_sum (Finset.Icc 3 b)
    (fun k hk => unicyclicConstantLength_weight k (Finset.mem_Icc.mp hk).1)
  have he : (∑ _k∈Finset.Icc 3 b,(1:ℝ))=(b:ℝ)-2 := by
    rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    have h₀ : (b+1-3:ℕ)=b-2 := by omega
    rw [h₀,Nat.cast_sub (show 2≤b by omega)]
    norm_num
  rw [he] at h
  exact h

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicConstantLength_scaled_mass (k : ℕ) (hk : 3≤k) :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicActualLengthMass n k)
      atTop (𝓝 (Real.sqrt (2/Real.pi))) := by
  have h := unicyclicHalfNormal_local (fun _ => k) 0 (by norm_num)
    (Filter.Eventually.of_forall (fun _ => hk)) (unicyclicConstantLength_scaled k)
  simpa using h

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicFixedShortMass_weight_normalized (n b : ℕ) (hn : 3≤n) (hb : b≤n) :
    unicyclicFixedShortMass n b=
      (∑ k∈Finset.Icc 3 b,realUnicyclicWeight n k)/unicyclicLengthNormalizer n := by
  rw [unicyclicFixedShortMass,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hh := Finset.mem_Icc.mp hk
  rw [unicyclicActualLengthMass,dif_pos hn,unicyclicLengthPMF_normalized n k hn hh.1 (hh.2.trans hb)]

/-- The exact nonzero first-order coefficient of the original probability. Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicFixedShortMass_scaled_limit (b : ℕ) (hb : 3≤b) :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicFixedShortMass n b) atTop
      (𝓝 (((b:ℝ)-2)*Real.sqrt (2/Real.pi))) := by
  have h := (unicyclicFixedShortWeight_sum_limit b hb).div
    unicyclicLengthNormalizer_limit (by positivity)
  have he : ((b:ℝ)-2)/Real.sqrt (Real.pi/2)=((b:ℝ)-2)*Real.sqrt (2/Real.pi) := by
    rw [div_eq_mul_inv,←Real.sqrt_inv,show (Real.pi/2)⁻¹=2/Real.pi by ring]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop b] with n hn
  have hn3 : 3≤n := hb.trans hn
  have hS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  have hD := unicyclicLengthNormalizer_pos n hn3
  rw [unicyclicFixedShortMass_weight_normalized n b hn3 hn]
  change (∑ k∈Finset.Icc 3 b,realUnicyclicWeight n k)/
      (unicyclicLengthNormalizer n/Real.sqrt (n:ℝ))=
    Real.sqrt (n:ℝ)*((∑ k∈Finset.Icc 3 b,realUnicyclicWeight n k)/unicyclicLengthNormalizer n)
  field_simp

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicFixedShortMass_asymptotic (b : ℕ) (hb : 3≤b) :
    (fun n : ℕ => unicyclicFixedShortMass n b-
      (((b:ℝ)-2)*Real.sqrt (2/Real.pi))/Real.sqrt (n:ℝ)) =o[atTop]
      (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
  · let C := ((b:ℝ)-2)*Real.sqrt (2/Real.pi)
    have h : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicFixedShortMass n b-C) atTop (𝓝 0) := by
      have h' := (unicyclicFixedShortMass_scaled_limit b hb).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C))
      change Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicFixedShortMass n b-C) atTop (𝓝 (C-C)) at h'
      simpa only [sub_self] using h' 
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    change Real.sqrt (n:ℝ)*unicyclicFixedShortMass n b-C=
      (unicyclicFixedShortMass n b-C/Real.sqrt (n:ℝ))/(Real.sqrt (n:ℝ))⁻¹
    field_simp
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn hnzero
    exact False.elim ((inv_ne_zero (Real.sqrt_pos.2 (by positivity : 0<(n:ℝ))).ne') hnzero)

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicFixedShortMass_tendsto_zero (b : ℕ) (hb : 3≤b) :
    Tendsto (fun n => unicyclicFixedShortMass n b) atTop (𝓝 0) := by
  have h := (unicyclicFixedShortMass_scaled_limit b hb).div_atTop unicyclicSqrt_tendsto
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  change Real.sqrt (n:ℝ)*unicyclicFixedShortMass n b/Real.sqrt (n:ℝ)=unicyclicFixedShortMass n b
  field_simp

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem unicyclicFixedShortMass_leading_positive (b : ℕ) (hb : 3≤b) :
    0<((b:ℝ)-2)*Real.sqrt (2/Real.pi) := by
  have h : (3:ℝ)≤b := by exact_mod_cast hb
  exact mul_pos (by linarith) (by positivity)

/-- The actual limiting density assigns no mass to zero; this is strictly
less information than the nonzero scaled coefficient above. Math Workspace anchor: h-75333252e1c6c85d -/
theorem halfNormalDensity_no_zero_atom :
    (volume.withDensity (fun x => ENNReal.ofReal (halfNormalDensity x))) {0}=0 := by
  rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton (0:ℝ)),
    Measure.restrict_eq_zero.2 (by simp : volume ({0}:Set ℝ)=0)]
  simp

/-- Math Workspace anchor: h-75333252e1c6c85d -/
theorem halfNormalCDF_zero_value :
    (∫ x in Ioi (0:ℝ),(if x≤0 then 1 else 0)*halfNormalDensity x)=0 := by
  calc
    _ = ∫ _x in Ioi (0:ℝ),(0:ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      simp [(show 0<x from hx).not_ge]
    _ = 0 := by simp

end
end MathLibrary.AnalyticCombinatorics
