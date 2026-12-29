import MathLibrary.Analysis.Taylor
import MathLibrary.NumericalAnalysis.Quadrature.Endpoint.PowerSubstitution.ChangeOfVariables
import MathLibrary.NumericalAnalysis.Quadrature.Endpoint.LogarithmicMoments.LogWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exact Taylor subtraction for powers and logarithms at zero -/

open Finset Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Endpoint

noncomputable section

private theorem scale_unit {x t : ℝ} (hx : x ∈ unitInterval) (ht : t ∈ unitInterval) :
    t * x ∈ unitInterval :=
  ⟨mul_nonneg ht.1 hx.1, mul_le_one₀ ht.2 hx.1 hx.2⟩

private def kernel (g : ℝ → ℝ) (n k : ℕ) (x t : ℝ) : ℝ :=
  (1 - t) ^ n * t ^ k * g (t * x)

private def kernelIntegral (g : ℝ → ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, kernel g n k x t

private theorem joint_kernel_continuous {g : ℝ → ℝ} (hg : ContinuousOn g unitInterval) (n k : ℕ) :
    ContinuousOn (Function.uncurry (kernel g n k)) (unitInterval ×ˢ unitInterval) := by
  have inner : MapsTo (fun z : ℝ × ℝ => z.2 * z.1) (unitInterval ×ˢ unitInterval) unitInterval :=
    fun _ hz => scale_unit hz.1 hz.2
  exact (show ContinuousOn (fun z : ℝ × ℝ => (1 - z.2) ^ n * z.2 ^ k) _ by fun_prop).mul
    (hg.comp (by fun_prop) inner)

private theorem kernel_section {g : ℝ → ℝ} (hg : ContinuousOn g unitInterval) {x : ℝ}
    (hx : x ∈ unitInterval) (n k : ℕ) : ContinuousOn (kernel g n k x) unitInterval :=
  (joint_kernel_continuous hg n k).comp (by fun_prop : ContinuousOn (fun t : ℝ => (x, t)) _)
    (fun t ht => show (x,t) ∈ unitInterval ×ˢ unitInterval from ⟨hx,ht⟩)

private theorem kernel_column {g : ℝ → ℝ} (hg : ContinuousOn g unitInterval) {t : ℝ}
    (ht : t ∈ unitInterval) (n k : ℕ) : ContinuousOn (fun x => kernel g n k x t) unitInterval :=
  (joint_kernel_continuous hg n k).comp (by fun_prop : ContinuousOn (fun x : ℝ => (x, t)) _)
    (fun x hx => show (x,t) ∈ unitInterval ×ˢ unitInterval from ⟨hx,ht⟩)

private theorem kernelIntegral_continuous {g : ℝ → ℝ} (hg : ContinuousOn g unitInterval) (n k : ℕ) :
    ContinuousOn (kernelIntegral g n k) unitInterval := by
  have hc := (joint_kernel_continuous hg n k).norm
  have nonempty : (unitInterval ×ˢ unitInterval).Nonempty := ⟨(0, 0), by norm_num⟩
  obtain ⟨z, _, maximum⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn nonempty hc
  intro x hx
  apply continuousWithinAt_of_dominated_interval (bound := fun _ => ‖Function.uncurry (kernel g n k) z‖)
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    rw [uIoc_of_le zero_le_one]
    exact ((kernel_section hg hy n k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    exact Eventually.of_forall fun t ht => (isMaxOn_iff.mp maximum) (y,t)
      ⟨hy, Ioc_subset_Icc_self (by simpa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)⟩
  · exact intervalIntegral.intervalIntegrable_const
  · filter_upwards [] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact kernel_column hg (Ioc_subset_Icc_self ht) n k x hx

private theorem kernel_derivative {g g' : ℝ → ℝ} {t x : ℝ} (ht : t ∈ unitInterval) (hx : x ∈ unitInterval)
    (hg' : ∀ y ∈ unitInterval, HasDerivWithinAt g (g' y) unitInterval y) (n k : ℕ) :
    HasDerivWithinAt (fun u => kernel g n k u t) (kernel g' n (k + 1) x t) unitInterval x := by
  have slope : HasDerivWithinAt (fun u : ℝ => t * u) t unitInterval x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  have chain := ((hg' _ (scale_unit hx ht)).comp x slope (fun _ hu => scale_unit hu ht)).const_mul
    ((1 - t) ^ n * t ^ k)
  convert chain using 1
  rw [kernel, pow_succ]
  ring

private theorem kernelIntegral_derivative {g g' : ℝ → ℝ} (hg : ContinuousOn g unitInterval)
    (continuous' : ContinuousOn g' unitInterval)
    (hg' : ∀ y ∈ unitInterval, HasDerivWithinAt g (g' y) unitInterval y) (n k : ℕ)
    {x : ℝ} (hx : x ∈ unitInterval) :
    HasDerivWithinAt (kernelIntegral g n k) (kernelIntegral g' n (k + 1) x) unitInterval x := by
  let K := kernelIntegral g' n (k + 1)
  have K_cont := kernelIntegral_continuous continuous' n (k + 1)
  have relation (s : ℝ) (hs : s ∈ unitInterval) :
      kernelIntegral g n k s = kernelIntegral g n k 0 + ∫ u in (0 : ℝ)..s, K u := by
    have fiber (t : ℝ) (ht : t ∈ unitInterval) :
        (∫ u in (0 : ℝ)..s, kernel g' n (k + 1) u t) = kernel g n k s t - kernel g n k 0 t := by
      have sub : Icc (0 : ℝ) s ⊆ unitInterval := Icc_subset_Icc_right hs.2
      apply integral_eq_sub_of_hasDerivAt_of_le hs.1 ((kernel_column hg ht n k).mono sub)
      · intro u hu
        have inside : u ∈ unitInterval := sub (Ioo_subset_Icc_self hu)
        exact (kernel_derivative ht inside hg' n k).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))
      · exact ((kernel_column continuous' ht n (k + 1)).mono sub).intervalIntegrable_of_Icc hs.1
    have source_cont := joint_kernel_continuous continuous' n (k + 1)
    have product_int : Integrable (Function.uncurry (kernel g' n (k + 1)))
        ((volume.restrict (uIoc 0 s)).prod (volume.restrict (Ioc 0 1))) := by
      rw [uIoc_of_le hs.1, Measure.prod_restrict]
      exact (source_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono (fun _ ht => ⟨ht.1.le, ht.2.trans hs.2⟩) Ioc_subset_Icc_self)
    have swap := intervalIntegral_integral_swap product_int
    simp_rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at swap
    have eval : (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, kernel g' n (k + 1) u t) =
        (∫ t in (0 : ℝ)..1, kernel g n k s t - kernel g n k 0 t) :=
      intervalIntegral.integral_congr (fun t ht => fiber t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    have int_s : IntervalIntegrable (kernel g n k s) volume 0 1 :=
      (kernel_section hg hs n k).intervalIntegrable_of_Icc zero_le_one
    have int_0 : IntervalIntegrable (kernel g n k 0) volume 0 1 :=
      (kernel_section hg (show (0 : ℝ) ∈ unitInterval by norm_num) n k).intervalIntegrable_of_Icc zero_le_one
    change kernelIntegral g n k s = kernelIntegral g n k 0 + ∫ u in (0 : ℝ)..s, K u
    unfold K kernelIntegral
    rw [swap, eval, intervalIntegral.integral_sub int_s int_0]
    ring
  letI : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  have K_int : IntervalIntegrable K volume 0 x :=
    (K_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have derivative : HasDerivWithinAt (fun y => ∫ u in (0 : ℝ)..y, K u) (K x) unitInterval x :=
    intervalIntegral.integral_hasDerivWithinAt_right K_int
      (K_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (K_cont x hx)
  exact (derivative.const_add (kernelIntegral g n k 0)).congr_of_mem relation hx

private theorem kernelIntegral_contDiffOn {g : ℝ → ℝ} (j n k : ℕ)
    (hg : ContDiffOn ℝ j g unitInterval) : ContDiffOn ℝ j (kernelIntegral g n k) unitInterval := by
  induction j generalizing g k with
  | zero => exact contDiffOn_zero.mpr (kernelIntegral_continuous hg.continuousOn n k)
  | succ j ih =>
    have unique : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin unique] at hg ⊢
    have derivative (x : ℝ) (hx : x ∈ unitInterval) :=
      kernelIntegral_derivative (hg.1.continuousOn) hg.2.2.continuousOn
        (fun y hy => (hg.1 y hy).hasDerivWithinAt) n k hx
    exact ⟨fun x hx => (derivative x hx).differentiableWithinAt, by simp,
      (ih (k + 1) hg.2.2).congr fun x hx => (derivative x hx).derivWithin (unique x hx)⟩

private theorem iteratedDeriv_smooth {v : ℝ → ℝ} (m j : ℕ)
    (smooth : ContDiffOn ℝ (m + j : ℕ) v unitInterval) :
    ContDiffOn ℝ j (iteratedDerivWithin m v unitInterval) unitInterval := by
  induction m generalizing v with
  | zero => simpa only [zero_add, iteratedDerivWithin_zero] using smooth
  | succ m ih =>
    rw [show m + 1 + j = m + j + 1 by omega, Nat.cast_succ,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)] at smooth
    exact (ih smooth.2.2).congr fun x _ => iteratedDerivWithin_succ'

/-- The normalized remainder after retaining `n+1` Taylor coefficients at zero. -/
def endpointTaylorRemainder (v : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
    kernelIntegral (iteratedDerivWithin (n + 1) v unitInterval) n 0 x / (n.factorial : ℝ)

/-- The actual endpoint Taylor coefficient indexed by its degree. -/
def endpointTaylorCoefficient (v : ℝ → ℝ) (k : ℕ) : ℝ :=
  iteratedDerivWithin k v unitInterval 0 / (k.factorial : ℝ)

/-- Math Workspace anchor: h-4334806078a47856
The normalized integral is exactly the endpoint Taylor remainder in the textbook. -/
theorem endpoint_taylor_identity {v : ℝ → ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ unitInterval)
    (smooth : ContDiffOn ℝ (n + 1) v unitInterval) :
    v x = (∑ k ∈ range (n + 1), endpointTaylorCoefficient v k * x ^ k) +
      x ^ (n + 1) * endpointTaylorRemainder v n x := by
  let d := iteratedDerivWithin (n + 1) v unitInterval
  have representation := (MathLibrary.Analysis.taylor_oriented_integral_remainders
    (a := 0) (n := n) zero_lt_one (by norm_num) hx smooth).2
  have continuous : ContinuousOn (fun t : ℝ => (1 - t) ^ n * d (t * x)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hd := smooth.continuousOn_iteratedDerivWithin (m := n + 1) (by norm_cast) (uniqueDiffOn_Icc zero_lt_one)
    have core := kernel_section hd hx n 0
    unfold kernel at core
    simpa only [pow_zero, mul_one] using core
  simp only [sub_zero, zero_add] at representation
  rw [MathLibrary.Analysis.Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn continuous,
    taylor_within_apply, sub_zero] at representation
  unfold endpointTaylorRemainder kernelIntegral endpointTaylorCoefficient kernel
  simp only [pow_zero, mul_one, smul_eq_mul, div_eq_mul_inv] at representation ⊢
  have same : (∑ k ∈ range (n + 1), (↑k.factorial)⁻¹ * x ^ k * iteratedDerivWithin k v unitInterval 0) =
      ∑ k ∈ range (n + 1), iteratedDerivWithin k v unitInterval 0 * (↑k.factorial)⁻¹ * x ^ k := by
    apply sum_congr rfl
    intro k _
    ring
  rw [same] at representation
  calc
    v x = _ := (sub_eq_iff_eq_add.mp representation)
    _ = _ := by ring

/-- Math Workspace anchor: h-4334806078a47856
Four further derivatives remain continuous on the closed interval after normalization. -/
theorem endpoint_taylor_remainder_contDiffOn {v : ℝ → ℝ} {n : ℕ}
    (smooth : ContDiffOn ℝ (n + 1 + 4 : ℕ) v unitInterval) :
    ContDiffOn ℝ 4 (endpointTaylorRemainder v n) unitInterval := by
  have d := iteratedDeriv_smooth (n + 1) 4 smooth
  exact (kernelIntegral_contDiffOn 4 n 0 d).div_const _

private theorem smooth_for_identity {v : ℝ → ℝ} {n : ℕ}
    (smooth : ContDiffOn ℝ (n + 1 + 4 : ℕ) v unitInterval) : ContDiffOn ℝ (n + 1) v unitInterval := by
  apply smooth.of_le
  exact_mod_cast (show n + 1 ≤ n + 1 + 4 by omega)

private theorem integrate_endpoint_subtraction {v W shifted moment : ℝ → ℝ} {n : ℕ}
    {exactMoment : ℕ → ℝ}
    (smooth : ContDiffOn ℝ (n + 1) v unitInterval)
    (term_int : ∀ k : ℕ, IntervalIntegrable (fun x => moment x * x ^ k) volume 0 1)
    (term_eq : ∀ k : ℕ, (∫ x in (0 : ℝ)..1, moment x * x ^ k) = exactMoment k)
    (moment_weight : ∀ x ∈ Ioc (0 : ℝ) 1, W x = moment x)
    (rem_int : IntervalIntegrable (fun x => shifted x * endpointTaylorRemainder v n x) volume 0 1)
    (rem_weight : ∀ x ∈ Ioc (0 : ℝ) 1, W x * x ^ (n + 1) = shifted x) :
    (∫ x in (0 : ℝ)..1, W x * v x) = (∑ k ∈ range (n + 1), endpointTaylorCoefficient v k * exactMoment k) +
      ∫ x in (0 : ℝ)..1, shifted x * endpointTaylorRemainder v n x := by
  let term := fun (k : ℕ) (x : ℝ) => endpointTaylorCoefficient v k * (moment x * x ^ k)
  have integrable (k : ℕ) (_ : k ∈ range (n + 1)) : IntervalIntegrable (term k) volume 0 1 :=
    (term_int k).const_mul _
  have distribute : (∫ x in (0 : ℝ)..1, W x * v x) =
      ∫ x in (0 : ℝ)..1, (∑ k ∈ range (n + 1), term k x) + shifted x * endpointTaylorRemainder v n x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [endpoint_taylor_identity (Ioc_subset_Icc_self hx) smooth, mul_add, ← mul_assoc (W x), rem_weight x hx,
      mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [moment_weight x hx]
    unfold term
    ring
  have sum_eq : (∑ k ∈ range (n + 1), term k) = fun x => ∑ k ∈ range (n + 1), term k x := by
    funext x
    rw [Finset.sum_apply]
  have sum_int : IntervalIntegrable (fun x => ∑ k ∈ range (n + 1), term k x) volume 0 1 := by
    rw [← sum_eq]
    exact IntervalIntegrable.sum _ integrable
  rw [distribute, intervalIntegral.integral_add sum_int rem_int,
    intervalIntegral.integral_finset_sum integrable]
  simp_rw [term, intervalIntegral.integral_const_mul, term_eq]

private theorem power_moment {r : ℝ} (hr : -1 < r) :
    (∫ x in (0 : ℝ)..1, x ^ r) = (r + 1)⁻¹ := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), Real.one_rpow, sub_zero, one_div]

private theorem integrable_power_times_nat (r : ℝ) (hr : -1 < r) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ r * x ^ k) volume 0 1 := by
  have h : -1 < r + (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  apply (intervalIntegrable_rpow' h).congr_ae
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.rpow_add (mem_Ioc.mp hx).1, Real.rpow_natCast]

/-- Math Workspace anchor: h-1fe01750814602d8
The original power integral separates into exact Taylor moments and the genuinely transformed remainder. -/
theorem endpoint_power_taylor_subtraction {v : ℝ → ℝ} {α : ℝ} {n : ℕ} (hα : -1 < α)
    (smooth : ContDiffOn ℝ (n + 1 + 4 : ℕ) v unitInterval) :
    (∫ x in (0 : ℝ)..1, x ^ α * v x) =
      (∑ k ∈ range (n + 1), endpointTaylorCoefficient v k / (α + k + 1)) +
      ∫ x in (0 : ℝ)..1, x ^ (α + (n + 1 : ℕ)) * endpointTaylorRemainder v n x := by
  have shifted_pos : -1 < α + (n + 1 : ℕ) := by linarith [show (0 : ℝ) ≤ (↑(n + 1) : ℝ) by positivity]
  have rem_continuous := (endpoint_taylor_remainder_contDiffOn smooth).continuousOn
  have rem_int := (endpoint_power_substitution (p := 1) shifted_pos (by decide) rem_continuous).1
  have moment_eq (k : ℕ) : (∫ x in (0 : ℝ)..1, x ^ α * x ^ k) = (α + k + 1)⁻¹ := by
    refine (intervalIntegral.integral_congr_ae ?_).trans (power_moment (by linarith : -1 < α + (k : ℝ)))
    filter_upwards [] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.rpow_add hx.1, Real.rpow_natCast]
  simpa only [div_eq_mul_inv] using integrate_endpoint_subtraction (smooth_for_identity smooth)
    (integrable_power_times_nat α hα) moment_eq (fun _ _ => rfl) rem_int (fun x hx => by
      rw [Real.rpow_add hx.1, Real.rpow_natCast])

/-- Math Workspace anchor: h-1fe01750814602d8
After subtracting the Taylor terms, the power integrand is `C^4` for shifted exponent at least four. -/
theorem endpoint_power_taylor_smooth {v : ℝ → ℝ} {α : ℝ} {n : ℕ}
    (smooth : ContDiffOn ℝ (n + 1 + 4 : ℕ) v unitInterval) (threshold : 4 ≤ α + (n + 1 : ℕ)) :
    ContDiffOn ℝ 4 (fun x => x ^ (α + (n + 1 : ℕ)) * endpointTaylorRemainder v n x) unitInterval :=
  ((contDiff_id.contDiffOn : ContDiffOn ℝ 4 id unitInterval).rpow_const_of_le (by simpa using threshold)).mul
    (endpoint_taylor_remainder_contDiffOn smooth)

private theorem log_mul_power (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    logWeight α x * x ^ k = logWeight (α + k) x := by
  rw [logWeight, logWeight, Real.rpow_add hx, Real.rpow_natCast]
  ring

/-- Math Workspace anchor: h-1fe01750814602d8
Taylor subtraction also separates the exact logarithmic moments from the remainder integral. -/
theorem endpoint_log_taylor_subtraction {v : ℝ → ℝ} {α : ℝ} {n : ℕ} (hα : -1 < α)
    (smooth : ContDiffOn ℝ (n + 1 + 4 : ℕ) v unitInterval) :
    (∫ x in (0 : ℝ)..1, logWeight α x * v x) =
      (∑ k ∈ range (n + 1), endpointTaylorCoefficient v k * (-((α + k + 1) ^ 2)⁻¹)) +
      ∫ x in (0 : ℝ)..1, logWeight (α + (n + 1 : ℕ)) x * endpointTaylorRemainder v n x := by
  have shifted_pos : -1 < α + (n + 1 : ℕ) := by linarith [show (0 : ℝ) ≤ (↑(n + 1) : ℝ) by positivity]
  have rem_int := logWeight_mul_intervalIntegrable shifted_pos (endpoint_taylor_remainder_contDiffOn smooth).continuousOn
  have term_int (k : ℕ) : IntervalIntegrable (fun x : ℝ => logWeight α x * x ^ k) volume 0 1 := by
    apply (logarithmic_moment (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity] : -1 < α + (k : ℝ))).1.congr_ae
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (log_mul_power α k (mem_Ioc.mp hx).1).symm
  have term_eq (k : ℕ) : (∫ x in (0 : ℝ)..1, logWeight α x * x ^ k) = -((α + k + 1) ^ 2)⁻¹ := by
    refine (intervalIntegral.integral_congr_ae ?_).trans
      (logarithmic_moment (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity] : -1 < α + (k : ℝ))).2
    filter_upwards [] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    exact log_mul_power α k hx.1
  exact integrate_endpoint_subtraction (smooth_for_identity smooth) term_int term_eq
    (fun _ _ => rfl) rem_int (fun _ hx => log_mul_power α (n + 1) hx.1)

/-- Math Workspace anchor: h-1fe01750814602d8
The logarithmic remainder is `C^4` under the source's strict exponent condition. -/
theorem endpoint_log_taylor_smooth {v : ℝ → ℝ} {α : ℝ} {n : ℕ}
    (smooth : ContDiffOn ℝ (n + 1 + 4 : ℕ) v unitInterval) (threshold : 4 < α + (n + 1 : ℕ)) :
    ContDiffOn ℝ 4 (fun x => logWeight (α + (n + 1 : ℕ)) x * endpointTaylorRemainder v n x) unitInterval :=
  logWeight_mul_contDiffOn threshold (endpoint_taylor_remainder_contDiffOn smooth)

end
end MathLibrary.NumericalAnalysis.Quadrature.Endpoint
