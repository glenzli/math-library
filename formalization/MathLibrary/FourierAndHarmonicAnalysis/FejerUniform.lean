import MathLibrary.FourierAndHarmonicAnalysis.FejerKernel
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "CircleFunctions" => C(PeriodicCircle, ℂ)
local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)

private theorem integrable_continuous_map (f : CircleFunctions) : Integrable f circleHaar :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def continuous_mean (n : ℕ) (f : CircleFunctions) : CircleFunctions where
  toFun := fejer_mean f n
  continuous_toFun := by
    rw [show fejer_mean (f : PeriodicCircle → ℂ) n = fun x =>
        ∑ j ∈ frequency_band n, (fejer_weight n j : ℂ) * fourierCoeff f j * fourier j x from
      funext (fejer_mean_frequency f n)]
    exact continuous_finset_sum (frequency_band n) fun j _ =>
      (fourier j).continuous.const_mul ((fejer_weight n j : ℂ) * fourierCoeff f j)

/-- Fejér averaging as a linear operator on continuous functions on the circle. -/
def fejer_operator (n : ℕ) : CircleFunctions →ₗ[ℂ] CircleFunctions where
  toFun := continuous_mean n
  map_add' f g := by
    ext x
    change fejer_mean (↑(f + g) : PeriodicCircle → ℂ) n x =
      fejer_mean f n x + fejer_mean g n x
    have hcoeff (k : ℤ) :
        fourierCoeff (↑(f + g) : PeriodicCircle → ℂ) k = fourierCoeff f k + fourierCoeff g k :=
      congrFun (fourierCoeff.add (integrable_continuous_map f) (integrable_continuous_map g)) k
    simp only [fejer_mean_frequency, hcoeff, mul_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    ext x
    change fejer_mean (↑(c • f) : PeriodicCircle → ℂ) n x = c * fejer_mean f n x
    simp only [fejer_mean_frequency, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcoeff :
        fourierCoeff (↑(c • f) : PeriodicCircle → ℂ) k = c * fourierCoeff f k :=
      fourierCoeff.const_smul (f : PeriodicCircle → ℂ) c k
    rw [hcoeff]
    ring

/-- Evaluation of the bundled operator is the original average of partial sums. -/
theorem fejer_operator_apply (n : ℕ) (f : CircleFunctions) (x : PeriodicCircle) :
    fejer_operator n f x = fejer_mean f n x := rfl

private theorem integral_norm_fejer_kernel (n : ℕ) : (∫ t, ‖fejer_kernel n t‖ ∂circleHaar) = 1 := by
  have hnorm (t : PeriodicCircle) : ‖fejer_kernel n t‖ = (fejer_kernel n t).re := by
    obtain ⟨hreality, hnonneg⟩ := fejer_kernel_real_nonneg n t
    have hreal : fejer_kernel n t = ((fejer_kernel n t).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa only [Complex.ofReal_im] using hreality
    calc
      _ = ‖((fejer_kernel n t).re : ℂ)‖ := congrArg norm hreal
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hint : Integrable (fejer_kernel n) circleHaar :=
    (continuous_fejer_kernel n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hnorm]
  have hre : (∫ t, (fejer_kernel n t).re ∂circleHaar) = (∫ t, fejer_kernel n t ∂circleHaar).re :=
    integral_re hint
  rw [hre, fejer_kernel_mass, Complex.one_re]

/-- Nonnegativity and unit mass give contraction in the supremum norm. -/
theorem norm_fejer_operator_le (n : ℕ) (f : CircleFunctions) :
    ‖fejer_operator n f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le_of_nonempty]
  intro x
  rw [fejer_operator_apply, fejer_mean_convolution f (integrable_continuous_map f) n x,
    periodic_convolution]
  have hk : Integrable (fejer_kernel n) circleHaar :=
    (continuous_fejer_kernel n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont : Continuous (fun t => f (x - t) * fejer_kernel n t) :=
    (f.continuous.comp (continuous_const.sub continuous_id)).mul (continuous_fejer_kernel n)
  have hg : Integrable (fun t => f (x - t) * fejer_kernel n t) circleHaar :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ t, ‖f (x - t) * fejer_kernel n t‖ ∂circleHaar := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖f‖ * ‖fejer_kernel n t‖ ∂circleHaar := by
      apply integral_mono hg.norm (hk.norm.const_mul _)
      intro t
      change ‖f (x - t) * fejer_kernel n t‖ ≤ ‖f‖ * ‖fejer_kernel n t‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (x - t)) (norm_nonneg _)
    _ = ‖f‖ := by
      calc
        _ = ‖f‖ * (∫ t, ‖fejer_kernel n t‖ ∂circleHaar) :=
          integral_const_mul (μ := circleHaar) _ (fun t => ‖fejer_kernel n t‖)
        _ = _ := by rw [integral_norm_fejer_kernel, mul_one]

private theorem tendsto_fejer_on_character (k : ℤ) :
    Tendsto (fun n : ℕ => fejer_operator n (fourier k)) atTop (𝓝 (fourier k)) := by
  have hquot :=
    (tendsto_const_div_atTop_nhds_zero_nat (k.natAbs : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hreal : Tendsto (fun n : ℕ => fejer_weight n k) atTop (𝓝 (1 : ℝ)) := by
    simpa only [fejer_weight, Function.comp_apply, Nat.cast_add, Nat.cast_one, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hquot
  have hcomplex : Tendsto (fun n : ℕ => (fejer_weight n k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_apply, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hscaled : Tendsto (fun n : ℕ => (fejer_weight n k : ℂ) • (fourier k : CircleFunctions))
      atTop (𝓝 (fourier k)) := by
    simpa only [one_smul] using hcomplex.smul (tendsto_const_nhds (x := (fourier k : CircleFunctions)))
  refine hscaled.congr' ((eventually_ge_atTop k.natAbs).mono ?_)
  intro n hn
  ext x
  simp only [ContinuousMap.smul_apply, smul_eq_mul, fejer_operator_apply, fejer_mean_mode,
    if_neg (Nat.not_lt_of_ge hn)]

private theorem tendsto_fejer_on_span (f : CircleFunctions)
    (hf : f ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))) :
    Tendsto (fun n : ℕ => fejer_operator n f) atTop (𝓝 f) := by
  refine Submodule.span_induction
    (p := fun g _ => Tendsto (fun n : ℕ => fejer_operator n g) atTop (𝓝 g)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨k, rfl⟩
    exact tendsto_fejer_on_character k
  · have hz : Tendsto (fun _ : ℕ => (0 : CircleFunctions)) atTop (𝓝 0) := tendsto_const_nhds
    simpa only [map_zero] using hz
  · intro g h _ _ hg hh
    simpa only [map_add] using hg.add hh
  · intro c g _ hg
    simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul hg

/-- Fejér operators converge to the identity in the uniform norm on each continuous
function. The finite character span is dense by Stone–Weierstrass. -/
theorem tendsto_fejer_operator (f : CircleFunctions) :
    Tendsto (fun n : ℕ => fejer_operator n f) atTop (𝓝 f) := by
  let modes := Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))
  have hf : f ∈ closure (modes : Set CircleFunctions) := by
    rw [← Submodule.topologicalClosure_coe]
    change f ∈ modes.topologicalClosure
    rw [show modes.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨g, hg, hclose⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  have hg' := tendsto_fejer_on_span g hg
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hg' (ε / 3) (by positivity)
  refine ⟨m, fun n hn => ?_⟩
  have hcontraction : dist (fejer_operator n f) (fejer_operator n g) ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_fejer_operator_le n (f - g)
  calc
    _ ≤ dist (fejer_operator n f) (fejer_operator n g) +
        dist (fejer_operator n g) f := dist_triangle _ _ _
    _ ≤ dist f g + (dist (fejer_operator n g) g + dist g f) :=
      add_le_add hcontraction (dist_triangle _ _ _)
    _ < ε := by linarith [hm n hn, dist_comm g f]

/-- Math Workspace anchor: h-abe95099d41b9217

The real-line supremum of the error tends to zero for every continuous
`2π`-periodic function, with the textbook's `N - 1` indexing. -/
theorem fejer_mean_uniform_real (f : ℝ → ℂ) (hp : Function.Periodic f (2 * Real.pi))
    (hc : Continuous f) :
    Tendsto (fun N : ℕ => sSup (Set.range fun x : ℝ =>
      ‖fejer_mean hp.lift (N - 1) (x : PeriodicCircle) - f x‖)) atTop (𝓝 0) := by
  let F : CircleFunctions := ⟨hp.lift, continuous_quot_lift _ hc⟩
  have h := (tendsto_fejer_operator F).comp (tendsto_sub_atTop_nat 1)
  have hnorm : Tendsto (fun N : ℕ => ‖fejer_operator (N - 1) F - F‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using (h.sub_const F).norm
  have herror (N : ℕ) : ‖fejer_operator (N - 1) F - F‖ = sSup (Set.range fun x : ℝ =>
      ‖fejer_mean hp.lift (N - 1) (x : PeriodicCircle) - f x‖) := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    change sSup (Set.range fun x : PeriodicCircle =>
      ‖(fejer_operator (N - 1) F - F) x‖) = _
    simp only [ContinuousMap.sub_apply, fejer_operator_apply]
    have hF : (F : PeriodicCircle → ℂ) = hp.lift := rfl
    rw [hF]
    congr 1
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      have hsurj : Function.Surjective (fun t : ℝ => (t : PeriodicCircle)) :=
        QuotientAddGroup.mk_surjective
      obtain ⟨t, rfl⟩ := hsurj x
      exact ⟨t, by simp only [hp.lift_coe]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x : PeriodicCircle), by simp only [hp.lift_coe]⟩
  simpa only [herror] using hnorm

end
end MathLibrary.FourierAndHarmonicAnalysis
