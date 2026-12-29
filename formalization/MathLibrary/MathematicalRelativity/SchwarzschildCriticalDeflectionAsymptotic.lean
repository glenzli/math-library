import MathLibrary.MathematicalRelativity.SchwarzschildCriticalDeflectionRemainder
import MathLibrary.MathematicalRelativity.SchwarzschildCriticalDeflectionImpact

/-! # The critical deflection in the physical impact parameter -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter
open scoped Topology

/-- The normalized prefactor relating the impact excess to the unwrapped
critical Schwarzschild azimuth.
Math Workspace anchor: h-61746485e483a778 -/
def schwarzschildStrongDeflectionConstant : ℝ := 216 * (7 - 4 * Real.sqrt 3)

/-- The real positive constant in the final logarithm, with its exact
factorization from the model, finite remainder, and parameter scaling.
Math Workspace anchor: h-61746485e483a778 -/
theorem schwarzschild_strong_deflection_constant_identity :
    0 < schwarzschildStrongDeflectionConstant ∧
      2 * (2 * Real.log (2 / (1 + (Real.sqrt 3)⁻¹))) + Real.log (3 / 8 : ℝ) +
        Real.log 16 - Real.pi = Real.log schwarzschildStrongDeflectionConstant - Real.pi := by
  let S := Real.sqrt (3 : ℝ)
  let v := 2 / (1 + S⁻¹)
  have hS : 0 < S := Real.sqrt_pos.mpr (by norm_num)
  have hS2 : S ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : 0 < v := by dsimp only [v]; positivity
  have hV : v = 3 - S := by
    dsimp only [v]
    apply (div_eq_iff (show 1 + S⁻¹ ≠ 0 by positivity)).2
    field_simp [hS.ne']
    nlinarith only [hS2]
  have hv2 : v ^ 2 = 12 - 6 * S := by rw [hV]; nlinarith only [hS2]
  have hFact : 6 * v ^ 4 = schwarzschildStrongDeflectionConstant := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring,hv2]
    change 6 * (12 - 6 * S) ^ 2 = 216 * (7 - 4 * S)
    nlinarith only [hS2]
  have hC : 0 < schwarzschildStrongDeflectionConstant := hFact ▸ mul_pos (by norm_num) (pow_pos hv 4)
  have hSix : Real.log (3 / 8 : ℝ) + Real.log 16 = Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hPow : Real.log (v ^ 4) = 4 * Real.log v := by rw [Real.log_pow]; norm_num
  refine ⟨hC,?_⟩
  change 2 * (2 * Real.log v) + Real.log (3 / 8 : ℝ) + Real.log 16 - Real.pi = _
  calc
    _ = Real.log 6 + Real.log (v ^ 4) - Real.pi := by rw [hPow]; linarith only [hSix]
    _ = _ := by rw [← Real.log_mul (by norm_num) (pow_ne_zero 4 hv.ne'),hFact]

/-- On the entire physical exterior branch the impact excess bounds the
square of the gap away from below. This makes approach in either parameter
an equivalent condition for the asymptotic limit.
Math Workspace anchor: h-61746485e483a778 -/
theorem schwarzschild_critical_impact_excess_lower {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 2) :
    δ ^ 2 / 8 ≤ schwarzschildCriticalImpactExcess δ := by
  let q := schwarzschildCriticalImpactLoss δ
  let S := Real.sqrt (1 - q)
  have hQ : q = δ ^ 2 * (3 - δ) / 4 := by dsimp only [q,schwarzschildCriticalImpactLoss]; ring
  have hQlow : δ ^ 2 / 4 ≤ q := by
    rw [hQ]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 3 - δ by linarith [hδ.2]) (sq_nonneg δ)]
  have hQ0 : 0 ≤ q := (div_nonneg (sq_nonneg _) (by norm_num)).trans hQlow
  have hP : 1 - q = (1 - δ / 2) ^ 2 * (1 + δ) := by dsimp only [q,schwarzschildCriticalImpactLoss]; ring
  have hPos : 0 < 1 - q := by rw [hP]; exact mul_pos (sq_pos_of_pos (by linarith [hδ.2])) (by linarith [hδ.1])
  have hS : 0 < S := Real.sqrt_pos.mpr hPos
  have hS2 : S ^ 2 = 1 - q := Real.sq_sqrt hPos.le
  have hS1 : S ≤ 1 := (sq_le_sq₀ hS.le (by norm_num)).1 (by rw [hS2]; nlinarith only [hQ0])
  have hD : 0 < S * (1 + S) := by positivity
  have hD2 : S * (1 + S) ≤ 2 := by
    have hSq : S ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hS.le (by norm_num)).2 hS1
    nlinarith only [hS1,hSq]
  have hId := schwarzschild_critical_impact_excess_rational hPos
  change schwarzschildCriticalImpactExcess δ = q / (S * (1 + S)) at hId
  rw [hId]
  calc
    _ ≤ q / 2 := by linarith only [hQlow]
    _ ≤ _ := div_le_div_of_nonneg_left hQ0 hD hD2

/-- The normalized scattering angle has the exact logarithmic asymptotic in
its impact excess, retaining the actual unwrapped azimuth.
Math Workspace anchor: h-61746485e483a778 -/
theorem schwarzschild_critical_deflection_gap_limit :
    Tendsto (fun δ => schwarzschildDeflectionAngle ((2 - δ) / 3) +
      Real.log (schwarzschildCriticalImpactExcess δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log schwarzschildStrongDeflectionConstant - Real.pi)) := by
  have hHalf := schwarzschild_critical_half_azimuth_limit
  have hRatio := schwarzschild_critical_impact_normalized_limit
  have hLog : Tendsto (fun δ => Real.log (schwarzschildCriticalImpactExcess δ / δ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (3 / 8))) :=
    (Real.continuousAt_log (by norm_num : (3 / 8 : ℝ) ≠ 0)).tendsto.comp hRatio
  have hShift : Tendsto (fun _ : ℝ => Real.log 16 - Real.pi) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log 16 - Real.pi)) := tendsto_const_nhds
  have hRe := ((hHalf.const_mul 2).add hLog).add hShift
  have hT : 2 * (2 * Real.log (2 / (1 + (Real.sqrt 3)⁻¹))) + Real.log (3 / 8 : ℝ) +
      (Real.log 16 - Real.pi) = Real.log schwarzschildStrongDeflectionConstant - Real.pi := by
    linarith only [schwarzschild_strong_deflection_constant_identity.2]
  rw [hT] at hRe
  apply hRe.congr'
  have hAt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hAt] with δ hd hn
  have hδ : 0 < δ := hd
  have hE : 0 < schwarzschildCriticalImpactExcess δ :=
    (div_pos (sq_pos_of_pos hδ) (by norm_num)).trans_le (schwarzschild_critical_impact_excess_lower ⟨hδ,hn⟩)
  have hPow : Real.log (δ ^ 2) = 2 * Real.log δ := by rw [Real.log_pow]; norm_num
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    norm_num
  change 2 * (schwarzschildDeflectionAzimuth ((2 - δ) / 3) / 2 - Real.log (4 / δ)) +
      Real.log (schwarzschildCriticalImpactExcess δ / δ ^ 2) + (Real.log 16 - Real.pi) =
    schwarzschildDeflectionAngle ((2 - δ) / 3) + Real.log (schwarzschildCriticalImpactExcess δ)
  rw [Real.log_div (by norm_num) hδ.ne',Real.log_div hE.ne' (pow_ne_zero 2 hδ.ne'),hPow,h16]
  unfold schwarzschildDeflectionAngle
  ring

/-- The exact asymptotic for the physical family of exterior scattering
rays as their conserved impact ratios decrease to one. The mass may vary.
Math Workspace anchor: h-61746485e483a778 -/
theorem schwarzschild_critical_scattering_impact_limit {ι : Type*} {l : Filter ι}
    (mass radius : ι → ℝ) (hExt : ∀ᶠ i in l, 0 < mass i ∧ 3 * mass i < radius i) :
    let ε := fun i => schwarzschildScatteringImpact (mass i) (radius i) / (3 * Real.sqrt 3 * mass i) - 1
    Tendsto ε l (𝓝 0) → Tendsto (fun i => schwarzschildDeflectionAngle (2 * mass i / radius i) + Real.log (ε i))
      l (𝓝 (Real.log schwarzschildStrongDeflectionConstant - Real.pi)) := by
  intro ε hLim
  let δ := fun i => schwarzschildCriticalGap (2 * mass i / radius i)
  have hGood : ∀ᶠ i in l, δ i ∈ Ioo (0 : ℝ) 2 ∧ ε i = schwarzschildCriticalImpactExcess (δ i) := by
    filter_upwards [hExt] with i hi
    have hExact := schwarzschild_critical_impact_ratio hi.1 hi.2
    exact ⟨hExact.1,hExact.2.2.2⟩
  have hSqrt : Tendsto (fun i => Real.sqrt (8 * ε i)) l (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hLim.const_mul 8)
    simpa only [mul_zero,Real.sqrt_zero] using h
  have hBound : ∀ᶠ i in l, 0 ≤ δ i ∧ δ i ≤ Real.sqrt (8 * ε i) := by
    filter_upwards [hGood] with i hi
    have hD := schwarzschild_critical_impact_excess_lower hi.1
    have hE : 0 ≤ ε i := by rw [hi.2]; exact (div_nonneg (sq_nonneg _) (by norm_num)).trans hD
    refine ⟨hi.1.1.le, (sq_le_sq₀ hi.1.1.le (Real.sqrt_nonneg _)).1 ?_⟩
    rw [Real.sq_sqrt (by positivity),hi.2]
    linarith only [hD]
  have hD0 : Tendsto δ l (𝓝 0) := squeeze_zero' (hBound.mono (fun _ hi => hi.1)) (hBound.mono (fun _ hi => hi.2)) hSqrt
  have hDRight : Tendsto δ l (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨hD0,hGood.mono (fun _ hi => hi.1.1)⟩
  apply (schwarzschild_critical_deflection_gap_limit.comp hDRight).congr'
  filter_upwards [hGood] with i hi
  have hH : (2 - δ i) / 3 = 2 * mass i / radius i := by dsimp only [δ,schwarzschildCriticalGap]; ring
  change schwarzschildDeflectionAngle ((2 - δ i) / 3) + Real.log (schwarzschildCriticalImpactExcess (δ i)) = _
  rw [hH,hi.2]

end

end MathLibrary.MathematicalRelativity
