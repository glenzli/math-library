import MathLibrary.MathematicalGeophysicalModels.HalfSpaceReboundPeak
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace MathLibrary.MathematicalGeophysicalModels

open Filter Set
open scoped Topology

/-- Multiplying either the rigidity or the restoring coefficient by a positive factor
changes the slowest wavelength and rebound time by the corresponding fourth-root powers.

Math Workspace anchor: h-ce4ac6738e393c5f
Math Workspace anchor: h-eecf3849c10f1fb1
-/
theorem halfSpace_rebound_peak_scaling (η D K m : ℝ)
    (hη : 0 < η) (hD : 0 < D) (hK : 0 < K) (hm : 0 < m) :
    let peak := fun d q : ℝ => Real.sqrt (Real.sqrt (q / (3 * d)))
    let wavelength := fun d q : ℝ => 2 * Real.pi / peak d q
    let time := fun d q : ℝ => halfSpaceReboundTime η d q (peak d q)
    let root := Real.sqrt (Real.sqrt m)
    wavelength D K = 2 * Real.pi * Real.sqrt (Real.sqrt (3 * D / K)) ∧
      time D K = (3 * η / (2 * K)) * peak D K ∧
      wavelength (D * m) K = root * wavelength D K ∧
      time (D * m) K = time D K / root ∧
      wavelength D (K * m) = wavelength D K / root ∧
      time D (K * m) = time D K / root ^ 3 := by
  let peak := fun d q : ℝ => Real.sqrt (Real.sqrt (q / (3 * d)))
  let wavelength := fun d q : ℝ => 2 * Real.pi / peak d q
  let time := fun d q : ℝ => halfSpaceReboundTime η d q (peak d q)
  let root := Real.sqrt (Real.sqrt m)
  change wavelength D K = 2 * Real.pi * Real.sqrt (Real.sqrt (3 * D / K)) ∧
    time D K = (3 * η / (2 * K)) * peak D K ∧
    wavelength (D * m) K = root * wavelength D K ∧
    time (D * m) K = time D K / root ∧
    wavelength D (K * m) = wavelength D K / root ∧
    time D (K * m) = time D K / root ^ 3
  have root_pos : 0 < root := by dsimp only [root]; positivity
  have root_sq : root ^ 2 = Real.sqrt m := Real.sq_sqrt (Real.sqrt_nonneg _)
  have root_four : root ^ 4 = m := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, root_sq, Real.sq_sqrt hm.le]
  have peak_pos : 0 < peak D K := by dsimp only [peak]; positivity
  have peak_rigidity : peak (D * m) K = peak D K / root := by
    dsimp only [peak, root]
    rw [← mul_assoc, ← div_div, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  have peak_restoring : peak D (K * m) = peak D K * root := by
    dsimp only [peak, root]
    rw [show (K * m) / (3 * D) = (K / (3 * D)) * m by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have peak_time (d q : ℝ) (hd : 0 < d) (hq : 0 < q) :
      time d q = 3 * η * peak d q / (2 * q) :=
    (halfSpace_rebound_unique_slowest η d q hη hd hq).2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [wavelength, peak]
    rw [div_eq_mul_inv, ← Real.sqrt_inv, ← Real.sqrt_inv, inv_div]
  · rw [peak_time D K hD hK]
    ring
  · dsimp only [wavelength]
    rw [peak_rigidity]
    field_simp [peak_pos.ne', root_pos.ne']
  · rw [peak_time (D * m) K (mul_pos hD hm) hK, peak_time D K hD hK, peak_rigidity]
    ring
  · dsimp only [wavelength]
    rw [peak_restoring, div_div]
  · rw [peak_time D (K * m) hD (mul_pos hK hm), peak_time D K hD hK, peak_restoring, ← root_four]
    field_simp [hK.ne', root_pos.ne']

/-- The rebound time for a small positive wavenumber is asymptotic to 2ηk / K.

Math Workspace anchor: h-eecf3849c10f1fb1
-/
theorem halfSpace_rebound_time_asymptotic_at_zero (η D K : ℝ) (hη : 0 < η)
    (hD : 0 < D) (hK : 0 < K) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (halfSpaceReboundTime η D K) (fun k : ℝ => 2 * η * k / K) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hcont : ContinuousAt (fun k : ℝ => K / (D * k ^ 4 + K)) 0 := by
    apply continuousAt_const.div (by fun_prop)
    simpa using hK.ne'
  have hlim : Tendsto (fun k : ℝ => K / (D * k ^ 4 + K)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have ht := hcont.continuousWithinAt (s := Ioi (0 : ℝ))
    change Tendsto (fun k : ℝ => K / (D * k ^ 4 + K)) (𝓝[>] (0 : ℝ)) (𝓝 (K / (D * 0 ^ 4 + K))) at ht
    simpa [hK.ne'] using ht
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hkpos : 0 < k := hk
  have hrestore : 0 < D * k ^ 4 + K := by positivity
  change K / (D * k ^ 4 + K) = halfSpaceReboundTime η D K k / (2 * η * k / K)
  rw [halfSpaceReboundTime, halfSpaceReboundRate, inv_div, abs_of_pos hkpos]
  field_simp [hη.ne', hK.ne', hkpos.ne', hrestore.ne']

/-- Below the slowest wavenumber, a longer wavelength has a strictly shorter rebound time.

Math Workspace anchor: h-ce4ac6738e393c5f
Math Workspace anchor: h-eecf3849c10f1fb1
-/
theorem halfSpace_rebound_time_strictMono_below_peak (η D K : ℝ)
    (hη : 0 < η) (hD : 0 < D) (hK : 0 < K) :
    StrictMonoOn (halfSpaceReboundTime η D K) (Ioc 0 (Real.sqrt (Real.sqrt (K / (3 * D))))) := by
  let peak := Real.sqrt (Real.sqrt (K / (3 * D)))
  have hpeak : D * peak ^ 4 = K / 3 := (halfSpace_rebound_unique_slowest η D K hη hD hK).2.2.2.2
  intro a ha b hb hab
  have ha_pos : 0 < a := ha.1
  have hb_pos : 0 < b := hb.1
  have hab_sq : a ^ 2 < b ^ 2 := (sq_lt_sq₀ ha_pos.le hb_pos.le).mpr hab
  have hab_mul : a * b < b ^ 2 := by
    simpa only [pow_two] using mul_lt_mul_of_pos_right hab hb_pos
  have hsum : a ^ 2 + a * b + b ^ 2 ≤ 3 * b ^ 2 := by linarith only [hab_sq, hab_mul]
  have hsum_pos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
  have hprod : D * (a * b) * (a ^ 2 + a * b + b ^ 2) < K := by
    calc
      _ < D * (b ^ 2 * (3 * b ^ 2)) := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (mul_lt_mul hab_mul hsum hsum_pos (sq_nonneg _)) hD
      _ = 3 * (D * b ^ 4) := by ring
      _ ≤ 3 * (D * peak ^ 4) := by
        gcongr
        exact hb.2
      _ = K := by rw [hpeak]; ring
  have hcross :
      b * (D * a ^ 4 + K) - a * (D * b ^ 4 + K) =
        (b - a) * (K - D * (a * b) * (a ^ 2 + a * b + b ^ 2)) := by ring
  have hpos := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hprod)
  have hlt := sub_pos.mp (hcross.symm ▸ hpos)
  simp only [halfSpaceReboundTime, halfSpaceReboundRate, inv_div, abs_of_pos ha_pos, abs_of_pos hb_pos]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (2 * η) * (a * (D * b ^ 4 + K)) := by ring
    _ < (2 * η) * (b * (D * a ^ 4 + K)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = _ := by ring

end MathLibrary.MathematicalGeophysicalModels
