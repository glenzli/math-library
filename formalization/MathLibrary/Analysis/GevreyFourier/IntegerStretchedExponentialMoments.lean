import MathLibrary.Analysis.GevreyFourier.StretchedExponentialMoments
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace MathLibrary.Analysis

open Filter MeasureTheory Set

/-- A positive stretched exponential is summable on the integers. -/
theorem summable_int_stretched_exp {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    Summable (fun k : ℤ => Real.exp (-b * |(k : ℝ)| ^ p)) := by
  let weight : ℝ → ℝ := fun x => Real.exp (-b * |x| ^ p)
  have hWeight : Integrable weight := by
    simpa only [weight, pow_zero, one_mul] using
      (stretched_exp_moment_integrable_and_integral_eq hb hp 0).1
  have hAnti : AntitoneOn weight (Ici 0) := by
    intro x hx y hy hxy
    have hPower := Real.rpow_le_rpow (mem_Ici.mp hx) hxy hp.le
    exact Real.exp_le_exp.mpr (by
      simpa only [abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)] using
        mul_le_mul_of_nonpos_left
          (show x ^ p ≤ y ^ p from hPower) (neg_nonpos.mpr hb.le))
  have hShift : Summable (fun n : ℕ => weight ((n + 1 : ℕ) : ℝ)) := by
    apply summable_of_sum_range_le (c := ∫ x : ℝ, weight x)
      (fun n => (Real.exp_pos _).le)
    intro N
    calc
      _ ≤ ∫ x in (0 : ℝ)..(N : ℝ), weight x := by
        have hOn : AntitoneOn weight (Icc (0 : ℝ) (0 + (N : ℝ))) :=
          hAnti.mono Icc_subset_Ici_self
        simpa only [zero_add] using hOn.sum_le_integral (a := N)
      _ ≤ _ := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact setIntegral_le_integral hWeight (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hNat : Summable (fun n : ℕ => weight (n : ℝ)) := (summable_nat_add_iff 1).mp hShift
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa only [weight, Int.cast_natCast] using hNat,
    by simpa only [weight, Int.cast_neg, Int.cast_natCast, abs_neg] using hNat⟩

/-- Every discrete moment is summable and obeys one Gevrey factorial bound.
The prefactor is the positive sum of the half-decay weights. -/
theorem int_stretched_exp_moment_bound {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (0 < ∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))) ∧
    ∀ n : ℕ, Summable (fun k : ℤ => |(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) ∧
      (∑' k : ℤ, |(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) ≤
        (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))) *
          ((s / (c / 2)) ^ s) ^ n * (n.factorial : ℝ) ^ s := by
  let b := c / 2
  let p := 1 / s
  let weight : ℤ → ℝ := fun k => Real.exp (-b * |(k : ℝ)| ^ p)
  have hb : 0 < b := div_pos hc two_pos
  have hWeight : Summable weight := summable_int_stretched_exp hb (one_div_pos.mpr hs)
  have hWeightSum : 0 < ∑' k : ℤ, weight k :=
    (Real.exp_pos _).trans_le (hWeight.le_tsum 0 (fun k _ => (Real.exp_pos _).le))
  refine ⟨hWeightSum, ?_⟩
  intro n
  let M := ((s / b) ^ s) ^ n * (n.factorial : ℝ) ^ s
  have hBound (k : ℤ) :
      |(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ p) ≤ M * weight k := by
    have hSplit : Real.exp (-c * |(k : ℝ)| ^ p) = weight k * weight k := by
      dsimp [weight]
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    rw [hSplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (stretched_exp_power_le_factorial hb hs (abs_nonneg _) n)
      (Real.exp_pos _).le
  have hMajorant := hWeight.mul_left M
  have hMoment : Summable (fun k : ℤ => |(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ p)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hBound hMajorant
  refine ⟨hMoment, ?_⟩
  calc
    _ ≤ ∑' k : ℤ, M * weight k := Summable.tsum_mono hMoment hMajorant hBound
    _ = _ := by
      rw [tsum_mul_left]
      change M * (∑' k : ℤ, weight k) =
        (∑' k : ℤ, weight k) * ((s / b) ^ s) ^ n * (n.factorial : ℝ) ^ s
      dsimp [M]
      ring

/-- The full two-sided tail starts at `N + 1`; after factoring out the corresponding
half-decay weight, the remaining constant is an actual summable moment. -/
theorem int_stretched_exp_moment_tail_le {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (n N : ℕ) :
    (∑' k : {k : ℤ // N < k.natAbs},
      |(k.1 : ℝ)| ^ n * Real.exp (-c * |(k.1 : ℝ)| ^ (1 / s))) ≤
      Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s)) *
        ∑' k : ℤ, |(k : ℝ)| ^ n * Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s)) := by
  let tail : Set ℤ := {k | N < k.natAbs}
  let b := c / 2
  let p := 1 / s
  let m : ℤ → ℝ := fun k => |(k : ℝ)| ^ n * Real.exp (-b * |(k : ℝ)| ^ p)
  let factor := Real.exp (-b * ((N : ℝ) + 1) ^ p)
  have hb : 0 < b := div_pos hc two_pos
  have hM : Summable m := ((int_stretched_exp_moment_bound hb hs).2 n).1
  have hAll := ((int_stretched_exp_moment_bound hc hs).2 n).1
  have hTail := hAll.subtype tail
  have hRight := (hM.subtype tail).mul_left factor
  have hBound (k : tail) :
      |(k.1 : ℝ)| ^ n * Real.exp (-c * |(k.1 : ℝ)| ^ p) ≤ factor * m k := by
    have hInt : N + 1 ≤ k.1.natAbs := Nat.succ_le_of_lt k.2
    have hReal : (N : ℝ) + 1 ≤ |(k.1 : ℝ)| := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] using
        (Nat.cast_le.mpr hInt : ((N + 1 : ℕ) : ℝ) ≤ (k.1.natAbs : ℝ))
    have hPower := Real.rpow_le_rpow (by positivity : 0 ≤ (N : ℝ) + 1) hReal
      (one_div_nonneg.mpr hs.le)
    have hFactor : Real.exp (-b * |(k.1 : ℝ)| ^ p) ≤ factor :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hPower (neg_nonpos.mpr hb.le))
    have hSplit : Real.exp (-c * |(k.1 : ℝ)| ^ p) =
        Real.exp (-b * |(k.1 : ℝ)| ^ p) * Real.exp (-b * |(k.1 : ℝ)| ^ p) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    calc
      _ = Real.exp (-b * |(k.1 : ℝ)| ^ p) * m k := by
        rw [hSplit]
        dsimp [m]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (by positivity)
  calc
    _ ≤ ∑' k : tail, factor * m k := hTail.tsum_mono hRight hBound
    _ = factor * ∑' k : tail, m k := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj hM (fun _ => by positivity) Subtype.coe_injective)
      (Real.exp_pos _).le

end MathLibrary.Analysis
