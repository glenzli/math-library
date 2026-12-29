import MathLibrary.InformationTheory.GaussianHeatFlow.ScalarMixture.MixtureDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Uniform integrable envelopes for real Gaussian mixtures
-/

open scoped BigOperators NNReal ENNReal MeasureTheory
open Classical MeasureTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def gaussianEnvelope (k : ℕ) (c x : ℝ) : ℝ :=
  (1 + |x|)^k * Real.exp (-c * x^2)

theorem gaussianEnvelope_nonneg (k : ℕ) (c x : ℝ) : 0 ≤ gaussianEnvelope k c x := by
  unfold gaussianEnvelope
  positivity

theorem gaussianEnvelope_integrable (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (gaussianEnvelope k c) := by
  have hk : (-1 : ℝ) < (k : ℝ) := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg _)
  have h0 := integrable_exp_neg_mul_sq hc
  have h1 : Integrable (fun x : ℝ => |x|^k * Real.exp (-c * x^2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hc hk
    simp only [Real.rpow_natCast] at h
    refine h.norm.congr (.of_forall fun x => ?_)
    change ‖x^k * Real.exp (-c*x^2)‖ = |x|^k * Real.exp (-c*x^2)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  refine ((h0.add h1).const_mul ((2 : ℝ)^k)).mono'
    ((by unfold gaussianEnvelope; fun_prop : Measurable (gaussianEnvelope k c)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianEnvelope_nonneg k c x), gaussianEnvelope]
  by_cases hx : |x| ≤ 1
  · have hp := pow_le_pow_left₀ (show 0 ≤ 1 + |x| by positivity)
      (show 1 + |x| ≤ (2 : ℝ) by linarith) k
    calc
      _ ≤ (2 : ℝ)^k * Real.exp (-c*x^2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
      _ ≤ _ := by
        change _ ≤ (2 : ℝ)^k * (Real.exp (-c*x^2) + |x|^k * Real.exp (-c*x^2))
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hp := pow_le_pow_left₀ (show 0 ≤ 1 + |x| by positivity)
      (show 1 + |x| ≤ (2 : ℝ) * |x| by linarith [not_le.mp hx]) k
    calc
      _ ≤ ((2 : ℝ) * |x|)^k * Real.exp (-c*x^2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
      _ = (2 : ℝ)^k * (|x|^k * Real.exp (-c*x^2)) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        change _ ≤ (2 : ℝ)^k * (Real.exp (-c*x^2) + |x|^k * Real.exp (-c*x^2))
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_nonneg _)) (by positivity)

private def lowerPrefactor (a b M : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * b))⁻¹ * Real.exp (-M^2/a)

private def upperPrefactor (a b M : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (M^2/(2*b))

private theorem normalDensity_uniform_tail (m v a b M x : ℝ)
    (ha : 0 < a) (hav : a ≤ v) (hvb : v ≤ b) (hm : |m| ≤ M) :
    lowerPrefactor a b M * Real.exp (-(1/a)*x^2) ≤ normalDensity m v x ∧
    normalDensity m v x ≤ upperPrefactor a b M * Real.exp (-(1/(4*b))*x^2) := by
  have hv := ha.trans_le hav
  have hb := hv.trans_le hvb
  have hm2 : m^2 ≤ M^2 := by
    rw [← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hS : 0 < 2 * Real.pi := by positivity
  have hC₁ : (Real.sqrt (2*Real.pi*b))⁻¹ ≤ (Real.sqrt (2*Real.pi*v))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hS hv)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvb hS.le))
  have hC₂ : (Real.sqrt (2*Real.pi*v))⁻¹ ≤ (Real.sqrt (2*Real.pi*a))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hS ha)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hav hS.le))
  have eLow : -(M^2)/a + -(1/a)*x^2 ≤ -(x-m)^2/(2*v) := by
    have h₀ : (x-m)^2 ≤ 2*(x^2+M^2) := by nlinarith [sq_nonneg (x+m)]
    calc
      _ = -(2*(x^2+M^2))/(2*a) := by field_simp [ha.ne']; ring
      _ ≤ -(x-m)^2/(2*a) :=
        div_le_div_of_nonneg_right (neg_le_neg h₀) (by positivity)
      _ ≤ _ := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hav (by norm_num))
  have eHigh : -(x-m)^2/(2*v) ≤ M^2/(2*b) + -(1/(4*b))*x^2 := by
    have h₀ : x^2/2-M^2 ≤ (x-m)^2 := by nlinarith [sq_nonneg (x-2*m)]
    calc
      _ ≤ -(x-m)^2/(2*b) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hvb (by norm_num))
      _ ≤ -(x^2/2-M^2)/(2*b) :=
        div_le_div_of_nonneg_right (neg_le_neg h₀) (by positivity)
      _ = _ := by field_simp [hb.ne']; ring
  unfold lowerPrefactor upperPrefactor normalDensity
  constructor
  · rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul hC₁ (Real.exp_le_exp.mpr eLow) (Real.exp_nonneg _) (by positivity)
  · rw [show (Real.sqrt (2*Real.pi*a))⁻¹ * Real.exp (M^2/(2*b)) * Real.exp (-(1/(4*b))*x^2) =
      (Real.sqrt (2*Real.pi*a))⁻¹ * Real.exp (M^2/(2*b) + -(1/(4*b))*x^2) by
        rw [Real.exp_add, mul_assoc]]
    exact mul_le_mul hC₂ (Real.exp_le_exp.mpr eHigh) (Real.exp_nonneg _) (by positivity)

namespace RealGaussianMixture

variable {ι : Type*} [Fintype ι] (P : RealGaussianMixture ι)

private theorem abs_sum_component_mul_le {t : ℝ} (ht : P.ValidAt t) (x B : ℝ) (g : ι → ℝ)
    (h : ∀ i, |g i| ≤ B) : |∑ i, P.component t i x * g i| ≤ P.density t x * B := by
  calc
    _ ≤ ∑ i, |P.component t i x * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, P.component t i x * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_pos (P.component_pos ht i x)]
      exact mul_le_mul_of_nonneg_left (h i) (P.component_pos ht i x).le
    _ = _ := by rw [← Finset.sum_mul, density]

/-- Math Workspace anchor: #h-447f3feb73d8c2d2

Uniform scalar envelopes on a compact time interval with positive variances.
The derivatives of order one and two have integrable polynomial factors. -/
theorem compact_time_bounds (lower upper : ℝ) (hL : P.ValidAt lower) (hLU : lower ≤ upper) :
    ∃ low a C c : ℝ, 0 < low ∧ 0 < a ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ t ∈ Icc lower upper, ∀ x,
        low * Real.exp (-a*x^2) ≤ P.density t x ∧
        P.density t x ≤ C * gaussianEnvelope 0 c x ∧
        |Real.log (P.density t x)| ≤ C * (1+|x|)^2 ∧
        |scalarScore (P.density t) x| ≤ C * (1+|x|) ∧
        |P.derivative t x| ≤ C * gaussianEnvelope 1 c x ∧
        |P.secondDerivative t x| ≤ C * gaussianEnvelope 2 c x := by
  have hNonempty : Nonempty ι := by
    by_contra! hh
    letI := hh
    simpa using P.weight_sum
  letI := hNonempty
  let a := Finset.univ.inf' Finset.univ_nonempty (fun i => P.variance i + lower)
  let b := Finset.univ.sup' Finset.univ_nonempty (fun i => P.variance i + upper)
  let M := 1 + ∑ i, |P.mean i|
  have ha : 0 < a := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => P.variance i + lower)
    rw [show a = P.variance i + lower from hi]
    exact hL i
  have hVar (i : ι) : a ≤ P.variance i + lower ∧ P.variance i + upper ≤ b :=
    ⟨Finset.inf'_le (fun j => P.variance j + lower) (Finset.mem_univ i),
      Finset.le_sup' (fun j => P.variance j + upper) (Finset.mem_univ i)⟩
  obtain ⟨i₀⟩ := hNonempty
  have hb : 0 < b :=
    (hL i₀).trans_le ((add_le_add le_rfl hLU).trans (hVar i₀).2)
  have hM (i : ι) : |P.mean i| ≤ M :=
    (Finset.single_le_sum (f := fun j => |P.mean j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hM0 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let c := 1/(4*b)
  let low := (P.weight i₀ : ℝ) * lowerPrefactor a b M
  let high := upperPrefactor a b M
  let S := M/a
  let D := S^2 + 1/a
  let K := |Real.log low| + |Real.log high| + 1/a
  let C := 1 + high + K + S + high*S + high*D
  have hc : 0 < c := by dsimp [c]; positivity
  have hlow : 0 < low := by
    exact mul_pos (NNReal.coe_pos.mpr (P.weight_pos i₀)) (by unfold lowerPrefactor; positivity)
  have hhigh : 0 < high := by unfold high upperPrefactor; positivity
  have hS : 0 ≤ S := div_nonneg (zero_le_one.trans hM0) ha.le
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (by positivity)
  have hK : 0 ≤ K := by unfold K; positivity
  have hSD : 0 ≤ high*D := mul_nonneg hhigh.le hD
  have hSS : 0 ≤ high*S := mul_nonneg hhigh.le hS
  have hC : 1 ≤ C := by unfold C; linarith only [hhigh.le,hK,hS,hSD,hSS]
  refine ⟨low,1/a,C,c,hlow,by positivity,hC,hc,?_⟩
  intro t ht x
  let r := 1+|x|
  have hr : 1 ≤ r := le_add_of_nonneg_right (abs_nonneg x)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr2 : 1 ≤ r^2 := one_le_pow₀ hr
  have hx2 : x^2 ≤ r^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (by norm_num)) _
  have hV₁ (i : ι) : a ≤ P.variance i + t := (hVar i).1.trans (add_le_add le_rfl ht.1)
  have hV₂ (i : ι) : P.variance i + t ≤ b := (add_le_add le_rfl ht.2).trans (hVar i).2
  have hvalid : P.ValidAt t := fun i => ha.trans_le (hV₁ i)
  have hDensity := P.density_pos hvalid x
  have hbds (i : ι) := normalDensity_uniform_tail (P.mean i) (P.variance i+t) a b M x
    ha (hV₁ i) (hV₂ i) (hM i)
  have hLx : low * Real.exp (-(1/a)*x^2) ≤ P.density t x := by
    calc
      _ ≤ P.component t i₀ x := by
        unfold low component
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbds i₀).1 (NNReal.coe_nonneg _)
      _ ≤ _ := Finset.single_le_sum (fun i _ => (P.component_pos hvalid i x).le) (Finset.mem_univ i₀)
  have hsumW : ∑ i, (P.weight i : ℝ) = 1 := by exact_mod_cast P.weight_sum
  have hUx : P.density t x ≤ high * Real.exp (-c*x^2) := by
    calc
      _ ≤ ∑ i, (P.weight i : ℝ) * (high * Real.exp (-c*x^2)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbds i).2 (NNReal.coe_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsumW, one_mul]
  have hLogs : Real.log low - (1/a)*x^2 ≤ Real.log (P.density t x) ∧
      Real.log (P.density t x) ≤ Real.log high - c*x^2 := by
    have h₁ := Real.log_le_log (mul_pos hlow (Real.exp_pos _)) hLx
    have h₂ := Real.log_le_log hDensity hUx
    rw [Real.log_mul hlow.ne' (Real.exp_ne_zero _), Real.log_exp] at h₁
    rw [Real.log_mul hhigh.ne' (Real.exp_ne_zero _), Real.log_exp] at h₂
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have hLogK : |Real.log (P.density t x)| ≤ K * r^2 := by
    have hneg : -Real.log (P.density t x) ≤ -Real.log low + (1/a)*x^2 := by linarith only [hLogs.1]
    have hCAbs : |Real.log low| + |Real.log high| ≤ (|Real.log low| + |Real.log high|)*r^2 :=
      le_mul_of_one_le_right (by positivity) hr2
    have hInv := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 1/a by positivity)
    have hcx : 0 ≤ c*x^2 := by positivity
    rw [abs_le]
    unfold K
    constructor
    · linarith only [hneg,hCAbs,hInv,neg_le_abs (Real.log low),abs_nonneg (Real.log high)]
    · linarith only [hLogs.2,hCAbs,hcx,le_abs_self (Real.log high),abs_nonneg (Real.log low),
        show 0 ≤ (1/a)*r^2 by positivity]
  have hScore (i : ι) : |P.componentScore t i x| ≤ S*r := by
    have hM1 : 1 ≤ M := hM0
    have hmX : |x-P.mean i| ≤ M*r := by
      calc
        _ ≤ |x|+|P.mean i| := abs_sub _ _
        _ ≤ |x|+M := add_le_add le_rfl (hM i)
        _ ≤ M*r := by
          have hh := mul_le_mul_of_nonneg_right hM1 (abs_nonneg x)
          dsimp [r]
          nlinarith only [hh]
    unfold componentScore
    rw [abs_div, abs_neg, abs_of_pos (hvalid i)]
    calc
      _ ≤ (M*r)/(P.variance i+t) := div_le_div_of_nonneg_right hmX (hvalid i).le
      _ ≤ (M*r)/a := div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hM0) hr0) ha (hV₁ i)
      _ = _ := by unfold S; ring
  have hDiff := P.abs_sum_component_mul_le hvalid x (S*r) (fun i => P.componentScore t i x) hScore
  change |P.derivative t x| ≤ P.density t x * (S*r) at hDiff
  have hScoreMix : |scalarScore (P.density t) x| ≤ S*r := by
    rw [P.score_eq_derivative_div_density hvalid, abs_div, abs_of_pos hDensity]
    exact (div_le_iff₀ hDensity).2 (by simpa only [mul_comm] using hDiff)
  have hSec (i : ι) : |(P.componentScore t i x)^2 - 1/(P.variance i+t)| ≤ D*r^2 := by
    have hi : 1/(P.variance i+t) ≤ 1/a := one_div_le_one_div_of_le ha (hV₁ i)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hScore i) 2
    rw [sq_abs, mul_pow] at hsq
    have hrInv := le_mul_of_one_le_right (show 0 ≤ 1/a by positivity) hr2
    calc
      _ ≤ |(P.componentScore t i x)^2| + |1/(P.variance i+t)| := abs_sub _ _
      _ = (P.componentScore t i x)^2 + 1/(P.variance i+t) := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (div_nonneg zero_le_one (hvalid i).le)]
      _ ≤ S^2*r^2 + (1/a)*r^2 := add_le_add hsq (hi.trans hrInv)
      _ = _ := by unfold D; ring
  have hSecond := P.abs_sum_component_mul_le hvalid x (D*r^2)
    (fun i => (P.componentScore t i x)^2 - 1/(P.variance i+t)) hSec
  change |P.secondDerivative t x| ≤ P.density t x * (D*r^2) at hSecond
  have high_le : high ≤ C := by unfold C; linarith only [hK,hS,hSD,hSS]
  have K_le : K ≤ C := by unfold C; linarith only [hhigh.le,hS,hSD,hSS]
  have S_le : S ≤ C := by unfold C; linarith only [hhigh.le,hK,hSD,hSS]
  have hs_le : high*S ≤ C := by unfold C; linarith only [hhigh.le,hK,hS,hSD]
  have hd_le : high*D ≤ C := by unfold C; linarith only [hhigh.le,hK,hS,hSS]
  refine ⟨hLx, ?_, hLogK.trans (mul_le_mul_of_nonneg_right K_le (sq_nonneg _)),
    hScoreMix.trans (mul_le_mul_of_nonneg_right S_le hr0), ?_, ?_⟩
  · unfold gaussianEnvelope
    rw [pow_zero, one_mul]
    exact hUx.trans (mul_le_mul_of_nonneg_right high_le (Real.exp_nonneg _))
  · calc
      _ ≤ P.density t x * (S*r) := hDiff
      _ ≤ (high*Real.exp (-c*x^2)) * (S*r) :=
        mul_le_mul_of_nonneg_right hUx (mul_nonneg hS hr0)
      _ = (high*S) * gaussianEnvelope 1 c x := by unfold gaussianEnvelope r; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs_le (gaussianEnvelope_nonneg _ _ _)
  · calc
      _ ≤ P.density t x * (D*r^2) := hSecond
      _ ≤ (high*Real.exp (-c*x^2)) * (D*r^2) :=
        mul_le_mul_of_nonneg_right hUx (mul_nonneg hD (sq_nonneg _))
      _ = (high*D) * gaussianEnvelope 2 c x := by unfold gaussianEnvelope r; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd_le (gaussianEnvelope_nonneg _ _ _)

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
