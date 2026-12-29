import MathLibrary.ComplexAnalysis.Chapter7Annuli
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Laurent series and their circle coefficients -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

/-- One Laurent term, with a signed integer exponent. -/
noncomputable def laurentTerm (a : ℂ) (c : ℤ → ℂ) (z : ℂ) (n : ℤ) : ℂ :=
  c n * (z - a) ^ n

/-- Ordinary convergence requires separate convergence of the nonnegative powers and the
principal part (indices `-1, -2, …`). -/
def LaurentSumsAt (a : ℂ) (c : ℤ → ℂ) (z w : ℂ) : Prop :=
  ∃ u v : ℂ, Tendsto (fun N => ∑ k ∈ Finset.range N, laurentTerm a c z k) atTop (𝓝 u) ∧
    Tendsto (fun N => ∑ k ∈ Finset.range N, laurentTerm a c z (Int.negSucc k)) atTop (𝓝 v) ∧
    u + v = w

/-- The two Laurent series represent `f` at each point of the specified domain. -/
def LaurentRepresents (f : ℂ → ℂ) (a : ℂ) (D : Set ℂ) (c : ℤ → ℂ) : Prop :=
  ∀ z ∈ D, LaurentSumsAt a c z (f z)

theorem LaurentSumsAt.of_hasSum {a z w : ℂ} {c : ℤ → ℂ}
    (h : HasSum (laurentTerm a c z) w) : LaurentSumsAt a c z w := by
  have hp := h.summable.comp_injective Int.ofNat_injective
  have hn := h.summable.comp_injective (fun _ _ h => Int.negSucc.inj h)
  exact ⟨_, _, hp.hasSum.tendsto_sum_nat, hn.hasSum.tendsto_sum_nat,
    (hp.hasSum.of_nat_of_neg_add_one hn.hasSum).unique h⟩

/-- Coefficients are positively oriented circle integrals normalized by `2πi`. -/
noncomputable def laurentCircleCoefficient (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (n : ℤ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, ρ), f ζ * (ζ - a) ^ (-n - 1)

theorem laurentCircleCoefficient_eq_div (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (n : ℤ) :
    laurentCircleCoefficient f a ρ n =
      (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, ρ), f ζ / (ζ - a) ^ (n + 1) := by
  simp only [laurentCircleCoefficient, show -n - 1 = -(n + 1) by omega, zpow_neg, div_eq_mul_inv]

/-- The coefficient integral is independent of the admissible radius. -/
theorem laurentCircleCoefficient_radius_independent {f : ℂ → ℂ} {a : ℂ}
    {r s t : ℝ≥0} {R : ℝ≥0∞} (hf : DifferentiableOn ℂ f (centeredAnnulus a r R))
    (hs₁ : r < s) (hs₂ : (s : ℝ≥0∞) < R) (ht₁ : r < t) (ht₂ : (t : ℝ≥0∞) < R)
    (n : ℤ) :
    laurentCircleCoefficient f a s n = laurentCircleCoefficient f a t n := by
  have hg : DifferentiableOn ℂ (fun ζ => f ζ * (ζ - a) ^ (-n - 1)) (centeredAnnulus a r R) :=
    hf.mul (((differentiable_id.sub_const a).differentiableOn).zpow
      (Or.inl fun ζ hζ => sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ (center_not_mem_centeredAnnulus a r R))))
  have aux (u v : ℝ≥0) (hu : r < u) (huv : u ≤ v) (hv : (v : ℝ≥0∞) < R) :
      laurentCircleCoefficient f a u n = laurentCircleCoefficient f a v n := by
    have hz := circleIntegral_sub_eq_zero_of_closedAnnulus
      (NNReal.coe_pos.mpr ((zero_le r).trans_lt hu)) (NNReal.coe_le_coe.mpr huv)
      (isOpen_centeredAnnulus a r R) (closedSubannulus_subset hu hv) hg
    rw [laurentCircleCoefficient, laurentCircleCoefficient, sub_eq_zero.mp hz]
  rcases le_total s t with h | h
  · exact aux s t hs₁ h ht₂
  · exact (aux t s ht₁ h hs₂).symm

/-- Cauchy's coefficient estimate with the signed Laurent exponent. -/
theorem laurentCircleCoefficient_norm_le {f : ℂ → ℂ} {a : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ ζ ∈ sphere a ρ, ‖f ζ‖ ≤ M) (n : ℤ) :
    ‖laurentCircleCoefficient f a ρ n‖ ≤ M * ρ ^ (-n) := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le
    (f := fun ζ => f ζ * (ζ - a) ^ (-n - 1)) (c := a) (C := M * ρ ^ (-n - 1))
    (fun ζ hζ => by
      rw [norm_mul, norm_zpow, mem_sphere_iff_norm.mp hζ]
      exact mul_le_mul_of_nonneg_right (hM ζ hζ) (zpow_nonneg hρ.le _))
  have he : ρ * ρ ^ (-n - 1) = ρ ^ (-n) := by
    calc
      _ = ρ ^ (1 : ℤ) * ρ ^ (-n - 1) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hρ.ne', show (1 : ℤ) + (-n - 1) = -n by omega]
  rwa [mul_left_comm ρ M, he] at h

/-- The signed-power bound for a Laurent term at a point with nonzero distance from its center. -/
theorem laurentTerm_norm_le_of_circle {f : ℂ → ℂ} {a z : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ ζ ∈ sphere a ρ, ‖f ζ‖ ≤ M) (n : ℤ) :
    ‖laurentTerm a (laurentCircleCoefficient f a ρ) z n‖ ≤ M * (‖z - a‖ / ρ) ^ n := by
  rw [laurentTerm, norm_mul, norm_zpow]
  calc
    _ ≤ (M * ρ ^ (-n)) * ‖z - a‖ ^ n :=
      mul_le_mul_of_nonneg_right (laurentCircleCoefficient_norm_le hρ hM n)
        (zpow_nonneg (norm_nonneg (z - a)) _)
    _ = _ := by rw [div_zpow, div_eq_mul_inv, zpow_neg]; ring

/-- Integration commutes with a countable sum that is dominated on the circle by one
summable numerical majorant. -/
theorem normalizedCircleIntegral_hasSum_of_bound {ι : Type*} [Countable ι]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {a : ℂ} {ρ : ℝ} {b : ι → ℝ}
    (hρ : 0 ≤ ρ) (hF : ∀ n, ContinuousOn (F n) (sphere a ρ)) (hb : Summable b)
    (hbound : ∀ n ζ, ζ ∈ sphere a ρ → ‖F n ζ‖ ≤ b n)
    (hsum : ∀ ζ ∈ sphere a ρ, HasSum (fun n => F n ζ) (f ζ)) :
    HasSum (fun n => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, ρ), F n ζ)
      ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, ρ), f ζ) := by
  open MeasureTheory in
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * π)
    (F := fun n θ => deriv (circleMap a ρ) θ • F n (circleMap a ρ θ))
    (f := fun θ => deriv (circleMap a ρ) θ • f (circleMap a ρ θ))
    (fun n _ => ρ * b n)
    (fun n => (circleIntegrable_iff ρ).mp ((hF n).circleIntegrable hρ) |>.aestronglyMeasurable_restrict_uIoc)
    (fun n => Eventually.of_forall fun θ _ => by
      simp only [norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_left (hbound n _ (circleMap_mem_sphere a hρ θ)) hρ)
    (Eventually.of_forall fun _ _ => hb.mul_left ρ)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ => (hsum _ (circleMap_mem_sphere a hρ θ)).const_smul _)
  exact h.const_smul _

private theorem laurentOuter_hasSum {f : ℂ → ℂ} {a z : ℂ} {β : ℝ}
    (hf : CircleIntegrable f a β) (hz : ‖z - a‖ < β) :
    HasSum (fun k : ℕ => laurentTerm a (laurentCircleCoefficient f a β) z k)
      ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, β), (ζ - z)⁻¹ • f ζ) := by
  have hs := (hasSum_two_pi_I_cauchyPowerSeries_integral hf hz).const_smul
    ((2 * π * I : ℂ)⁻¹)
  rw [add_sub_cancel] at hs
  convert hs using 1
  funext k
  simp only [laurentTerm, laurentCircleCoefficient, smul_eq_mul, zpow_natCast]
  rw [mul_assoc, mul_comm (∮ ζ in C(a, β), f ζ * (ζ - a) ^ (-(k : ℤ) - 1)), ← circleIntegral.integral_const_mul]
  congr 1
  apply circleIntegral.integral_congr ((norm_nonneg _).trans hz.le)
  intro ζ _
  change (z - a) ^ k * (f ζ * (ζ - a) ^ (-(k : ℤ) - 1)) =
    ((z - a) / (ζ - a)) ^ k * ((ζ - a)⁻¹ * f ζ)
  rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, div_pow, pow_succ, mul_inv, div_eq_mul_inv]
  ring

private theorem laurentInner_hasSum {f : ℂ → ℂ} {a z : ℂ} {α M : ℝ}
    (hα : 0 < α) (hz : α < ‖z - a‖) (hf : ContinuousOn f (sphere a α))
    (hM : ∀ ζ ∈ sphere a α, ‖f ζ‖ ≤ M) :
    HasSum (fun k : ℕ => laurentTerm a (laurentCircleCoefficient f a α) z (Int.negSucc k))
      (-((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, α), (ζ - z)⁻¹ • f ζ)) := by
  let u := z - a
  have hu : 0 < ‖u‖ := hα.trans hz
  have hune : u ≠ 0 := norm_pos_iff.mp hu
  let T : ℕ → ℂ → ℂ := fun k ζ => ((ζ - a) / u) ^ k * u⁻¹ * f ζ
  let B : ℕ → ℝ := fun k => (α / ‖u‖) ^ k * ‖u‖⁻¹ * M
  have hcont (k : ℕ) : ContinuousOn (T k) (sphere a α) :=
    ((((continuous_id.sub continuous_const).div_const u).pow k).mul continuous_const).continuousOn.mul hf
  have hb : Summable B :=
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hu).2 hz)).mul_right _).mul_right _
  have hbound (k : ℕ) (ζ : ℂ) (hζ : ζ ∈ sphere a α) : ‖T k ζ‖ ≤ B k := by
    rw [show T k ζ = ((ζ - a) / u) ^ k * u⁻¹ * f ζ from rfl, norm_mul, norm_mul, norm_pow,
      norm_div, norm_inv, mem_sphere_iff_norm.mp hζ]
    exact mul_le_mul_of_nonneg_left (hM ζ hζ) (by positivity)
  have hsum (ζ : ℂ) (hζ : ζ ∈ sphere a α) :
      HasSum (fun k => T k ζ) (-((ζ - z)⁻¹ • f ζ)) := by
    have hq : ‖(ζ - a) / u‖ < 1 := by
      rw [norm_div, mem_sphere_iff_norm.mp hζ]
      exact (div_lt_one hu).2 hz
    convert ((hasSum_geometric_of_norm_lt_one hq).mul_right u⁻¹).mul_right (f ζ) using 1
    have he : (1 - (ζ - a) / u) * u = z - ζ := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hune]
      dsimp [u]
      ring
    rw [← mul_inv, he, show z - ζ = -(ζ - z) by ring, inv_neg, neg_mul, smul_eq_mul]
  have h := normalizedCircleIntegral_hasSum_of_bound hα.le hcont hb hbound hsum
  have hneg : (∮ ζ in C(a, α), -((ζ - z)⁻¹ • f ζ)) =
      -(∮ ζ in C(a, α), (ζ - z)⁻¹ • f ζ) := by
    simp [circleIntegral, intervalIntegral.integral_neg]
  rw [hneg, smul_neg] at h
  convert h using 1
  funext k
  simp only [laurentTerm, laurentCircleCoefficient, smul_eq_mul]
  rw [mul_right_comm, mul_assoc, ← circleIntegral.integral_const_mul]
  congr 1
  apply circleIntegral.integral_congr hα.le
  intro ζ _
  change (z - a) ^ (Int.negSucc k) * (f ζ * (ζ - a) ^ (-Int.negSucc k - 1)) =
    ((ζ - a) / (z - a)) ^ k * (z - a)⁻¹ * f ζ
  rw [show -Int.negSucc k - 1 = (k : ℤ) by omega, show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_neg, zpow_natCast, div_pow, pow_succ, mul_inv, div_eq_mul_inv]
  ring

/-- Every point in the annulus has an admissible inner circle and outer circle. -/
theorem exists_laurent_inner_outer_radii {a z : ℂ} {r : ℝ≥0} {R : ℝ≥0∞}
    (hz : z ∈ centeredAnnulus a r R) :
    ∃ α β : ℝ≥0, r < α ∧ (α : ℝ) < ‖z - a‖ ∧ ‖z - a‖ < β ∧ (β : ℝ≥0∞) < R := by
  rcases mem_centeredAnnulus.mp hz with ⟨h₁, h₂⟩
  obtain ⟨α, hα, hα'⟩ := exists_between (NNReal.coe_lt_coe.mp h₁ : r < ‖z - a‖₊)
  obtain ⟨β, hβ, hβ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h₂
  exact ⟨α, β, hα, NNReal.coe_lt_coe.mpr hα', NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hβ), hβ'⟩

/-- Circle coefficients at any admissible radius give the entire Laurent expansion. -/
theorem laurentCircleCoefficient_hasSum {f : ℂ → ℂ} {a : ℂ} {r ρ : ℝ≥0} {R : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (centeredAnnulus a r R)) (hρ₁ : r < ρ) (hρ₂ : (ρ : ℝ≥0∞) < R)
    {z : ℂ} (hz : z ∈ centeredAnnulus a r R) :
    HasSum (laurentTerm a (laurentCircleCoefficient f a ρ) z) (f z) := by
  obtain ⟨α, β, hα, hαz, hzβ, hβ⟩ := exists_laurent_inner_outer_radii hz
  have hαβ : α < β := NNReal.coe_lt_coe.mp (hαz.trans hzβ)
  have hα₂ : (α : ℝ≥0∞) < R := (ENNReal.coe_lt_coe.mpr hαβ).trans hβ
  have hcα := hf.continuousOn.mono (sphere_subset_centeredAnnulus hα hα₂)
  have hcβ := hf.continuousOn.mono (sphere_subset_centeredAnnulus (hα.trans hαβ) hβ)
  have hα₀ : (0 : ℝ) < α := NNReal.coe_pos.mpr ((zero_le r).trans_lt hα)
  have hβ₀ : (0 : ℝ) < β := hα₀.trans (hαz.trans hzβ)
  obtain ⟨w, _, hw⟩ := (isCompact_sphere a α).exists_isMaxOn
    ⟨circleMap a α 0, circleMap_mem_sphere a hα₀.le 0⟩ hcα.norm
  have hp := laurentOuter_hasSum (hcβ.circleIntegrable hβ₀.le) hzβ
  have hn := laurentInner_hasSum hα₀ hαz hcα fun ζ hζ => hw hζ
  have hp' : laurentCircleCoefficient f a β = laurentCircleCoefficient f a ρ :=
    funext (laurentCircleCoefficient_radius_independent hf (hα.trans hαβ) hβ hρ₁ hρ₂)
  have hn' : laurentCircleCoefficient f a α = laurentCircleCoefficient f a ρ :=
    funext (laurentCircleCoefficient_radius_independent hf hα hα₂ hρ₁ hρ₂)
  rw [hp'] at hp
  rw [hn'] at hn
  rw [annulus_cauchy_representation hf hz hα hβ hαz hzβ, smul_sub, sub_eq_add_neg]
  exact hp.of_nat_of_neg_add_one hn

end MathLibrary.ComplexAnalysis
