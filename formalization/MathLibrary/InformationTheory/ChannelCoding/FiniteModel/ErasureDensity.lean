import MathLibrary.InformationTheory.ChannelCoding.FiniteModel.InformationDensity
import MathLibrary.InformationTheory.FiniteErasureChannel

/-!
# Information density of the binary erasure channel under a biased prior
-/

open scoped BigOperators ENNReal NNReal
open Classical

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding

noncomputable section

variable {α : Type*} [Fintype α]

theorem erasure_bitDensity_none (p : PMF α) (e : ℝ≥0) (he : e ≤ 1) (he₀ : 0 < e) (x : α) :
    bitDensity p (erasureChannel e he) x none = 0 := by
  have hre : (0 : ℝ) < e := NNReal.coe_pos.mpr he₀
  rw [bitDensity, likelihoodRatio, erasureChannel_none_mass, ← channelJoint_snd p,
    erasureChannel_output_none, ENNReal.coe_toReal, div_self hre.ne', logLikelihood_one]

theorem erasure_bitDensity_visible (p : PMF α) (e : ℝ≥0) (he : e ≤ 1) (he₁ : e < 1)
    (x : α) (hx : p x ≠ 0) :
    bitDensity p (erasureChannel e he) x (some x) = (Real.logb 2 ((p x).toReal)⁻¹ : WithBot ℝ) := by
  have hv : (0 : ℝ) < ((1 - e : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (tsub_pos_of_lt he₁)
  have hp := ENNReal.toReal_pos hx (p.apply_ne_top x)
  rw [bitDensity, likelihoodRatio, erasureChannel_some_mass, if_pos rfl, ← channelJoint_snd p,
    erasureChannel_output_some, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hdiv : ((1 - e : ℝ≥0) : ℝ) / ((p x).toReal * ((1 - e : ℝ≥0) : ℝ)) = ((p x).toReal)⁻¹ := by
    field_simp
  rw [hdiv, logLikelihood_pos _ (inv_pos.mpr hp)]

/-- Push the actual joint law through its information density. Erasure and
each visible letter contribute their exact marginal masses. -/
theorem erasure_bitDensity_distribution (p : PMF α) (hfull : ∀ x, p x ≠ 0)
    (e : ℝ≥0) (he₀ : 0 < e) (he₁ : e < 1) (t : WithBot ℝ) :
    let W := erasureChannel e he₁.le
    (((channelJoint p W).map (fun z => bitDensity p W z.1 z.2)) t).toReal =
      (if t = 0 then (e : ℝ) else 0) +
        ∑ x, if t = (Real.logb 2 ((p x).toReal)⁻¹ : WithBot ℝ) then (p x).toReal * (1 - (e : ℝ)) else 0 := by
  dsimp only
  let W : α → PMF (Option α) := erasureChannel e he₁.le
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Fintype.sum_prod_type]
    have hrow (x : α) :
        (∑ y : Option α, (@ite ℝ≥0∞ (t = bitDensity p W x y) (Classical.propDecidable _) (channelJoint p W (x,y)) 0).toReal) =
          (if t = 0 then (p x).toReal * (e : ℝ) else 0) +
            (if t = (Real.logb 2 ((p x).toReal)⁻¹ : WithBot ℝ)
              then (p x).toReal * (1 - (e : ℝ)) else 0) := by
      rw [Fintype.sum_option]
      congr 1
      · rw [erasure_bitDensity_none p e he₁.le he₀]
        by_cases ht : t = 0
        · rw [if_pos ht, if_pos ht, channelJoint_mass, erasureChannel_none_mass,
            ENNReal.toReal_mul, ENNReal.coe_toReal]
        · simp [ht]
      · rw [Finset.sum_eq_single x]
        · rw [erasure_bitDensity_visible p e he₁.le he₁ x (hfull x)]
          by_cases ht : t = (Real.logb 2 ((p x).toReal)⁻¹ : WithBot ℝ)
          · rw [if_pos ht, if_pos ht, channelJoint_mass, erasureChannel_some_mass, if_pos rfl,
              ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub he₁.le, NNReal.coe_one]
          · rw [if_neg ht, if_neg ht, ENNReal.toReal_zero]
        · intro y _ hy
          rw [channelJoint_mass, erasureChannel_some_mass, if_neg hy, mul_zero]
          split <;> rfl
        · simp
    change (∑ x, ∑ y : Option α, (@ite ℝ≥0∞ (t = bitDensity p W x y) (Classical.propDecidable _) (channelJoint p W (x,y)) 0).toReal) = _
    simp only [hrow, Finset.sum_add_distrib]
    congr 1
    by_cases ht : t = 0
    · simp only [if_pos ht, ← Finset.sum_mul, sum_mass_toReal, one_mul]
    · simp [ht]
  · intro z _
    split
    · exact (channelJoint p W).apply_ne_top z
    · exact ENNReal.zero_ne_top

private theorem one_quarter_le_one : (1/4 : ℝ≥0) ≤ 1 := by
  exact_mod_cast (show (1/4 : ℝ) ≤ 1 by norm_num)

def erasureQuarterPrior : PMF Bool := PMF.bernoulli (1/4 : ℝ≥0) one_quarter_le_one

private theorem erasureQuarter_true : (erasureQuarterPrior true).toReal = 1/4 := by
  simp [erasureQuarterPrior, PMF.bernoulli_apply]

private theorem erasureQuarter_false : (erasureQuarterPrior false).toReal = 3/4 := by
  simp only [erasureQuarterPrior, PMF.bernoulli_apply, Bool.cond_false, ENNReal.coe_toReal,
    NNReal.coe_sub one_quarter_le_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  norm_num

private theorem erasureQuarter_nonzero (b : Bool) : erasureQuarterPrior b ≠ 0 := by
  intro hz
  have hh := congrArg ENNReal.toReal hz
  cases b
  · rw [erasureQuarter_false, ENNReal.toReal_zero] at hh
    norm_num at hh
  · rw [erasureQuarter_true, ENNReal.toReal_zero] at hh
    norm_num at hh

private theorem logb_inverse_quarter : Real.logb 2 ((1/4 : ℝ)⁻¹) = 2 := by
  rw [show ((1/4 : ℝ)⁻¹) = (2 : ℝ) ^ (2 : ℝ) by norm_num [Real.rpow_ofNat]]
  exact Real.logb_rpow (by norm_num) (by norm_num)

private theorem entropy_quarter_terms :
    entropy erasureQuarterPrior = (1/4 : ℝ) * 2 + (3/4 : ℝ) * Real.logb 2 (4/3) := by
  have hatom (u : ℝ) : Real.negMulLog u / Real.log 2 = u * Real.logb 2 u⁻¹ := by
    rw [Real.logb_inv, Real.logb, Real.negMulLog]
    ring
  rw [entropy, Fintype.sum_bool, add_div, hatom, hatom, erasureQuarter_false, erasureQuarter_true,
    logb_inverse_quarter, show ((3/4 : ℝ)⁻¹) = 4/3 by norm_num]

/-- Math Workspace anchor: #h-19a5e349adf11983

The three displayed values and their exact masses come from the actual
erasure-channel joint law with the quarter Bernoulli prior. -/
theorem erasureQuarter_density_exercise (e : ℝ≥0) (he₀ : 0 < e) (he₁ : e < 1) :
    let W := erasureChannel e he₁.le
    let J := channelJoint erasureQuarterPrior W
    (∀ t : WithBot ℝ, (J.map (fun z => bitDensity erasureQuarterPrior W z.1 z.2) t).toReal =
      (if t = 0 then (e : ℝ) else 0) + (if t = ((2 : ℝ) : WithBot ℝ) then (1 - (e : ℝ)) / 4 else 0) +
        (if t = (Real.logb 2 (4/3) : WithBot ℝ) then 3 * (1 - (e : ℝ)) / 4 else 0)) ∧
    (0 < Real.logb 2 (4/3) ∧ Real.logb 2 (4/3) < 2) ∧
    (∑ z, (J z).toReal * informationDensity erasureQuarterPrior W z.1 z.2) =
      (1 - (e : ℝ)) * ((1/4 : ℝ) * 2 + (3/4 : ℝ) * Real.logb 2 (4/3)) := by
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro t
    rw [erasure_bitDensity_distribution erasureQuarterPrior erasureQuarter_nonzero e he₀ he₁ t,
      Fintype.sum_bool, erasureQuarter_false, erasureQuarter_true, logb_inverse_quarter,
      show ((3/4 : ℝ)⁻¹) = 4/3 by norm_num]
    split_ifs <;> ring
  · exact Real.logb_pos (by norm_num) (by norm_num)
  · apply (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr
    norm_num [Real.rpow_ofNat]
  · rw [informationDensity_mean, (erasureChannel_information e he₁.le erasureQuarterPrior).2,
      entropy_quarter_terms]

end

end MathLibrary.InformationTheory.ChannelCoding
