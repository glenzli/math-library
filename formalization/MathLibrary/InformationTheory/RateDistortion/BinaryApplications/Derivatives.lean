import MathLibrary.InformationTheory.RateDistortion.Binary.Optimality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Interior and one-sided derivatives of the binary rate
-/

open Set Filter Topology
open scoped ENNReal NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

/-- On the feasible domain this is the rate in ordinary real-valued bits. -/
def realBinaryRate (p : ℝ≥0) (hp : p ≤ 1) (D : ℝ) : ℝ :=
  (binaryRateDistortion p hp D).toReal

private theorem small_binaryThreshold (p : ℝ) (hp : p ≤ 1 / 2) :
    binaryThreshold p = p :=
  min_eq_left (by linarith)

private theorem realBinaryRate_low_formula (p : ℝ≥0) (hp : p ≤ 1) (hhalf : (p : ℝ) ≤ 1 / 2)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : D ≤ p) :
    realBinaryRate p hp D = binaryEntropyBits p - binaryEntropyBits D := by
  have ht : D ≤ binaryThreshold p := by rwa [small_binaryThreshold _ hhalf]
  rw [realBinaryRate, (binary_hamming_rate_distortion p hp hD₀).2.2, if_pos ht]

private theorem entropyDifference_derivative (p : ℝ) {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < 1) :
    HasDerivAt (fun x => binaryEntropyBits p - binaryEntropyBits x)
      (-Real.logb 2 ((1 - D) / D)) D := by
  have h := (hasDerivAt_const D (binaryEntropyBits p)).sub
    ((Real.hasDerivAt_binEntropy hD₀.ne' hD₁.ne).div_const (Real.log 2))
  have he : 0 - (Real.log (1 - D) - Real.log D) / Real.log 2 =
      -Real.logb 2 ((1 - D) / D) := by
    rw [Real.logb_div (sub_pos.mpr hD₁).ne' hD₀.ne']
    unfold Real.logb
    ring
  rw [he] at h
  exact h

theorem realBinaryRate_first_derivative (p : ℝ≥0) (hp : p ≤ 1) (hhalf : (p : ℝ) < 1 / 2)
    {D : ℝ} (hD₀ : 0 < D) (hD : D < p) :
    HasDerivAt (realBinaryRate p hp) (-Real.logb 2 ((1 - D) / D)) D := by
  refine (entropyDifference_derivative (p : ℝ) hD₀ (by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hD₀ hD] with t ht
  exact realBinaryRate_low_formula p hp hhalf.le ht.1.le ht.2.le

theorem realBinaryRate_second_derivative (p : ℝ≥0) (hp : p ≤ 1) (hhalf : (p : ℝ) < 1 / 2)
    {D : ℝ} (hD₀ : 0 < D) (hD : D < p) :
    HasDerivAt (deriv (realBinaryRate p hp)) ((1 / Real.log 2) * (1 / D + 1 / (1 - D))) D := by
  have hD₁ : D < 1 := by linarith
  have logD := (hasDerivAt_id D).log hD₀.ne'
  have logRest := ((hasDerivAt_const D (1 : ℝ)).sub (hasDerivAt_id D)).log (sub_pos.mpr hD₁).ne'
  have hs := (logD.sub logRest).div_const (Real.log 2)
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x - Real.log (1 - x)) / Real.log 2)
      ((1 / Real.log 2) * (1 / D + 1 / (1 - D))) D := by
    convert hs using 1
    simp
    ring
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hD₀ hD] with t ht
  have hlt : t < 1 := by linarith [ht.2]
  rw [(realBinaryRate_first_derivative p hp hhalf ht.1 ht.2).deriv,
    Real.logb_div (sub_pos.mpr hlt).ne' ht.1.ne']
  unfold Real.logb
  ring

theorem realBinaryRate_left_derivative (p : ℝ≥0) (hp : p ≤ 1)
    (hpos : 0 < (p : ℝ)) (hhalf : (p : ℝ) < 1 / 2) :
    HasDerivWithinAt (realBinaryRate p hp) (-Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ))) (Iic (p : ℝ)) (p : ℝ) := by
  have hposNear : {t : ℝ | 0 < t} ∈ 𝓝[Iic (p : ℝ)] (p : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)
  refine (entropyDifference_derivative (p : ℝ) hpos (by linarith)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    ?_ (mem_Iic.mpr le_rfl)
  filter_upwards [hposNear, self_mem_nhdsWithin] with t ht₀ ht
  exact realBinaryRate_low_formula p hp hhalf.le ht₀.le ht

theorem realBinaryRate_right_derivative (p : ℝ≥0) (hp : p ≤ 1) (hhalf : (p : ℝ) ≤ 1 / 2) :
    HasDerivWithinAt (realBinaryRate p hp) 0 (Ici (p : ℝ)) (p : ℝ) := by
  refine (hasDerivAt_const (p : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ (mem_Ici.mpr le_rfl)
  intro D hD
  have ht : binaryThreshold p ≤ D := by rwa [small_binaryThreshold _ hhalf]
  rw [realBinaryRate, (binary_rate_eq_zero_iff p hp D).mpr ht, ENNReal.toReal_zero]

private theorem binary_minimumDistortion (p : ℝ≥0) (hp : p ≤ 1) :
    minimumDistortion (PMF.bernoulli p hp) hamming = 0 := by
  let P := PMF.bernoulli p hp
  have hcopy : channelDistortion P hamming (fun x => PMF.pure x) = 0 := by
    rw [channelDistortion_deterministic]
    simp [hamming]
  apply le_antisymm ((minimumDistortion_le P hamming (fun x => PMF.pure x)).trans_eq hcopy)
  obtain ⟨W, hW⟩ := minimumDistortion_attained P hamming
  have h := hamming_distortion_nonneg (channelJoint P W)
  change 0 ≤ channelDistortion P hamming W at h
  rwa [hW] at h

theorem realBinaryRate_convex (p : ℝ≥0) (hp : p ≤ 1) :
    ConvexOn ℝ (Ici 0) (realBinaryRate p hp) := by
  have h := rateDistortion_convex (PMF.bernoulli p hp) hamming
  rw [binary_minimumDistortion p hp] at h
  exact h

/-- Math Workspace anchor: #h-86e7245b493c15d2

The biased binary rate has the stated two interior derivatives. At the
junction the negative left slope joins the zero right slope, and the
rate is still convex on the nonnegative budget domain.
-/
theorem binary_rate_derivative_exercise (p : ℝ≥0) (hp₀ : 0 < (p : ℝ)) (hpHalf : (p : ℝ) < 1 / 2) :
    let hp : p ≤ 1 := NNReal.coe_le_one.mp (hpHalf.le.trans (by norm_num))
    let R := realBinaryRate p hp
    (∀ D : ℝ, 0 < D → D < p →
      deriv R D = -Real.logb 2 ((1 - D) / D) ∧
      deriv (deriv R) D = (1 / Real.log 2) * (1 / D + 1 / (1 - D)) ∧
      0 < (1 / Real.log 2) * (1 / D + 1 / (1 - D))) ∧
    derivWithin R (Iic (p : ℝ)) (p : ℝ) = -Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ)) ∧
    derivWithin R (Ici (p : ℝ)) (p : ℝ) = 0 ∧
    -Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ)) < 0 ∧ ConvexOn ℝ (Ici 0) R := by
  let hp : p ≤ 1 := NNReal.coe_le_one.mp (hpHalf.le.trans (by norm_num))
  refine ⟨?_, (realBinaryRate_left_derivative p hp hp₀ hpHalf).derivWithin (uniqueDiffWithinAt_Iic _),
    (realBinaryRate_right_derivative p hp hpHalf.le).derivWithin (uniqueDiffWithinAt_Ici _), ?_,
    realBinaryRate_convex p hp⟩
  · intro D hD₀ hD
    refine ⟨(realBinaryRate_first_derivative p hp hpHalf hD₀ hD).deriv,
      (realBinaryRate_second_derivative p hp hpHalf hD₀ hD).deriv, ?_⟩
    have hRest : 0 < 1 - D := by linarith
    exact mul_pos (one_div_pos.mpr (Real.log_pos (by norm_num)))
      (add_pos (one_div_pos.mpr hD₀) (one_div_pos.mpr hRest))
  · have hRatio : 1 < (1 - (p : ℝ)) / (p : ℝ) := (lt_div_iff₀ hp₀).mpr (by linarith)
    exact neg_lt_zero.mpr (Real.logb_pos (by norm_num) hRatio)

end

end MathLibrary.InformationTheory.RateDistortion
