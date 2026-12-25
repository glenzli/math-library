import MathLibrary.Analysis.WhitneyGradientCompatibility
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Large compact sets of Whitney-compatible Lipschitz gradients

Countable tests express each uniform remainder bound as a measurable set.
Continuity of measure and inner regularity then retain a compact set with
uniform small remainders. On it, coordinate difference quotients converge
uniformly to the actual gradient coordinates.
-/

namespace MathLibrary.Analysis.Whitney

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- The first-order remainder at `x` for the actual Fréchet derivative. -/
noncomputable def whitneyFDerivRemainder (f : V → ℝ) (x h : V) : ℝ :=
  f (x + h) - f x - fderiv ℝ f x h

/-- The first-order remainder is uniformly small compared with the increment
at all base points of `S`. Increments may leave `S`. -/
def uniformFDerivRemainderOn (f : V → ℝ) (S : Set V) : Prop :=
  ∀ a > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ S, ∀ h : V, ‖h‖ < r →
    ‖whitneyFDerivRemainder f x h‖ ≤ a * ‖h‖

private noncomputable def reciprocalScale (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem reciprocalScale_pos (k : ℕ) : 0 < reciprocalScale k := by
  unfold reciprocalScale
  positivity

private def remainderTest (D : Set V) (f : V → ℝ) (a r : ℝ) : Set V :=
  {x | ∀ h ∈ D, h ≠ 0 → ‖h‖ < r → ‖whitneyFDerivRemainder f x h‖ ≤ a * ‖h‖}

private theorem measurableSet_remainderTest {D : Set V} (hD : D.Countable) {f : V → ℝ}
    (hf : Continuous f) (a r : ℝ) : MeasurableSet (remainderTest D f a r) := by
  have hEq : remainderTest D f a r =
      ⋂ h ∈ D ∩ {h : V | h ≠ 0 ∧ ‖h‖ < r}, {x | ‖whitneyFDerivRemainder f x h‖ ≤ a * ‖h‖} := by
    ext x
    simp only [remainderTest, mem_setOf_eq, mem_iInter, mem_inter_iff, and_imp]
  rw [hEq]
  refine MeasurableSet.biInter (hD.mono inter_subset_left) fun h _ => ?_
  have hShift : Measurable (fun x : V => f (x + h)) :=
    hf.measurable.comp (continuous_id.add continuous_const).measurable
  have hEval : Measurable (fun x : V => fderiv ℝ f x h) := measurable_fderiv_apply_const ℝ f h
  exact measurableSet_le (((hShift.sub hf.measurable).sub hEval).norm) measurable_const

private theorem remainderTest_bound {D : Set V} (hD : Dense D) {f : V → ℝ}
    (hf : Continuous f) {a r : ℝ} {x : V} (hx : x ∈ remainderTest D f a r)
    {h : V} (hh : ‖h‖ < r) : ‖whitneyFDerivRemainder f x h‖ ≤ a * ‖h‖ := by
  by_cases hZero : h = 0
  · simp [hZero, whitneyFDerivRemainder]
  by_contra! hBad
  let U := (ball (0 : V) r ∩ ({0} : Set V)ᶜ) ∩
    {k | a * ‖k‖ < ‖whitneyFDerivRemainder f x k‖}
  have hRemainder : Continuous (whitneyFDerivRemainder f x) :=
    ((hf.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      (fderiv ℝ f x).continuous
  have hOpen : IsOpen U := (isOpen_ball.inter isClosed_singleton.isOpen_compl).inter
    (isOpen_lt (continuous_const.mul continuous_norm) hRemainder.norm)
  have hIn : h ∈ U := ⟨⟨mem_ball_zero_iff.mpr hh, hZero⟩, hBad⟩
  obtain ⟨k, hkD, hk⟩ := hD.exists_mem_open hOpen ⟨h, hIn⟩
  exact (hx k hkD hk.1.2 (mem_ball_zero_iff.mp hk.1.1)).not_gt hk.2

private theorem exists_small_remainderTest_compl {D : Set V} (hD : D.Countable)
    {f : V → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {K : Set V} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ k, volume (K \ remainderTest D f a (reciprocalScale k)) < b := by
  let B (k : ℕ) := K \ remainderTest D f a (reciprocalScale k)
  have hScale : Tendsto reciprocalScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAnti : Antitone B := by
    intro j k hjk x hx
    have hR : reciprocalScale k ≤ reciprocalScale j := by
      unfold reciprocalScale
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
    exact ⟨hx.1, fun hGood => hx.2 fun h hD hZero hh => hGood h hD hZero (hh.trans_le hR)⟩
  have hMeas (k : ℕ) : MeasurableSet (B k) :=
    hK.measurableSet.diff (measurableSet_remainderTest hD hf.continuous _ _)
  have hFinite : volume (B 0) ≠ ∞ :=
    ne_top_of_le_ne_top (hK.measure_lt_top (μ := volume)).ne (measure_mono diff_subset)
  have hAE : ∀ᵐ x ∂(volume : Measure V), x ∉ ⋂ k, B k := by
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    have hO : (fun h => whitneyFDerivRemainder f x h) =o[𝓝 (0 : V)] fun h => h :=
      hasFDerivAt_iff_isLittleO_nhds_zero.mp hx.hasFDerivAt
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hO.bound ha)
    obtain ⟨k, hk⟩ := (hScale.eventually_lt_const hr).exists
    intro hAll
    exact (mem_iInter.mp hAll k).2 fun h _ _ hh => hBall (mem_ball_zero_iff.mpr (hh.trans hk))
  have hZero : volume (⋂ k, B k) = 0 := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using hAE
  have hLim := tendsto_measure_iInter_atTop (μ := volume) (fun k => (hMeas k).nullMeasurableSet)
    hAnti ⟨0, hFinite⟩
  rw [hZero] at hLim
  exact (hLim.eventually_lt_const hb).exists

private theorem uniformFDerivRemainderOn.hasFDerivAt {f : V → ℝ} {S : Set V}
    (hS : uniformFDerivRemainderOn f S) {x : V} (hx : x ∈ S) : HasFDerivAt f (fderiv ℝ f x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsLittleO.of_bound fun a ha => ?_
  obtain ⟨r, hr, hBound⟩ := hS a ha
  exact Metric.mem_nhds_iff.mpr ⟨r, hr, fun _ hh => hBound x hx _ (mem_ball_zero_iff.mp hh)⟩

/-- A large compact set in the original compact set carries uniform remainder
bounds for the actual derivatives of the original Lipschitz function. -/
theorem exists_compact_uniform_fderiv_remainder {f : V → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set V, IsCompact E ∧ E ⊆ K ∧ volume (K \ E) < ENNReal.ofReal ε ∧
      uniformFDerivRemainderOn f E ∧ ∀ x ∈ E, HasFDerivAt f (fderiv ℝ f x) x := by
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense V
  have hBudget : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨budget, hBudgetPos, hBudgetSum⟩ := ENNReal.exists_pos_sum_of_countable' hBudget.ne' ℕ
  choose k hk using fun j =>
    exists_small_remainderTest_compl hCount hf hK (reciprocalScale_pos j) (hBudgetPos j)
  let G (j : ℕ) := remainderTest D f (reciprocalScale j) (reciprocalScale (k j))
  let S := K ∩ ⋂ j, G j
  have hMeas : MeasurableSet S := hK.measurableSet.inter
    (MeasurableSet.iInter fun _ => measurableSet_remainderTest hCount hf.continuous _ _)
  have hFinite : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (hK.measure_lt_top (μ := volume)).ne (measure_mono inter_subset_left)
  have hDiff : K \ S = ⋃ j, K \ G j := by
    ext x
    constructor
    · intro hx
      have hNot : ¬ ∀ j, x ∈ G j := fun h => hx.2 ⟨hx.1, mem_iInter.mpr h⟩
      push Not at hNot
      obtain ⟨j, hj⟩ := hNot
      exact mem_iUnion.mpr ⟨j, hx.1, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨hj.1, fun h => hj.2 (mem_iInter.mp h.2 j)⟩
  have hLoss : volume (K \ S) < ENNReal.ofReal (ε / 2) := calc
    _ ≤ ∑' j, volume (K \ G j) := by rw [hDiff]; exact measure_iUnion_le _
    _ ≤ ∑' j, budget j := ENNReal.tsum_le_tsum fun j => (hk j).le
    _ < _ := hBudgetSum
  obtain ⟨E, hES, hE, hRest⟩ := hMeas.exists_isCompact_diff_lt hFinite hBudget.ne'
  have hUnion : K \ E ⊆ (K \ S) ∪ (S \ E) := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have hLossTotal : volume (K \ E) < ENNReal.ofReal ε := calc
    _ ≤ volume ((K \ S) ∪ (S \ E)) := measure_mono hUnion
    _ ≤ volume (K \ S) + volume (S \ E) := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hLoss hRest
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have hUniform : uniformFDerivRemainderOn f E := by
    intro a ha
    have hScale : Tendsto reciprocalScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨j, hj⟩ := (hScale.eventually_lt_const ha).exists
    refine ⟨reciprocalScale (k j), reciprocalScale_pos _, fun x hx h hh => ?_⟩
    have hGood := mem_iInter.mp (hES hx).2 j
    exact (remainderTest_bound hDense hf.continuous hGood hh).trans
      (mul_le_mul_of_nonneg_right hj.le (norm_nonneg h))
  exact ⟨E, hE, hES.trans inter_subset_left, hLossTotal, hUniform,
    fun _ hx => hUniform.hasFDerivAt hx⟩

/-- Uniform small increments make each coordinate of the gradient a uniform
limit of continuous difference quotients on the same set. -/
theorem uniformFDerivRemainderOn.continuousOn_gradient {f : V → ℝ} {S : Set V}
    (hS : uniformFDerivRemainderOn f S) (hf : Continuous f) : ContinuousOn (gradient f) S := by
  have hCoord (i : Fin n) : ContinuousOn (fun x => gradient f x i) S := by
    let e : V := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by
      change ‖(PiLp.single 2 i (1 : ℝ) : V)‖ = 1
      rw [PiLp.norm_single, norm_one]
    let Q (k : ℕ) (x : V) := (f (x + reciprocalScale k • e) - f x) / reciprocalScale k
    have hConv : TendstoUniformlyOn Q (fun x => gradient f x i) atTop S := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun a ha => ?_
      obtain ⟨r, hr, hBound⟩ := hS (a / 2) (half_pos ha)
      have hScale : Tendsto reciprocalScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hScale.eventually_lt_const hr] with k hk x hx
      let t := reciprocalScale k
      have ht : 0 < t := reciprocalScale_pos k
      have hNorm : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
      have hEval : fderiv ℝ f x e = gradient f x i := by
        rw [← inner_gradient_left (y := e) (hS.hasFDerivAt hx).differentiableAt]
        simpa only [RCLike.conj_to_real, one_mul] using
          EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) (gradient f x)
      have hQ : Q k x = (f (x + t • e) - f x) / t := rfl
      have hEq : whitneyFDerivRemainder f x (t • e) = t * (Q k x - gradient f x i) := by
        rw [whitneyFDerivRemainder, map_smul, smul_eq_mul, hEval, hQ]
        field_simp [ht.ne']
      have hErr := hBound x hx (t • e) (hNorm.symm ▸ hk)
      rw [hEq, norm_mul, Real.norm_of_nonneg ht.le, hNorm] at hErr
      have hEstimate : ‖Q k x - gradient f x i‖ ≤ a / 2 :=
        le_of_mul_le_mul_left (by simpa only [mul_comm (a / 2)] using hErr) ht
      rw [dist_comm, dist_eq_norm]
      exact hEstimate.trans_lt (half_lt_self ha)
    have hCont (k : ℕ) : ContinuousOn (Q k) S :=
      (((hf.comp (continuous_id.add continuous_const)).sub hf).div_const
        (reciprocalScale k)).continuousOn
    exact hConv.continuousOn (Eventually.of_forall hCont).frequently
  have hPi : ContinuousOn (fun x : V => fun i : Fin n => gradient f x i) S :=
    continuousOn_pi.mpr hCoord
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn hPi

/-- The actual gradient of a Lipschitz function is continuous and satisfies
both terms of the Whitney condition on a compact subset of arbitrarily small
Lebesgue loss in the prescribed compact set. -/
theorem exists_compact_whitney_compatible_gradient {f : V → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set V, IsCompact E ∧ E ⊆ K ∧ volume (K \ E) < ENNReal.ofReal ε ∧
      (∀ x ∈ E, HasGradientAt f (gradient f x) x) ∧ ContinuousOn f E ∧
      ContinuousOn (gradient f) E ∧ Tendsto (gradientWhitneyModulus E f (gradient f)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨E, hE, hSub, hLoss, hUniform, hActual⟩ := exists_compact_uniform_fderiv_remainder hf hK hε
  have hGradient := hUniform.continuousOn_gradient hf.continuous
  refine ⟨E, hE, hSub, hLoss, fun x hx => (hActual x hx).differentiableAt.hasGradientAt,
    hf.continuous.continuousOn, hGradient, tendsto_gradientWhitneyModulus_iff.mpr ?_⟩
  intro a ha
  obtain ⟨r, hr, hBound⟩ := hUniform (a / 2) (half_pos ha)
  obtain ⟨d, hd, hGradBound⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hE.uniformContinuousOn_of_continuous hGradient) (a / 2) (half_pos ha)
  refine ⟨min (r / 2) d, lt_min (half_pos hr) hd, ?_⟩
  intro p hp q hq hpq hDist
  have hGradNorm : ‖gradient f p - gradient f q‖ ≤ a / 2 := by
    have hClose : dist p q ≤ d := by rw [dist_eq_norm]; exact hDist.trans (min_le_right _ _)
    simpa only [dist_eq_norm] using hGradBound p hp q hq hClose
  have hNear : ‖p - q‖ < r := (hDist.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hRemainder := hBound q hq (p - q) hNear
  have hMove : q + (p - q) = p := by abel
  have hErr : gradientWhitneyRemainder f (gradient f) p q ≤ a / 2 := by
    rw [gradientWhitneyRemainder, div_le_iff₀ hpq]
    simpa only [whitneyFDerivRemainder, gradientWhitneyAffine, hMove, Real.norm_eq_abs,
      inner_gradient_left (hActual q hq).differentiableAt, sub_add_eq_sub_sub] using hRemainder
  linarith only [hGradNorm, hErr]

end MathLibrary.Analysis.Whitney
