import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.WhitneyHermiteGap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Necessity of the first Whitney compatibility condition

The modulus is the supremum of the actual nonnegative remainder quotients.
Its extended nonnegative codomain treats empty and unbounded sets of
quotients, and the finite case agrees with the real supremum.
-/

open Set Filter Metric
open scoped Topology ENNReal Interval

namespace MathLibrary.Analysis.Whitney

/-- The normalized error of using the prescribed slope at the first point. -/
noncomputable def whitneyRemainderQuotient (f g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  |f y - f x - g x * (y - x)| / |y - x|

theorem whitney_remainder_le_modulus {E : Set ℝ} {f g : ℝ → ℝ} {δ x y : ℝ}
    (hx : x ∈ E) (hy : y ∈ E) (hxy : 0 < |y - x|) (hδ : |y - x| ≤ δ) :
    ENNReal.ofReal (whitneyRemainderQuotient f g x y) ≤ whitneyRemainderModulus E f g δ :=
  le_sSup ⟨x, hx, y, hy, hxy, hδ, rfl⟩

theorem whitney_modulus_eq_zero_of_no_pairs {E : Set ℝ} {f g : ℝ → ℝ} {δ : ℝ}
    (h : ∀ x ∈ E, ∀ y ∈ E, 0 < |y - x| → δ < |y - x|) :
    whitneyRemainderModulus E f g δ = 0 := by
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro _ ⟨x, hx, y, hy, hxy, hδ, rfl⟩
  exact ((h x hx y hy hxy).not_ge hδ).elim

theorem whitney_modulus_le_ofReal_iff {E : Set ℝ} {f g : ℝ → ℝ} {δ B : ℝ} (hB : 0 ≤ B) :
    whitneyRemainderModulus E f g δ ≤ ENNReal.ofReal B ↔
      ∀ x ∈ E, ∀ y ∈ E, 0 < |y - x| → |y - x| ≤ δ → whitneyRemainderQuotient f g x y ≤ B := by
  constructor
  · intro h x hx y hy hxy hδ
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp ((whitney_remainder_le_modulus hx hy hxy hδ).trans h)
  · intro h
    apply sSup_le
    rintro _ ⟨x, hx, y, hy, hxy, hδ, rfl⟩
    exact ENNReal.ofReal_le_ofReal (h x hx y hy hxy hδ)

/-- When the quotients are bounded above, the modulus recovers the real
supremum of the textbook, including its convention for the empty set. -/
theorem whitney_modulus_eq_ofReal_sSup {E : Set ℝ} {f g : ℝ → ℝ} {δ : ℝ} :
    let Q := {q : ℝ | ∃ x ∈ E, ∃ y ∈ E, 0 < |y - x| ∧ |y - x| ≤ δ ∧
      q = whitneyRemainderQuotient f g x y}
    BddAbove Q → whitneyRemainderModulus E f g δ = ENNReal.ofReal (sSup Q) := by
  intro Q hB
  have hNonneg (q : ℝ) (hq : q ∈ Q) : 0 ≤ q := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hImage :
      {u | ∃ x ∈ E, ∃ y ∈ E, 0 < |y - x| ∧ |y - x| ≤ δ ∧
        u = ENNReal.ofReal (whitneyRemainderQuotient f g x y)} = ENNReal.ofReal '' Q := by
    ext u
    constructor
    · rintro ⟨x, hx, y, hy, hxy, hδ, rfl⟩
      exact mem_image_of_mem _ ⟨x, hx, y, hy, hxy, hδ, rfl⟩
    · rintro ⟨_, ⟨x, hx, y, hy, hxy, hδ, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, hxy, hδ, rfl⟩
  change sSup {u | ∃ x ∈ E, ∃ y ∈ E, 0 < |y - x| ∧ |y - x| ≤ δ ∧
    u = ENNReal.ofReal (whitneyRemainderQuotient f g x y)} = ENNReal.ofReal (sSup Q)
  rw [hImage]
  by_cases hN : Q.Nonempty
  · have hUpper : sSup (ENNReal.ofReal '' Q) ≤ ENNReal.ofReal (sSup Q) := by
      apply sSup_le
      rintro _ ⟨q, hq, rfl⟩
      exact ENNReal.ofReal_le_ofReal (le_csSup hB hq)
    refine le_antisymm hUpper ?_
    have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
    rw [← ENNReal.ofReal_toReal hFin]
    apply ENNReal.ofReal_le_ofReal
    refine csSup_le hN fun q hq => ?_
    have hLe := le_sSup (mem_image_of_mem ENNReal.ofReal hq)
    exact (ENNReal.toReal_ofReal (hNonneg q hq)).symm.trans_le (ENNReal.toReal_mono hFin hLe)
  · rw [Set.not_nonempty_iff_eq_empty.mp hN]
    simp

/-- The modulus tends to zero exactly when small-distanced pairs satisfy a
uniform bound on the true normalized remainder. -/
theorem tendsto_whitneyRemainderModulus_iff {E : Set ℝ} {f g : ℝ → ℝ} :
    Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ E, ∀ y ∈ E,
        0 < |y - x| → |y - x| ≤ δ → whitneyRemainderQuotient f g x y ≤ ε := by
  constructor
  · intro h ε hε
    have hNear := ENNReal.tendsto_nhds_zero.mp h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hNear
    have hHalf : r / 2 ∈ ball (0 : ℝ) r ∩ Ioi 0 := by
      refine ⟨?_, half_pos hr⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    exact ⟨r / 2, half_pos hr, (whitney_modulus_le_ofReal_iff hε.le).mp (hBall hHalf)⟩
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun B hB => ?_
    obtain ⟨ε, _, hεp, hεB⟩ := ENNReal.lt_iff_exists_real_btwn.mp hB
    have hε := ENNReal.ofReal_pos.mp hεp
    obtain ⟨δ, hδ, hUniform⟩ := h ε hε
    have hNearby : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
      (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
    filter_upwards [hNearby] with t ht
    refine ((whitney_modulus_le_ofReal_iff hε.le).mpr ?_).trans hεB.le
    exact fun x hx y hy hxy hyt => hUniform x hx y hy hxy (hyt.trans ht.le)

/-- The first-order Taylor remainder is the actual oriented Darboux
integral of the derivative difference. -/
theorem c1_whitney_remainder_darboux {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    F y - F x - deriv F x * (y - x) =
      Darboux.orientedIntegral (fun t => deriv F t - deriv F x) x y := by
  let G := fun t : ℝ => F t - deriv F x * t
  have hC : ContinuousOn (fun t => deriv F t - deriv F x) (uIcc x y) :=
    (hF.continuous_deriv_one.sub continuous_const).continuousOn
  have hG : ContinuousOn G (uIcc x y) :=
    (hF.continuous.sub (continuous_const.mul continuous_id)).continuousOn
  have hDeriv (t : ℝ) : HasDerivAt G (deriv F t - deriv F x) t := by
    simpa only [mul_one] using
      ((hF.differentiable (by norm_num) t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv F x)))
  rw [(Darboux.orientedIntegral_eq_sub_of_continuousOn hC hG (fun t _ => hDeriv t)).2]
  dsimp only [G]
  ring

/-- Necessity of Whitney compatibility. A true global C¹ extension controls
all nearby ordered point pairs of the compact set at once. -/
theorem whitney_compatibility_necessary {E : Set ℝ} {f g F : ℝ → ℝ}
    (hE : IsCompact E) (hF : ContDiff ℝ 1 F) (hVal : EqOn F f E) (hDer : EqOn (deriv F) g E) :
    Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, ha⟩ := hE.bddBelow
  obtain ⟨b, hb⟩ := hE.bddAbove
  have hInt : E ⊆ Icc a b := fun x hx => ⟨ha hx, hb hx⟩
  have hC := hF.continuous_deriv_one
  refine tendsto_whitneyRemainderModulus_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hC.continuousOn : ContinuousOn (deriv F) (Icc a b))) ε hε
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx y hy hxy hDist
  have hSegment : uIcc x y ⊆ Icc a b := uIcc_subset_Icc (hInt hx) (hInt hy)
  have hIntegrand (t : ℝ) (ht : t ∈ uIoc x y) : ‖deriv F t - deriv F x‖ ≤ ε := by
    have ht' := uIoc_subset_uIcc ht
    have htx : dist t x < r := by
      rw [dist_comm t x]
      exact (Real.dist_left_le_of_mem_uIcc ht').trans_lt (by
        rw [dist_comm x y, Real.dist_eq]
        exact hDist.trans_lt (half_lt_self hr))
    simpa only [Real.dist_eq, Real.norm_eq_abs] using (hUC t (hSegment ht') x (hInt hx) htx).le
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hIntegrand
  unfold whitneyRemainderQuotient
  rw [← hVal hx, ← hVal hy, ← hDer hx, c1_whitney_remainder_darboux hF x y,
    Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
      (hC.sub continuous_const).continuousOn]
  exact (div_le_iff₀ hxy).mpr (by simpa only [Real.norm_eq_abs] using hBound)

end MathLibrary.Analysis.Whitney
