import MathLibrary.Analysis.WhitneyReciprocalExamples
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The necessary Whitney conditions for values and gradients

The modulus in (25.1) combines the norm of the gradient difference with the
normalized error of evaluating the affine jet of one point at the other.
-/

open Filter InnerProductSpace Metric Set
open scoped ENNReal Gradient Interval RealInnerProductSpace Topology

namespace MathLibrary.Analysis.Whitney

section GradientCompatibility

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The affine jet based at `q`, evaluated at `p`. -/
noncomputable def gradientWhitneyAffine (a : V → ℝ) (g : V → V) (q p : V) : ℝ :=
  a q + ⟪g q, p - q⟫_ℝ

/-- The normalized remainder of the affine jet of `q` at `p`. -/
noncomputable def gradientWhitneyRemainder (a : V → ℝ) (g : V → V) (p q : V) : ℝ :=
  |a p - gradientWhitneyAffine a g q p| / ‖p - q‖

/-- The actual error values of all admissible ordered point pairs at scale `r`. -/
def gradientWhitneyErrors (E : Set V) (a : V → ℝ) (g : V → V) (r : ℝ) : Set ℝ :=
  {w | ∃ p ∈ E, ∃ q ∈ E, 0 < ‖p - q‖ ∧ ‖p - q‖ ≤ r ∧
    w = ‖g p - g q‖ + gradientWhitneyRemainder a g p q}

/-- The supremum of the errors in (25.1), with the empty supremum equal to zero. -/
noncomputable def gradientWhitneyModulus (E : Set V) (a : V → ℝ) (g : V → V) (r : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' gradientWhitneyErrors E a g r)

theorem gradient_whitney_modulus_eq_zero_of_no_pairs {E : Set V} {a : V → ℝ} {g : V → V} {r : ℝ}
    (h : ∀ p ∈ E, ∀ q ∈ E, 0 < ‖p - q‖ → r < ‖p - q‖) :
    gradientWhitneyModulus E a g r = 0 := by
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro _ ⟨_, ⟨p, hp, q, hq, hpq, hr, rfl⟩, rfl⟩
  exact ((h p hp q hq hpq).not_ge hr).elim

theorem gradient_whitney_pair_le_modulus {E : Set V} {a : V → ℝ} {g : V → V} {r : ℝ} {p q : V}
    (hp : p ∈ E) (hq : q ∈ E) (hpq : 0 < ‖p - q‖) (hr : ‖p - q‖ ≤ r) :
    ENNReal.ofReal (‖g p - g q‖ + gradientWhitneyRemainder a g p q) ≤
      gradientWhitneyModulus E a g r :=
  le_sSup ⟨_, ⟨p, hp, q, hq, hpq, hr, rfl⟩, rfl⟩

theorem gradient_whitney_modulus_le_iff {E : Set V} {a : V → ℝ} {g : V → V} {r B : ℝ}
    (hB : 0 ≤ B) : gradientWhitneyModulus E a g r ≤ ENNReal.ofReal B ↔
      ∀ p ∈ E, ∀ q ∈ E, 0 < ‖p - q‖ → ‖p - q‖ ≤ r →
        ‖g p - g q‖ + gradientWhitneyRemainder a g p q ≤ B := by
  constructor
  · intro h p hp q hq hpq hr
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp
      ((gradient_whitney_pair_le_modulus hp hq hpq hr).trans h)
  · intro h
    apply sSup_le
    rintro _ ⟨_, ⟨p, hp, q, hq, hpq, hr, rfl⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (h p hp q hq hpq hr)

/-- A finite supremum of the nonnegative error values agrees with the real supremum. -/
theorem gradient_whitney_modulus_eq_ofReal_sSup {E : Set V} {a : V → ℝ} {g : V → V} {r : ℝ}
    (hB : BddAbove (gradientWhitneyErrors E a g r)) :
    gradientWhitneyModulus E a g r = ENNReal.ofReal (sSup (gradientWhitneyErrors E a g r)) := by
  let Q := gradientWhitneyErrors E a g r
  change sSup (ENNReal.ofReal '' Q) = ENNReal.ofReal (sSup Q)
  by_cases hN : Q.Nonempty
  · have hUpper : sSup (ENNReal.ofReal '' Q) ≤ ENNReal.ofReal (sSup Q) := by
      apply sSup_le
      rintro _ ⟨u, hu, rfl⟩
      exact ENNReal.ofReal_le_ofReal (le_csSup hB hu)
    refine le_antisymm hUpper ?_
    have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
    rw [← ENNReal.ofReal_toReal hFin]
    apply ENNReal.ofReal_le_ofReal
    refine csSup_le hN fun u hu => ?_
    have hLe := le_sSup (mem_image_of_mem ENNReal.ofReal hu)
    have hNonneg : 0 ≤ u := by
      obtain ⟨p, _, q, _, _, _, rfl⟩ := hu
      exact add_nonneg (norm_nonneg _) (div_nonneg (abs_nonneg _) (norm_nonneg _))
    exact (ENNReal.toReal_ofReal hNonneg).symm.trans_le (ENNReal.toReal_mono hFin hLe)
  · rw [Set.not_nonempty_iff_eq_empty.mp hN]
    simp

/-- The positive right limit of the modulus is exactly the uniform point-pair condition. -/
theorem tendsto_gradientWhitneyModulus_iff {E : Set V} {a : V → ℝ} {g : V → V} :
    Tendsto (gradientWhitneyModulus E a g) (𝓝[>] 0) (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p ∈ E, ∀ q ∈ E, 0 < ‖p - q‖ → ‖p - q‖ ≤ δ →
        ‖g p - g q‖ + gradientWhitneyRemainder a g p q ≤ ε := by
  constructor
  · intro h ε hε
    have hNear := ENNReal.tendsto_nhds_zero.mp h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hNear
    have hHalf : r / 2 ∈ ball (0 : ℝ) r ∩ Ioi 0 := by
      refine ⟨?_, half_pos hr⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    exact ⟨r / 2, half_pos hr, (gradient_whitney_modulus_le_iff hε.le).mp (hBall hHalf)⟩
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun B hB => ?_
    obtain ⟨ε, _, hεp, hεB⟩ := ENNReal.lt_iff_exists_real_btwn.mp hB
    have hε := ENNReal.ofReal_pos.mp hεp
    obtain ⟨δ, hδ, hUniform⟩ := h ε hε
    have hNearby : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
      (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
    filter_upwards [hNearby] with t ht
    refine ((gradient_whitney_modulus_le_iff hε.le).mpr ?_).trans hεB.le
    exact fun p hp q hq hpq hpt => hUniform p hp q hq hpq (hpt.trans ht.le)

variable [CompleteSpace V]

private theorem continuous_gradient_of_c1 {F : V → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (gradient F) :=
  (toDual ℝ V).symm.continuous.comp (hF.continuous_fderiv one_ne_zero)

/-- The remainder is the actual oriented Darboux integral of the gradient difference
along the segment from `q` to `p`. -/
theorem c1_gradient_whitney_segment_remainder {F : V → ℝ} (hF : ContDiff ℝ 1 F) (p q : V) :
    F p - gradientWhitneyAffine F (gradient F) q p =
      Darboux.orientedIntegral (fun t : ℝ =>
        ⟪gradient F (AffineMap.lineMap q p t) - gradient F q, p - q⟫_ℝ) 0 1 := by
  let x : ℝ → V := AffineMap.lineMap q p
  let G := fun t : ℝ => F (x t) - t * ⟪gradient F q, p - q⟫_ℝ
  have hLine (t : ℝ) : HasDerivAt x (p - q) t := AffineMap.hasDerivAt_lineMap
  have hLineC : Continuous x := continuous_iff_continuousAt.mpr fun t => (hLine t).continuousAt
  have hC : Continuous (fun t : ℝ => ⟪gradient F (x t) - gradient F q, p - q⟫_ℝ) :=
    ((continuous_gradient_of_c1 hF).comp hLineC |>.sub continuous_const).inner continuous_const
  have hG : Continuous G :=
    (hF.continuous.comp hLineC).sub (continuous_id.mul continuous_const)
  have hd (t : ℝ) : HasDerivAt G ⟪gradient F (x t) - gradient F q, p - q⟫_ℝ t := by
    have hGrad := (hF.differentiable (by norm_num) (x t)).hasGradientAt
    simpa only [G, toDual_apply_apply, inner_sub_left, one_mul] using
      (hGrad.hasFDerivAt.comp_hasDerivAt t (hLine t)).sub
        ((hasDerivAt_id' t).mul_const ⟪gradient F q, p - q⟫_ℝ)
  rw [(Darboux.orientedIntegral_eq_sub_of_continuousOn hC.continuousOn hG.continuousOn
    (fun t _ => hd t)).2]
  simp only [G, x, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    gradientWhitneyAffine, zero_mul, one_mul, sub_zero]
  ring

/-- A global `C¹` function matching a compact set's values and gradients satisfies
(25.1). Its gradient is uniformly continuous on a compact closed ball containing
the set and the relevant line segments. -/
theorem gradient_whitney_compatibility_necessary [FiniteDimensional ℝ V]
    {E : Set V} {a : V → ℝ} {g : V → V} {F : V → ℝ}
    (hE : IsCompact E) (hF : ContDiff ℝ 1 F) (ha : EqOn F a E) (hg : EqOn (gradient F) g E) :
    Tendsto (gradientWhitneyModulus E a g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall (0 : V)
  let B := closedBall (0 : V) (R + 1)
  have hEB : E ⊆ B := hR.trans (closedBall_subset_closedBall (by linarith))
  have hBall : IsCompact B := isCompact_closedBall _ _
  have hc := continuous_gradient_of_c1 hF
  refine tendsto_gradientWhitneyModulus_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hBall.uniformContinuousOn_of_continuous hc.continuousOn) (ε / 2) (half_pos hε)
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro p hp q hq hpq hDist
  have hNear : dist p q < r := by
    rw [dist_eq_norm]
    exact hDist.trans_lt (half_lt_self hr)
  have hGradient : ‖gradient F p - gradient F q‖ ≤ ε / 2 := by
    simpa only [dist_eq_norm] using (hU p (hEB hp) q (hEB hq) hNear).le
  let I := fun t : ℝ => ⟪gradient F (AffineMap.lineMap q p t) - gradient F q, p - q⟫_ℝ
  have hI : Continuous I := by
    have hLine : Continuous (AffineMap.lineMap q p : ℝ → V) :=
      continuous_iff_continuousAt.mpr fun _ => AffineMap.hasDerivAt_lineMap.continuousAt
    exact ((hc.comp hLine).sub continuous_const).inner continuous_const
  have hIntegrand (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖I t‖ ≤ (ε / 2) * ‖p - q‖ := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
    let z := AffineMap.lineMap q p t
    have hzSegment : z ∈ segment ℝ q p :=
      (segment_eq_image_lineMap ℝ q p).symm ▸ mem_image_of_mem _ ht'
    have hzB : z ∈ B := (convex_closedBall _ _).segment_subset (hEB hq) (hEB hp) hzSegment
    have hzq : dist z q < r := by
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hzSegment).trans_lt (dist_eq_norm p q ▸ hNear)
    have hU' : ‖gradient F z - gradient F q‖ ≤ ε / 2 := by
      simpa only [dist_eq_norm] using (hU z hzB q (hEB hq) hzq).le
    exact (norm_inner_le_norm (gradient F z - gradient F q) (p - q)).trans
      (mul_le_mul_of_nonneg_right hU' (norm_nonneg _))
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hIntegrand
  have hRemainder : gradientWhitneyRemainder a g p q ≤ ε / 2 := by
    unfold gradientWhitneyRemainder gradientWhitneyAffine
    rw [← ha hp, ← ha hq, ← hg hq]
    change |F p - gradientWhitneyAffine F (gradient F) q p| / ‖p - q‖ ≤ ε / 2
    rw [c1_gradient_whitney_segment_remainder hF p q]
    change |Darboux.orientedIntegral I 0 1| / ‖p - q‖ ≤ ε / 2
    rw [Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn hI.continuousOn]
    exact (div_le_iff₀ hpq).mpr (by simpa [Real.norm_eq_abs] using hInt)
  rw [← hg hp, ← hg hq]
  linarith only [hGradient, hRemainder]

end GradientCompatibility

section PlanarReciprocal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The prescribed gradient `(1,0)` in the genuine Euclidean plane. -/
noncomputable def planarHorizontal : Plane := EuclideanSpace.single 0 1

theorem planarHorizontal_coordinates : planarHorizontal 0 = 1 ∧ planarHorizontal 1 = 0 := by
  norm_num [planarHorizontal, PiLp.single_apply]

private theorem planarHorizontal_norm : ‖planarHorizontal‖ = 1 := by
  rw [planarHorizontal, PiLp.norm_single, norm_one]

/-- The concrete compact set of planar reciprocal nodes on the first coordinate axis. -/
def planarReciprocalSet : Set Plane := (fun s : ℝ => s • planarHorizontal) '' reciprocalWhitneySet

theorem planar_reciprocal_set_eq :
    planarReciprocalSet = insert 0 (range fun n => reciprocalWhitneyNode n • planarHorizontal) := by
  rw [planarReciprocalSet, reciprocalWhitneySet, image_insert_eq, zero_smul, ← range_comp']

theorem planar_reciprocal_set_isCompact : IsCompact planarReciprocalSet :=
  reciprocalWhitneySet_isCompact.image (continuous_id.smul continuous_const)

private theorem planar_zero_mem : (0 : Plane) ∈ planarReciprocalSet :=
  ⟨0, mem_insert _ _, zero_smul _ _⟩

private theorem planar_node_mem (n : ℕ) : reciprocalWhitneyNode n • planarHorizontal ∈ planarReciprocalSet :=
  ⟨reciprocalWhitneyNode n, mem_insert_of_mem _ (mem_range_self n), rfl⟩

/-- For every distinct planar pair the two terms are zero and one, respectively. -/
theorem planar_reciprocal_pair_errors {p q : Plane} (hp : p ∈ planarReciprocalSet)
    (hq : q ∈ planarReciprocalSet) (hpq : 0 < ‖p - q‖) :
    ‖planarHorizontal - planarHorizontal‖ = 0 ∧
      gradientWhitneyRemainder (fun _ => 0) (fun _ => planarHorizontal) p q = 1 := by
  obtain ⟨s, _, rfl⟩ := hp
  obtain ⟨t, _, rfl⟩ := hq
  refine ⟨by simp, ?_⟩
  rw [gradientWhitneyRemainder, gradientWhitneyAffine, zero_add, ← sub_smul, real_inner_smul_self_right,
    planarHorizontal_norm, mul_one, mul_one, zero_sub, abs_neg, norm_smul, planarHorizontal_norm,
    mul_one, Real.norm_eq_abs]
  have hPos : 0 < |s - t| := by
    simpa only [← sub_smul, norm_smul, planarHorizontal_norm, mul_one, Real.norm_eq_abs] using hpq
  exact div_self hPos.ne'

/-- The full modulus is one at every positive scale for the planar example. -/
theorem planar_reciprocal_gradient_modulus {r : ℝ} (hr : 0 < r) :
    gradientWhitneyModulus planarReciprocalSet (fun _ => 0) (fun _ => planarHorizontal) r = 1 := by
  apply le_antisymm
  · rw [← ENNReal.ofReal_one]
    refine (gradient_whitney_modulus_le_iff zero_le_one).mpr ?_
    intro p hp q hq hpq _
    obtain ⟨hGrad, hRem⟩ := planar_reciprocal_pair_errors hp hq hpq
    rw [hGrad, hRem, zero_add]
  · obtain ⟨n, hn⟩ := (reciprocalWhitneyNode_tendsto.eventually (gt_mem_nhds hr)).exists
    have hNorm : ‖reciprocalWhitneyNode n • planarHorizontal - (0 : Plane)‖ = reciprocalWhitneyNode n := by
      rw [sub_zero, norm_smul, planarHorizontal_norm, mul_one, Real.norm_of_nonneg (reciprocalWhitneyNode_pos n).le]
    have hpq : 0 < ‖reciprocalWhitneyNode n • planarHorizontal - (0 : Plane)‖ := by
      rw [hNorm]
      exact reciprocalWhitneyNode_pos n
    have hSmall : ‖reciprocalWhitneyNode n • planarHorizontal - (0 : Plane)‖ ≤ r := by
      rw [hNorm]
      exact hn.le
    obtain ⟨hGrad, hRem⟩ := planar_reciprocal_pair_errors (planar_node_mem n) planar_zero_mem hpq
    have h := gradient_whitney_pair_le_modulus (g := fun _ => planarHorizontal) (a := fun _ => 0)
      (planar_node_mem n) planar_zero_mem hpq hSmall
    simpa only [hGrad, hRem, zero_add, ENNReal.ofReal_one] using h

/-- A true Fréchet derivative of any function taking the prescribed values has
zero derivative in the first coordinate direction, by the actual reciprocal-node quotients. -/
theorem planar_reciprocal_fderiv_horizontal {F : Plane → ℝ} {D : Plane →L[ℝ] ℝ}
    (ha : EqOn F (fun _ => 0) planarReciprocalSet) (hD : HasFDerivAt F D 0) :
    D planarHorizontal = 0 := by
  let x : ℝ → Plane := fun t => t • planarHorizontal
  have hx : HasDerivAt x planarHorizontal 0 := by
    simpa only [x, one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const planarHorizontal
  have hScalar : HasDerivAt (F ∘ x) (D planarHorizontal) 0 := by
    have hD' : HasFDerivAt F D (x 0) := by simpa only [x, zero_smul] using hD
    exact hD'.comp_hasDerivAt 0 hx
  have hNodes : Tendsto reciprocalWhitneyNode atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨reciprocalWhitneyNode_tendsto,
      Eventually.of_forall fun n => mem_Ioi.mpr (reciprocalWhitneyNode_pos n)⟩
  have h := hScalar.tendsto_slope_zero_right.comp hNodes
  have h0 : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
      ((fun t : ℝ => t⁻¹ • ((F ∘ x) (0 + t) - (F ∘ x) 0)) ∘ reciprocalWhitneyNode) := by
    refine Eventually.of_forall fun n => ?_
    simp [x, ha (planar_node_mem n), ha planar_zero_mem]
  exact tendsto_nhds_unique (h.congr' h0.symm) tendsto_const_nhds

/-- Even differentiability at the origin with the prescribed gradient is impossible. -/
theorem planar_reciprocal_no_gradient_at_zero {F : Plane → ℝ}
    (ha : EqOn F (fun _ => 0) planarReciprocalSet) : ¬ HasGradientAt F planarHorizontal 0 := by
  intro h
  have hZero := planar_reciprocal_fderiv_horizontal ha h.hasFDerivAt
  rw [toDual_apply_apply, real_inner_self_eq_norm_sq, planarHorizontal_norm, one_pow] at hZero
  exact one_ne_zero hZero

/-- The planar data of exercise 25.2 admit no global `C¹` extension. -/
theorem planar_reciprocal_no_c1_extension :
    ¬ ∃ F : Plane → ℝ, ContDiff ℝ 1 F ∧ EqOn F (fun _ => 0) planarReciprocalSet ∧
      EqOn (gradient F) (fun _ => planarHorizontal) planarReciprocalSet := by
  rintro ⟨F, hF, ha, hg⟩
  have h := (hF.differentiable (by norm_num) 0).hasGradientAt
  rw [hg planar_zero_mem] at h
  exact planar_reciprocal_no_gradient_at_zero ha h

end PlanarReciprocal

end MathLibrary.Analysis.Whitney
