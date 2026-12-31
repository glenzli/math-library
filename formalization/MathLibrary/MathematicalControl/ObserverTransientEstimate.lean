import MathLibrary.MathematicalControl.ObserverFeedbackSeparation
import MathLibrary.MathematicalControl.VariationOfConstants
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The observer error contribution to the transient state

The autonomous observer error acts as an input to the state feedback dynamics.
The convolution of the two scalar decay estimates gives the exact time factor.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The integrated product of the two exponential decay envelopes.
Math Workspace anchor: h-f93608fae411b7c0. -/
def observerTransientFactor (αc αo t : ℝ) : ℝ :=
  if αc = αo then t * Real.exp (-αc * t)
  else (Real.exp (-αo * t) - Real.exp (-αc * t)) / (αc - αo)

/-- The convolution of the decay envelopes has the source's exact two branches.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_factor_integral (αc αo t : ℝ) :
    (∫ s in 0..t, Real.exp (-αc * (t - s) - αo * s)) = observerTransientFactor αc αo t := by
  by_cases h : αc = αo
  · subst αo
    have he : (fun s : ℝ => Real.exp (-αc * (t - s) - αc * s)) = fun _ => Real.exp (-αc * t) := by
      funext s
      congr 1
      ring
    rw [he, intervalIntegral.integral_const]
    simp [observerTransientFactor]
  · let d := αc - αo
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    let f (s : ℝ) := Real.exp (-αc * t + d * s) / d
    have hderiv (s : ℝ) : HasDerivAt f (Real.exp (-αc * (t - s) - αo * s)) s := by
      have hexp : HasDerivAt (fun r : ℝ => Real.exp (-αc * t + d * r))
          (Real.exp (-αc * t + d * s) * d) s := by
        simpa only [id_eq, mul_one] using (((hasDerivAt_id s).const_mul d).const_add (-αc * t)).exp
      convert hexp.div_const d using 1
      change Real.exp (-αc * (t - s) - αo * s) = Real.exp (-αc * t + d * s) * d / d
      rw [mul_div_cancel_right₀ _ hd]
      congr 1
      dsimp [d]
      ring
    have hc : Continuous (fun s : ℝ => Real.exp (-αc * (t - s) - αo * s)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hc.intervalIntegrable (μ := volume) 0 t), observerTransientFactor, if_neg h]
    change Real.exp (-αc * t + d * t) / d - Real.exp (-αc * t + d * 0) / d = _
    have harg : -αc * t + d * t = -αo * t := by dsimp [d]; ring
    rw [harg, mul_zero, add_zero, ← sub_div]

/-- The time factor is nonnegative on the nonnegative time axis for either ordering of the rates.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_factor_nonneg (αc αo t : ℝ) (ht : 0 ≤ t) :
    0 ≤ observerTransientFactor αc αo t := by
  rw [← observer_transient_factor_integral]
  exact intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le

/-- Equal decay rates do not allow a constant prefactor at the common rate.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_factor_no_critical_bound (α : ℝ) :
    ¬ ∃ M : ℝ, ∀ (t : ℝ), 0 ≤ t → observerTransientFactor α α t ≤ M * Real.exp (-α * t) := by
  rintro ⟨M, hM⟩
  let t := max M 0 + 1
  have ht : 0 ≤ t := by dsimp [t]; linarith [le_max_right M (0 : ℝ)]
  have hb : t * Real.exp (-α * t) ≤ M * Real.exp (-α * t) := by
    simpa only [observerTransientFactor, if_pos rfl] using hM t ht
  have hle := le_of_mul_le_mul_right hb (Real.exp_pos _)
  dsimp [t] at hle
  linarith [le_max_left M (0 : ℝ)]

/-- A strictly smaller decay rate absorbs the equal-rate time factor with a uniform constant.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_factor_lower_rate (α β : ℝ) (h : β < α) (t : ℝ) :
    observerTransientFactor α α t ≤ (1 / (Real.exp 1 * (α - β))) * Real.exp (-β * t) := by
  let d := α - β
  have hd : 0 < d := sub_pos.mpr h
  rw [observerTransientFactor, if_pos rfl]
  calc
    t * Real.exp (-α * t) = (d⁻¹ * ((d * t) * Real.exp (-(d * t)))) * Real.exp (-β * t) := by
      rw [← mul_assoc d⁻¹, inv_mul_cancel_left₀ hd.ne', mul_assoc, ← Real.exp_add,
        show -(d * t) + -β * t = -α * t by dsimp [d]; ring]
    _ ≤ (d⁻¹ * Real.exp (-1)) * Real.exp (-β * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one _) (inv_nonneg.mpr hd.le)) (Real.exp_pos _).le
    _ = _ := by
      change (d⁻¹ * Real.exp (-1)) * Real.exp (-β * t) = (1 / (Real.exp 1 * d)) * Real.exp (-β * t)
      rw [Real.exp_neg]
      field_simp [hd.ne', Real.exp_ne_zero]

variable {n : ℕ}

private theorem continuous_transient_mulVec (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hF : Continuous F) (v : Fin n → ℝ) :
    Continuous (fun s => WithLp.toLp 2 (F s *ᵥ v)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finset_sum _ fun j _ =>
    (((continuous_apply j).comp (continuous_apply i)).comp hF).mul continuous_const

/-- The autonomous observer error serves as the input to the state equation.
Math Workspace anchor: h-f93608fae411b7c0. -/
def observerTransientError (Fo : Matrix (Fin n) (Fin n) ℝ) (e₀ : Fin n → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (exp (s • Fo) *ᵥ e₀)

private theorem observer_transient_error_memLp (Fo : Matrix (Fin n) (Fin n) ℝ)
    (e₀ : Fin n → ℝ) (t : ℝ) : MemLp (observerTransientError Fo e₀) 2 (volume.restrict (Ioc 0 t)) := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hE : Continuous (fun s : ℝ => exp (s • Fo)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hc : Continuous (observerTransientError Fo e₀) := continuous_transient_mulVec _ hE e₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc (0 : ℝ) t))
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
  exact hC s ⟨hs.1.le, hs.2⟩

/-- Every solution of the autonomous observer error equation agrees with the homogeneous exponential.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_error_eq (Fo : Matrix (Fin n) (Fin n) ℝ) (e₀ : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (e : ℝ → Fin n → ℝ)
    (he : IsContinuousControlSolution Fo (0 : Matrix (Fin n) (Fin n) ℝ) t e₀ 0 e) :
    EqOn e (fun s => WithLp.ofLp (observerTransientError Fo e₀ s)) (Icc 0 t) := by
  let Z : Matrix (Fin n) (Fin n) ℝ := 0
  let u : ℝ → EuclideanSpace ℝ (Fin n) := 0
  have hu : MemLp u 2 (volume.restrict (Ioc 0 t)) := MemLp.zero
  intro s hs
  have hzero : horizonDisplacement Fo Z s u = 0 := by
    funext i
    simp [horizonDisplacement, Z]
  rw [continuousControlState_unique Fo Z t ht e₀ u hu e he hs,
    continuousControlState_formula Fo Z t ht e₀ u hu s hs, hzero, add_zero]
  rfl

variable (Fc Fo D : Matrix (Fin n) (Fin n) ℝ)

private theorem continuous_observer_convolution (e₀ : Fin n → ℝ) (t : ℝ) :
    Continuous (fun s : ℝ => WithLp.toLp 2 (((exp ((t-s) • Fc) * D) * exp (s • Fo)) *ᵥ e₀)) := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hC : Continuous (fun s : ℝ => exp ((t-s) • Fc)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hO : Continuous (fun s : ℝ => exp (s • Fo)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact continuous_transient_mulVec _ ((hC.mul continuous_const).mul hO) e₀

/-- Variation of constants applied to the state driven by the actual homogeneous error.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_state_formula (x₀ e₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hx : IsContinuousControlSolution Fc D t x₀ (observerTransientError Fo e₀) x) :
    WithLp.toLp 2 (x t) = WithLp.toLp 2 (exp (t • Fc) *ᵥ x₀) +
      ∫ s in 0..t, WithLp.toLp 2 (((exp ((t-s) • Fc) * D) * exp (s • Fo)) *ᵥ e₀) := by
  let u := observerTransientError Fo e₀
  let f (s : ℝ) := WithLp.toLp 2 (((exp ((t-s) • Fc) * D) * exp (s • Fo)) *ᵥ e₀)
  have hu := observer_transient_error_memLp Fo e₀ t
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hf : Continuous f := continuous_observer_convolution Fc Fo D e₀ t
  have hi (i : Fin n) : Integrable (fun s => f s i) (volume.restrict (Ioc 0 t)) :=
    (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hf)).intervalIntegrable (μ := volume) 0 t).1
  have hh : WithLp.toLp 2 (horizonDisplacement Fc D t u) = ∫ s in 0..t, f s := by
    rw [intervalIntegral.integral_of_le ht]
    apply WithLp.ofLp_injective 2
    funext i
    change horizonDisplacement Fc D t u i = (∫ s in Ioc 0 t, f s) i
    rw [MeasureTheory.eval_integral_piLp hi]
    simp only [horizonDisplacement, f, u, observerTransientError, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  rw [continuousControlState_unique Fc D t ht x₀ u hu x hx ht',
    continuousControlState_formula Fc D t ht x₀ u hu t ht', WithLp.toLp_add, hh]

/-- The observer error contribution satisfies the two-branch convolution estimate.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_transient_bound (x₀ e₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (Mc Mo αc αo : ℝ)
    (hc : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • Fc)‖ ≤ Mc * Real.exp (-αc * s))
    (ho : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • Fo)‖ ≤ Mo * Real.exp (-αo * s))
    (t : ℝ) (ht : 0 ≤ t) (hx : IsContinuousControlSolution Fc D t x₀ (observerTransientError Fo e₀) x) :
    ‖WithLp.toLp 2 (x t)‖ ≤ Mc * Real.exp (-αc * t) * ‖WithLp.toLp 2 x₀‖ +
      (Mc * Mo * ‖D‖ * ‖WithLp.toLp 2 e₀‖) * observerTransientFactor αc αo t := by
  let f (s : ℝ) := WithLp.toLp 2 (((exp ((t-s) • Fc) * D) * exp (s • Fo)) *ᵥ e₀)
  let Q := Mc * Mo * ‖D‖ * ‖WithLp.toLp 2 e₀‖
  let g (s : ℝ) := Q * Real.exp (-αc * (t-s) - αo * s)
  have hMc : 0 ≤ Mc := by
    have h0 := (norm_nonneg _).trans (hc 0 le_rfl)
    simpa only [mul_zero, Real.exp_zero, mul_one] using h0
  have hf : Continuous f := continuous_observer_convolution Fc Fo D e₀ t
  have hg : Continuous g := by unfold g; fun_prop
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : ‖f s‖ ≤ g s := by
    let C := exp ((t-s) • Fc)
    let O := exp (s • Fo)
    have hC : ‖C‖ ≤ Mc * Real.exp (-αc * (t-s)) := hc _ (sub_nonneg.mpr hs.2)
    have hO : ‖O‖ ≤ Mo * Real.exp (-αo * s) := ho s hs.1
    have hP : ‖(C * D) * O‖ ≤ (Mc * Real.exp (-αc * (t-s)) * ‖D‖) * (Mo * Real.exp (-αo * s)) :=
      calc
        _ ≤ ‖C * D‖ * ‖O‖ := norm_mul_le _ _
        _ ≤ (Mc * Real.exp (-αc * (t-s)) * ‖D‖) * (Mo * Real.exp (-αo * s)) := by
          refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
            hO (norm_nonneg _) (by positivity)
    calc
      ‖f s‖ ≤ ‖(C * D) * O‖ * ‖WithLp.toLp 2 e₀‖ :=
        Matrix.l2_opNorm_mulVec ((C * D) * O) (WithLp.toLp 2 e₀)
      _ ≤ ((Mc * Real.exp (-αc * (t-s)) * ‖D‖) * (Mo * Real.exp (-αo * s))) * ‖WithLp.toLp 2 e₀‖ :=
        mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = g s := by
        unfold g Q
        rw [show -αc * (t-s) - αo * s = -αc * (t-s) + -αo * s by ring, Real.exp_add]
        ring
  have hconv : ‖∫ s in 0..t, f s‖ ≤ Q * observerTransientFactor αc αo t := by
    calc
      _ ≤ ∫ s in 0..t, ‖f s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in 0..t, g s :=
        intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable (μ := volume) 0 t)
          (hg.intervalIntegrable (μ := volume) 0 t) hp
      _ = _ := by
        change (∫ s in 0..t, Q * Real.exp (-αc * (t-s) - αo * s)) = _
        rw [intervalIntegral.integral_const_mul, observer_transient_factor_integral]
  have hhom : ‖WithLp.toLp 2 (exp (t • Fc) *ᵥ x₀)‖ ≤
      Mc * Real.exp (-αc * t) * ‖WithLp.toLp 2 x₀‖ :=
    (Matrix.l2_opNorm_mulVec (exp (t • Fc)) (WithLp.toLp 2 x₀)).trans
      (mul_le_mul_of_nonneg_right (hc t ht) (norm_nonneg _))
  rw [observer_transient_state_formula Fc Fo D x₀ e₀ x t ht hx]
  exact (norm_add_le _ _).trans (add_le_add hhom hconv)

/-- The transient estimate for the actual state-feedback block, error block, and injection gain.
Math Workspace anchor: h-f93608fae411b7c0. -/
theorem observer_feedback_transient_bound {m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (x₀ e₀ : Fin n → ℝ) (x e : ℝ → Fin n → ℝ) (Mc Mo αc αo : ℝ)
    (hc : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • (A - B * K))‖ ≤ Mc * Real.exp (-αc * s))
    (ho : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • (A - L * C))‖ ≤ Mo * Real.exp (-αo * s))
    (t : ℝ) (ht : 0 ≤ t)
    (he : IsContinuousControlSolution (A - L * C) (0 : Matrix (Fin n) (Fin n) ℝ) t e₀ 0 e)
    (hx : IsContinuousControlSolution (A - B * K) (B * K) t x₀ (fun s => WithLp.toLp 2 (e s)) x) :
    ‖WithLp.toLp 2 (x t)‖ ≤ Mc * Real.exp (-αc * t) * ‖WithLp.toLp 2 x₀‖ +
      (Mc * Mo * ‖B * K‖ * ‖WithLp.toLp 2 e₀‖) * observerTransientFactor αc αo t := by
  have herror := observer_transient_error_eq (A - L * C) e₀ t ht e he
  apply observer_transient_bound (A - B * K) (A - L * C) (B * K) x₀ e₀ x Mc Mo αc αo hc ho t ht
  refine ⟨hx.1, hx.2.1, ?_⟩
  filter_upwards [hx.2.2] with s hdx hs
  have hs' : s ∈ Icc 0 t := by simpa only [uIcc_of_le ht] using hs
  have heq : e s = WithLp.ofLp (observerTransientError (A - L * C) e₀ s) := herror hs'
  rw [← heq]
  exact hdx hs

end

end MathLibrary.MathematicalControl
