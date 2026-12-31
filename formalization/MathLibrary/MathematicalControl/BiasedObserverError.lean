import MathLibrary.MathematicalControl.LuenbergerObserverError
import MathLibrary.MathematicalControl.ObserverTransientEstimate
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Observer error under input mismatch and biased measurements

Subtracting the plant and observer equations leaves a forced stable equation.
The Euclidean estimate uses an almost everywhere bound on each disturbance.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n m p : ℕ}
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)

/-- The error equation's forcing due to the input discrepancy and the measurement bias.
Math Workspace anchor: h-6d52ebfe282226fd. -/
def observerBiasedForcing (u uhat : ℝ → Fin m → ℝ) (d : ℝ → Fin p → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (B *ᵥ (u s - uhat s) - L *ᵥ d s)

/-- Subtraction of the actual plant and observer vector fields gives both source disturbance terms.
Math Workspace anchor: h-6d52ebfe282226fd. -/
theorem observer_biased_error_rhs (x xhat : Fin n → ℝ) (u uhat : Fin m → ℝ) (d : Fin p → ℝ) :
    (A *ᵥ x + B *ᵥ u) - luenbergerObserverRhs A B C L xhat uhat (C *ᵥ x + d) =
      (A - L * C) *ᵥ (x - xhat) + (B *ᵥ (u - uhat) - L *ᵥ d) := by
  simp only [luenbergerObserverRhs, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec]
  abel

/-- The actual trajectory difference is a solution of the forced error equation.
Math Workspace anchor: h-6d52ebfe282226fd. -/
theorem observer_biased_error_solves (u uhat : ℝ → Fin m → ℝ) (d : ℝ → Fin p → ℝ)
    (x xhat : ℝ → Fin n → ℝ) (t : ℝ)
    (hx : IsContinuousControlSolution A B t (x 0) (fun s => WithLp.toLp 2 (u s)) x)
    (hach : AbsolutelyContinuousOnInterval xhat 0 t)
    (hh : ∀ᵐ s ∂volume, s ∈ uIcc 0 t →
      HasDerivAt xhat (luenbergerObserverRhs A B C L (xhat s) (uhat s) (C *ᵥ x s + d s)) s) :
    IsContinuousControlSolution (A - L * C) (1 : Matrix (Fin n) (Fin n) ℝ) t (x 0 - xhat 0)
      (observerBiasedForcing B L u uhat d) (fun s => x s - xhat s) := by
  refine ⟨hx.1.sub hach, rfl, ?_⟩
  filter_upwards [hx.2.2, hh] with s hs hhs hs'
  have hd := (hs hs').sub (hhs hs')
  rw [observer_biased_error_rhs] at hd
  simpa only [observerBiasedForcing, WithLp.ofLp_toLp, Matrix.one_mulVec] using hd

private theorem observer_forcing_measurable (F : Matrix (Fin n) (Fin n) ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (e : ℝ → Fin n → ℝ) (e₀ : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (he : IsContinuousControlSolution F (1 : Matrix (Fin n) (Fin n) ℝ) t e₀ z e) :
    AEStronglyMeasurable z (volume.restrict (Ioc 0 t)) := by
  let μ := volume.restrict (Ioc 0 t)
  have hc : ContinuousOn e (Ioc 0 t) := he.1.continuousOn.mono (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self)
  have hMe : AEStronglyMeasurable (fun s => F *ᵥ e s) μ :=
    F.mulVecLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      (hc.aestronglyMeasurable measurableSet_Ioc)
  have hDz : AEStronglyMeasurable (fun s => deriv e s - F *ᵥ e s) μ :=
    (aestronglyMeasurable_deriv e μ).sub hMe
  apply ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hDz).congr
  filter_upwards [ae_restrict_of_ae he.2.2, ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs ht'
  have hs' : s ∈ uIcc (0 : ℝ) t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self ht'
  simp only [(hs hs').deriv, Matrix.one_mulVec, add_sub_cancel_left, WithLp.toLp_ofLp]

private theorem observer_convolution_integrand_measurable (F : Matrix (Fin n) (Fin n) ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (μ : Measure ℝ) (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun s => WithLp.toLp 2 (exp ((t - s) • F) *ᵥ WithLp.ofLp (z s))) μ := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hF : Continuous (fun s : ℝ => exp ((t - s) • F)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hp : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      WithLp.toLp 2 (q.1 *ᵥ WithLp.ofLp q.2)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hp.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hz)

/-- A bounded forcing of a stable error block gives the variation-of-constants envelope.
Math Workspace anchor: h-6d52ebfe282226fd. -/
theorem observer_forced_error_bound (F : Matrix (Fin n) (Fin n) ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n))
    (e : ℝ → Fin n → ℝ) (e₀ : Fin n → ℝ) (M α G t : ℝ) (hM : 0 ≤ M) (hα : 0 < α) (ht : 0 ≤ t)
    (hF : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • F)‖ ≤ M * Real.exp (-α * s))
    (hz : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖z s‖ ≤ G)
    (he : IsContinuousControlSolution F (1 : Matrix (Fin n) (Fin n) ℝ) t e₀ z e) :
    ‖WithLp.toLp 2 (e t)‖ ≤ M * Real.exp (-α * t) * ‖WithLp.toLp 2 e₀‖ +
      M / α * (1 - Real.exp (-α * t)) * G := by
  let μ := volume.restrict (Ioc 0 t)
  let f (s : ℝ) := WithLp.toLp 2 (exp ((t-s) • F) *ᵥ WithLp.ofLp (z s))
  let g (s : ℝ) := (M * G) * Real.exp (-α * (t-s))
  have hzm := observer_forcing_measurable F z e e₀ t ht he
  have hzLp : MemLp z 2 μ := MemLp.of_bound hzm G hz
  have hfm : AEStronglyMeasurable f μ := observer_convolution_integrand_measurable F z t μ hzm
  have hg : Continuous g := by unfold g; fun_prop
  have hgi : Integrable g μ := (hg.intervalIntegrable (μ := volume) 0 t).1
  have hb : ∀ᵐ s ∂μ, ‖f s‖ ≤ g s := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc, hz] with s hs hzs
    calc
      ‖f s‖ ≤ ‖exp ((t-s) • F)‖ * ‖z s‖ := Matrix.l2_opNorm_mulVec _ (z s)
      _ ≤ (M * Real.exp (-α * (t-s))) * G :=
        mul_le_mul (hF (t-s) (sub_nonneg.mpr hs.2)) hzs (norm_nonneg _)
          (mul_nonneg hM (Real.exp_pos _).le)
      _ = g s := by unfold g; ring
  have hfi : Integrable f μ := hgi.mono' hfm hb
  have hh : WithLp.toLp 2 (horizonDisplacement F (1 : Matrix (Fin n) (Fin n) ℝ) t z) = ∫ s, f s ∂μ := by
    apply WithLp.ofLp_injective 2
    funext i
    change horizonDisplacement F (1 : Matrix (Fin n) (Fin n) ℝ) t z i = (∫ s, f s ∂μ) i
    rw [eval_integral_piLp (fun i => hfi.eval_piLp i)]
    simp only [horizonDisplacement, f, μ, Matrix.mul_one]
  have hscalar : (∫ s in 0..t, Real.exp (-α * (t-s))) = (1 - Real.exp (-α * t)) / α := by
    simpa [observerTransientFactor, hα.ne'] using observer_transient_factor_integral α 0 t
  have hconv : ‖∫ s, f s ∂μ‖ ≤ M / α * (1 - Real.exp (-α * t)) * G := by
    calc
      _ ≤ ∫ s, ‖f s‖ ∂μ := norm_integral_le_integral_norm f
      _ ≤ ∫ s, g s ∂μ := integral_mono_ae hfi.norm hgi hb
      _ = _ := by
        change (∫ s in Ioc 0 t, (M * G) * Real.exp (-α * (t-s))) = _
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, hscalar]
        ring
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  rw [continuousControlState_unique F 1 t ht e₀ z hzLp e he ht',
    continuousControlState_formula F 1 t ht e₀ z hzLp t ht', WithLp.toLp_add, hh]
  exact (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 e₀)).trans
    (mul_le_mul_of_nonneg_right (hF t ht) (norm_nonneg _))) hconv)

/-- The paired exercise bound in terms of the separate essential disturbance bounds.
Math Workspace anchor: h-6d52ebfe282226fd. -/
theorem observer_biased_error_bound (u uhat : ℝ → Fin m → ℝ) (d : ℝ → Fin p → ℝ)
    (x xhat : ℝ → Fin n → ℝ) (M α U D t : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (ht : 0 ≤ t)
    (hF : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • (A - L * C))‖ ≤ M * Real.exp (-α * s))
    (hu : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖WithLp.toLp 2 (u s - uhat s)‖ ≤ U)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖WithLp.toLp 2 (d s)‖ ≤ D)
    (hx : IsContinuousControlSolution A B t (x 0) (fun s => WithLp.toLp 2 (u s)) x)
    (hach : AbsolutelyContinuousOnInterval xhat 0 t)
    (hh : ∀ᵐ s ∂volume, s ∈ uIcc 0 t →
      HasDerivAt xhat (luenbergerObserverRhs A B C L (xhat s) (uhat s) (C *ᵥ x s + d s)) s) :
    ‖WithLp.toLp 2 (x t - xhat t)‖ ≤ M * Real.exp (-α * t) * ‖WithLp.toLp 2 (x 0 - xhat 0)‖ +
      M / α * (1 - Real.exp (-α * t)) * (‖B‖ * U + ‖L‖ * D) := by
  have hz : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖observerBiasedForcing B L u uhat d s‖ ≤ ‖B‖ * U + ‖L‖ * D := by
    filter_upwards [hu, hd] with s hus hds
    rw [observerBiasedForcing, WithLp.toLp_sub]
    exact (norm_sub_le _ _).trans (add_le_add
      ((Matrix.l2_opNorm_mulVec B (WithLp.toLp 2 (u s - uhat s))).trans (mul_le_mul_of_nonneg_left hus (norm_nonneg _)))
      ((Matrix.l2_opNorm_mulVec L (WithLp.toLp 2 (d s))).trans (mul_le_mul_of_nonneg_left hds (norm_nonneg _))))
  exact observer_forced_error_bound (A - L * C) (observerBiasedForcing B L u uhat d)
    (fun s => x s - xhat s) (x 0 - xhat 0) M α (‖B‖ * U + ‖L‖ * D) t (zero_le_one.trans hM) hα ht hF hz
    (observer_biased_error_solves A B C L u uhat d x xhat t hx hach hh)

/-- The Hurwitz condition provides the constants in the paired bound for every admissible signal.
Math Workspace anchor: h-6d52ebfe282226fd. -/
theorem observer_biased_error_bound_of_hurwitz (hn : 0 < n) (hFo : IsHurwitz (A - L * C)) :
    ∃ M ≥ 1, ∃ α > 0, ∀ (u uhat : ℝ → Fin m → ℝ) (d : ℝ → Fin p → ℝ)
      (x xhat : ℝ → Fin n → ℝ) (U D t : ℝ), 0 ≤ t →
      (∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖WithLp.toLp 2 (u s - uhat s)‖ ≤ U) →
      (∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖WithLp.toLp 2 (d s)‖ ≤ D) →
      IsContinuousControlSolution A B t (x 0) (fun s => WithLp.toLp 2 (u s)) x →
      AbsolutelyContinuousOnInterval xhat 0 t →
      (∀ᵐ s ∂volume, s ∈ uIcc 0 t →
        HasDerivAt xhat (luenbergerObserverRhs A B C L (xhat s) (uhat s) (C *ᵥ x s + d s)) s) →
      ‖WithLp.toLp 2 (x t - xhat t)‖ ≤ M * Real.exp (-α * t) * ‖WithLp.toLp 2 (x 0 - xhat 0)‖ +
        M / α * (1 - Real.exp (-α * t)) * (‖B‖ * U + ‖L‖ * D) := by
  obtain ⟨M, hM, α, hα, hF⟩ := (luenbergerObserver_error_decay_iff A C L hn).1 hFo
  exact ⟨M, hM, α, hα, fun u uhat d x xhat U D t ht hu hd hx hach hh =>
    observer_biased_error_bound A B C L u uhat d x xhat M α U D t hM hα ht hF hu hd hx hach hh⟩

end

end MathLibrary.MathematicalControl
