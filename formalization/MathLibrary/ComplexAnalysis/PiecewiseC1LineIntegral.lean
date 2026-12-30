import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Piecewise smooth complex curves, their integrals, and primitives -/

namespace MathLibrary.ComplexAnalysis

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Topology

/-- A finite subdivision of `[a,b]` into closed intervals on which the curve is `C¹`.
Only `node 0` through `node count` are used. -/
structure C1CurveSubdivision (γ : ℝ → ℂ) (a b : ℝ) where
  count : ℕ
  node : ℕ → ℝ
  start : node 0 = a
  finish : node count = b
  increasing : StrictMonoOn node (Iic count)
  continuous : ContinuousOn γ (Icc a b)
  smooth : ∀ i < count, ContDiffOn ℝ 1 γ (Icc (node i) (node (i + 1)))

/-- A piecewise `C¹` curve on a nontrivial interval, with direction of increasing parameter. -/
def IsPiecewiseC1CurveOn (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ Nonempty (C1CurveSubdivision γ a b)

/-- The trace of the curve on its closed parameter interval. -/
def complexCurveTrace (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ := γ '' Icc a b

/-- A curve is closed if its two endpoints agree. -/
def IsClosedComplexCurveOn (γ : ℝ → ℂ) (a b : ℝ) : Prop := γ a = γ b

/-- The length of the curve is the integral of its speed. -/
noncomputable def complexCurveLength (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv γ t‖

/-- The complex line integral pairs the integrand with the complex velocity. -/
noncomputable def complexLineIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t

variable {γ : ℝ → ℂ} {a b : ℝ}

private theorem C1CurveSubdivision.step_lt (p : C1CurveSubdivision γ a b) {k : ℕ} (hk : k < p.count) :
    p.node k < p.node (k + 1) :=
  p.increasing hk.le (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)

private theorem C1CurveSubdivision.piece_subset (p : C1CurveSubdivision γ a b) {k : ℕ} (hk : k < p.count) :
    Icc (p.node k) (p.node (k + 1)) ⊆ Icc a b := by
  have hlo : p.node 0 ≤ p.node k := p.increasing.monotoneOn (Nat.zero_le p.count) hk.le (Nat.zero_le k)
  have hhi : p.node (k + 1) ≤ p.node p.count :=
    p.increasing.monotoneOn (Nat.succ_le_of_lt hk) (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hk)
  rw [p.start] at hlo
  rw [p.finish] at hhi
  exact fun _ ht => ⟨hlo.trans ht.1, ht.2.trans hhi⟩

private theorem C1CurveSubdivision.continuousOn_velocity (p : C1CurveSubdivision γ a b) {k : ℕ}
    (hk : k < p.count) :
    ContinuousOn (derivWithin γ (Icc (p.node k) (p.node (k + 1)))) (Icc (p.node k) (p.node (k + 1))) :=
  (p.smooth k hk).continuousOn_derivWithin (uniqueDiffOn_Icc (p.step_lt hk)) le_rfl

private theorem C1CurveSubdivision.velocity_eq_ae (p : C1CurveSubdivision γ a b) {k : ℕ}
    (hk : k < p.count) : deriv γ =ᵐ[volume.restrict (uIoc (p.node k) (p.node (k + 1)))]
      derivWithin γ (Icc (p.node k) (p.node (k + 1))) := by
  rw [uIoc_of_le (p.step_lt hk).le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

private theorem C1CurveSubdivision.integral_pieces {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : C1CurveSubdivision γ a b) (G : ℝ → ℂ → E)
    (hG : ∀ k < p.count, ContinuousOn
      (fun t => G t (derivWithin γ (Icc (p.node k) (p.node (k + 1))) t)) (Icc (p.node k) (p.node (k + 1)))) :
    IntervalIntegrable (fun t => G t (deriv γ t)) volume a b ∧
      (∫ t in a..b, G t (deriv γ t)) = ∑ k ∈ Finset.range p.count,
        ∫ t in p.node k..p.node (k + 1), G t (derivWithin γ (Icc (p.node k) (p.node (k + 1))) t) := by
  have heq (k : ℕ) (hk : k < p.count) :
      (fun t => G t (deriv γ t)) =ᵐ[volume.restrict (uIoc (p.node k) (p.node (k + 1)))]
        fun t => G t (derivWithin γ (Icc (p.node k) (p.node (k + 1))) t) :=
    (p.velocity_eq_ae hk).mono fun t ht => congrArg (G t) ht
  have hp (k : ℕ) (hk : k < p.count) :
      IntervalIntegrable (fun t => G t (deriv γ t)) volume (p.node k) (p.node (k + 1)) :=
    ((hG k hk).intervalIntegrable_of_Icc (p.step_lt hk).le).congr_ae (heq k hk).symm
  refine ⟨by simpa only [p.start, p.finish] using IntervalIntegrable.trans_iterate hp, ?_⟩
  calc
    (∫ t in a..b, G t (deriv γ t)) = ∑ k ∈ Finset.range p.count,
        ∫ t in p.node k..p.node (k + 1), G t (deriv γ t) := by
      simpa only [p.start, p.finish] using (sum_integral_adjacent_intervals hp).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact integral_congr_ae_restrict (heq k (Finset.mem_range.mp hk))

/-- The length is the sum of the one-sided speed integrals for any valid subdivision. -/
theorem complexCurveLength_subdivision (p : C1CurveSubdivision γ a b) :
    IntervalIntegrable (fun t => ‖deriv γ t‖) volume a b ∧
      complexCurveLength γ a b = ∑ k ∈ Finset.range p.count,
        ∫ t in p.node k..p.node (k + 1), ‖derivWithin γ (Icc (p.node k) (p.node (k + 1))) t‖ :=
  p.integral_pieces (fun _ v => ‖v‖) fun _ hk => (p.continuousOn_velocity hk).norm

private theorem C1CurveSubdivision.continuousOn_pullback (p : C1CurveSubdivision γ a b)
    {f : ℂ → ℂ} (hf : ContinuousOn f (complexCurveTrace γ a b)) : ContinuousOn (f ∘ γ) (Icc a b) :=
  hf.comp p.continuous (fun _ ht => mem_image_of_mem γ ht)

private theorem C1CurveSubdivision.continuousOn_lineIntegrand (p : C1CurveSubdivision γ a b)
    {f : ℂ → ℂ} (hf : ContinuousOn f (complexCurveTrace γ a b)) {k : ℕ} (hk : k < p.count) :
    ContinuousOn (fun t => f (γ t) * derivWithin γ (Icc (p.node k) (p.node (k + 1))) t)
      (Icc (p.node k) (p.node (k + 1))) :=
  ((p.continuousOn_pullback hf).mono (p.piece_subset hk)).mul (p.continuousOn_velocity hk)

/-- The integral is the sum of the one-sided derivative integrals for any valid subdivision.
Thus both the length and the line integral agree for two different subdivisions. -/
theorem complexLineIntegral_subdivision (p : C1CurveSubdivision γ a b) {f : ℂ → ℂ}
    (hf : ContinuousOn f (complexCurveTrace γ a b)) :
    IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b ∧
      complexLineIntegral f γ a b = ∑ k ∈ Finset.range p.count,
        ∫ t in p.node k..p.node (k + 1), f (γ t) * derivWithin γ (Icc (p.node k) (p.node (k + 1))) t :=
  p.integral_pieces (fun t v => f (γ t) * v) fun _ hk => p.continuousOn_lineIntegrand hf hk

/-- The complex integral is obtained by integrating its real and imaginary components. -/
theorem complexLineIntegral_components (hγ : IsPiecewiseC1CurveOn γ a b) {f : ℂ → ℂ}
    (hf : ContinuousOn f (complexCurveTrace γ a b)) :
    (complexLineIntegral f γ a b).re = (∫ t in a..b, (f (γ t) * deriv γ t).re) ∧
      (complexLineIntegral f γ a b).im = (∫ t in a..b, (f (γ t) * deriv γ t).im) := by
  obtain ⟨p⟩ := hγ.2
  have hi := (complexLineIntegral_subdivision p hf).1
  exact ⟨(Complex.reCLM.intervalIntegral_comp_comm hi).symm, (Complex.imCLM.intervalIntegral_comp_comm hi).symm⟩

/-- Math Workspace anchor: h-1f5e821931076b70
The ML inequality on an arbitrary piecewise `C¹` curve. -/
theorem norm_complexLineIntegral_le_mul_length (hγ : IsPiecewiseC1CurveOn γ a b) {f : ℂ → ℂ}
    (hf : ContinuousOn f (complexCurveTrace γ a b)) {M : ℝ} (hM : ∀ t ∈ Icc a b, ‖f (γ t)‖ ≤ M) :
    ‖complexLineIntegral f γ a b‖ ≤ M * complexCurveLength γ a b := by
  obtain ⟨hab, ⟨p⟩⟩ := hγ
  have hnorm := (complexLineIntegral_subdivision p hf).1.norm
  have hspeed := (complexCurveLength_subdivision p).1.const_mul M
  calc
    ‖complexLineIntegral f γ a b‖ ≤ ∫ t in a..b, ‖f (γ t) * deriv γ t‖ :=
      norm_integral_le_integral_norm hab.le
    _ ≤ ∫ t in a..b, M * ‖deriv γ t‖ := by
      refine integral_mono_on hab.le hnorm hspeed fun t ht => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)
    _ = M * complexCurveLength γ a b := integral_const_mul M _

/-- Math Workspace anchor: h-1f5e821931076b70
The bound can use the attained maximum of the integrand norm along the curve. -/
theorem complexLineIntegral_exists_max_bound (hγ : IsPiecewiseC1CurveOn γ a b) {f : ℂ → ℂ}
    (hf : ContinuousOn f (complexCurveTrace γ a b)) :
    ∃ t ∈ Icc a b, (∀ s ∈ Icc a b, ‖f (γ s)‖ ≤ ‖f (γ t)‖) ∧
      ‖complexLineIntegral f γ a b‖ ≤ ‖f (γ t)‖ * complexCurveLength γ a b := by
  obtain ⟨p⟩ := hγ.2
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hγ.1.le)
    (p.continuousOn_pullback hf).norm
  have hbound : ∀ s ∈ Icc a b, ‖f (γ s)‖ ≤ ‖f (γ t)‖ := by
    simpa only [IsMaxOn, IsMaxFilter, eventually_principal, Function.comp_apply] using hmax
  exact ⟨t, ht, hbound, norm_complexLineIntegral_le_mul_length hγ hf hbound⟩

/-- The difference quotient on an open domain characterizes the complex derivative there. -/
theorem hasDerivAt_iff_complex_slope_on_open {F : ℂ → ℂ} {U : Set ℂ} {z L : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) :
    HasDerivAt F L z ↔ Tendsto (fun w => (F w - F z) / (w - z)) (𝓝[U \ {z}] z) (𝓝 L) := by
  calc
    HasDerivAt F L z ↔ HasDerivWithinAt F L U z :=
      ⟨HasDerivAt.hasDerivWithinAt, fun h => h.hasDerivAt (hU.mem_nhds hz)⟩
    _ ↔ _ := by simp only [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field]

/-- A primitive is complex differentiable on the open domain, with the specified derivative. -/
theorem complexPrimitiveOn_iff {F f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    (∀ z ∈ U, HasDerivAt F (f z) z) ↔ DifferentiableOn ℂ F U ∧ EqOn (deriv F) f U := by
  constructor
  · intro h
    exact ⟨fun z hz => (h z hz).differentiableAt.differentiableWithinAt, fun z hz => (h z hz).deriv⟩
  · rintro ⟨hdiff, heq⟩ z hz
    rw [← heq hz]
    exact ((hdiff z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt

/-- The difference quotient error with its zero value at the base point, as in (2.1). -/
noncomputable def complexDerivativeQuotientError (F : ℂ → ℂ) (z L w : ℂ) : ℂ :=
  if w = z then 0 else (F w - F z) / (w - z) - L

/-- The increment factorization also holds when the increment vanishes. -/
theorem complexDerivativeQuotientError_factor (F : ℂ → ℂ) (z L w : ℂ) :
    F w - F z = (L + complexDerivativeQuotientError F z L w) * (w - z) := by
  by_cases hw : w = z
  · subst w
    simp
  · calc
      F w - F z = ((F w - F z) / (w - z)) * (w - z) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hw)).symm
      _ = (L + complexDerivativeQuotientError F z L w) * (w - z) := by
        rw [complexDerivativeQuotientError, if_neg hw]
        congr 1
        ring

/-- The quotient error in (2.1) tends to zero, including its assigned base-point value. -/
theorem tendsto_complexDerivativeQuotientError {F : ℂ → ℂ} {z L : ℂ} (hF : HasDerivAt F L z) :
    Tendsto (complexDerivativeQuotientError F z L) (𝓝 z) (𝓝 0) := by
  have hlim : Tendsto (fun w => (F w - F z) / (w - z) - L) (𝓝[≠] z) (𝓝 0) := by
    simpa only [slope_fun_def_field, sub_self] using hF.tendsto_slope.sub_const L
  have hpunctured : Tendsto (complexDerivativeQuotientError F z L) (𝓝[≠] z) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    exact (if_neg hw).symm
  have hc : ContinuousAt (complexDerivativeQuotientError F z L) z :=
    continuousAt_iff_punctured_nhds.mpr (by simpa only [complexDerivativeQuotientError, if_pos rfl] using hpunctured)
  simpa only [complexDerivativeQuotientError, if_pos rfl] using hc.tendsto

/-- Math Workspace anchor: h-8f1b6850e1923df5
The integral of a complex derivative along a piecewise `C¹` curve is the difference of endpoint values. -/
theorem complexLineIntegral_eq_primitive_endpoints (hγ : IsPiecewiseC1CurveOn γ a b) {F f : ℂ → ℂ} {U : Set ℂ}
    (hγU : MapsTo γ (Icc a b) U) (hf : ContinuousOn f U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    complexLineIntegral f γ a b = F (γ b) - F (γ a) := by
  obtain ⟨p⟩ := hγ.2
  have htrace : ContinuousOn f (complexCurveTrace γ a b) := hf.mono (mapsTo_iff_image_subset.mp hγU)
  have hcontF : ContinuousOn F U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (F ∘ γ) (Icc a b) := hcontF.comp p.continuous hγU
  have hpiece (k : ℕ) (hk : k < p.count) :
      (∫ t in p.node k..p.node (k + 1), f (γ t) * derivWithin γ (Icc (p.node k) (p.node (k + 1))) t) =
        F (γ (p.node (k + 1))) - F (γ (p.node k)) := by
    refine integral_eq_sub_of_hasDerivAt_of_le (p.step_lt hk).le (hcont.mono (p.piece_subset hk)) ?_
      ((p.continuousOn_lineIntegrand htrace hk).intervalIntegrable_of_Icc (p.step_lt hk).le)
    intro t ht
    have htm := Ioo_subset_Icc_self ht
    have hγt := (p.smooth k hk).differentiableOn_one t htm
    have hvel := hγt.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hF (γ t) (hγU (p.piece_subset hk htm))).comp t hvel
  rw [(complexLineIntegral_subdivision p htrace).2]
  calc
    _ = ∑ k ∈ Finset.range p.count, (F (γ (p.node (k + 1))) - F (γ (p.node k))) :=
      Finset.sum_congr rfl fun k hk => hpiece k (Finset.mem_range.mp hk)
    _ = _ := by rw [Finset.sum_range_sub (fun k => F (γ (p.node k))), p.start, p.finish]

/-- Math Workspace anchor: h-8f1b6850e1923df5
A primitive has zero integral on a closed piecewise `C¹` curve. -/
theorem complexLineIntegral_eq_zero_of_closed_primitive (hγ : IsPiecewiseC1CurveOn γ a b)
    (hclosed : IsClosedComplexCurveOn γ a b) {F f : ℂ → ℂ} {U : Set ℂ}
    (hγU : MapsTo γ (Icc a b) U) (hf : ContinuousOn f U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    complexLineIntegral f γ a b = 0 := by
  change γ a = γ b at hclosed
  rw [complexLineIntegral_eq_primitive_endpoints hγ hγU hf hF, hclosed, sub_self]

end MathLibrary.ComplexAnalysis
