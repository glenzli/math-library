import MathLibrary.Probability.SufficientStatistics.FiniteCriterion
import MathLibrary.Probability.ConditionalExpectation.Risk
import MathLibrary.Probability.Estimation.SampleMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability.SufficientStatistics

open MathLibrary.Probability.Estimation

noncomputable section

variable {Ω A Θ : Type*} [Fintype Ω] [DecidableEq A]

/-- Average a fixed rule using the parameter-free group table. -/
def FiberTable.average {S : Ω → A} (K : FiberTable S) (T : Ω → ℝ) (s : A) : ℝ :=
  ∑ x ∈ fiber S s, K.entry s x * T x

theorem FiberTable.average_of_statistic {S : Ω → A} (K : FiberTable S) (u : A → ℝ) (x : Ω) :
    K.average (u ∘ S) (S x) = u (S x) := by
  have hGroup : (fiber S (S x)).Nonempty := ⟨x, (mem_fiber S (S x) x).mpr rfl⟩
  calc
    _ = ∑ y ∈ fiber S (S x), K.entry (S x) y * u (S x) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [(mem_fiber S (S x) y).mp hy]
    _ = _ := by rw [← Finset.sum_mul, K.normalized (S x) hGroup, one_mul]

theorem FiberTable.weighted_row {S : Ω → A} {laws : Θ → PMF Ω} {K : FiberTable S}
    (hK : K.agreesWith laws) (T : Ω → ℝ) (θ : Θ) (s : A) :
    (∑ x ∈ fiber S s, mass (laws θ) x * T x) = fiberMass (laws θ) S s * K.average T s := by
  rw [FiberTable.average, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [FiberTable.mass_eq hK θ ((mem_fiber S s x).mp hx), mul_assoc]

variable [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Almost-sure statements on a PMF are exactly statements on its positive-mass records. -/
theorem pmf_ae_iff {p : PMF Ω} {P : Ω → Prop} :
    (∀ᵐ x ∂p.toMeasure, P x) ↔ ∀ x, 0 < mass p x → P x := by
  rw [ae_iff, p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete, Set.disjoint_left]
  constructor
  · intro h x hx
    by_contra hP
    exact h ((p.mem_support_iff x).mpr ((mass_pos_iff p x).mp hx)) hP
  · intro h x hx j
    exact j (h x ((mass_pos_iff p x).mpr ((p.mem_support_iff x).mp hx)))

/-- Zero mean under every parameter forces zero at each statistic value used by any parameter. -/
def Complete (laws : Θ → PMF Ω) (S : Ω → A) : Prop :=
  ∀ b : A → ℝ, (∀ θ, (∫ x, b (S x) ∂(laws θ).toMeasure) = 0) →
    ∀ s, (∃ θ, 0 < fiberMass (laws θ) S s) → b s = 0

theorem complete_iff_ae_zero (laws : Θ → PMF Ω) (S : Ω → A) :
    Complete laws S ↔ ∀ b : A → ℝ, (∀ θ, (∫ x, b (S x) ∂(laws θ).toMeasure) = 0) →
      ∀ θ, ∀ᵐ x ∂(laws θ).toMeasure, b (S x) = 0 := by
  constructor
  · intro h b hb θ
    exact pmf_ae_iff.mpr (fun x hx ↦ h b hb (S x)
      ⟨θ, hx.trans_le (mass_le_fiberMass (laws θ) S rfl)⟩)
  · rintro h b hb s ⟨θ,hs⟩
    by_contra hz
    have hZero : fiberMass (laws θ) S s = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      refine le_antisymm (le_of_not_gt (fun hPos ↦ hz ?_)) (mass_nonneg _ _)
      simpa only [(mem_fiber S s x).mp hx] using pmf_ae_iff.mp (h b hb θ) x hPos
    exact hs.ne' hZero

variable [Fintype A]

private theorem integral_fiber_sum (p : PMF Ω) (S : Ω → A) (T : Ω → ℝ) (H : A → ℝ) :
    (∫ x, H (S x) * T x ∂p.toMeasure) =
      ∑ s, H s * ∑ x ∈ fiber S s, mass p x * T x := by
  rw [PMF.integral_eq_sum, ← Finset.sum_fiberwise Finset.univ S]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxs : S x = s := (mem_fiber S s x).mp hx
  simp only [hxs, smul_eq_mul, mass]
  ring

theorem FiberTable.average_preserves_weighted_mean {S : Ω → A} {laws : Θ → PMF Ω}
    {K : FiberTable S} (hK : K.agreesWith laws) (T : Ω → ℝ) (θ : Θ) (H : A → ℝ) :
    (∫ x, H (S x) * K.average T (S x) ∂(laws θ).toMeasure) =
      ∫ x, H (S x) * T x ∂(laws θ).toMeasure := by
  rw [integral_fiber_sum, integral_fiber_sum]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (fun y ↦ H s * y) ?_
  rw [FiberTable.weighted_row hK T θ s, fiberMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(mem_fiber S s x).mp hx]

theorem FiberTable.average_preserves_mean {S : Ω → A} {laws : Θ → PMF Ω}
    {K : FiberTable S} (hK : K.agreesWith laws) (T : Ω → ℝ) (θ : Θ) :
    (∫ x, K.average T (S x) ∂(laws θ).toMeasure) = ∫ x, T x ∂(laws θ).toMeasure := by
  simpa only [one_mul] using K.average_preserves_weighted_mean hK T θ (fun _ ↦ 1)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The same average represents conditional expectation for each law separately. -/
theorem FiberTable.average_ae_eq_condExp {S : Ω → A} {laws : Θ → PMF Ω} {K : FiberTable S}
    (hK : K.agreesWith laws) (T : Ω → ℝ) (θ : Θ) :
    (K.average T ∘ S) =ᵐ[(laws θ).toMeasure]
      (laws θ).toMeasure[T | MeasurableSpace.comap S ‹MeasurableSpace A›] := by
  have hm : MeasurableSpace.comap S ‹MeasurableSpace A› ≤ mΩ :=
    (Measurable.of_discrete (f := S)).comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ ?_
  · intro e he _
    obtain ⟨u,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp he
    let H : A → ℝ := u.indicator (fun _ ↦ 1)
    have hI (f : Ω → ℝ) : (fun x ↦ H (S x) * f x) = (S ⁻¹' u).indicator f := by
      funext x
      by_cases hx : S x ∈ u <;> simp [H,hx]
    have hTest := K.average_preserves_weighted_mean hK T θ H
    change (∫ x, H (S x) * (K.average T ∘ S) x ∂(laws θ).toMeasure) = _ at hTest
    rw [hI (K.average T ∘ S), hI T, integral_indicator (Measurable.of_discrete hu),
      integral_indicator (Measurable.of_discrete hu)] at hTest
    exact hTest
  · have hS : Measurable[MeasurableSpace.comap S ‹MeasurableSpace A›] S :=
      fun u hu ↦ ⟨u,hu,rfl⟩
    exact (Measurable.of_discrete.comp hS).stronglyMeasurable.aestronglyMeasurable

/-- Finite Rao–Blackwell compares the risks for any fixed target, including biased rules. -/
theorem rao_blackwell {S : Ω → A} {laws : Θ → PMF Ω} {K : FiberTable S}
    (hK : K.agreesWith laws) (T : Ω → ℝ) (θ : Θ) (c : ℝ) :
    let μ := (laws θ).toMeasure
    let V := K.average T ∘ S
    (∫ x, V x ∂μ) = (∫ x, T x ∂μ) ∧
      estimatorMSE μ T c - estimatorMSE μ V c = (∫ x, (T x - V x)^2 ∂μ) ∧
      estimatorMSE μ V c ≤ estimatorMSE μ T c ∧
      (estimatorMSE μ T c = estimatorMSE μ V c ↔ T =ᵐ[μ] V) := by
  let μ := (laws θ).toMeasure
  let V := K.average T ∘ S
  have hm : MeasurableSpace.comap S ‹MeasurableSpace A› ≤ mΩ :=
    (Measurable.of_discrete (f := S)).comap_le
  have hV : V =ᵐ[μ] μ[T | MeasurableSpace.comap S ‹MeasurableSpace A›] :=
    K.average_ae_eq_condExp hK T θ
  have hT : MemLp T 2 μ := MemLp.of_discrete
  have hc : MemLp (fun _ : Ω ↦ c) 2 μ := MemLp.of_discrete
  have hLoss := (conditional_mean_squared_loss (μ := μ) hm hT hc
    stronglyMeasurable_const.aestronglyMeasurable).1
  have hLossV : estimatorMSE μ T c =
      (∫ x, (T x - V x)^2 ∂μ) + estimatorMSE μ V c := by
    have h₁ : (∫ x, (T x - V x)^2 ∂μ) =
        ∫ x, (T x - (μ[T | MeasurableSpace.comap S ‹MeasurableSpace A›]) x)^2 ∂μ :=
      integral_congr_ae (by filter_upwards [hV] with x hx; rw [hx])
    have h₂ : (∫ x, (V x-c)^2 ∂μ) =
        ∫ x, ((μ[T | MeasurableSpace.comap S ‹MeasurableSpace A›]) x-c)^2 ∂μ :=
      integral_congr_ae (by filter_upwards [hV] with x hx; rw [hx])
    exact hLoss.trans (congrArg₂ (· + ·) h₁.symm h₂.symm)
  have hNonneg : 0 ≤ ∫ x, (T x - V x)^2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨K.average_preserves_mean hK T θ, sub_eq_of_eq_add hLossV, ?_, ?_⟩
  · change estimatorMSE μ V c ≤ estimatorMSE μ T c
    linarith
  change estimatorMSE μ T c = estimatorMSE μ V c ↔ T =ᵐ[μ] V
  constructor
  · intro he
    have hZero : (∫ x, (T x - V x)^2 ∂μ) = 0 := by linarith
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (T x - V x)) Integrable.of_finite).mp hZero
    filter_upwards [h] with x hx
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx)
  · intro h
    have hZero : (∫ x, (T x - V x)^2 ∂μ) = 0 := by
      rw [← integral_zero Ω ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      simp [hx]
    linarith

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem rao_blackwell_unbiased {S : Ω → A} {laws : Θ → PMF Ω} {K : FiberTable S}
    (hK : K.agreesWith laws) {T : Ω → ℝ} {g : Θ → ℝ}
    (hT : UnbiasedFor (fun θ ↦ (laws θ).toMeasure) T g) :
    UnbiasedFor (fun θ ↦ (laws θ).toMeasure) (K.average T ∘ S) g := by
  intro θ
  change (∫ x, K.average T (S x) ∂(laws θ).toMeasure) - g θ = 0
  rw [K.average_preserves_mean hK T θ]
  exact hT θ

/-- Finite Lehmann–Scheffé gives the exact pointwise variance gap and the almost-sure
 condition for equality. Completeness compares the two parameter-free conditional averages. -/
theorem lehmann_scheffe {S : Ω → A} {laws : Θ → PMF Ω} {K : FiberTable S}
    (hK : K.agreesWith laws) (hC : Complete laws S) {T : Ω → ℝ} {g : Θ → ℝ}
    (hT : UnbiasedFor (fun θ ↦ (laws θ).toMeasure) T g) :
    let V := K.average T ∘ S
    UnbiasedFor (fun θ ↦ (laws θ).toMeasure) V g ∧
      ∀ U : Ω → ℝ, UnbiasedFor (fun θ ↦ (laws θ).toMeasure) U g → ∀ θ : Θ,
        let μ := (laws θ).toMeasure
        Var[U; μ] - Var[V; μ] = (∫ x, (U x - V x)^2 ∂μ) ∧
          Var[V; μ] ≤ Var[U; μ] ∧ (Var[U; μ] = Var[V; μ] ↔ U =ᵐ[μ] V) := by
  let V := K.average T ∘ S
  have hV := rao_blackwell_unbiased hK hT
  refine ⟨hV, ?_⟩
  intro U hU θ
  let W := K.average U ∘ S
  let μ := (laws θ).toMeasure
  have hW := rao_blackwell_unbiased hK hU
  have hEq : W =ᵐ[μ] V := by
    apply (complete_iff_ae_zero laws S).mp hC (fun s ↦ K.average U s - K.average T s) ?_ θ |>.mono
    · intro x hx
      exact sub_eq_zero.mp hx
    · intro η
      have hVa := sub_eq_zero.mp (hV η)
      have hWa := sub_eq_zero.mp (hW η)
      change ∫ x, W x - V x ∂(laws η).toMeasure = 0
      rw [integral_sub Integrable.of_finite Integrable.of_finite, hVa, hWa, sub_self]
  have hv (R : Ω → ℝ) (hR : UnbiasedFor (fun η ↦ (laws η).toMeasure) R g) :
      estimatorMSE μ R (g θ) = Var[R; μ] := by
    rw [estimatorMSE_eq_variance_add_bias_sq μ R (g θ) MemLp.of_discrete, hR θ, zero_pow (by decide), add_zero]
  obtain ⟨_, hgap, hle, hOnly⟩ := rao_blackwell hK U θ (g θ)
  have hVar := variance_congr hEq
  have hD : (∫ x, (U x - W x)^2 ∂μ) = ∫ x, (U x - V x)^2 ∂μ :=
    integral_congr_ae (by filter_upwards [hEq] with x hx; rw [hx])
  change estimatorMSE μ U (g θ) - estimatorMSE μ W (g θ) = _ at hgap
  change estimatorMSE μ W (g θ) ≤ estimatorMSE μ U (g θ) at hle
  change (estimatorMSE μ U (g θ) = estimatorMSE μ W (g θ) ↔ U =ᵐ[μ] W) at hOnly
  rw [hv U hU, hv W hW, hVar, hD] at hgap
  rw [hv U hU, hv W hW, hVar] at hle hOnly
  refine ⟨hgap, hle, hOnly.trans ⟨fun h ↦ h.trans hEq, fun h ↦ h.trans hEq.symm⟩⟩

/-- A fixed unbiased function of a complete sufficient statistic is already optimal. -/
theorem unbiased_statistic_min_variance {S : Ω → A} {laws : Θ → PMF Ω} {K : FiberTable S}
    (hK : K.agreesWith laws) (hC : Complete laws S) {v : A → ℝ} {g : Θ → ℝ}
    (hv : UnbiasedFor (fun θ ↦ (laws θ).toMeasure) (v ∘ S) g)
    {U : Ω → ℝ} (hU : UnbiasedFor (fun θ ↦ (laws θ).toMeasure) U g) (θ : Θ) :
    Var[v ∘ S; (laws θ).toMeasure] ≤ Var[U; (laws θ).toMeasure] := by
  have hSame : K.average (v ∘ S) ∘ S = v ∘ S := funext (K.average_of_statistic v)
  have hCompare := (lehmann_scheffe hK hC hv).2 U hU θ
  simpa only [hSame] using hCompare.2.1

end
end MathLibrary.Probability.SufficientStatistics
