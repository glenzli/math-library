import MathLibrary.FunctionalAnalysis.Differentiation
import MathLibrary.FunctionalAnalysis.IntegralNorm
import MathLibrary.FunctionalAnalysis.Volterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The inverse of differentiation with zero initial value

The domain uses the sum of the supremum norms of the function and its
derivative. The primitive identifies it with the Banach space of continuous
functions and gives the two sharp constants in the text.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

local notation "IntervalFunction" => C(unitInterval, ℝ)
local notation "IntervalPair" => WithLp 1 (IntervalFunction × IntervalFunction)

/-- The first coordinate minus the primitive of the second coordinate. -/
noncomputable def unitIntervalPrimitiveResidual : IntervalPair →L[ℝ] IntervalFunction :=
  (WithLp.fstL 1 ℝ _ _) - (volterra ℝ).comp (WithLp.sndL 1 ℝ _ _)

/-- The graph of the primitive, with the function coordinate first. -/
noncomputable def unitIntervalZeroInitialGraph : Submodule ℝ IntervalPair :=
  unitIntervalPrimitiveResidual.ker

local notation "ZeroInitialDomain" => unitIntervalZeroInitialGraph

theorem mem_unitIntervalZeroInitialGraph_iff_primitive (p : IntervalPair) :
    p ∈ unitIntervalZeroInitialGraph ↔ p.fst = volterra ℝ p.snd := by
  change p.fst - volterra ℝ p.snd = 0 ↔ _
  exact sub_eq_zero

private theorem volterra_at_zero (g : IntervalFunction) : volterra ℝ g (0 : unitInterval) = 0 := by
  rw [volterra_apply]
  simp

private theorem hasDerivAt_extend_volterra (g : IntervalFunction) (t : unitInterval)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (extendUnitInterval (volterra ℝ g)) (g t) (t : ℝ) := by
  have hg := continuous_extendUnitInterval g
  have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (t : ℝ))
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [extendUnitInterval_apply_coe] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  change volterra ℝ g (projIcc 0 1 zero_le_one x) = _
  rw [volterra_apply, projIcc_of_mem zero_le_one hx']
  rfl

private theorem graph_value_eq_volterra (f : unitIntervalC1Graph ℝ) (h0 : f.val.fst 0 = 0) :
    f.val.fst = volterra ℝ f.val.snd := by
  have hf := continuous_extendUnitInterval f.val.fst
  have hg := continuous_extendUnitInterval f.val.snd
  have hzero : extendUnitInterval f.val.fst 0 = 0 := (extendUnitInterval_apply_coe _ 0).trans h0
  have hderiv (t : unitInterval) :
      ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
        HasDerivAt (extendUnitInterval f.val.fst) (extendUnitInterval f.val.snd s) s := by
    intro s hs
    let u : unitInterval := ⟨s, hs.1.le, hs.2.le.trans t.property.2⟩
    have hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le t.property.2⟩
    change HasDerivAt (extendUnitInterval f.val.fst) (extendUnitInterval f.val.snd (u : ℝ)) (u : ℝ)
    rw [extendUnitInterval_apply_coe]
    exact unitIntervalC1Graph_hasDerivAt f u hu
  ext t
  symm
  change (∫ s in (0 : ℝ)..(t : ℝ), extendUnitInterval f.val.snd s) = f.val.fst t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 hf.continuousOn (hderiv t)
    (hg.intervalIntegrable 0 t), extendUnitInterval_apply_coe, hzero, sub_zero]

/-- The primitive graph consists precisely of continuously differentiable functions vanishing at zero. -/
theorem mem_unitIntervalZeroInitialGraph_iff (p : IntervalPair) :
    p ∈ unitIntervalZeroInitialGraph ↔ p ∈ unitIntervalC1Graph ℝ ∧ p.fst 0 = 0 := by
  rw [mem_unitIntervalZeroInitialGraph_iff_primitive]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, h ▸ volterra_at_zero p.snd⟩
    change HasDerivAt (extendUnitInterval p.fst) (p.snd t) (t : ℝ)
    rw [h]
    exact hasDerivAt_extend_volterra p.snd t ht
  · rintro ⟨hp, hzero⟩
    exact graph_value_eq_volterra ⟨p, hp⟩ hzero

theorem unitIntervalZeroInitial_banach_spaces : CompleteSpace ZeroInitialDomain ∧ CompleteSpace IntervalFunction :=
  ⟨unitIntervalPrimitiveResidual.isClosed_ker.completeSpace_coe, inferInstance⟩

/-- Differentiation on the zero-initial-value graph. -/
noncomputable def unitIntervalZeroInitialDerivative : ZeroInitialDomain →L[ℝ] IntervalFunction :=
  (WithLp.sndL 1 ℝ _ _).comp unitIntervalZeroInitialGraph.subtypeL

@[simp]
theorem unitIntervalZeroInitialDerivative_apply (f : ZeroInitialDomain) :
    unitIntervalZeroInitialDerivative f = f.val.snd := rfl

theorem unitIntervalZeroInitialGraph_norm (f : ZeroInitialDomain) :
    ‖f‖ = ‖f.val.fst‖ + ‖f.val.snd‖ := WithLp.prod_norm_eq_of_L1 f.val

theorem unitIntervalZeroInitialDerivative_apply_norm_le (f : ZeroInitialDomain) :
    ‖unitIntervalZeroInitialDerivative f‖ ≤ ‖f‖ := by
  rw [unitIntervalZeroInitialDerivative_apply, unitIntervalZeroInitialGraph_norm]
  exact le_add_of_nonneg_left (norm_nonneg _)

private noncomputable def primitiveInZeroInitialGraph (g : IntervalFunction) : ZeroInitialDomain :=
  ⟨WithLp.toLp 1 (volterra ℝ g, g), (mem_unitIntervalZeroInitialGraph_iff_primitive _).mpr rfl⟩

/-- The bounded primitive starting at zero, with its derivative in the second coordinate. -/
noncomputable def unitIntervalZeroInitialPrimitive : IntervalFunction →L[ℝ] ZeroInitialDomain := by
  let P : IntervalFunction →ₗ[ℝ] ZeroInitialDomain :=
    { toFun := primitiveInZeroInitialGraph
      map_add' := fun g h => by
        apply Subtype.ext
        apply WithLp.ofLp_injective 1
        change (volterra ℝ (g + h), g + h) = (volterra ℝ g + volterra ℝ h, g + h)
        rw [map_add]
      map_smul' := fun c g => by
        apply Subtype.ext
        apply WithLp.ofLp_injective 1
        change (volterra ℝ (c • g), c • g) = (c • volterra ℝ g, c • g)
        rw [map_smul] }
  apply P.mkContinuous 2
  intro g
  change ‖primitiveInZeroInitialGraph g‖ ≤ 2 * ‖g‖
  rw [unitIntervalZeroInitialGraph_norm]
  change ‖volterra ℝ g‖ + ‖g‖ ≤ 2 * ‖g‖
  have hV : ‖volterra ℝ‖ = 1 := by simpa using norm_volterra_pow ℝ 1
  have h := (volterra ℝ).le_of_opNorm_le hV.le g
  linarith

theorem unitIntervalZeroInitialPrimitive_apply (g : IntervalFunction) (t : unitInterval) :
    (unitIntervalZeroInitialPrimitive g).val.fst t =
      ∫ s in (0 : ℝ)..(t : ℝ), extendUnitInterval g s :=
  volterra_apply g t

theorem unitIntervalZeroInitialPrimitive_graph_norm (g : IntervalFunction) :
    ‖unitIntervalZeroInitialPrimitive g‖ = ‖volterra ℝ g‖ + ‖g‖ := by
  rw [unitIntervalZeroInitialGraph_norm]
  rfl

theorem unitIntervalZeroInitialPrimitive_right_inverse :
    Function.RightInverse unitIntervalZeroInitialPrimitive unitIntervalZeroInitialDerivative :=
  fun _ => rfl

theorem unitIntervalZeroInitialPrimitive_left_inverse :
    Function.LeftInverse unitIntervalZeroInitialPrimitive unitIntervalZeroInitialDerivative := by
  intro f
  have h := (mem_unitIntervalZeroInitialGraph_iff_primitive _).mp f.property
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  change (volterra ℝ f.val.snd, f.val.snd) = (f.val.fst, f.val.snd)
  rw [h]

/-- The derivative and the zero-initial-value primitive are mutually inverse. -/
noncomputable def unitIntervalZeroInitialDerivativeEquiv : ZeroInitialDomain ≃L[ℝ] IntervalFunction :=
  ContinuousLinearEquiv.equivOfInverse unitIntervalZeroInitialDerivative unitIntervalZeroInitialPrimitive
    unitIntervalZeroInitialPrimitive_left_inverse unitIntervalZeroInitialPrimitive_right_inverse

theorem unitIntervalZeroInitialDerivative_bijective : Function.Bijective unitIntervalZeroInitialDerivative :=
  ⟨unitIntervalZeroInitialPrimitive_left_inverse.injective, unitIntervalZeroInitialPrimitive_right_inverse.surjective⟩

private theorem volterra_const_one_right_endpoint : volterra ℝ (1 : IntervalFunction) 1 = 1 := by
  rw [volterra_apply]
  simp [intervalIntegral.integral_const, smul_eq_mul]

theorem unitIntervalZeroInitialPrimitive_one_norm :
    ‖unitIntervalZeroInitialPrimitive (1 : IntervalFunction)‖ = 2 := by
  have hV : ‖volterra ℝ‖ = 1 := by simpa using norm_volterra_pow ℝ 1
  have h₁ : ‖volterra ℝ (1 : IntervalFunction)‖ ≤ 1 := by
    simpa only [norm_one, mul_one] using (volterra ℝ).le_of_opNorm_le hV.le (1 : IntervalFunction)
  have h₂ : 1 ≤ ‖volterra ℝ (1 : IntervalFunction)‖ := by
    have h := (volterra ℝ (1 : IntervalFunction)).norm_coe_le_norm (1 : unitInterval)
    rwa [volterra_const_one_right_endpoint, norm_one] at h
  rw [unitIntervalZeroInitialPrimitive_graph_norm, le_antisymm h₁ h₂, norm_one]
  norm_num

noncomputable instance instNormedAddCommGroupZeroInitialPrimitive :
    NormedAddCommGroup (IntervalFunction →L[ℝ] ZeroInitialDomain) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ IntervalFunction ZeroInitialDomain
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

theorem unitIntervalZeroInitialPrimitive_norm : ‖unitIntervalZeroInitialPrimitive‖ = 2 := by
  apply le_antisymm
  · unfold unitIntervalZeroInitialPrimitive
    exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  · have h := @ContinuousLinearMap.le_opNorm ℝ ℝ IntervalFunction ZeroInitialDomain
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (RingHom.id ℝ) inferInstance unitIntervalZeroInitialPrimitive (1 : IntervalFunction)
    change ‖unitIntervalZeroInitialPrimitive (1 : IntervalFunction)‖ ≤
      ‖unitIntervalZeroInitialPrimitive‖ * ‖(1 : IntervalFunction)‖ at h
    rwa [unitIntervalZeroInitialPrimitive_one_norm, norm_one, mul_one] at h

theorem unitIntervalZeroInitialPrimitive_apply_norm_le (g : IntervalFunction) :
    ‖unitIntervalZeroInitialPrimitive g‖ ≤ 2 * ‖g‖ := by
  have h := @ContinuousLinearMap.le_opNorm ℝ ℝ IntervalFunction ZeroInitialDomain
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance unitIntervalZeroInitialPrimitive g
  change ‖unitIntervalZeroInitialPrimitive g‖ ≤ ‖unitIntervalZeroInitialPrimitive‖ * ‖g‖ at h
  rwa [unitIntervalZeroInitialPrimitive_norm] at h

theorem unitIntervalZeroInitialGraph_sub_norm_le (f g : ZeroInitialDomain) :
    ‖f - g‖ ≤ 2 * ‖unitIntervalZeroInitialDerivative f - unitIntervalZeroInitialDerivative g‖ := by
  have h := unitIntervalZeroInitialPrimitive_apply_norm_le (unitIntervalZeroInitialDerivative (f - g))
  rwa [unitIntervalZeroInitialPrimitive_left_inverse, map_sub] at h

theorem unitIntervalZeroInitialPrimitive_half_norm :
    ‖unitIntervalZeroInitialPrimitive ((1 / 2 : ℝ) • (1 : IntervalFunction))‖ = 1 := by
  rw [map_smul]
  change ‖(1 / 2 : ℝ) • (unitIntervalZeroInitialPrimitive (1 : IntervalFunction)).val‖ = 1
  rw [norm_smul, Real.norm_eq_abs]
  change |(1 / 2 : ℝ)| * ‖unitIntervalZeroInitialPrimitive (1 : IntervalFunction)‖ = 1
  rw [unitIntervalZeroInitialPrimitive_one_norm]
  norm_num

/-- The largest target radius is one half. The constant half function prevents any larger radius.

Math Workspace anchor: h-2761f5047ead5ed5
-/
theorem unitIntervalZeroInitialDerivative_ball_iff (c : ℝ) :
    Metric.ball (0 : IntervalFunction) c ⊆ unitIntervalZeroInitialDerivative '' Metric.ball (0 : ZeroInitialDomain) 1 ↔
      c ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra! hc
    let y : IntervalFunction := (1 / 2 : ℝ) • (1 : IntervalFunction)
    have hy : ‖y‖ = 1 / 2 := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
      norm_num
    have hyball : y ∈ Metric.ball (0 : IntervalFunction) c := by
      rw [Metric.mem_ball, dist_zero_right, hy]
      exact hc
    obtain ⟨f, hf, hfy⟩ := h hyball
    have hf' : f = unitIntervalZeroInitialPrimitive y := by
      rw [← hfy, unitIntervalZeroInitialPrimitive_left_inverse]
    change dist f.val (0 : IntervalPair) < 1 at hf
    rw [dist_zero_right] at hf
    change ‖f‖ < 1 at hf
    rw [hf', unitIntervalZeroInitialPrimitive_half_norm] at hf
    exact (lt_irrefl 1) hf
  · intro hc y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    refine ⟨unitIntervalZeroInitialPrimitive y, ?_, unitIntervalZeroInitialPrimitive_right_inverse y⟩
    change dist (unitIntervalZeroInitialPrimitive y).val (0 : IntervalPair) < 1
    rw [dist_zero_right]
    exact (unitIntervalZeroInitialPrimitive_apply_norm_le y).trans_lt (by linarith)

end MathLibrary.FunctionalAnalysis
