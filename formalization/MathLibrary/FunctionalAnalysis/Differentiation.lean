import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# Differentiation on the closed unit interval

Example 2.10 and exercise 2.3 use the same derivative with two norms on its domain.
The derivative is stored as a continuous extension of the derivative on the open interval.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def extendC1Coordinate (f : C(unitInterval, 𝕜)) (x : ℝ) : 𝕜 :=
  f (projIcc 0 1 zero_le_one x)

private theorem continuous_extendC1Coordinate (f : C(unitInterval, 𝕜)) :
    Continuous (extendC1Coordinate f) :=
  f.continuous.comp continuous_projIcc

private theorem extendC1Coordinate_apply_coe (f : C(unitInterval, 𝕜)) (t : unitInterval) :
    extendC1Coordinate f t = f t := by
  unfold extendC1Coordinate
  rw [projIcc_of_mem zero_le_one t.property]

/-- The graph of differentiation, with both coordinates continuous on the closed interval.

Math Workspace anchor: h-3028825105638970
-/
def unitIntervalC1Graph (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (WithLp 1 (C(unitInterval, 𝕜) × C(unitInterval, 𝕜))) where
  carrier := {p | ∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 →
    HasDerivAt (extendC1Coordinate p.fst) (p.snd t) (t : ℝ)}
  zero_mem' := fun t _ => hasDerivAt_const (t : ℝ) (0 : 𝕜)
  add_mem' := fun hf hg t ht => HasDerivAt.add (hf t ht) (hg t ht)
  smul_mem' := fun c _ hf t ht => (hf t ht).const_smul c

theorem unitIntervalC1Graph_hasDerivAt (f : unitIntervalC1Graph 𝕜) (t : unitInterval)
    (ht : (t : ℝ) ∈ Ioo 0 1) :
    HasDerivAt (fun x : ℝ => f.val.fst (projIcc 0 1 zero_le_one x)) (f.val.snd t) (t : ℝ) :=
  f.property t ht

/-- The same differentiable functions, with the norm induced by the function coordinate.

Math Workspace anchor: h-3028825105638970
-/
structure UnitIntervalC1Sup (𝕜 : Type*) [RCLike 𝕜] where
  toGraph : unitIntervalC1Graph 𝕜

private def c1SupEquiv (𝕜 : Type*) [RCLike 𝕜] : UnitIntervalC1Sup 𝕜 ≃ unitIntervalC1Graph 𝕜 where
  toFun := UnitIntervalC1Sup.toGraph
  invFun := UnitIntervalC1Sup.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup (UnitIntervalC1Sup 𝕜) :=
  (c1SupEquiv 𝕜).addCommGroup

noncomputable instance : Module 𝕜 (UnitIntervalC1Sup 𝕜) :=
  (c1SupEquiv 𝕜).module 𝕜

noncomputable def unitIntervalC1Value (𝕜 : Type*) [RCLike 𝕜] :
    UnitIntervalC1Sup 𝕜 →ₗ[𝕜] C(unitInterval, 𝕜) :=
  (WithLp.fstₗ 1 𝕜 _ _).comp ((unitIntervalC1Graph 𝕜).subtype.comp
    ((c1SupEquiv 𝕜).linearEquiv 𝕜).toLinearMap)

/-- The continuous derivative extension is uniquely determined by the function.

Math Workspace anchor: h-3028825105638970
-/
theorem unitIntervalC1Value_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (unitIntervalC1Value 𝕜) := by
  intro f g h
  let f' := f.toGraph
  let g' := g.toGraph
  change f'.val.fst = g'.val.fst at h
  have hIoo : EqOn (extendC1Coordinate f'.val.snd) (extendC1Coordinate g'.val.snd) (Ioo 0 1) := by
    intro x hx
    let t : unitInterval := ⟨x, hx.1.le, hx.2.le⟩
    change extendC1Coordinate f'.val.snd (t : ℝ) = extendC1Coordinate g'.val.snd (t : ℝ)
    rw [extendC1Coordinate_apply_coe, extendC1Coordinate_apply_coe]
    have hf := unitIntervalC1Graph_hasDerivAt f' t hx
    have hg := unitIntervalC1Graph_hasDerivAt g' t hx
    rw [h] at hf
    exact hf.unique hg
  have hclosed := hIoo.closure (continuous_extendC1Coordinate _) (continuous_extendC1Coordinate _)
  rw [closure_Ioo zero_ne_one] at hclosed
  have hderiv : f'.val.snd = g'.val.snd := by
    ext t
    simpa only [extendC1Coordinate_apply_coe] using hclosed t.property
  exact (c1SupEquiv 𝕜).injective (Subtype.ext ((WithLp.ofLp_injective 1) (Prod.ext h hderiv)))

noncomputable instance : NormedAddCommGroup (UnitIntervalC1Sup 𝕜) :=
  NormedAddCommGroup.induced _ _ (unitIntervalC1Value 𝕜) (unitIntervalC1Value_injective 𝕜)

noncomputable instance : NormedSpace 𝕜 (UnitIntervalC1Sup 𝕜) :=
  NormedSpace.induced 𝕜 _ _ (unitIntervalC1Value 𝕜)

theorem norm_unitIntervalC1Sup (f : UnitIntervalC1Sup 𝕜) :
    ‖f‖ = ‖unitIntervalC1Value 𝕜 f‖ :=
  rfl

/-- Differentiation with the supremum norm on the function coordinate of the domain.

Math Workspace anchor: h-3028825105638970
-/
noncomputable def unitIntervalSupDerivative (𝕜 : Type*) [RCLike 𝕜] :
    UnitIntervalC1Sup 𝕜 →ₗ[𝕜] C(unitInterval, 𝕜) :=
  (WithLp.sndₗ 1 𝕜 _ _).comp ((unitIntervalC1Graph 𝕜).subtype.comp
    ((c1SupEquiv 𝕜).linearEquiv 𝕜).toLinearMap)

/-- Differentiation with the sum of the two supremum norms on the domain.

Math Workspace anchor: h-bfe435bad988824e
-/
noncomputable def unitIntervalGraphDerivative (𝕜 : Type*) [RCLike 𝕜] :
    unitIntervalC1Graph 𝕜 →L[𝕜] C(unitInterval, 𝕜) :=
  (WithLp.sndL 1 𝕜 _ _).comp (unitIntervalC1Graph 𝕜).subtypeL

/-- Use the ordinary operator norm on maps from the graph subspace. -/
noncomputable instance instNormedAddCommGroupUnitIntervalGraphOperators :
    NormedAddCommGroup (unitIntervalC1Graph 𝕜 →L[𝕜] C(unitInterval, 𝕜)) :=
  @ContinuousLinearMap.toNormedAddCommGroup 𝕜 𝕜 (unitIntervalC1Graph 𝕜) C(unitInterval, 𝕜)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id 𝕜) inferInstance

/-- The induced norm of the graph is exactly the textbook graph norm.

Math Workspace anchor: h-bfe435bad988824e
-/
theorem norm_unitIntervalC1Graph (f : unitIntervalC1Graph 𝕜) :
    ‖f‖ = ‖UnitIntervalC1Sup.mk f‖ + ‖unitIntervalGraphDerivative 𝕜 f‖ :=
  WithLp.prod_norm_eq_of_L1 f.val

private noncomputable def c1Power (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : C(unitInterval, 𝕜) :=
  ⟨fun t => (((t : ℝ) ^ n : ℝ) : 𝕜), RCLike.continuous_ofReal.comp (continuous_subtype_val.pow n)⟩

private theorem norm_c1Power (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : ‖c1Power 𝕜 n‖ = 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_
    change ‖(((t : ℝ) ^ n : ℝ) : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal, abs_of_nonneg (pow_nonneg t.property.1 _)]
    simpa only [one_pow] using pow_le_pow_left₀ t.property.1 t.property.2 n
  · have h := (c1Power 𝕜 n).norm_coe_le_norm (1 : unitInterval)
    change ‖(((1 : ℝ) ^ n : ℝ) : 𝕜)‖ ≤ ‖c1Power 𝕜 n‖ at h
    simpa only [one_pow, RCLike.ofReal_one, norm_one] using h

/-- The polynomial witness with exponent `n + 1` and derivative `t ^ n`.

Math Workspace anchor: h-3028825105638970
-/
noncomputable def unitIntervalC1Power (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : unitIntervalC1Graph 𝕜 := by
  let f : C(unitInterval, 𝕜) := ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) • c1Power 𝕜 (n + 1)
  let g := c1Power 𝕜 n
  refine ⟨WithLp.toLp 1 (f, g), fun t ht => ?_⟩
  have hreal : HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1))
      ((t : ℝ) ^ n) (t : ℝ) := by
    convert (hasDerivAt_pow (n + 1) (t : ℝ)).div_const ((n : ℝ) + 1) using 1
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  have hcast := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasFDerivAt.comp_hasDerivAt (t : ℝ) hreal
  change HasDerivAt (extendC1Coordinate f) (g t) (t : ℝ)
  refine hcast.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  simp only [extendC1Coordinate, projIcc_of_mem zero_le_one hx', f, ContinuousMap.smul_apply,
    smul_eq_mul, c1Power, ContinuousMap.coe_mk, ← RCLike.ofReal_mul,
    Function.comp_apply, RCLike.ofRealCLM_apply]
  congr 1
  rw [one_div, div_eq_mul_inv, mul_comm]

theorem unitIntervalC1Power_values (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : unitInterval) :
    (unitIntervalC1Power 𝕜 n).val.fst t = (((t : ℝ) ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : 𝕜) ∧
      (unitIntervalC1Power 𝕜 n).val.snd t = (((t : ℝ) ^ n : ℝ) : 𝕜) := by
  refine ⟨?_, rfl⟩
  change ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) • (((t : ℝ) ^ (n + 1) : ℝ) : 𝕜) = _
  rw [smul_eq_mul, ← RCLike.ofReal_mul, one_div, div_eq_mul_inv, mul_comm]

/-- The function and derivative attain their supremum norms at the right endpoint.

Math Workspace anchor: h-3028825105638970
-/
theorem unitIntervalC1Power_norms (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖UnitIntervalC1Sup.mk (unitIntervalC1Power 𝕜 n)‖ = 1 / ((n : ℝ) + 1) ∧
      ‖unitIntervalSupDerivative 𝕜 ⟨unitIntervalC1Power 𝕜 n⟩‖ = 1 := by
  refine ⟨?_, norm_c1Power 𝕜 n⟩
  change ‖((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) • c1Power 𝕜 (n + 1)‖ = _
  rw [norm_smul, norm_c1Power, mul_one, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]

/-- No supremum-norm estimate can bound differentiation, as seen on the polynomial sequence.

Math Workspace anchor: h-3028825105638970
-/
theorem unitIntervalSupDerivative_unbounded (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖unitIntervalSupDerivative 𝕜 f‖ ≤ C * ‖f‖ := by
  rintro ⟨C, _, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC ⟨unitIntervalC1Power 𝕜 n⟩
  obtain ⟨hfun, hderiv⟩ := unitIntervalC1Power_norms 𝕜 n
  rw [hfun, hderiv, mul_one_div] at h
  have hle := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).1 h
  linarith

theorem unitIntervalSupDerivative_not_continuousAt_zero (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ContinuousAt (unitIntervalSupDerivative 𝕜) 0 := by
  intro h
  have hseq : Tendsto (fun n => UnitIntervalC1Sup.mk (unitIntervalC1Power 𝕜 n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa only [fun n => (unitIntervalC1Power_norms 𝕜 n).1] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim := (h.tendsto.comp hseq).norm
  have hzero : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, map_zero, norm_zero, fun n => (unitIntervalC1Power_norms 𝕜 n).2]
      using hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

/-- The graph norm and the derivative-to-input norm ratio of the polynomial witness.

Math Workspace anchor: h-bfe435bad988824e
-/
theorem unitIntervalC1Power_graph_norm_ratio (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖unitIntervalC1Power 𝕜 n‖ = 1 / ((n : ℝ) + 1) + 1 ∧
      ‖unitIntervalGraphDerivative 𝕜 (unitIntervalC1Power 𝕜 n)‖ /
        ‖unitIntervalC1Power 𝕜 n‖ = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  obtain ⟨hfun, hderiv⟩ := unitIntervalC1Power_norms 𝕜 n
  change ‖unitIntervalGraphDerivative 𝕜 (unitIntervalC1Power 𝕜 n)‖ = 1 at hderiv
  rw [norm_unitIntervalC1Graph, hfun, hderiv]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

/-- The norm ratio along the textbook sequence tends to one.

Math Workspace anchor: h-bfe435bad988824e
-/
theorem unitIntervalGraphDerivative_ratio_tendsto_one (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun n => ‖unitIntervalGraphDerivative 𝕜 (unitIntervalC1Power 𝕜 n)‖ /
      ‖unitIntervalC1Power 𝕜 n‖) atTop (𝓝 1) := by
  have hscalar : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add (tendsto_const_nhds (x := (1 : ℝ)))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div hscalar one_ne_zero
  have hderiv (n : ℕ) : ‖unitIntervalGraphDerivative 𝕜 (unitIntervalC1Power 𝕜 n)‖ = 1 :=
    (unitIntervalC1Power_norms 𝕜 n).2
  simpa only [norm_unitIntervalC1Graph, hderiv, fun n => (unitIntervalC1Power_norms 𝕜 n).1,
    div_one] using h

/-- Differentiation has operator norm one on the graph norm domain.

Math Workspace anchor: h-bfe435bad988824e
-/
theorem norm_unitIntervalGraphDerivative (𝕜 : Type*) [RCLike 𝕜] :
    ‖unitIntervalGraphDerivative 𝕜‖ = 1 := by
  apply le_antisymm
  · have hbound (f : unitIntervalC1Graph 𝕜) : ‖unitIntervalGraphDerivative 𝕜 f‖ ≤ 1 * ‖f‖ := by
      rw [one_mul, norm_unitIntervalC1Graph]
      exact le_add_of_nonneg_left (norm_nonneg _)
    exact @ContinuousLinearMap.opNorm_le_bound 𝕜 𝕜 (unitIntervalC1Graph 𝕜) C(unitInterval, 𝕜)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (RingHom.id 𝕜) (unitIntervalGraphDerivative 𝕜) 1 zero_le_one hbound
  · refine le_of_tendsto (unitIntervalGraphDerivative_ratio_tendsto_one 𝕜)
      (Eventually.of_forall fun n => ?_)
    have hnorm : 0 < ‖unitIntervalC1Power 𝕜 n‖ := by
      rw [norm_unitIntervalC1Graph, (unitIntervalC1Power_norms 𝕜 n).1]
      positivity
    exact (div_le_iff₀ hnorm).2
      (@ContinuousLinearMap.le_opNorm 𝕜 𝕜 (unitIntervalC1Graph 𝕜) C(unitInterval, 𝕜)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (RingHom.id 𝕜) inferInstance (unitIntervalGraphDerivative 𝕜) (unitIntervalC1Power 𝕜 n))

/-- The supremum norm is bounded by the graph norm, while the reverse uniform bound fails.

Math Workspace anchor: h-bfe435bad988824e
-/
theorem unitIntervalC1Graph_norm_comparison (𝕜 : Type*) [RCLike 𝕜] :
    (∀ f : unitIntervalC1Graph 𝕜, ‖UnitIntervalC1Sup.mk f‖ ≤ ‖f‖) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : unitIntervalC1Graph 𝕜, ‖f‖ ≤ C * ‖UnitIntervalC1Sup.mk f‖ := by
  constructor
  · intro f
    rw [norm_unitIntervalC1Graph]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rintro ⟨C, hC, h⟩
    refine unitIntervalSupDerivative_unbounded 𝕜 ⟨C, hC, fun f => ?_⟩
    let f' := f.toGraph
    have hbound : ‖unitIntervalGraphDerivative 𝕜 f'‖ ≤ ‖f'‖ := by
      rw [norm_unitIntervalC1Graph]
      exact le_add_of_nonneg_left (norm_nonneg _)
    exact hbound.trans (h f')

end MathLibrary.FunctionalAnalysis
