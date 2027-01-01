import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
local notation "W" => WeakDual 𝕜 X

/-- Evaluation as a linear map on the genuine weak-star dual. -/
def weakStarReadoutEval (x : X) : W →ₗ[𝕜] 𝕜 where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weakStarReadoutEval_apply (x : X) (f : W) :
    weakStarReadoutEval x f = f x := rfl

theorem weakStarReadoutEval_continuous (x : X) :
    Continuous (weakStarReadoutEval (𝕜:=𝕜) x) :=
  WeakDual.eval_continuous x

set_option backward.isDefEq.respectTransparency false in
/-- Continuity at zero gives a single common positive radius and finite list
of original readouts; this is the neighborhood in the paired answer.
Math Workspace anchor: h-f5bbdfe55b8d4b22 -/
theorem weakStarReadout_small_neighborhood (Λ : W →ₗ[𝕜] 𝕜) (hc : Continuous Λ) :
    ∃ (s : Finset X) (ε : ℝ), 0 < ε ∧
      ∀ f : W, (∀ x ∈ s, ‖f x‖ < ε) → ‖Λ f‖ < 1 := by
  have hm : Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (Λ 0) := by
    rw [map_zero]
    exact Metric.ball_mem_nhds _ zero_lt_one
  have hn : {f : W | ‖Λ f‖ < 1} ∈ 𝓝 (0 : W) := by
    have he : {f : W | ‖Λ f‖ < 1} = Λ ⁻¹' Metric.ball 0 1 := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [he]
    exact hc.continuousAt.preimage_mem_nhds hm
  obtain ⟨V, hV, hs⟩ :=
    (LinearMap.hasBasis_weakBilin (topDualPairing 𝕜 X)).mem_iff.mp hn
  obtain ⟨s, ε, hε, rfl⟩ :=
    (SeminormFamily.basisSets_iff (topDualPairing 𝕜 X).toSeminormFamily).mp hV
  refine ⟨s, ε, hε, ?_⟩
  intro f hf
  apply hs
  simp only [id_eq]
  rw [Seminorm.mem_ball_zero]
  apply Seminorm.finset_sup_apply_lt hε
  intro x hx
  change ‖f x‖ < ε
  exact hf x hx

/-- A finite family of exact readouts, with codomain the actual finite product. -/
def weakStarReadoutMap (s : Finset X) : W →ₗ[𝕜] (s → 𝕜) :=
  LinearMap.pi (fun i : s => weakStarReadoutEval (𝕜:=𝕜) (i : X))

theorem weakStarReadoutMap_apply (s : Finset X) (f : W) (i : s) :
    weakStarReadoutMap (𝕜:=𝕜) s f i = f (i : X) := rfl

theorem weakStarReadoutMap_zero_iff (s : Finset X) (f : W) :
    weakStarReadoutMap (𝕜:=𝕜) s f = 0 ↔ ∀ x ∈ s, f x = 0 := by
  constructor
  · intro h x hx
    have he := congrFun h ⟨x,hx⟩
    simpa only [weakStarReadoutMap_apply, Pi.zero_apply] using he
  · intro h
    funext i
    exact h i i.property

/-- If all chosen readings vanish, multiplying by the inverse nonzero
Λ-value would remain in the same small neighborhood and make its norm one. -/
theorem weakStarReadout_annihilates_kernel (Λ : W →ₗ[𝕜] 𝕜)
    (s : Finset X) (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ f : W, (∀ x ∈ s, ‖f x‖ < ε) → ‖Λ f‖ < 1)
    (f : W) (hf : weakStarReadoutMap (𝕜:=𝕜) s f = 0) :
    Λ f = 0 := by
  by_contra hz
  have hzero := (weakStarReadoutMap_zero_iff s f).mp hf
  let c : 𝕜 := (Λ f)⁻¹
  have hsmall (x : X) (hx : x ∈ s) : ‖(c • f) x‖ < ε := by
    change ‖c * f x‖ < ε
    rw [hzero x hx, mul_zero, norm_zero]
    exact hε
  have hv := hs (c • f) hsmall
  rw [map_smul, smul_eq_mul] at hv
  change ‖(Λ f)⁻¹ * Λ f‖ < 1 at hv
  rw [inv_mul_cancel₀ hz, norm_one] at hv
  exact lt_irrefl _ hv

/-- The finite coordinate factor is an actual linear map on the full product. -/
def weakStarReadoutCombination {s : Finset X} (a : s → 𝕜) : (s → 𝕜) →ₗ[𝕜] 𝕜 :=
  ∑ i, a i • LinearMap.proj i

omit [NormedAddCommGroup X] [NormedSpace 𝕜 X] in
theorem weakStarReadoutCombination_apply {s : Finset X} (a : s → 𝕜) (y : s → 𝕜) :
    weakStarReadoutCombination a y = ∑ i, a i * y i := by
  unfold weakStarReadoutCombination
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]

/-- The finite-dimensional factorization in the answer follows from the exact
kernel inclusion; Mathlib's finite kernel-span lemma is the quotient/range
linear algebra argument, with no finite-dimensional assumption on X. -/
theorem weakStarReadout_factors (Λ : W →ₗ[𝕜] 𝕜) (s : Finset X)
    (hk : ∀ f : W, weakStarReadoutMap (𝕜:=𝕜) s f = 0 → Λ f = 0) :
    ∃ a : s → 𝕜, Λ = (weakStarReadoutCombination a).comp (weakStarReadoutMap (𝕜:=𝕜) s) := by
  classical
  let L (i : s) : W →ₗ[𝕜] 𝕜 := weakStarReadoutEval (𝕜:=𝕜) i
  have hK : (⨅ i : s, LinearMap.ker (L i)) ≤ LinearMap.ker Λ := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    apply hk f
    apply (weakStarReadoutMap_zero_iff s f).mpr
    intro x hx
    have hh := ((Submodule.mem_iInf _).mp hf) ⟨x,hx⟩
    exact LinearMap.mem_ker.mp hh
  have hspan : Λ ∈ Submodule.span 𝕜 (Set.range L) :=
    mem_span_of_iInf_ker_le_ker hK
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hspan
  refine ⟨a, ?_⟩
  ext f
  rw [LinearMap.comp_apply, weakStarReadoutCombination_apply]
  have hh := LinearMap.congr_fun ha f
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, L,
    weakStarReadoutEval_apply] at hh
  simpa only [weakStarReadoutMap_apply] using hh.symm

/-- Actual finite product factorization whenever Λ is weak-star continuous. -/
theorem weakStarReadout_continuous_factors (Λ : W →ₗ[𝕜] 𝕜) (hc : Continuous Λ) :
    ∃ (s : Finset X) (ε : ℝ) (a : s → 𝕜), 0 < ε ∧
      (∀ f : W, (∀ x ∈ s, ‖f x‖ < ε) → ‖Λ f‖ < 1) ∧
      Λ = (weakStarReadoutCombination a).comp (weakStarReadoutMap (𝕜:=𝕜) s) := by
  obtain ⟨s, ε, hε, hs⟩ := weakStarReadout_small_neighborhood Λ hc
  obtain ⟨a, ha⟩ := weakStarReadout_factors Λ s
    (fun f hf => weakStarReadout_annihilates_kernel Λ s ε hε hs f hf)
  exact ⟨s, ε, a, hε, hs, ha⟩

/-- Every weak-star continuous linear functional is evaluation at a vector
of X, with its converse. The vector comes from the finite linear combination.
Math Workspace anchor: h-f566e30f8b11d5d3 -/
theorem weakStarReadout_representation (Λ : W →ₗ[𝕜] 𝕜) :
    Continuous Λ ↔ ∃ x : X, ∀ f : W, Λ f = f x := by
  constructor
  · intro hc
    obtain ⟨s, _, a, _, _, ha⟩ := weakStarReadout_continuous_factors Λ hc
    refine ⟨∑ i : s, a i • (i : X), ?_⟩
    intro f
    have hf := LinearMap.congr_fun ha f
    rw [LinearMap.comp_apply, weakStarReadoutCombination_apply] at hf
    simpa only [weakStarReadoutMap_apply, map_sum, map_smul, smul_eq_mul] using hf
  · rintro ⟨x, hx⟩
    exact (weakStarReadoutEval_continuous (𝕜:=𝕜) x).congr
      (fun f => (hx f).symm)

end MathLibrary.FunctionalAnalysis
