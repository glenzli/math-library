import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

set_option autoImplicit false

open Filter Function
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 A E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Two complete normed copies of a scalar function space have equivalent norms when their
pointwise readouts are continuous. The algebraic linear equivalence `J` represents the identity
of underlying functions via the two readouts `a`, `b`.
Math Workspace anchor: h-9dc84fb9bbf2d538 点值泛函与两种 Banach 范数 -/
theorem equivalent_function_norms_of_point_evaluations
    (J : E ≃ₗ[𝕜] F) (a : E →ₗ[𝕜] (A → 𝕜)) (b : F →ₗ[𝕜] (A → 𝕜))
    (hb : Injective b) (hJ : ∀ x, b (J x) = a x)
    (hca : ∀ s : A, Continuous (fun x : E => a x s))
    (hcb : ∀ s : A, Continuous (fun y : F => b y s)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ ‖J x‖ ∧ ‖J x‖ ≤ C * ‖x‖ := by
  have hcont : Continuous J.toLinearMap := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply hb
    funext s
    have ha : Tendsto (fun n => a (u n) s) atTop (𝓝 (a x s)) :=
      ((hca s).tendsto x).comp hu
    have hb' : Tendsto (fun n => b (J (u n)) s) atTop (𝓝 (b y s)) :=
      ((hcb s).tendsto y).comp hy
    have hb'' : Tendsto (fun n => b (J (u n)) s) atTop (𝓝 (a x s)) := by
      simpa only [hJ] using ha
    have h := tendsto_nhds_unique hb' hb''
    change b y s = b (J x) s
    rw [hJ]
    exact h
  have hj : Continuous J := hcont
  have hi : Continuous J.symm.toLinearMap := J.continuous_symm hj
  obtain ⟨C, hC, hupper⟩ := SemilinearMapClass.bound_of_continuous J.toLinearMap hcont
  obtain ⟨K, hK, hlower⟩ := SemilinearMapClass.bound_of_continuous J.symm.toLinearMap hi
  refine ⟨K⁻¹, C, inv_pos.mpr hK, hC, fun x => ⟨?_, hupper x⟩⟩
  have h := hlower (J x)
  change ‖J.symm (J x)‖ ≤ K * ‖J x‖ at h
  rw [J.symm_apply_apply] at h
  rw [inv_mul_eq_div, div_le_iff₀ hK, mul_comm]
  exact h

/-- In particular, any complete norm on the same continuous functions on `[0,1]`, with
continuous point evaluations, is equivalent to the supremum norm. The linear equivalence `J`
forgets the alternate norm but is not assumed continuous.
Math Workspace anchor: h-9dc84fb9bbf2d538 点值泛函与两种 Banach 范数 -/
theorem equivalent_unitInterval_sup_norm
    (J : E ≃ₗ[𝕜] C(unitInterval, 𝕜))
    (h : ∀ s : unitInterval, Continuous (fun x : E => J x s)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ ‖J x‖ ∧ ‖J x‖ ≤ C * ‖x‖ := by
  let b : C(unitInterval, 𝕜) →ₗ[𝕜] (unitInterval → 𝕜) := ContinuousMap.coeFnLinearMap 𝕜
  have hb : Injective b := by
    intro f g hfg
    exact DFunLike.coe_injective hfg
  exact equivalent_function_norms_of_point_evaluations J (b.comp J.toLinearMap) b hb
    (fun _ => rfl) h (fun s => continuous_eval_const s)

end MathLibrary.FunctionalAnalysis
