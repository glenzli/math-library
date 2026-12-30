import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

noncomputable section

open Filter Set Function
open scoped Topology NNReal

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The closed graph condition is equivalent to the zero-input sequential criterion.
Math Workspace anchor: h-35cb4d912180b5c1 零点判据与有限维目标 -/
theorem closed_graph_iff_zero_limit (T : X →ₗ[𝕜] Y) :
    IsClosed (T.graph : Set (X × Y)) ↔
      ∀ (z : ℕ → X) (y : Y), Tendsto z atTop (𝓝 0) →
        Tendsto (fun n => T (z n)) atTop (𝓝 y) → y = 0 := by
  constructor
  · intro hg z y hz hTy
    have hy : (0, y) ∈ T.graph := hg.mem_of_tendsto (hz.prodMk_nhds hTy)
      (Eventually.of_forall fun n => by simp [LinearMap.mem_graph_iff])
    simpa [LinearMap.mem_graph_iff] using hy
  · intro hz
    apply IsSeqClosed.isClosed
    intro u p hu hp
    have h₁ : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hp
    have h₂ : Tendsto (fun n => T (u n).1) atTop (𝓝 p.2) := by
      have h := (continuous_snd.tendsto p).comp hp
      have he (n : ℕ) : (u n).2 = T (u n).1 := (T.mem_graph_iff (u n)).mp (hu n)
      simpa only [Function.comp_def, he] using h
    have h₁' : Tendsto (fun n => (u n).1 - p.1) atTop (𝓝 0) := by
      simpa only [sub_self] using h₁.sub (tendsto_const_nhds (x := p.1))
    have h₂' : Tendsto (fun n => T ((u n).1 - p.1)) atTop (𝓝 (p.2 - T p.1)) := by
      simpa only [map_sub] using h₂.sub (tendsto_const_nhds (x := T p.1))
    exact (T.mem_graph_iff p).mpr (sub_eq_zero.mp (hz _ _ h₁' h₂'))

/-- Normalization and compactness of the finite-dimensional unit sphere yield boundedness,
without a completeness hypothesis on the domain.
Math Workspace anchor: h-35cb4d912180b5c1 零点判据与有限维目标 -/
theorem bounded_of_closed_graph_finiteDimensional [FiniteDimensional 𝕜 Y]
    (T : X →ₗ[𝕜] Y) (hT : IsClosed (T.graph : Set (X × Y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  classical
  by_contra h
  have hchoose (n : ℕ) : ∃ x : X, ((n : ℝ) + 1) * ‖x‖ < ‖T x‖ := by
    by_contra! hno
    exact h ⟨(n : ℝ) + 1, by positivity, hno⟩
  choose x hx using hchoose
  have hpos (n : ℕ) : 0 < ‖T (x n)‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hx n)
  let z (n : ℕ) : X := ((‖T (x n)‖⁻¹ : ℝ) : 𝕜) • x n
  have hz (n : ℕ) : ‖z n‖ < 1 / ((n : ℝ) + 1) := by
    dsimp only [z]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (hpos n).le),
      inv_mul_eq_div, div_lt_div_iff₀ (hpos n) (by positivity : (0 : ℝ) < n + 1)]
    simpa only [one_mul, mul_comm] using hx n
  have hunit (n : ℕ) : ‖T (z n)‖ = 1 := by
    dsimp only [z]
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (hpos n).le),
      inv_mul_cancel₀ (hpos n).ne']
  have hz0 : Tendsto z atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hz n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  letI : ProperSpace Y := FiniteDimensional.proper_rclike 𝕜 Y
  have hm (n : ℕ) : T (z n) ∈ Metric.sphere (0 : Y) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hunit n
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Y) 1).tendsto_subseq hm
  have hy0 : y = 0 := (closed_graph_iff_zero_limit T).mp hT (z ∘ φ) y
    (hz0.comp hφ.tendsto_atTop) hlim
  have hnorm : ‖y‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hy
  rw [hy0, norm_zero] at hnorm
  norm_num at hnorm

/-- The inverse of the injective operator on its actual range, not on an enlarged domain. -/
def inverseOnRange (S : Y →L[𝕜] X) (hS : Injective S) : LinearPMap 𝕜 X Y :=
  ⟨S.range, (LinearEquiv.ofInjective S.toLinearMap hS).symm.toLinearMap⟩

/-- The inverse takes every vector in the range back to its unique antecedent.
Math Workspace anchor: h-e215d6708d626320 逆算子闭图像与闭值域 -/
theorem inverseOnRange_apply (S : Y →L[𝕜] X) (hS : Injective S) (y : Y) :
    (inverseOnRange S hS) (S.rangeRestrict y) = y :=
  (LinearEquiv.ofInjective S.toLinearMap hS).symm_apply_apply y

/-- The inverse is also a right inverse on the actual range. -/
theorem apply_inverseOnRange (S : Y →L[𝕜] X) (hS : Injective S)
    (x : (inverseOnRange S hS).domain) : S ((inverseOnRange S hS) x) = (x : X) :=
  LinearEquiv.ofInjective_symm_apply S.toLinearMap (h := hS) x

/-- The inverse graph is an ambient equalizer, including when the actual range is not closed.
Math Workspace anchor: h-e215d6708d626320 逆算子闭图像与闭值域 -/
theorem inverseOnRange_graph_eq (S : Y →L[𝕜] X) (hS : Injective S) :
    ((inverseOnRange S hS).graph : Set (X × Y)) = {p | p.1 = S p.2} := by
  ext p
  change p ∈ (inverseOnRange S hS).graph ↔ p.1 = S p.2
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [← hy, ← hx, apply_inverseOnRange]
  · intro h
    exact ⟨S.rangeRestrict p.2, h.symm, inverseOnRange_apply S hS p.2⟩

/-- Ambient closedness of the inverse graph follows directly from continuity of the forward map.
Math Workspace anchor: h-e215d6708d626320 逆算子闭图像与闭值域 -/
theorem inverseOnRange_isClosed (S : Y →L[𝕜] X) (hS : Injective S) :
    (inverseOnRange S hS).IsClosed := by
  change IsClosed ((inverseOnRange S hS).graph : Set (X × Y))
  rw [inverseOnRange_graph_eq]
  exact isClosed_eq continuous_fst (S.continuous.comp continuous_snd)

/-- The inverse is bounded on the inherited norm of the actual range if and only if that range is
closed, using completeness of both ambient spaces.
Math Workspace anchor: h-e215d6708d626320 逆算子闭图像与闭值域 -/
theorem inverseOnRange_bounded_iff_range_closed [CompleteSpace X] [CompleteSpace Y]
    (S : Y →L[𝕜] X) (hS : Injective S) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : (inverseOnRange S hS).domain,
      ‖(inverseOnRange S hS) x‖ ≤ C * ‖x‖) ↔ IsClosed (range S) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    let K : ℝ≥0 := ⟨C, hC⟩
    have hanti : AntilipschitzWith K S := S.antilipschitz_of_bound fun y => by
      have h := hbound (S.rangeRestrict y)
      rw [inverseOnRange_apply] at h
      exact h
    exact hanti.isClosed_range S.uniformContinuous
  · intro hclosed
    have hc : Continuous (inverseOnRange S hS).toFun := (S.equivRange hS hclosed).symm.continuous
    obtain ⟨C, hC, hbound⟩ := SemilinearMapClass.bound_of_continuous _ hc
    exact ⟨C, hC.le, hbound⟩

end MathLibrary.FunctionalAnalysis
