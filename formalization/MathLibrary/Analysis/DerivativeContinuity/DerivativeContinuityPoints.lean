import MathLibrary.Analysis.DerivativeContinuity.PointwiseLimitOscillation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

private noncomputable def reciprocalStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem reciprocalStep_pos (n : ℕ) : 0 < reciprocalStep n := by
  unfold reciprocalStep
  positivity

private theorem tendsto_reciprocalStep : Tendsto reciprocalStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The ordinary forward difference quotient with positive step (1/(n+1)). -/
noncomputable def forwardReciprocalDifference (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (reciprocalStep n)⁻¹ * (f (x + reciprocalStep n) - f x)

theorem tendsto_forwardReciprocalDifference {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) : Tendsto (fun n => forwardReciprocalDifference f n x) atTop (𝓝 d) := by
  have hRight : Tendsto reciprocalStep atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_reciprocalStep,
      Eventually.of_forall fun n => reciprocalStep_pos n⟩
  simpa only [Function.comp_def, smul_eq_mul, forwardReciprocalDifference] using
    hf.tendsto_slope_zero_right.comp hRight

/-- In every nonempty open patch of the differentiability domain, a smaller
open patch has arbitrarily small oscillation of the ordinary derivative.
The Baire closed-cover argument is performed on an actual compact interval.

Math Workspace anchor: h-f2374cf16dd319f6
-/
theorem exists_open_small_derivative_oscillation {U V : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hV : IsOpen V) (hVne : V.Nonempty)
    (hVU : V ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set ℝ, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ x ∈ W, ∀ y ∈ W, dist (deriv f x) (deriv f y) < ε := by
  obtain ⟨center, hCenter⟩ := hVne
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.1 hV center hCenter
  let a := center - δ / 2
  let b := center + δ / 2
  let J := Icc a b
  have hab : a < b := by dsimp [a, b]; linarith
  have hCenterJ : center ∈ J := by
    change a ≤ center ∧ center ≤ b
    dsimp [a, b]
    constructor <;> linarith
  letI : Nonempty J := ⟨⟨center, hCenterJ⟩⟩
  letI : CompleteSpace J := isClosed_Icc.completeSpace_coe
  have hJV : J ⊆ V := by
    intro x hx
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change a ≤ x ∧ x ≤ b at hx
    dsimp [a, b] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hJU : J ⊆ U := hJV.trans hVU
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 tendsto_reciprocalStep).2 (δ / 2) (by positivity))
  have hTranslate (n : ℕ) (x : J) : (x : ℝ) + reciprocalStep (n + N) ∈ U := by
    apply hVU
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hx : a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := x.2
    have hSmall := hN (n + N) (by omega)
    have hPos := reciprocalStep_pos (n + N)
    dsimp [a, b] at hx
    constructor <;> linarith [hx.1, hx.2]
  let F : ℕ → J → ℝ := fun n x => forwardReciprocalDifference f (n + N) x
  let g : J → ℝ := fun x => deriv f x
  have hF (n : ℕ) : Continuous (F n) := by
    have hBase : Continuous (fun x : J => f x) := (hf.continuousOn.mono hJU).restrict
    have hTranslated : Continuous (fun x : J => f ((x : ℝ) + reciprocalStep (n + N))) :=
      hf.continuousOn.comp_continuous (continuous_subtype_val.add continuous_const) (hTranslate n)
    exact continuous_const.mul (hTranslated.sub hBase)
  have hLimit (x : J) : Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
    (tendsto_forwardReciprocalDifference
      (hf.differentiableAt (hU.mem_nhds (hJU x.2))).hasDerivAt).comp (tendsto_add_atTop_nat N)
  obtain ⟨W, hW, ⟨p, hp⟩, hDiam⟩ :=
    exists_open_small_oscillation_of_pointwise_limit hF hLimit hε
  obtain ⟨O, hO, hPre⟩ : ∃ O : Set ℝ, IsOpen O ∧ ((↑) : J → ℝ) ⁻¹' O = W :=
    isOpen_induced_iff.1 hW
  have hpO : (p : ℝ) ∈ O := by
    change p ∈ ((↑) : J → ℝ) ⁻¹' O
    rwa [hPre]
  have hpClosure : (p : ℝ) ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact p.2
  have hNonempty : (O ∩ Ioo a b).Nonempty := mem_closure_iff.1 hpClosure O hO hpO
  refine ⟨O ∩ Ioo a b, hO.inter isOpen_Ioo, hNonempty,
    fun _ hx => hJV (Ioo_subset_Icc_self hx.2), ?_⟩
  intro x hx y hy
  let xJ : J := ⟨x, Ioo_subset_Icc_self hx.2⟩
  let yJ : J := ⟨y, Ioo_subset_Icc_self hy.2⟩
  have hxJ : xJ ∈ W := by rw [← hPre]; exact hx.1
  have hyJ : yJ ∈ W := by rw [← hPre]; exact hy.1
  exact hDiam xJ hxJ yJ hyJ

/-- Ordinary derivative continuity points form a relatively dense
(G_delta) set on the real open differentiability domain. The display
uses ordinary continuity in the ambient line, even in the relative density clause.

Math Workspace anchor: h-f2374cf16dd319f6
-/
theorem derivative_continuity_points_denseGdelta {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) :
    Dense {x : U | ContinuousAt (deriv f) (x : ℝ)} ∧
      IsGδ {x : ℝ | x ∈ U ∧ ContinuousAt (deriv f) x} ∧
      U ⊆ closure {x : ℝ | x ∈ U ∧ ContinuousAt (deriv f) x} := by
  let g : U → ℝ := U.restrict (deriv f)
  letI : BaireSpace U := hU.baireSpace
  have hDenseOscillation (n : ℕ) :
      Dense (openSmallOscillation g (1 / ((n : ℝ) + 1))) := by
    refine dense_iff_inter_open.2 fun V hV hVne => ?_
    let O := ((↑) : U → ℝ) '' V
    have hO : IsOpen O := hU.isOpenMap_subtype_val _ hV
    have hOne : O.Nonempty := hVne.image _
    have hOU : O ⊆ U := by rintro _ ⟨q, _, rfl⟩; exact q.2
    obtain ⟨W, hW, ⟨x, hx⟩, hWO, hDiam⟩ :=
      exists_open_small_derivative_oscillation hU hf hO hOne hOU
        (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨p, hp, hEq⟩ := hWO hx
    have hpW : (p : ℝ) ∈ W := by rwa [hEq]
    exact ⟨p, hp, ((↑) : U → ℝ) ⁻¹' W, hW.preimage continuous_subtype_val,
      hpW, fun y hy z hz => hDiam y hy z hz⟩
  have hRelative : Dense {x : U | ContinuousAt g x} := by
    rw [setOf_continuousAt_eq_iInter_smallOscillation]
    exact dense_iInter_of_isOpen_nat (fun _ => isOpen_openSmallOscillation _ _) hDenseOscillation
  have hEq : {x : U | ContinuousAt g x} = {x : U | ContinuousAt (deriv f) (x : ℝ)} := by
    ext x
    exact (continuousWithinAt_iff_continuousAt_restrict (deriv f) x.2).symm.trans
      (continuousWithinAt_iff_continuousAt (hU.mem_nhds x.2))
  rw [hEq] at hRelative
  refine ⟨hRelative, hU.isGδ.inter (IsGδ.setOf_continuousAt (deriv f)), ?_⟩
  intro x hx
  refine mem_closure_iff.2 fun V hV hxV => ?_
  obtain ⟨p, hpV, hpCont⟩ := hRelative.inter_open_nonempty (((↑) : U → ℝ) ⁻¹' V)
    (hV.preimage continuous_subtype_val) ⟨⟨x, hx⟩, hxV⟩
  exact ⟨(p : ℝ), hpV, p.2, hpCont⟩

end MathLibrary.Analysis
