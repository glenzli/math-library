import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Local scalar implicit graph for volume compensation

A nonzero vertical differential gives the graph of a unique small root on
a fixed product neighborhood. The branch is twice continuously differentiable.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

/-- The derivative of the vertical coordinate slice is the actual vertical
component of the Fréchet derivative. -/
theorem real_fderiv_vertical_eq_of_hasDerivAt {F : ℝ × ℝ → ℝ} {a : ℝ}
    (hF : DifferentiableAt ℝ F (0, 0))
    (ha : HasDerivAt (fun z : ℝ => F (0, z)) a 0) :
    fderiv ℝ F (0, 0) (0, 1) = a := by
  have hLine : HasDerivAt (fun z : ℝ => ((0 : ℝ), z)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine rfl).unique ha

/-- The derivative of the horizontal coordinate slice is the actual horizontal
component of the Fréchet derivative. -/
theorem real_fderiv_horizontal_eq_of_hasDerivAt {F : ℝ × ℝ → ℝ} {a : ℝ}
    (hF : DifferentiableAt ℝ F (0, 0))
    (ha : HasDerivAt (fun t : ℝ => F (t, 0)) a 0) :
    fderiv ℝ F (0, 0) (1, 0) = a := by
  have hLine : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine rfl).unique ha

/-- The zeros of a scalar equation with nonzero vertical derivative form a
unique local `C²` graph. Its derivative at zero is the implicit quotient. -/
theorem exists_real_implicit_graph_c2_at_zero {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0, 0)) (hZero : F (0, 0) = 0)
    (hVertical : fderiv ℝ F (0, 0) (0, 1) ≠ 0) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ c : ℝ → ℝ,
      let U := Metric.ball (0 : ℝ) δ
      let V := Metric.ball (0 : ℝ) ε
      c 0 = 0 ∧ MapsTo c U V ∧ ContDiffOn ℝ 2 c U ∧
        (∀ t ∈ U, F (t, c t) = 0) ∧ (∀ t ∈ U, ∀ z ∈ V, F (t, z) = 0 ↔ z = c t) ∧
        HasDerivAt c (-(fderiv ℝ F (0, 0) (1, 0)) / fderiv ℝ F (0, 0) (0, 1)) 0 := by
  let A := fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hA : A 1 ≠ 0 := hVertical
  have hInv : A.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 (A 1) hA), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change A 1 * x = A x
    simpa [mul_comm] using (A.map_smul x (1 : ℝ)).symm
  have hTwo : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let c := hF.implicitFunction hTwo hInv
  have hc0 : c 0 = 0 := hF.implicitFunction_apply_self hTwo hInv
  have hc : ContDiffAt ℝ 2 c 0 := hF.contDiffAt_implicitFunction hTwo hInv
  have hGraph : ∀ᶠ t in 𝓝 0, F (t, c t) = 0 :=
    (hF.eventually_apply_implicitFunction hTwo hInv).mono (fun _ ht => ht.trans hZero)
  have hZeros : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), F p = 0 ↔ p.2 = c p.1 :=
    (hF.eventually_apply_eq_iff_implicitFunction hTwo hInv).mono (fun _ hp => by
      simpa only [hZero, eq_comm] using hp)
  obtain ⟨ε, hε, hZeroBall⟩ := Metric.mem_nhds_iff.mp hZeros
  have hRange : ∀ᶠ t in 𝓝 0, c t ∈ Metric.ball 0 ε := by
    apply hc.continuousAt
    rw [hc0]
    exact Metric.ball_mem_nhds _ hε
  have hRegular : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 c t := hc.eventually (by decide)
  have hSmall : ∀ᶠ t in 𝓝 0,
      t ∈ Metric.ball 0 ε ∧ c t ∈ Metric.ball 0 ε ∧ ContDiffAt ℝ 2 c t :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball 0 ε from Metric.ball_mem_nhds _ hε).and
      (hRange.and hRegular)
  obtain ⟨δ, hδ, hδBall⟩ := Metric.mem_nhds_iff.mp hSmall
  have hMaps : MapsTo c (Metric.ball 0 δ) (Metric.ball 0 ε) := fun _ ht => (hδBall ht).2.1
  have hOn : ContDiffOn ℝ 2 c (Metric.ball 0 δ) :=
    fun _ ht => (hδBall ht).2.2.contDiffWithinAt
  have hIff : ∀ t ∈ Metric.ball 0 δ, ∀ z ∈ Metric.ball 0 ε, F (t, z) = 0 ↔ z = c t := by
    intro t ht z hz
    apply hZeroBall
    rw [← ball_prod_same]
    exact ⟨(hδBall ht).1, hz⟩
  refine ⟨δ, hδ, ε, hε, c, hc0, hMaps, hOn,
    fun t ht => (hIff t ht (c t) (hMaps ht)).2 rfl, hIff, ?_⟩
  have hcDeriv : HasDerivAt c (deriv c 0) 0 := (hc.differentiableAt hTwo).hasDerivAt
  have hCurve : HasDerivAt (fun t : ℝ => (t, c t)) (1, deriv c 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hcDeriv
  have hComposite : HasDerivAt (fun t : ℝ => F (t, c t))
      (fderiv ℝ F (0, 0) (1, deriv c 0)) 0 :=
    (hF.differentiableAt hTwo).hasFDerivAt.comp_hasDerivAt_of_eq 0 hCurve (by rw [hc0])
  have hConst : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => F (t, c t) :=
    hGraph.mono (fun _ ht => ht.symm)
  have hLinear := (hComposite.congr_of_eventuallyEq hConst).unique (hasDerivAt_const 0 (0 : ℝ))
  have hSplit : ((1, deriv c 0) : ℝ × ℝ) = (1, 0) + deriv c 0 • (0, 1) := by
    ext <;> simp
  rw [hSplit, map_add, map_smul, smul_eq_mul] at hLinear
  have hValue : deriv c 0 = -(fderiv ℝ F (0, 0) (1, 0)) / fderiv ℝ F (0, 0) (0, 1) :=
    (eq_div_iff hVertical).mpr (by linarith only [hLinear])
  rwa [← hValue]

end MathLibrary.GeometricMeasureTheory
