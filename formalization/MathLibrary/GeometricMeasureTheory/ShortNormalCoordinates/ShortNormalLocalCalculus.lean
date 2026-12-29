import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Local calculus for genuine normal coordinates -/

open scoped ContDiff InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

/-- The normal-coordinate map in the actual real product of the parameter
space and the normal-displacement line. -/
noncomputable def shortNormalChartMap {m : ℕ} (param normal : V[m] → V[m + 1])
    (q : V[m] × ℝ) : V[m + 1] :=
  param q.1 + q.2 • normal q.1

/-- The zero-displacement derivative adds the tangent derivative to the
linear normal displacement. -/
noncomputable def shortNormalChartDerivative {m : ℕ}
    (D : V[m] →L[ℝ] V[m + 1]) (n : V[m + 1]) :
    V[m] × ℝ →L[ℝ] V[m + 1] :=
  D.comp (ContinuousLinearMap.fst ℝ V[m] ℝ) +
    (ContinuousLinearMap.snd ℝ V[m] ℝ).smulRight n

@[simp]
theorem shortNormalChartDerivative_apply {m : ℕ} (D : V[m] →L[ℝ] V[m + 1])
    (n : V[m + 1]) (u : V[m]) (t : ℝ) :
    shortNormalChartDerivative D n (u, t) = D u + t • n :=
  rfl

/-- The actual Fréchet derivative at zero displacement. The derivative
of the normal field is multiplied by the zero displacement. -/
theorem hasFDerivAt_shortNormalChartMap_zero {m : ℕ} {param normal : V[m] → V[m + 1]}
    {p : V[m]} {D : V[m] →L[ℝ] V[m + 1]}
    (hParam : HasFDerivAt param D p) (hNormal : DifferentiableAt ℝ normal p) :
    HasFDerivAt (shortNormalChartMap param normal)
      (shortNormalChartDerivative D (normal p)) (p, 0) := by
  have hFst : HasFDerivAt (Prod.fst : V[m] × ℝ → V[m])
      (ContinuousLinearMap.fst ℝ V[m] ℝ) (p, 0) := hasFDerivAt_fst
  have hSnd : HasFDerivAt (Prod.snd : V[m] × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ V[m] ℝ) (p, 0) := hasFDerivAt_snd
  have hTangent := hParam.comp (p, (0 : ℝ)) hFst
  have hNormalAlong := hNormal.hasFDerivAt.comp (p, (0 : ℝ)) hFst
  simpa only [shortNormalChartMap, shortNormalChartDerivative, Function.comp_apply,
    zero_smul, zero_add, Pi.smul_apply, Pi.add_apply] using
    hTangent.add (hSnd.smul hNormalAlong)

/-- The derivative sends the true parameter variation and displacement
variation to, respectively, the chart derivative and the normal vector. -/
theorem fderiv_shortNormalChartMap_zero_apply {m : ℕ} {param normal : V[m] → V[m + 1]}
    {p : V[m]} (hParam : DifferentiableAt ℝ param p) (hNormal : DifferentiableAt ℝ normal p)
    (u : V[m]) (t : ℝ) :
    fderiv ℝ (shortNormalChartMap param normal) (p, 0) (u, t) =
      fderiv ℝ param p u + t • normal p := by
  rw [(hasFDerivAt_shortNormalChartMap_zero hParam.hasFDerivAt hNormal).fderiv,
    shortNormalChartDerivative_apply]

/-- A full-rank tangent map and a nonzero orthogonal normal yield an
isomorphism on the actual parameter product. -/
theorem exists_short_normal_chart_derivative_equiv {m : ℕ}
    (D : V[m] →L[ℝ] V[m + 1]) (n : V[m + 1]) (hD : Function.Injective D)
    (hn : n ≠ 0) (hOrth : ∀ u, inner ℝ n (D u) = 0) :
    ∃ e : (V[m] × ℝ) ≃L[ℝ] V[m + 1],
      (e : V[m] × ℝ →L[ℝ] V[m + 1]) = shortNormalChartDerivative D n := by
  let F := shortNormalChartDerivative D n
  have hKernel (q : V[m] × ℝ) (hq : F q = 0) : q = 0 := by
    have hInner : inner ℝ n (F q) = 0 := by rw [hq, inner_zero_right]
    change inner ℝ n (D q.1 + q.2 • n) = 0 at hInner
    rw [inner_add_right, hOrth, real_inner_smul_right, zero_add] at hInner
    have hT : q.2 = 0 := (mul_eq_zero.mp hInner).resolve_right (real_inner_self_pos.2 hn).ne'
    have hV : D q.1 = 0 := by
      change D q.1 + q.2 • n = 0 at hq
      simpa only [hT, zero_smul, add_zero] using hq
    have hU : q.1 = 0 := hD (hV.trans (map_zero D).symm)
    exact Prod.ext hU hT
  have hInjective : Function.Injective F := by
    intro q r hqr
    apply sub_eq_zero.mp
    exact hKernel (q - r) (by rw [map_sub, hqr, sub_self])
  have hDim : Module.finrank ℝ (V[m] × ℝ) = Module.finrank ℝ V[m + 1] := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  let e := (F.toLinearMap.linearEquivOfInjective hInjective hDim).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

/-- The normal-coordinate map in a regular chart is C¹ at zero displacement. -/
theorem contDiffAt_shortNormalChartMap_zero {m : ℕ} {param normal : V[m] → V[m + 1]}
    {p : V[m]} (hParam : ContDiffAt ℝ 1 param p) (hNormal : ContDiffAt ℝ 1 normal p) :
    ContDiffAt ℝ 1 (shortNormalChartMap param normal) (p, 0) := by
  have hFst : ContDiffAt ℝ 1 (Prod.fst : V[m] × ℝ → V[m]) (p, 0) := contDiffAt_fst
  have hSnd : ContDiffAt ℝ 1 (Prod.snd : V[m] × ℝ → ℝ) (p, 0) := contDiffAt_snd
  exact (hParam.comp (p, (0 : ℝ)) hFst).add (hSnd.smul (hNormal.comp (p, (0 : ℝ)) hFst))

/-- The real normal-coordinate map restricts to a C¹ local diffeomorphism
around zero displacement. Both directions are C¹ throughout their
respective open neighborhoods. Orthogonality and the unit condition are
required only at the chart center. -/
theorem exists_short_normal_chart_openPartialHomeomorph {m : ℕ}
    {param normal : V[m] → V[m + 1]} {p : V[m]}
    (hParam : ContDiffAt ℝ 1 param p) (hNormal : ContDiffAt ℝ 1 normal p)
    (hRegular : Function.Injective (fderiv ℝ param p)) (hUnit : ‖normal p‖ = 1)
    (hOrth : ∀ u, inner ℝ (normal p) (fderiv ℝ param p u) = 0) :
    ∃ e : OpenPartialHomeomorph (V[m] × ℝ) V[m + 1], (p, 0) ∈ e.source ∧
      (e : V[m] × ℝ → V[m + 1]) = shortNormalChartMap param normal ∧
      (∀ q ∈ e.source, ContDiffAt ℝ 1 (e : V[m] × ℝ → V[m + 1]) q) ∧
      ∀ y ∈ e.target, ContDiffAt ℝ 1 (e.symm : V[m + 1] → V[m] × ℝ) y := by
  have hParamDiff := hParam.differentiableAt one_ne_zero
  have hNormalDiff := hNormal.differentiableAt one_ne_zero
  have hn : normal p ≠ 0 := norm_pos_iff.1 (by rw [hUnit]; exact zero_lt_one)
  obtain ⟨L, hL⟩ := exists_short_normal_chart_derivative_equiv (fderiv ℝ param p)
    (normal p) hRegular hn hOrth
  let f := shortNormalChartMap param normal
  have hSmooth : ContDiffAt ℝ 1 f (p, 0) := contDiffAt_shortNormalChartMap_zero hParam hNormal
  have hDeriv : HasFDerivAt f (L : V[m] × ℝ →L[ℝ] V[m + 1]) (p, 0) := by
    rw [hL]
    exact hasFDerivAt_shortNormalChartMap_zero hParamDiff.hasFDerivAt hNormalDiff
  let base := hSmooth.toOpenPartialHomeomorph f hDeriv one_ne_zero
  have hFiniteOrder : (1 : WithTop ℕ∞) ≠ ∞ := by decide
  let e := base.restrContDiff ℝ 1 hFiniteOrder
  have hSource : (p, 0) ∈ base.source :=
    hSmooth.mem_toOpenPartialHomeomorph_source hDeriv one_ne_zero
  have hInverse : ContDiffAt ℝ 1 (base.symm : V[m + 1] → V[m] × ℝ) (base (p, 0)) :=
    hSmooth.to_localInverse hDeriv one_ne_zero
  refine ⟨e, ?_, rfl, ?_, ?_⟩
  · exact ⟨hSource, hSmooth, hInverse⟩
  · intro q hq
    exact hq.2.1
  · intro y hy
    exact hy.2.1

end MathLibrary.GeometricMeasureTheory
