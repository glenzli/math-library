import MathLibrary.ComplexAnalysis.Chapter9Winding
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

namespace MathLibrary.ComplexAnalysis
open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology BigOperators

private theorem source_piece_lt {γ : ℝ→ℂ} {a b : ℝ} (p : C1CurveSubdivision γ a b)
    {i : ℕ} (hi : i<p.count) : p.node i<p.node (i+1) :=
  p.increasing hi.le (Nat.succ_le_of_lt hi) (Nat.lt_succ_self i)

private theorem source_piece_mem {γ : ℝ→ℂ} {a b : ℝ} (p : C1CurveSubdivision γ a b)
    {i : ℕ} (hi : i<p.count) : Icc (p.node i) (p.node (i+1))⊆Icc a b := by
  have hlo := p.increasing.monotoneOn (Nat.zero_le p.count) hi.le (Nat.zero_le i)
  have hhi := p.increasing.monotoneOn (Nat.succ_le_of_lt hi) (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hi)
  rw [p.start] at hlo
  rw [p.finish] at hhi
  exact fun _ ht=>⟨hlo.trans ht.1,ht.2.trans hhi⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def imageSubdivision {γ : ℝ→ℂ} {a b : ℝ} (p : C1CurveSubdivision γ a b)
    {Ω : Set ℂ} {g : ℂ→ℂ} (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω)
    (hγΩ : MapsTo γ (Icc a b) Ω) : C1CurveSubdivision (g ∘ γ) a b := by
  have hgdC : ContDiffOn ℂ 1 g Ω := (hg.analyticOnNhd hΩ).contDiffOn_of_completeSpace
  have hgdR : ContDiffOn ℝ 1 g Ω := hgdC.restrict_scalars ℝ
  exact ⟨p.count,p.node,p.start,p.finish,p.increasing,
    hg.continuousOn.comp p.continuous hγΩ,
    fun i hi=>hgdR.comp (p.smooth i hi) (fun t ht=>hγΩ (source_piece_mem p hi ht))⟩

/-- Math Workspace anchor: h-bd410a3c9b0dac99 -/
noncomputable def holomorphicCurveWinding (g : ℂ→ℂ) (γ : ℝ→ℂ) (a b : ℝ) : ℝ :=
  curveWindingNumber (g ∘ γ) a b

/-- Math Workspace anchor: h-bd410a3c9b0dac99 -/
theorem holomorphic_image_piecewise_C1 {γ : ℝ→ℂ} {a b : ℝ} {Ω : Set ℂ} {g : ℂ→ℂ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω) (hγ : IsPiecewiseC1CurveOn γ a b)
    (hγΩ : MapsTo γ (Icc a b) Ω) : IsPiecewiseC1CurveOn (g ∘ γ) a b := by
  obtain ⟨hab,⟨p⟩⟩ := hγ
  exact ⟨hab,⟨imageSubdivision p hΩ hg hγΩ⟩⟩

private theorem image_log_integral_pullback {γ : ℝ→ℂ} {a b : ℝ} {Ω : Set ℂ} {g : ℂ→ℂ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω)
    (hn : ∀ z∈Ω,g z≠0) (hγ : IsPiecewiseC1CurveOn γ a b)
    (hγΩ : MapsTo γ (Icc a b) Ω) :
    curveLogIntegral (g ∘ γ) a b=complexLineIntegral (fun z=>deriv g z/g z) γ a b := by
  obtain ⟨hab,⟨p⟩⟩ := hγ
  let q := imageSubdivision p hΩ hg hγΩ
  have hgder : DifferentiableOn ℂ (deriv g) Ω := hg.deriv hΩ
  have hgd : ContinuousOn (fun z=>deriv g z/g z) Ω :=
    hgder.continuousOn.div hg.continuousOn hn
  have htrace : ContinuousOn (fun z=>deriv g z/g z) (complexCurveTrace γ a b) :=
    hgd.mono (mapsTo_iff_image_subset.mp hγΩ)
  have hInv : ContinuousOn (fun z : ℂ=>z⁻¹) (complexCurveTrace (g ∘ γ) a b) :=
    continuous_id.continuousOn.inv₀ (fun _ ⟨t,ht,he⟩=>he ▸ hn _ (hγΩ ht))
  have hlog : curveLogIntegral (g ∘ γ) a b=complexLineIntegral (fun z : ℂ=>z⁻¹) (g ∘ γ) a b := by
    simp only [curveLogIntegral,complexLineIntegral,div_eq_mul_inv,mul_comm]
  rw [hlog,(complexLineIntegral_subdivision q hInv).2,(complexLineIntegral_subdivision p htrace).2]
  change (∑ i ∈ Finset.range p.count, ∫ t in p.node i..p.node (i+1),
    (g (γ t))⁻¹ * derivWithin (g ∘ γ) (Icc (p.node i) (p.node (i+1))) t) =
    ∑ i ∈ Finset.range p.count, ∫ t in p.node i..p.node (i+1),
      (deriv g (γ t)/g (γ t))*derivWithin γ (Icc (p.node i) (p.node (i+1))) t
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hlt := source_piece_lt p hi'
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (p.node i) (p.node (i+1)) := by rwa [uIcc_of_le hlt.le] at ht
  have htΩ := hγΩ (source_piece_mem p hi' ht')
  have hvel := ((p.smooth i hi').differentiableOn_one t ht').hasDerivWithinAt
  have hgdAt := (hg.differentiableAt (hΩ.mem_nhds htΩ)).hasDerivAt
  change (g (γ t))⁻¹ * derivWithin (g ∘ γ) (Icc (p.node i) (p.node (i+1))) t =
    (deriv g (γ t)/g (γ t))*derivWithin γ (Icc (p.node i) (p.node (i+1))) t
  rw [(hgdAt.comp_hasDerivWithinAt t hvel).derivWithin (uniqueDiffOn_Icc hlt t ht')]
  ring

/-- Math Workspace anchor: h-bd410a3c9b0dac99 -/
theorem holomorphic_curve_winding_integral {γ : ℝ→ℂ} {a b : ℝ} {Ω : Set ℂ} {g : ℂ→ℂ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω) (hn : ∀ z∈Ω,g z≠0)
    (hγ : IsPiecewiseC1CurveOn γ a b) (hγΩ : MapsTo γ (Icc a b) Ω)
    (hclosed : IsClosedComplexCurveOn γ a b) :
    ((holomorphicCurveWinding g γ a b : ℝ):ℂ)=
      complexLineIntegral (fun z=>deriv g z/g z) γ a b /(2*(Real.pi:ℂ)*Complex.I) ∧
    ∃ n : ℤ,holomorphicCurveWinding g γ a b=n := by
  have himage := holomorphic_image_piecewise_C1 hΩ hg hγ hγΩ
  have hclosed' : IsClosedComplexCurveOn (g ∘ γ) a b := congrArg g hclosed
  have hn' : ∀ t∈Icc a b,(g ∘ γ) t≠0 := fun t ht=>hn _ (hγΩ ht)
  have h := curveWindingNumber_eq_integral himage hclosed' hn'
  rw [image_log_integral_pullback hΩ hg hn hγ hγΩ] at h
  exact h

end MathLibrary.ComplexAnalysis
