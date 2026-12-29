import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Torsion-free coordinate pullbacks and the actual covariant geodesic variation equation. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Christoffel coefficients as a field of continuous bilinear maps on a coordinate chart. -/
abbrev OpticalChartConnection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] E

/-- Directional differentiation along a constant vector in a parameter domain.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalChartDirectional (v : P) (F : P → E) (p : P) : E := fderiv ℝ F p v

/-- Pull back a connection along a variation `F` and differentiate a vector field `U` along it.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalChartCovariant (Γ : OpticalChartConnection E) (F : P → E)
    (v : P) (U : P → E) (p : P) : E :=
  opticalChartDirectional v U p + Γ (F p) (opticalChartDirectional v F p) (U p)

/-- The curvature of the coordinate connection with the textbook order of its two vector slots.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalChartCurvature (Γ : OpticalChartConnection E) (q a b c : E) : E :=
  fderiv ℝ Γ q a b c - fderiv ℝ Γ q b a c + Γ q a (Γ q b c) - Γ q b (Γ q a c)

private theorem optical_directional_contDiffAt {F : P → E} {p : P} {n m : WithTop ℕ∞}
    (hF : ContDiffAt ℝ n F p) (hmn : m + 1 ≤ n) (v : P) :
    ContDiffAt ℝ m (opticalChartDirectional v F) p := by
  exact (hF.fderiv_right hmn).clm_apply contDiffAt_const

private theorem optical_chart_mixed {F : P → E} {p : P} (hF : ContDiffAt ℝ 2 F p) (u v : P) :
    opticalChartDirectional u (opticalChartDirectional v F) p =
      opticalChartDirectional v (opticalChartDirectional u F) p := by
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hu := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
  have hv := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const u p)).fderiv
  unfold opticalChartDirectional
  rw [hu, hv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hF.isSymmSndFDerivAt (by simp) u v

private theorem optical_directional_connection {Γ : OpticalChartConnection E} {F X U : P → E}
    {p : P} (hΓ : DifferentiableAt ℝ Γ (F p)) (hF : DifferentiableAt ℝ F p)
    (hX : DifferentiableAt ℝ X p) (hU : DifferentiableAt ℝ U p) (v : P) :
    opticalChartDirectional v (fun q => Γ (F q) (X q) (U q)) p =
      fderiv ℝ Γ (F p) (opticalChartDirectional v F p) (X p) (U p) +
      Γ (F p) (opticalChartDirectional v X p) (U p) +
      Γ (F p) (X p) (opticalChartDirectional v U p) := by
  let D := (fderiv ℝ Γ (F p)).comp (fderiv ℝ F p)
  have hGF : HasFDerivAt (fun q => Γ (F q)) D p :=
    HasFDerivAt.comp (g := Γ) (f := F) p hΓ.hasFDerivAt hF.hasFDerivAt
  have hGX : HasFDerivAt (fun q => Γ (F q) (X q))
      (((Γ (F p)).comp (fderiv ℝ X p)) + D.flip (X p)) p := hGF.clm_apply hX.hasFDerivAt
  have hd := (hGX.clm_apply hU.hasFDerivAt).fderiv
  unfold opticalChartDirectional
  rw [hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, D]
  abel

private theorem optical_covariant_expand {Γ : OpticalChartConnection E} {F U : P → E} {p : P}
    (hΓ : DifferentiableAt ℝ Γ (F p)) (hF : ContDiffAt ℝ 2 F p) (hU : ContDiffAt ℝ 2 U p) (u v : P) :
    opticalChartCovariant Γ F u (opticalChartCovariant Γ F v U) p =
      opticalChartDirectional u (opticalChartDirectional v U) p +
      (fderiv ℝ Γ (F p) (opticalChartDirectional u F p) (opticalChartDirectional v F p) (U p) +
        Γ (F p) (opticalChartDirectional u (opticalChartDirectional v F) p) (U p) +
        Γ (F p) (opticalChartDirectional v F p) (opticalChartDirectional u U p)) +
      Γ (F p) (opticalChartDirectional u F p) (opticalChartDirectional v U p) +
      Γ (F p) (opticalChartDirectional u F p) (Γ (F p) (opticalChartDirectional v F p) (U p)) := by
  have hF' := hF.differentiableAt (by norm_num)
  have hU' := hU.differentiableAt (by norm_num)
  have hDF := (optical_directional_contDiffAt (m := 1) hF (by norm_num) v).differentiableAt (by norm_num)
  have hDU := (optical_directional_contDiffAt (m := 1) hU (by norm_num) v).differentiableAt (by norm_num)
  have hGF : DifferentiableAt ℝ (fun q => Γ (F q)) p :=
    DifferentiableAt.fun_comp' (g := Γ) (f := F) p hΓ hF'
  have hGX : DifferentiableAt ℝ (fun q => Γ (F q) (opticalChartDirectional v F q)) p := hGF.clm_apply hDF
  have hTerm : DifferentiableAt ℝ (fun q => Γ (F q) (opticalChartDirectional v F q) (U q)) p :=
    hGX.clm_apply hU'
  have hAdd := congrArg (fun D : P →L[ℝ] E => D u) (fderiv_add hDU hTerm)
  change opticalChartDirectional u (opticalChartCovariant Γ F v U) p + _ = _
  rw [show opticalChartCovariant Γ F v U =
    (opticalChartDirectional v U) + fun q => Γ (F q) (opticalChartDirectional v F q) (U q) from rfl]
  rw [show opticalChartDirectional u ((opticalChartDirectional v U) +
      fun q => Γ (F q) (opticalChartDirectional v F q) (U q)) p =
      opticalChartDirectional u (opticalChartDirectional v U) p +
      opticalChartDirectional u (fun q => Γ (F q) (opticalChartDirectional v F q) (U q)) p by
    simpa only [opticalChartDirectional, ContinuousLinearMap.add_apply] using hAdd]
  rw [optical_directional_connection hΓ hF' hDF hU']
  simp only [Pi.add_apply, map_add, add_assoc]

/-- Commuting actual pulled-back covariant derivatives gives the coordinate curvature.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_chart_covariant_commutator {Γ : OpticalChartConnection E} {F U : P → E} {p : P}
    (hΓ : DifferentiableAt ℝ Γ (F p)) (hF : ContDiffAt ℝ 2 F p) (hU : ContDiffAt ℝ 2 U p)
    (u v : P) :
    opticalChartCovariant Γ F u (opticalChartCovariant Γ F v U) p -
        opticalChartCovariant Γ F v (opticalChartCovariant Γ F u U) p =
      opticalChartCurvature Γ (F p) (opticalChartDirectional u F p) (opticalChartDirectional v F p) (U p) := by
  rw [optical_covariant_expand hΓ hF hU u v, optical_covariant_expand hΓ hF hU v u,
    optical_chart_mixed hF u v, optical_chart_mixed hU u v]
  unfold opticalChartCurvature
  abel

/-- Torsion freeness makes the two covariant derivatives of the variation's coordinate tangent
fields equal.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_chart_torsion_swap {Γ : OpticalChartConnection E} {F : P → E} {p : P}
    (hF : ContDiffAt ℝ 2 F p) (hΓ : ∀ x y, Γ (F p) x y = Γ (F p) y x) (u v : P) :
    opticalChartCovariant Γ F u (opticalChartDirectional v F) p =
      opticalChartCovariant Γ F v (opticalChartDirectional u F) p := by
  unfold opticalChartCovariant
  rw [optical_chart_mixed hF u v, hΓ]

private theorem optical_covariant_congr {Γ : OpticalChartConnection E} {F U V : P → E} {p : P}
    (h : U =ᶠ[𝓝 p] V) (u : P) : opticalChartCovariant Γ F u U p = opticalChartCovariant Γ F u V p := by
  unfold opticalChartCovariant opticalChartDirectional
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- Varying affinely parametrized geodesics yields the ambient covariant Jacobi equation.
The two tangent fields are actual directional derivatives of the same variation.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_geodesic_variation_jacobi {Γ : OpticalChartConnection E} {F : P → E} {s : Set P}
    (hs : IsOpen s) (hF : ∀ p ∈ s, ContDiffAt ℝ 3 F p)
    (hΓ : ∀ p ∈ s, DifferentiableAt ℝ Γ (F p))
    (hΓtorsion : ∀ p ∈ s, ∀ x y, Γ (F p) x y = Γ (F p) y x)
    (time variation : P)
    (hgeodesic : ∀ p ∈ s, opticalChartCovariant Γ F time (opticalChartDirectional time F) p = 0)
    {p : P} (hp : p ∈ s) :
    opticalChartCovariant Γ F time
        (opticalChartCovariant Γ F time (opticalChartDirectional variation F)) p =
      -opticalChartCurvature Γ (F p) (opticalChartDirectional variation F p)
        (opticalChartDirectional time F p) (opticalChartDirectional time F p) := by
  let k := opticalChartDirectional time F
  let J := opticalChartDirectional variation F
  have hs' : ∀ q ∈ s, ContDiffAt ℝ 2 F q := fun q hq => (hF q hq).of_le (by norm_num)
  have hT : opticalChartCovariant Γ F time J =ᶠ[𝓝 p] opticalChartCovariant Γ F variation k := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact optical_chart_torsion_swap (hs' q hq) (hΓtorsion q hq) time variation
  have hG : opticalChartCovariant Γ F time k =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact hgeodesic q hq
  have hk := optical_directional_contDiffAt (m := 2) (hF p hp) (by norm_num) time
  have hC := optical_chart_covariant_commutator (hΓ p hp) (hs' p hp) hk time variation
  have hzero : opticalChartCovariant Γ F variation (fun _ => 0) p = 0 := by
    simp [opticalChartCovariant, opticalChartDirectional]
  rw [optical_covariant_congr hG variation, hzero, sub_zero] at hC
  change opticalChartCovariant Γ F time (opticalChartCovariant Γ F time J) p =
    -opticalChartCurvature Γ (F p) (J p) (k p) (k p)
  rw [optical_covariant_congr hT time]
  rw [show opticalChartCovariant Γ F time (opticalChartCovariant Γ F variation k) p =
      opticalChartCurvature Γ (F p) (k p) (J p) (k p) from hC]
  unfold opticalChartCurvature
  abel

end MathLibrary.MathematicalRelativity
