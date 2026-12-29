import MathLibrary.MathematicalRelativity.OpticalGeodesicVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! Metric compatibility and the persistence of orthogonality in a null geodesic variation. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate metric as an actual field of continuous bilinear forms. -/
abbrev OpticalChartMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] ℝ

/-- The equation `∇g=0` for the given chart coefficients.
Math Workspace anchor: h-99d1e8b89684238c -/
def IsOpticalMetricCompatible (g : OpticalChartMetric E) (Γ : OpticalChartConnection E) (s : Set E) : Prop :=
  ∀ q ∈ s, ∀ w x y,
    fderiv ℝ g q w x y = g q (Γ q w x) y + g q x (Γ q w y)

/-- The derivative of a varying metric paired with two varying coordinate fields.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_metric_pair_derivative {G : P → E →L[ℝ] E →L[ℝ] ℝ} {U V : P → E} {p : P}
    (hG : DifferentiableAt ℝ G p) (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (w : P) :
    fderiv ℝ (fun q => G q (U q) (V q)) p w =
      fderiv ℝ G p w (U p) (V p) + G p (fderiv ℝ U p w) (V p) + G p (U p) (fderiv ℝ V p w) := by
  have hGU : HasFDerivAt (fun q => G q (U q))
      (((G p).comp (fderiv ℝ U p)) + (fderiv ℝ G p).flip (U p)) p :=
    hG.hasFDerivAt.clm_apply hU.hasFDerivAt
  rw [(hGU.clm_apply hV.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- The ordinary derivative of a pulled-back inner product is its covariant product rule.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_covariant_metric_product {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {S : Set E} {F U V : P → E} {p : P} (hp : F p ∈ S) (hg : IsOpticalMetricCompatible g Γ S)
    (hG : DifferentiableAt ℝ g (F p)) (hF : DifferentiableAt ℝ F p)
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (w : P) :
    fderiv ℝ (fun q => g (F q) (U q) (V q)) p w =
      g (F p) (opticalChartCovariant Γ F w U p) (V p) +
      g (F p) (U p) (opticalChartCovariant Γ F w V p) := by
  have hGF : HasFDerivAt (fun q => g (F q)) ((fderiv ℝ g (F p)).comp (fderiv ℝ F p)) p :=
    HasFDerivAt.comp (g := g) (f := F) p hG.hasFDerivAt hF.hasFDerivAt
  rw [optical_metric_pair_derivative hGF.differentiableAt hU hV, hGF.fderiv]
  simp only [ContinuousLinearMap.comp_apply, opticalChartCovariant, opticalChartDirectional]
  rw [hg (F p) hp]
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring

/-- An affine time coordinate on the central member of the two-parameter variation.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalVariationCentralLine (t : ℝ) : ℝ × ℝ := (0, t)

/-- Time and variation directions in the parameter plane.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalVariationTime : ℝ × ℝ := (0, 1)

/-- The transverse direction in the parameter plane.
Math Workspace anchor: h-99d1e8b89684238c -/
def opticalVariationTransverse : ℝ × ℝ := (1, 0)

/-- Restricting a smooth parameter-plane field to the central geodesic takes the time derivative.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_restrict_time_derivative {F : (ℝ × ℝ) → E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (opticalVariationCentralLine t)) :
    HasDerivAt (fun u => F (opticalVariationCentralLine u))
      (opticalChartDirectional opticalVariationTime F (opticalVariationCentralLine t)) t := by
  have hId : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have hline : HasDerivAt opticalVariationCentralLine opticalVariationTime t :=
    HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) hId
  exact hF.hasFDerivAt.comp_hasDerivAt t hline

private theorem optical_variation_tangent_smooth {F : (ℝ × ℝ) → E} {p : ℝ × ℝ}
    {n m : WithTop ℕ∞} (hF : ContDiffAt ℝ n F p) (hmn : m + 1 ≤ n) (v : ℝ × ℝ) :
    ContDiffAt ℝ m (opticalChartDirectional v F) p := by
  exact (hF.fderiv_right hmn).clm_apply contDiffAt_const

/-- A true null, affine variation has constant `g(J,k)` along its central geodesic.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_null_variation_orthogonal_derivative {g : OpticalChartMetric E}
    {Γ : OpticalChartConnection E} {S : Set E} {F : (ℝ × ℝ) → E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hFS : MapsTo F U S) (hg : IsOpticalMetricCompatible g Γ S)
    (hgDiff : ∀ q ∈ S, DifferentiableAt ℝ g q)
    (hgSym : ∀ q ∈ S, ∀ x y, g q x y = g q y x)
    (hFDiff : ∀ q ∈ U, ContDiffAt ℝ 2 F q)
    (htorsion : ∀ q ∈ U, ∀ x y, Γ (F q) x y = Γ (F q) y x)
    (hgeodesic : ∀ q ∈ U,
      opticalChartCovariant Γ F opticalVariationTime (opticalChartDirectional opticalVariationTime F) q = 0)
    (hnull : ∀ q ∈ U,
      g (F q) (opticalChartDirectional opticalVariationTime F q)
        (opticalChartDirectional opticalVariationTime F q) = 0)
    {t : ℝ} (ht : opticalVariationCentralLine t ∈ U) :
    HasDerivAt (fun u => g (F (opticalVariationCentralLine u))
      (opticalChartDirectional opticalVariationTransverse F (opticalVariationCentralLine u))
      (opticalChartDirectional opticalVariationTime F (opticalVariationCentralLine u))) 0 t := by
  let p := opticalVariationCentralLine t
  let a := opticalVariationTime
  let b := opticalVariationTransverse
  let k := opticalChartDirectional a F
  let J := opticalChartDirectional b F
  have hF := (hFDiff p ht).differentiableAt (by norm_num)
  have hk := (optical_variation_tangent_smooth (m := 1) (hFDiff p ht) (by norm_num) a).differentiableAt (by norm_num)
  have hJ := (optical_variation_tangent_smooth (m := 1) (hFDiff p ht) (by norm_num) b).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fun q => g (F q)) p :=
    DifferentiableAt.fun_comp' (g := g) (f := F) p (hgDiff (F p) (hFS ht)) hF
  have hGJ : DifferentiableAt ℝ (fun q => g (F q) (J q)) p := hG.clm_apply hJ
  have hprod : DifferentiableAt ℝ (fun q => g (F q) (J q) (k q)) p := hGJ.clm_apply hk
  have hzeroF : (fun q => g (F q) (k q) (k q)) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds ht] with q hq
    exact hnull q hq
  have hFder : fderiv ℝ (fun q => g (F q) (k q) (k q)) p b = 0 := by
    rw [hzeroF.fderiv_eq]
    simp
  rw [optical_covariant_metric_product (hFS ht) hg (hgDiff (F p) (hFS ht)) hF hk hk,
    ← hgSym (F p) (hFS ht) (opticalChartCovariant Γ F b k p) (k p)] at hFder
  have hperp : g (F p) (opticalChartCovariant Γ F b k p) (k p) = 0 := by linarith
  have hd := optical_restrict_time_derivative hprod
  change HasDerivAt (fun u => g (F (opticalVariationCentralLine u)) (J (opticalVariationCentralLine u))
    (k (opticalVariationCentralLine u))) 0 t
  have hgoal : opticalChartDirectional a (fun q => g (F q) (J q) (k q)) p = 0 := by
    unfold opticalChartDirectional
    rw [optical_covariant_metric_product (hFS ht) hg (hgDiff (F p) (hFS ht)) hF hJ hk,
      optical_chart_torsion_swap (hFDiff p ht) (htorsion p ht) a b]
    rw [show opticalChartCovariant Γ F a k p = 0 from hgeodesic p ht, hperp]
    simp
  exact hgoal ▸ hd

/-- Initial transverse orthogonality of a null geodesic variation persists through the entire
central interval.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_null_variation_initial_orthogonality {g : OpticalChartMetric E}
    {Γ : OpticalChartConnection E} {S : Set E} {F : (ℝ × ℝ) → E} {U : Set (ℝ × ℝ)} {I : Set ℝ}
    (hU : IsOpen U) (hI : Convex ℝ I) (hUI : MapsTo opticalVariationCentralLine I U)
    (hFS : MapsTo F U S) (hg : IsOpticalMetricCompatible g Γ S)
    (hgDiff : ∀ q ∈ S, DifferentiableAt ℝ g q)
    (hgSym : ∀ q ∈ S, ∀ x y, g q x y = g q y x)
    (hFDiff : ∀ q ∈ U, ContDiffAt ℝ 2 F q)
    (htorsion : ∀ q ∈ U, ∀ x y, Γ (F q) x y = Γ (F q) y x)
    (hgeodesic : ∀ q ∈ U,
      opticalChartCovariant Γ F opticalVariationTime (opticalChartDirectional opticalVariationTime F) q = 0)
    (hnull : ∀ q ∈ U,
      g (F q) (opticalChartDirectional opticalVariationTime F q)
        (opticalChartDirectional opticalVariationTime F q) = 0)
    {x : ℝ} (hx : x ∈ I)
    (hzero : g (F (opticalVariationCentralLine x))
      (opticalChartDirectional opticalVariationTransverse F (opticalVariationCentralLine x))
      (opticalChartDirectional opticalVariationTime F (opticalVariationCentralLine x)) = 0)
    {t : ℝ} (ht : t ∈ I) :
    g (F (opticalVariationCentralLine t))
      (opticalChartDirectional opticalVariationTransverse F (opticalVariationCentralLine t))
      (opticalChartDirectional opticalVariationTime F (opticalVariationCentralLine t)) = 0 := by
  have hD (v : ℝ) (hv : v ∈ I) := optical_null_variation_orthogonal_derivative hU hFS hg hgDiff hgSym hFDiff
    htorsion hgeodesic hnull (hUI hv)
  have hnorm := hI.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun v hv => (hD v hv).differentiableAt) (fun v hv => by simp [(hD v hv).deriv]) hx ht
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))).trans hzero

end MathLibrary.MathematicalRelativity
