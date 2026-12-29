import MathLibrary.MathematicalRelativity.OpticalParallelNullFrame
import MathLibrary.MathematicalRelativity.OpticalTidalCurvature

/-! The projected Jacobi equation for an actual null geodesic variation. -/

open Filter Matrix Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual geodesic tidal endomorphism in its parallel Lorentz frame.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalTidalInParallelFrame {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {γ : ℝ → E} {I : Set ℝ} (frame : OpticalParallelNullFrame g Γ γ I) (t : ℝ) :
    OpticalNullCoordinates →ₗ[ℝ] OpticalNullCoordinates :=
  (frame.coordinates t).conj (opticalChartTidal Γ (γ t) (deriv γ t))

/-- The physical orthonormal frame vectors representing the two screen quotient axes.
Math Workspace anchor: h-99d1e8b89684238c -/
noncomputable def opticalParallelScreenBasis {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {γ : ℝ → E} {I : Set ℝ} (frame : OpticalParallelNullFrame g Γ γ I) (t : ℝ) (i : Fin 2) : E :=
  (frame.coordinates t).symm (opticalEmbedScreen (Pi.single i 1))

/-- Screen components of curvature are the indicated pairings against the physical parallel axes.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_parallel_tidal_coefficients {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {γ : ℝ → E} {I : Set ℝ} (frame : OpticalParallelNullFrame g Γ γ I) {t : ℝ} (ht : t ∈ I)
    (i j : Fin 2) :
    opticalScreenTidalMatrix (opticalTidalInParallelFrame frame t) i j =
      g (γ t) (opticalChartCurvature Γ (γ t) (opticalParallelScreenBasis frame t j)
        (deriv γ t) (deriv γ t)) (opticalParallelScreenBasis frame t i) := by
  rw [frame.metric t ht]
  unfold opticalScreenTidalMatrix opticalTidalInParallelFrame opticalParallelScreenBasis
  rw [LinearEquiv.apply_symm_apply]
  change opticalProjectScreen _ i = opticalNullFrameMetric _ _
  fin_cases i <;> simp [opticalProjectScreen, opticalNullFrameMetric, opticalEmbedScreen,
    opticalChartTidal]

private theorem optical_chart_directional_smooth {F : (ℝ × ℝ) → E} {p : ℝ × ℝ}
    {n m : WithTop ℕ∞} (hF : ContDiffAt ℝ n F p) (hmn : m + 1 ≤ n) (v : ℝ × ℝ) :
    ContDiffAt ℝ m (opticalChartDirectional v F) p :=
  (hF.fderiv_right hmn).clm_apply contDiffAt_const

private theorem optical_chart_covariant_diff {Γ : OpticalChartConnection E}
    {F U : (ℝ × ℝ) → E} {p : ℝ × ℝ} (hΓ : DifferentiableAt ℝ Γ (F p))
    (hF : ContDiffAt ℝ 2 F p) (hU : ContDiffAt ℝ 2 U p) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (opticalChartCovariant Γ F v U) p := by
  have hF' := hF.differentiableAt (by norm_num)
  have hU' := hU.differentiableAt (by norm_num)
  have hDF := (optical_chart_directional_smooth (m := 1) hF (by norm_num) v).differentiableAt (by norm_num)
  have hDU := (optical_chart_directional_smooth (m := 1) hU (by norm_num) v).differentiableAt (by norm_num)
  have hΓF : DifferentiableAt ℝ (fun q => Γ (F q)) p :=
    DifferentiableAt.fun_comp' (g := Γ) (f := F) p hΓ hF'
  have hΓk : DifferentiableAt ℝ (fun q => Γ (F q) (opticalChartDirectional v F q)) p := hΓF.clm_apply hDF
  exact hDU.add (hΓk.clm_apply hU')

/-- The screen-coordinate equation for a genuine affine null geodesic variation, in a true
parallel null frame. Initial orthogonality is propagated by metric compatibility and nullity.
Math Workspace anchor: h-99d1e8b89684238c -/
theorem optical_null_geodesic_variation_screen {g : OpticalChartMetric E} {Γ : OpticalChartConnection E}
    {S : Set E} {F : (ℝ × ℝ) → E} {U : Set (ℝ × ℝ)} {I : Set ℝ}
    (hS : IsOpen S) (hU : IsOpen U) (hI : IsOpen I) (hIcv : Convex ℝ I)
    (hUI : MapsTo opticalVariationCentralLine I U) (hFS : MapsTo F U S)
    (hG : ∀ q ∈ S, ContDiffAt ℝ 2 g q) (hΓ : ∀ q ∈ S, DifferentiableAt ℝ Γ q)
    (hcompat : IsOpticalMetricCompatible g Γ S)
    (htorsion : ∀ q ∈ S, ∀ a b, Γ q a b = Γ q b a)
    (hsym : ∀ q ∈ S, ∀ a b, g q a b = g q b a)
    (hF : ∀ q ∈ U, ContDiffAt ℝ 3 F q)
    (hgeodesic : ∀ q ∈ U,
      opticalChartCovariant Γ F opticalVariationTime (opticalChartDirectional opticalVariationTime F) q = 0)
    (hnull : ∀ q ∈ U,
      g (F q) (opticalChartDirectional opticalVariationTime F q)
        (opticalChartDirectional opticalVariationTime F q) = 0)
    (frame : OpticalParallelNullFrame g Γ (fun u => F (opticalVariationCentralLine u)) I)
    {x : ℝ} (hx : x ∈ I)
    (hzero : g (F (opticalVariationCentralLine x))
      (opticalChartDirectional opticalVariationTransverse F (opticalVariationCentralLine x))
      (opticalChartDirectional opticalVariationTime F (opticalVariationCentralLine x)) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γ := fun u => F (opticalVariationCentralLine u)
    let J := fun u => opticalChartDirectional opticalVariationTransverse F (opticalVariationCentralLine u)
    let X := fun u => opticalProjectScreen (frame.coordinates u (J u))
    let R := opticalScreenTidalMatrix (opticalTidalInParallelFrame frame t)
    frame.coordinates t (J t) ∈ opticalNullOrthogonal ∧
    Rᵀ = R ∧ R.trace = LinearMap.trace ℝ E (opticalChartTidal Γ (γ t) (deriv γ t)) ∧
    (∀ i j, R i j =
      g (γ t) (opticalChartCurvature Γ (γ t) (opticalParallelScreenBasis frame t j)
        (deriv γ t) (deriv γ t)) (opticalParallelScreenBasis frame t i)) ∧
    DifferentiableAt ℝ X t ∧ HasDerivAt (deriv X) (-(R.mulVec (X t))) t := by
  let γ := fun u => F (opticalVariationCentralLine u)
  let Jp := opticalChartDirectional opticalVariationTransverse F
  let Vp := opticalChartCovariant Γ F opticalVariationTime Jp
  let J := fun u => Jp (opticalVariationCentralLine u)
  let V := fun u => Vp (opticalVariationCentralLine u)
  let Z := fun u => frame.coordinates u (J u)
  let W := fun u => frame.coordinates u (V u)
  let T := opticalTidalInParallelFrame frame
  let R := opticalScreenTidalMatrix (T t)
  have hF₂ (q : ℝ × ℝ) (hq : q ∈ U) : ContDiffAt ℝ 2 F q := (hF q hq).of_le (by norm_num)
  have hF' (u : ℝ) (hu : u ∈ I) := (hF₂ (opticalVariationCentralLine u) (hUI hu)).differentiableAt (by norm_num)
  have hJp₂ (q : ℝ × ℝ) (hq : q ∈ U) : ContDiffAt ℝ 2 Jp q :=
    optical_chart_directional_smooth (hF q hq) (by norm_num) opticalVariationTransverse
  have hJp' (u : ℝ) (hu : u ∈ I) := (hJp₂ (opticalVariationCentralLine u) (hUI hu)).differentiableAt (by norm_num)
  have hg' (q : E) (hq : q ∈ S) := (hG q hq).differentiableAt (by norm_num)
  have hγ (u : ℝ) (hu : u ∈ I) := optical_restrict_time_derivative (hF' u hu)
  have hgeoT (u : ℝ) (hu : u ∈ I) : deriv γ u = opticalChartDirectional opticalVariationTime F (opticalVariationCentralLine u) :=
    (hγ u hu).deriv
  have hperp (u : ℝ) (hu : u ∈ I) : Z u ∈ opticalNullOrthogonal := by
    have hv := optical_null_variation_initial_orthogonality hU hIcv hUI hFS hcompat hg' hsym hF₂
      (fun q hq => htorsion (F q) (hFS hq)) hgeodesic hnull hx hzero hu
    have heq := frame.metric u hu (J u) (deriv γ u)
    rw [frame.tangent u hu] at heq
    exact (optical_mem_null_orthogonal (Z u)).mpr (heq.symm.trans ((hgeoT u hu).symm ▸ hv))
  have hTact (u : ℝ) (z : OpticalNullCoordinates) : T u z = frame.coordinates u
      (opticalChartTidal Γ (γ u) (deriv γ u) ((frame.coordinates u).symm z)) := rfl
  have htide (u : ℝ) (hu : u ∈ I) := optical_chart_tidal_properties hS (hFS (hUI hu))
    (hG (γ u) (hFS (hUI hu))) (hΓ (γ u) (hFS (hUI hu))) hcompat htorsion
    (hsym (γ u) (hFS (hUI hu))) (deriv γ u)
  have hTk (u : ℝ) (hu : u ∈ I) : T u opticalNullRay = 0 := by
    rw [hTact, ← frame.tangent u hu, LinearEquiv.symm_apply_apply, (htide u hu).1, map_zero]
  have hgood := optical_tidal_screen_symmetric_trace (T t) (hTk t ht) (by
    intro a b
    have he := (htide t ht).2 ((frame.coordinates t).symm a) ((frame.coordinates t).symm b)
    rw [frame.metric t ht, frame.metric t ht, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
    exact he)
  have hZfirst (u : ℝ) (hu : u ∈ I) : HasDerivAt Z (W u) u := by
    have hder := optical_parallel_frame_derivative hI frame hu (hFS (hUI hu)) hcompat
      (hg' (γ u) (hFS (hUI hu))) (hγ u hu).differentiableAt
      (optical_restrict_time_derivative (hJp' u hu)).differentiableAt
    rw [optical_restrict_covariant_time (hF' u hu) (hJp' u hu)] at hder
    exact hder
  have hAmbient : ∀ u ∈ I, DifferentiableAt ℝ Z u ∧ HasDerivAt (deriv Z) (-(T u (Z u))) u := by
    intro u hu
    refine ⟨(hZfirst u hu).differentiableAt, ?_⟩
    have huV' : DifferentiableAt ℝ Vp (opticalVariationCentralLine u) :=
      optical_chart_covariant_diff (hΓ (γ u) (hFS (hUI hu))) (hF₂ _ (hUI hu)) (hJp₂ _ (hUI hu)) opticalVariationTime
    have huW := optical_parallel_frame_derivative hI frame hu (hFS (hUI hu)) hcompat
      (hg' (γ u) (hFS (hUI hu))) (hγ u hu).differentiableAt (optical_restrict_time_derivative huV').differentiableAt
    rw [optical_restrict_covariant_time (hF' u hu) huV'] at huW
    have huu := optical_geodesic_variation_jacobi hU hF
      (fun q hq => hΓ (F q) (hFS hq)) (fun q hq => htorsion (F q) (hFS hq))
      opticalVariationTime opticalVariationTransverse hgeodesic (hUI hu)
    rw [huu, ← hgeoT u hu, map_neg] at huW
    have huW' : HasDerivAt W (-(T u (Z u))) u := by
      rw [hTact, LinearEquiv.symm_apply_apply]
      exact huW
    apply huW'.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds hu] with w hw
    exact (hZfirst w hw).deriv
  have hX : DifferentiableAt ℝ (fun u => opticalProjectScreen (Z u)) t :=
    DifferentiableAt.fun_comp' (g := opticalProjectScreen.toContinuousLinearMap) (f := Z) t
      (opticalProjectScreen.toContinuousLinearMap.differentiableAt) (hAmbient t ht).1
  refine ⟨hperp t ht, hgood.1, ?_, optical_parallel_tidal_coefficients frame ht, hX,
    optical_project_ambient_jacobi hI hAmbient hperp hTk ht⟩
  exact hgood.2.trans (LinearMap.trace_conj' (opticalChartTidal Γ (γ t) (deriv γ t)) (frame.coordinates t))

end MathLibrary.MathematicalRelativity
