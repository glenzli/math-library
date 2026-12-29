import MathLibrary.DifferentialGeometry.CotangentOneForms

namespace MathLibrary.DifferentialGeometry.OneFormPullback
open Set Filter Manifold ChartedSpace IsManifold Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms

section General

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
variable {M N P : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E' N] [TopologicalSpace P] [ChartedSpace E'' P]
variable [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N]
  [IsManifold (𝓘(ℝ,E'')) ∞ P]

private theorem curve_reading_in_chart {p : M} {f : M → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f p)
    {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hp : p ∈ e.source) (γ : Curve E p) :
    deriv (f ∘ γ.toFun) 0 = fderiv ℝ (f ∘ e.symm) (e p) (velocity e γ) := by
  have hγ := γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)
  have hv := ((contMDiffAt_of_mem_maximalAtlas he hp).comp_of_eq hγ γ.at_zero).contDiffAt
  have hDv : HasDerivAt (e ∘ γ.toFun) (velocity e γ) 0 :=
    (hv.differentiableAt (by simp)).hasDerivAt
  have hcoord := (hf.comp_of_eq
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)) (e.left_inv hp)).contDiffAt
  have hchain := (hcoord.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hDv (by simp [γ.at_zero])
  have hout : ∀ᶠ t in 𝓝 0, γ.toFun t ∈ e.source :=
    hγ.continuousAt (by rw [γ.at_zero]; exact e.open_source.mem_nhds hp)
  have heq : (f ∘ γ.toFun) =ᶠ[𝓝 0] ((f ∘ e.symm) ∘ (e ∘ γ.toFun)) := by
    filter_upwards [hout] with t ht
    simp [Function.comp_apply,e.left_inv ht]
  exact (hchain.congr_of_eventuallyEq heq).deriv

/-- The local differential is an actual linear functional on the quotient
of smooth curves, even when the real function is only smooth at the base point. -/
noncomputable def localDf {p : M} (f : M → ℝ)
    (_hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f p) : Cotangent E p :=
  (fderiv ℝ (f ∘ (chartAt E p).symm) (chartAt E p p)).toLinearMap.comp
    (coordinateLinearEquiv (chart_mem_maximalAtlas p) (mem_chart_source E p)).toLinearMap

/-- Math Workspace anchor: h-fd3b77d3ad6d063b
The local functional applied to an actual curve class is precisely the
real derivative obtained by composing that curve with the function. -/
theorem localDf_curve {p : M} {f : M → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f p) (γ : Curve E p) :
    localDf f hf (cls γ) = deriv (f ∘ γ.toFun) 0 :=
  (curve_reading_in_chart hf (chart_mem_maximalAtlas p) (mem_chart_source E p) γ).symm

/-- Math Workspace anchor: h-fd3b77d3ad6d063b
The actual local differential has the claimed derivative expression in
any compatible chart containing the base point. -/
theorem localDf_coordinate {p : M} {f : M → ℝ}
    (hf : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f p)
    {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hp : p ∈ e.source) (v : Tangent E p) :
    localDf f hf v = fderiv ℝ (f ∘ e.symm) (e p) (coordinateLinearEquiv he hp v) := by
  refine Quotient.inductionOn v ?_
  intro γ
  change localDf f hf (cls γ) = _
  rw [localDf_curve hf γ]
  exact curve_reading_in_chart hf he hp γ

/-- The genuine global function differential on curve-quotient tangent spaces. -/
noncomputable def dFunction (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f) : CovectorField (M := M) E :=
  fun p => localDf f (hf p)

/-- Math Workspace anchor: h-fd3b77d3ad6d063b
This agrees exactly with the original actual manifold differential followed
by the standard real coordinate identification of the target tangent space. -/
theorem dFunction_eq_differential {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f) (p : M) (v : Tangent E p) :
    dFunction f hf p v =
      coordinateLinearEquiv (chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ)) (n := ∞) (f p))
        (mem_chart_source ℝ (f p)) (differential f hf v) := by
  have h := differential_linear_coordinate_formula hf
    (chart_mem_maximalAtlas p) (mem_chart_source E p)
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ)) (n := ∞) (f p)) (mem_chart_source ℝ (f p)) v
  rw [dFunction,localDf_coordinate (hf p) (chart_mem_maximalAtlas p) (mem_chart_source E p)]
  simpa [chartAt_self_eq] using h.symm

/-- Definition 4.7: actual composition with the quotient tangent differential. -/
noncomputable def pullback (F : M → N)
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    (eta : CovectorField (M := N) E') : CovectorField (M := M) E :=
  fun p => (eta (F p)).comp (differential F hF)

/-- Math Workspace anchor: h-076da0eca2eb2eb1
The pullback of a function differential is the differential of the composite. -/
theorem pullback_dFunction {F : M → N} {g : N → ℝ}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    (hg : ContMDiff (𝓘(ℝ,E')) (𝓘(ℝ,ℝ)) ∞ g) :
    pullback F hF (dFunction g hg) = dFunction (g ∘ F) (hg.comp hF) := by
  funext p
  apply LinearMap.ext
  intro v
  change dFunction g hg (F p) (differential F hF v) = _
  rw [dFunction_eq_differential hg,dFunction_eq_differential (hg.comp hF)]
  rw [differential_chain hF hg]
  rfl

/-- Math Workspace anchor: h-076da0eca2eb2eb1
Pullbacks compose contravariantly on the actual covector fields. -/
theorem pullback_chain {F : M → N} {G : N → P}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    (hG : ContMDiff (𝓘(ℝ,E')) (𝓘(ℝ,E'')) ∞ G)
    (zeta : CovectorField (M := P) E'') :
    pullback (G ∘ F) (hG.comp hF) zeta = pullback F hF (pullback G hG zeta) := by
  funext p
  apply LinearMap.ext
  intro v
  change zeta (G (F p)) (differential (G ∘ F) (hG.comp hF) v) =
    zeta (G (F p)) (differential G hG (differential F hF v))
  rw [differential_chain hF hG]
  rfl

end General

section FiniteCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ ι) M]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M]

omit [DecidableEq ι] in
private theorem coefficient_read {omega : CovectorField (M := M) (EuclideanSpace ℝ ι)}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ e.target) (i : ι) :
    coordinateCoeff omega e he i x =
      omega (e.symm x) (coordBasis he (e.map_target hx) i) := by
  classical
  simp only [coordinateCoeff,dif_pos hx]

/-- Math Workspace anchor: h-fd3b77d3ad6d063b
All coefficients are actual partial derivatives of the function's chart
expression, and give the complete cotangent expansion. -/
theorem dFunction_coordinates {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,ℝ)) ∞ f)
    {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M) (hp : p ∈ e.source) :
    dFunction f hf p = ∑ i, fderiv ℝ (f ∘ e.symm) (e p)
      (EuclideanSpace.basisFun ι ℝ i) • dx he hp i := by
  rw [covector_expansion he hp (dFunction f hf p)]
  apply Finset.sum_congr rfl
  intro i _
  rw [dFunction,localDf_coordinate (hf p) he hp,coordBasis_component]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-fd3b77d3ad6d063b
Differentiating any smooth function gives a smooth one-form in the actual
coordinatewise definition, on every chart. -/
theorem dFunction_smooth {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,ℝ)) ∞ f) :
    SmoothOneForm (dFunction f hf) := by
  intro e he i
  have H : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HD := H.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have HC : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (f ∘ e.symm) x (EuclideanSpace.basisFun ι ℝ i)) e.target :=
    HD.clm_apply contDiffOn_const
  apply HC.congr
  intro x hx
  rw [coefficient_read he hx,dFunction,localDf_coordinate (hf (e.symm x)) he
    (e.map_target hx),coordBasis_component,e.right_inv hx]

omit [DecidableEq ι] in
private theorem coordinate_function_smoothAt {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M)
    {p : M} (hp : p ∈ e.source) (i : ι) :
    ContMDiffAt (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,ℝ)) ∞ (fun q => e q i) p := by
  let r : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  exact (r.contDiff.contMDiff.contMDiffAt).comp p (contMDiffAt_of_mem_maximalAtlas he hp)

/-- Math Workspace anchor: h-fd3b77d3ad6d063b
For any true chart and every point of its source, the local differential
of each actual coordinate function equals that coordinate's dual covector. -/
theorem local_coordinate_differential {p : M}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M)
    (hp : p ∈ e.source) (i : ι) :
    localDf (fun q => e q i) (coordinate_function_smoothAt he hp i) = dx he hp i := by
  apply LinearMap.ext
  intro v
  rw [localDf_coordinate (coordinate_function_smoothAt he hp i) he hp,dx_component]
  let r : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  have H : ((fun q => e q i) ∘ e.symm) =ᶠ[𝓝 (e p)] r := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with x hx
    change e (e.symm x) i = x i
    rw [e.right_inv hx]
  rw [H.fderiv_eq,r.fderiv]
  rfl


variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ κ) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N]

omit [DecidableEq ι] [DecidableEq κ] [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M] in
private theorem composite_coordinate_smoothAt {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ F)
    {p : M} {f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)}
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N) (hq : F p ∈ f.source) (a : κ) :
    ContMDiffAt (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,ℝ)) ∞ (fun q => f (F q) a) p :=
  (coordinate_function_smoothAt hf hq a).comp p (hF p)

omit [DecidableEq ι] in
private theorem df_composite_coordinate {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ F)
    {p : M} {f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)}
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N) (hq : F p ∈ f.source)
    (a : κ) (v : Tangent (EuclideanSpace ℝ ι) p) :
    localDf (fun q => f (F q) a) (composite_coordinate_smoothAt hF hf hq a) v =
      dx hf hq a (differential F hF v) := by
  refine Quotient.inductionOn v ?_
  intro γ
  change localDf (fun q => f (F q) a) (composite_coordinate_smoothAt hF hf hq a) (cls γ) =
    dx hf hq a (differential F hF (cls γ))
  rw [localDf_curve,differential_on_class,dx_component]
  change deriv ((fun q => f (F q) a) ∘ γ.toFun) 0 =
    velocity f (mapCurve F hF γ) a
  have Hγ := γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)
  have Hc := (hF p).comp_of_eq Hγ γ.at_zero
  have H := ((contMDiffAt_of_mem_maximalAtlas hf hq).comp_of_eq Hc
    (by simp [γ.at_zero])).contDiffAt
  have HD : HasDerivAt (f ∘ F ∘ γ.toFun) (velocity f (mapCurve F hF γ)) 0 :=
    (H.differentiableAt (by simp)).hasDerivAt
  let r : EuclideanSpace ℝ κ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : κ => ℝ) a
  exact (r.hasFDerivAt.comp_hasDerivAt 0 HD).deriv

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-076da0eca2eb2eb1
On the full inverse image of a target chart, the pullback is exactly
the weighted sum of local function differentials specified in the textbook. -/
theorem pullback_coordinate_expression {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ F)
    (eta : CovectorField (M := N) (EuclideanSpace ℝ κ))
    {p : M} {f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)}
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N) (hq : F p ∈ f.source) :
    pullback F hF eta p =
      ∑ a, eta (F p) (coordBasis hf hq a) •
        localDf (fun q => f (F q) a) (composite_coordinate_smoothAt hF hf hq a) := by
  apply LinearMap.ext
  intro v
  change eta (F p) (differential F hF v) = _
  rw [covector_reading hf hq]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    df_composite_coordinate hF hf hq,dx_component]

/-- True restricted source chart for the map into a chosen target chart. -/
def pullbackDomain (F : M → N)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι))
    (f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)) : Set (EuclideanSpace ℝ ι) :=
  e.target ∩ e.symm ⁻¹' (F ⁻¹' f.source)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [ChartedSpace (EuclideanSpace ℝ ι) M] [ChartedSpace (EuclideanSpace ℝ κ) N]
  [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M]
  [IsManifold (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N] in
private theorem pullbackDomain_open {F : M → N} (hF : Continuous F)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι))
    (f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)) :
    IsOpen (pullbackDomain F e f) :=
  e.continuousOn_symm.isOpen_inter_preimage e.open_target (f.open_source.preimage hF)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem map_coordinate_smooth {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ F)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    {f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N) :
    ContDiffOn ℝ ∞ (f ∘ F ∘ e.symm) (pullbackDomain F e f) :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hf).comp
    (hF.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left))
    inter_subset_right)

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-076da0eca2eb2eb1
In the true source and target charts, the pulled-back coefficients are the
target coefficients at the composed base map times its actual Jacobian. -/
theorem pullback_coefficient_formula {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ F)
    (eta : CovectorField (M := N) (EuclideanSpace ℝ κ))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    {f : OpenPartialHomeomorph N (EuclideanSpace ℝ κ)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ pullbackDomain F e f) (i : ι) :
    coordinateCoeff (pullback F hF eta) e he i x =
      ∑ a, coordinateCoeff eta f hf a (f (F (e.symm x))) *
        fderiv ℝ (f ∘ F ∘ e.symm) x (EuclideanSpace.basisFun ι ℝ i) a := by
  have hp : e.symm x ∈ e.source := e.map_target hx.1
  have hq : F (e.symm x) ∈ f.source := hx.2
  rw [coefficient_read he hx.1]
  change eta (F (e.symm x)) (differential F hF (coordBasis he hp i)) = _
  rw [covector_reading hf hq,differential_linear_coordinate_formula hF he hp hf hq,coordBasis_component]
  rw [e.right_inv hx.1]
  apply Finset.sum_congr rfl
  intro a _
  rw [coefficient_read hf (f.map_source hq)]
  have H : ∀ q (hq' : q ∈ f.source), q = F (e.symm x) →
      eta q (coordBasis hf hq' a) = eta (F (e.symm x)) (coordBasis hf hq a) := by
    intro q hq' h
    subst q
    rfl
  rw [H _ _ (f.left_inv hq)]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-076da0eca2eb2eb1
The pullback of a smooth one-form is smooth in every true chart,
without assuming injectivity or invertibility of the smooth map. -/
theorem pullback_smooth {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ ι)) (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ F)
    {eta : CovectorField (M := N) (EuclideanSpace ℝ κ)} (hEta : SmoothOneForm eta) :
    SmoothOneForm (pullback F hF eta) := by
  intro e he i x hx
  let f := chartAt (EuclideanSpace ℝ κ) (F (e.symm x))
  have hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ κ)) ∞ N := chart_mem_maximalAtlas _
  have hx' : x ∈ pullbackDomain F e f := ⟨hx,mem_chart_source _ _⟩
  have Hopen := pullbackDomain_open hF.continuous e f
  have Hg := map_coordinate_smooth hF he hf
  have HD := Hg.fderiv_of_isOpen Hopen (m := ∞) (by simp)
  have HJ (a : κ) : ContDiffOn ℝ ∞
      (fun u => fderiv ℝ (f ∘ F ∘ e.symm) u (EuclideanSpace.basisFun ι ℝ i) a)
      (pullbackDomain F e f) := by
    let r : EuclideanSpace ℝ κ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : κ => ℝ) a
    have HH : ContDiffOn ℝ ∞ (fun u => fderiv ℝ (f ∘ F ∘ e.symm) u
        (EuclideanSpace.basisFun ι ℝ i)) (pullbackDomain F e f) := HD.clm_apply contDiffOn_const
    exact r.contDiff.comp_contDiffOn HH
  have HB (a : κ) : ContDiffOn ℝ ∞
      (fun u => coordinateCoeff eta f hf a (f (F (e.symm u)))) (pullbackDomain F e f) :=
    (hEta f hf a).comp Hg (fun _ hu => f.map_source hu.2)
  have HS : ContDiffOn ℝ ∞ (fun u => ∑ a, coordinateCoeff eta f hf a (f (F (e.symm u))) *
      fderiv ℝ (f ∘ F ∘ e.symm) u (EuclideanSpace.basisFun ι ℝ i) a) (pullbackDomain F e f) :=
    ContDiffOn.sum (fun a _ => (HB a).mul (HJ a))
  have H := HS.congr (fun u hu => pullback_coefficient_formula hF eta he hf hu i)
  exact (H.contDiffAt (Hopen.mem_nhds hx')).contDiffWithinAt

end FiniteCoordinates

section RankOneExercise

noncomputable def planePoint (s t : ℝ) : Plane :=
  s • planeSingle 0 1 + t • planeSingle 1 1

private theorem planePoint_zero (s t : ℝ) : planePoint s t 0 = s := by
  simp [planePoint,planeSingle]

private theorem planePoint_one (s t : ℝ) : planePoint s t 1 = t := by
  simp [planePoint,planeSingle]

/-- The actual nonlinear, non-injective map of the plane into the plane. -/
noncomputable def rankOneMap (p : Plane) : Plane :=
  planePoint (p 0) ((p 0)^2)

private theorem rankOne_contDiff : ContDiff ℝ ∞ rankOneMap := by
  let r : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have Hr : ContDiff ℝ ∞ (fun p : Plane => p 0) := r.contDiff
  have H0 : ContDiff ℝ ∞ (fun _ : Plane => planeSingle 0 1) := contDiff_const
  have H1 : ContDiff ℝ ∞ (fun _ : Plane => planeSingle 1 1) := contDiff_const
  exact (Hr.smul H0).add ((Hr.pow 2).smul H1)

theorem rankOne_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ rankOneMap :=
  rankOne_contDiff.contMDiff

private theorem rankOne_deriv (p w : Plane) :
    fderiv ℝ rankOneMap p w = planePoint (w 0) (2*p 0*w 0) := by
  let r : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have Hr : HasFDerivAt (fun p : Plane => p 0) r p := r.hasFDerivAt
  have HD := (Hr.smul_const (planeSingle 0 1)).add ((Hr.pow 2).smul_const (planeSingle 1 1))
  change fderiv ℝ ((fun y : Plane => y 0 • planeSingle 0 1) +
    fun y : Plane => (y 0)^2 • planeSingle 1 1) p w = _
  rw [HD.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
    nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul]
  rw [show (2-1 : ℕ) = 1 by decide,pow_one]
  rfl

/-- Math Workspace anchor: h-dbe46a788d947b71
The actual curve-quotient differential has exactly the two claimed tangent
coordinate components, not merely an abstract rank-one linear map. -/
theorem rankOne_differential_components (p : Plane) (w : Tangent Plane p) :
    dx0 (rankOneMap p) (differential rankOneMap rankOne_smooth w) = dx0 p w ∧
    dy1 (rankOneMap p) (differential rankOneMap rankOne_smooth w) =
      2 * p 0 * dx0 p w := by
  let a := coordinateLinearEquiv xy_mem (xy_source p) w
  have H := differential_linear_coordinate_formula rankOne_smooth xy_mem (xy_source p)
    xy_mem (xy_source (rankOneMap p)) w
  change coordinateLinearEquiv xy_mem (xy_source (rankOneMap p))
    (differential rankOneMap rankOne_smooth w) = fderiv ℝ rankOneMap p a at H
  rw [rankOne_deriv] at H
  simp only [dx0,dy1,dx_component,H,planePoint_zero,planePoint_one]
  exact ⟨rfl,rfl⟩

/-- Actual one-form A dx + B dy on the plane. -/
noncomputable def abForm (A B : Plane → ℝ) : CovectorField (M := Plane) Plane :=
  fun p => A p • dx0 p + B p • dy1 p

/-- Math Workspace anchor: h-dbe46a788d947b71
For any given smooth coefficient functions, that field is an actual smooth one-form. -/
theorem abForm_smooth {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    SmoothOneForm (abForm A B) := by
  apply (smooth_iff_cover (abForm A B)).mpr
  intro p
  refine ⟨xyChart,xy_mem,xy_source p,?_⟩
  intro i
  have hc (x : Plane) : coordinateCoeff (abForm A B) xyChart xy_mem i x =
      A x * (if (0 : Fin 2) = i then 1 else 0) +
      B x * (if (1 : Fin 2) = i then 1 else 0) := by
    have hx : x ∈ xyChart.target := mem_univ _
    rw [coefficient_read xy_mem hx]
    change abForm A B x (coordBasis xy_mem (xy_source x) i) = _
    simp only [abForm,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      dx0,dy1,dx_on_basis]
  have H : ContDiff ℝ ∞ (fun x : Plane => A x * (if (0 : Fin 2) = i then 1 else 0) +
      B x * (if (1 : Fin 2) = i then 1 else 0)) :=
    (hA.mul contDiff_const).add (hB.mul contDiff_const)
  exact H.contDiffOn.congr (fun x _ => hc x)

/-- Math Workspace anchor: h-dbe46a788d947b71
The pullback is the exact actual one-form, pointwise on all real tangent vectors.
No smoothness is needed for this pointwise algebraic formula. -/
theorem pullback_ab_formula (A B : Plane → ℝ) (p : Plane) :
    pullback rankOneMap rankOne_smooth (abForm A B) p =
      (A (rankOneMap p) + 2*p 0*B (rankOneMap p)) • dx0 p := by
  apply LinearMap.ext
  intro w
  have H := rankOne_differential_components p w
  simp only [pullback,LinearMap.comp_apply,abForm,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,H.1,H.2]
  ring

/-- Math Workspace anchor: h-dbe46a788d947b71
At actual source coordinates (s,t), this is the required expression
with A and B evaluated at the actual point (s,s²). -/
theorem pullback_ab_at_coordinates (A B : Plane → ℝ) (s t : ℝ) :
    pullback rankOneMap rankOne_smooth (abForm A B) (planePoint s t) =
      (A (planePoint s (s^2)) + 2*s*B (planePoint s (s^2))) • dx0 (planePoint s t) := by
  rw [pullback_ab_formula]
  simp only [rankOneMap,planePoint_zero]

/-- Math Workspace anchor: h-9074cebc71f8baa3
The pullback vanishes everywhere exactly when the stated coefficient is
zero for every real s, including all points of the source plane. -/
theorem pullback_ab_zero_iff (A B : Plane → ℝ) :
    (∀ p, pullback rankOneMap rankOne_smooth (abForm A B) p = 0) ↔
      ∀ s : ℝ, A (planePoint s (s^2)) + 2*s*B (planePoint s (s^2)) = 0 := by
  constructor
  · intro h s
    let p := planePoint s 0
    have hp0 : p 0 = s := planePoint_zero s 0
    have H := congrArg (fun l : Cotangent Plane p => l (coordBasis xy_mem (xy_source p) 0)) (h p)
    rw [pullback_ab_formula] at H
    simp [LinearMap.smul_apply,smul_eq_mul,dx0,dx_on_basis] at H
    simpa only [rankOneMap,hp0] using H
  · intro h p
    rw [pullback_ab_formula]
    have H := h (p 0)
    change A (rankOneMap p) + 2*p 0*B (rankOneMap p) = 0 at H
    rw [H,zero_smul]

/-- The actual function with nowhere-zero differential but identically
zero differential after pullback by the rank-one map. -/
def witnessFunction (p : Plane) : ℝ := p 1 - (p 0)^2

theorem witness_smooth :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞ witnessFunction := by
  let r0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let r1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have H0 : ContDiff ℝ ∞ (fun p : Plane => p 0) := r0.contDiff
  have H1 : ContDiff ℝ ∞ (fun p : Plane => p 1) := r1.contDiff
  exact (H1.sub (H0.pow 2)).contMDiff

private theorem witness_fderiv (p w : Plane) :
    fderiv ℝ witnessFunction p w = w 1 - 2*p 0*w 0 := by
  let r0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let r1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have H0 : HasFDerivAt (fun p : Plane => p 0) r0 p := r0.hasFDerivAt
  have H1 : HasFDerivAt (fun p : Plane => p 1) r1 p := r1.hasFDerivAt
  have H := H1.sub (H0.pow 2)
  change fderiv ℝ ((fun p : Plane => p 1) - fun p : Plane => (p 0)^2) p w = _
  rw [H.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul]
  rw [show (2-1 : ℕ) = 1 by decide,pow_one]
  rfl

/-- Math Workspace anchor: h-9074cebc71f8baa3
The actual differential of y−x² is dy−2x dx, hence nonzero at every point. -/
theorem witness_differential (p : Plane) :
    dFunction witnessFunction witness_smooth p = dy1 p - (2*p 0) • dx0 p ∧
    dFunction witnessFunction witness_smooth p ≠ 0 := by
  have H : dFunction witnessFunction witness_smooth p = dy1 p - (2*p 0) • dx0 p := by
    apply LinearMap.ext
    intro w
    rw [dFunction,localDf_coordinate (witness_smooth p) xy_mem (xy_source p)]
    change fderiv ℝ witnessFunction p (coordinateLinearEquiv xy_mem (xy_source p) w) = _
    rw [witness_fderiv]
    simp only [dy1,dx0,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,dx_component]
  refine ⟨H,?_⟩
  intro h
  rw [H] at h
  have H' := congrArg (fun l : Cotangent Plane p => l (coordBasis xy_mem (xy_source p) 1)) h
  simp [dy1,dx0,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,dx_on_basis] at H'

/-- Math Workspace anchor: h-9074cebc71f8baa3
Its differential evaluates to exactly one on the actual vertical coordinate basis. -/
theorem witness_vertical_reading (p : Plane) :
    dFunction witnessFunction witness_smooth p (coordBasis xy_mem (xy_source p) 1) = 1 := by
  rw [(witness_differential p).1]
  simp [dy1,dx0,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,dx_on_basis]

/-- Math Workspace anchor: h-9074cebc71f8baa3
The composition is genuinely zero on all points. The functorial chain
formula identifies the vanishing pullback with its differential. -/
theorem witness_pullback_zero :
    (∀ p : Plane, witnessFunction (rankOneMap p) = 0) ∧
      pullback rankOneMap rankOne_smooth (dFunction witnessFunction witness_smooth) =
        (fun p : Plane => (0 : Cotangent Plane p)) := by
  have HC : ∀ p : Plane, witnessFunction (rankOneMap p) = 0 := by
    intro p
    simp [witnessFunction,rankOneMap,planePoint_zero,planePoint_one]
  refine ⟨HC,?_⟩
  rw [pullback_dFunction rankOne_smooth witness_smooth]
  funext p
  apply LinearMap.ext
  intro w
  rw [dFunction,localDf_coordinate ((witness_smooth.comp rankOne_smooth) p) xy_mem (xy_source p)]
  have heq : (witnessFunction ∘ rankOneMap) ∘ (xyChart.symm) = (fun _ : Plane => (0 : ℝ)) :=
    funext fun x => HC (xyChart.symm x)
  rw [heq]
  change fderiv ℝ (Function.const Plane (0 : ℝ)) _ _ = _
  rw [fderiv_const]
  rfl

end RankOneExercise
end MathLibrary.DifferentialGeometry.OneFormPullback
