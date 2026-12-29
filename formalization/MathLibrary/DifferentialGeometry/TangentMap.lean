import MathLibrary.DifferentialGeometry.CurveTangentBundle
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Functorial tangent map of the actual curve-quotient tangent bundle. -/
namespace MathLibrary.DifferentialGeometry.TangentMap
open Set Filter Manifold ChartedSpace IsManifold
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CurveTangentBundle

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
variable {M N P : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E' N] [TopologicalSpace P] [ChartedSpace E'' P]
variable [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N]
  [IsManifold (𝓘(ℝ,E'')) ∞ P]

/-- Math Workspace anchor: h-774078be5eefa051
The map between the dependent sums of genuine curve classes. -/
noncomputable def liftMap (F : M → N)
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F) (z : CurveBundle E M) : CurveBundle E' N :=
  ⟨F z.1, differential F hF z.2⟩

/-- Exact source coordinate domain obtained by intersecting the source
chart with the inverse image of the target chart. -/
def mapDomain (F : M → N) (e : OpenPartialHomeomorph M E)
    (f : OpenPartialHomeomorph N E') : Set E :=
  e.target ∩ e.symm ⁻¹' (F ⁻¹' f.source)

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] [ChartedSpace E M] [ChartedSpace E' N]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N] in
theorem mapDomain_eq_image (F : M → N) (e : OpenPartialHomeomorph M E)
    (f : OpenPartialHomeomorph N E') :
    mapDomain F e f = e '' (e.source ∩ F ⁻¹' f.source) := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨e.symm x,⟨e.map_target hx,hx'⟩,e.right_inv hx⟩
  · rintro ⟨p,⟨hp,hp'⟩,rfl⟩
    refine ⟨e.map_source hp,?_⟩
    change F (e.symm (e p)) ∈ f.source
    rwa [e.left_inv hp]

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] [ChartedSpace E M] [ChartedSpace E' N]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N] in
theorem mapDomain_open {F : M → N} (hF : Continuous F) (e : OpenPartialHomeomorph M E)
    (f : OpenPartialHomeomorph N E') : IsOpen (mapDomain F e f) :=
  e.continuousOn_symm.isOpen_inter_preimage e.open_target (f.open_source.preimage hF)

/-- Actual map in arbitrary source and target bundle coordinates. -/
noncomputable def coordinateMap (F : M → N) (e : OpenPartialHomeomorph M E)
    (f : OpenPartialHomeomorph N E') (x : E × E) : E' × E' :=
  (f (F (e.symm x.1)), fderiv ℝ (f ∘ F ∘ e.symm) x.1 x.2)

/-- Math Workspace anchor: h-774078be5eefa051
The coordinate expression is exactly the ordinary derivative of the real
coordinate expression of the base map, applied to the actual tangent coordinate. -/
theorem liftMap_coordinate_formula {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    {e : OpenPartialHomeomorph M E} {f : OpenPartialHomeomorph N E'}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hf : f ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N)
    {x : E × E} (hx : x.1 ∈ mapDomain F e f) :
    bundleChart f hf (liftMap F hF ((bundleChart e he).symm x)) =
      coordinateMap F e f x := by
  let b := bundleChart e he
  let z := b.symm x
  have hz : z.1 ∈ e.source := e.map_target hx.1
  have hFz : F z.1 ∈ f.source := hx.2
  have hx' : x ∈ b.target := hx.1
  have hc := (bundle_chart_formula he).2.2 z.1 hz z.2
  have hxy : (e z.1, coordinateLinearEquiv he hz z.2) = x :=
    hc.symm.trans (b.right_inv hx')
  change bundleChart f hf (⟨F z.1,differential F hF z.2⟩ : CurveBundle E' N) = _
  rw [(bundle_chart_formula hf).2.2 (F z.1) hFz (differential F hF z.2)]
  rw [differential_linear_coordinate_formula hF he hz hf hFz]
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg Prod.snd hxy
  change e z.1 = x.1 at h1
  change coordinateLinearEquiv he hz z.2 = x.2 at h2
  rw [h1,h2]
  rfl

private theorem base_coordinate_smooth {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    {e : OpenPartialHomeomorph M E} {f : OpenPartialHomeomorph N E'}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hf : f ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N) :
    ContDiffOn ℝ ∞ (f ∘ F ∘ e.symm) (mapDomain F e f) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_of_mem_maximalAtlas hf).comp
    (hF.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left))
    inter_subset_right

/-- Math Workspace anchor: h-98d8765d1f336a87
The derivative family and evaluation on the vector constitute a genuinely
smooth coordinate map on precisely the stated open source domain. -/
theorem coordinateMap_smooth {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    {e : OpenPartialHomeomorph M E} {f : OpenPartialHomeomorph N E'}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hf : f ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N) :
    ContDiffOn ℝ ∞ (coordinateMap F e f) (Prod.fst ⁻¹' mapDomain F e f) := by
  have H := base_coordinate_smooth hF he hf
  have HD := H.fderiv_of_isOpen (mapDomain_open hF.continuous e f) (m := ∞) (by simp)
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : E × E → E) (Prod.fst ⁻¹' mapDomain F e f) :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : E × E → E) (Prod.fst ⁻¹' mapDomain F e f) :=
    contDiff_snd.contDiffOn
  exact (H.comp hfst (fun _ hx => hx)).prodMk ((HD.comp hfst (fun _ hx => hx)).clm_apply hsnd)

/-- Math Workspace anchor: h-774078be5eefa051
The map of actual curve-quotient tangent bundles is genuinely smooth
for their previously constructed manifold structures. -/
theorem liftMap_smooth {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F) :
    ContMDiff (𝓘(ℝ,E × E)) (𝓘(ℝ,E' × E')) ∞ (liftMap F hF) := by
  intro z
  let e := chartAt E z.1
  let f := chartAt E' (F z.1)
  have he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M := chart_mem_maximalAtlas _
  have hf : f ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N := chart_mem_maximalAtlas _
  let b := bundleChart e he
  let c := bundleChart f hf
  have hb : b ∈ maximalAtlas (𝓘(ℝ,E × E)) ∞ (CurveBundle E M) :=
    subset_maximalAtlas (bundle_chart_mem_atlas he)
  have hc : c ∈ maximalAtlas (𝓘(ℝ,E' × E')) ∞ (CurveBundle E' N) :=
    subset_maximalAtlas (bundle_chart_mem_atlas hf)
  have hzb : z ∈ b.source := mem_chart_source E z.1
  have hzc : liftMap F hF z ∈ c.source := mem_chart_source E' (F z.1)
  have hcsource : (b z).1 ∈ mapDomain F e f := by
    change e z.1 ∈ mapDomain F e f
    refine ⟨e.map_source hzb,?_⟩
    change F (e.symm (e z.1)) ∈ f.source
    rw [e.left_inv hzb]
    exact hzc
  have hbSmooth := contMDiffAt_of_mem_maximalAtlas hb hzb
  let U : Set (E × E) := Prod.fst ⁻¹' mapDomain F e f
  have hU : IsOpen U := (mapDomain_open hF.continuous e f).preimage continuous_fst
  have hx : b z ∈ U := hcsource
  have hdSmooth := ((coordinateMap_smooth hF he hf).contDiffAt (hU.mem_nhds hx)).contMDiffAt
  have coordEq : c (liftMap F hF z) = coordinateMap F e f (b z) := by
    have H := liftMap_coordinate_formula hF he hf hcsource
    change c (liftMap F hF (b.symm (b z))) = _ at H
    rwa [b.left_inv hzb] at H
  have hct : coordinateMap F e f (b z) ∈ c.target := coordEq ▸ c.map_source hzc
  have hciSmooth := contMDiffAt_symm_of_mem_maximalAtlas hc hct
  have HH := hciSmooth.comp z (hdSmooth.comp z hbSmooth)
  apply HH.congr_of_eventuallyEq
  have hN : ∀ᶠ y in 𝓝 z, y ∈ b.source := b.open_source.mem_nhds hzb
  have hU' : ∀ᶠ y in 𝓝 z, b y ∈ U := hbSmooth.continuousAt (hU.mem_nhds hx)
  filter_upwards [hN,hU'] with y hy hy'
  have hyexact : (b y).1 ∈ mapDomain F e f := hy'
  have hyc : liftMap F hF y ∈ c.source := by
    change F y.1 ∈ f.source
    have hyF : F (e.symm (b y).1) ∈ f.source := hyexact.2
    have hby : (b y).1 = e y.1 := rfl
    rwa [hby,e.left_inv hy] at hyF
  have H := liftMap_coordinate_formula hF he hf hyexact
  change c (liftMap F hF (b.symm (b y))) = _ at H
  rw [b.left_inv hy] at H
  change liftMap F hF y = c.symm (coordinateMap F e f (b y))
  rw [← H, c.left_inv hyc]

/-- Math Workspace anchor: h-98d8765d1f336a87
The chain law holds as equality of actual maps of dependent sums. -/
theorem liftMap_chain {F : M → N} {G : N → P}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    (hG : ContMDiff (𝓘(ℝ,E')) (𝓘(ℝ,E'')) ∞ G) :
    liftMap (G ∘ F) (hG.comp hF) = liftMap G hG ∘ liftMap F hF := by
  funext z
  rcases z with ⟨p,v⟩
  change (⟨G (F p),differential (G ∘ F) (hG.comp hF) v⟩ : CurveBundle E'' P) =
    ⟨G (F p),differential G hG (differential F hF v)⟩
  rw [differential_chain hF hG]
  rfl

/-- Math Workspace anchor: h-98d8765d1f336a87
The genuine tangent map of the identity is the identity. -/
theorem liftMap_id :
    liftMap (id : M → M) (contMDiff_id (I := 𝓘(ℝ,E)) (n := ∞)) =
      (id : CurveBundle E M → CurveBundle E M) := by
  funext z
  rcases z with ⟨p,v⟩
  change (⟨p,differential (id : M → M) _ v⟩ : CurveBundle E M) = ⟨p,v⟩
  rw [differential_id]
  rfl

private theorem liftMap_congr {F G : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    (hG : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ G) (h : F = G) :
    liftMap F hF = liftMap G hG := by
  subst G
  rfl

/-- Math Workspace anchor: h-774078be5eefa051
The tangent map of a real diffeomorphism is an actual diffeomorphism of
the constructed bundles, with tangent map of the inverse as inverse. -/
noncomputable def liftDiffeomorph (F : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E')⟯ N) :
    CurveBundle E M ≃ₘ⟮𝓘(ℝ,E × E),𝓘(ℝ,E' × E')⟯ CurveBundle E' N where
  toFun := liftMap F F.contMDiff
  invFun := liftMap F.symm F.symm.contMDiff
  left_inv := by
    have H : (F.symm : N → M) ∘ (F : M → N) = id := funext F.left_inv
    have HH := liftMap_congr (F.symm.contMDiff.comp F.contMDiff)
      (contMDiff_id (I := 𝓘(ℝ,E)) (n := ∞)) H
    rw [liftMap_chain F.contMDiff F.symm.contMDiff,liftMap_id] at HH
    exact fun z => congrFun HH z
  right_inv := by
    have H : (F : M → N) ∘ (F.symm : N → M) = id := funext F.right_inv
    have HH := liftMap_congr (F.contMDiff.comp F.symm.contMDiff)
      (contMDiff_id (I := 𝓘(ℝ,E')) (n := ∞)) H
    rw [liftMap_chain F.symm.contMDiff F.contMDiff,liftMap_id] at HH
    exact fun z => congrFun HH z
  contMDiff_toFun := liftMap_smooth F.contMDiff
  contMDiff_invFun := liftMap_smooth F.symm.contMDiff

/-- Math Workspace anchor: h-98d8765d1f336a87
Explicit equality of the diffeomorphism's inverse and the tangent map of the inverse. -/
theorem liftDiffeomorph_inverse (F : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E')⟯ N) :
    ((liftDiffeomorph F).symm : CurveBundle E' N → CurveBundle E M) =
      liftMap F.symm F.symm.contMDiff := rfl

end MathLibrary.DifferentialGeometry.TangentMap
