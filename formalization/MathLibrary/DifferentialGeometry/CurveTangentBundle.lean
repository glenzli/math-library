import MathLibrary.DifferentialGeometry.TangentCurves
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Bases
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MathLibrary.DifferentialGeometry.CurveTangentBundle
open Set Filter Manifold ChartedSpace IsManifold
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves

section Reparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold (𝓘(ℝ,E)) ∞ M]

/-- Genuine local interval parameter map respecting the original curve's domain. -/
structure Parameter {p : M} (γ : Curve E p) where
  domain : Set ℝ
  domain_open : IsOpen domain
  domain_interval : OrdConnected domain
  zero_mem : (0 : ℝ) ∈ domain
  toFun : ℝ → ℝ
  at_zero : toFun 0 = 0
  smooth : ContDiffOn ℝ ∞ toFun domain
  mapsTo : MapsTo toFun domain γ.domain

def reparam {p : M} (γ : Curve E p) (h : Parameter γ) : Curve E p where
  domain := h.domain
  domain_open := h.domain_open
  domain_interval := h.domain_interval
  zero_mem := h.zero_mem
  toFun := γ.toFun ∘ h.toFun
  at_zero := by simp [h.at_zero, γ.at_zero]
  smooth := γ.smooth.comp (contMDiffOn_iff_contDiffOn.mpr h.smooth) h.mapsTo

private theorem reparam_velocity {p : M} (γ : Curve E p) (h : Parameter γ)
    {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) :
    velocity e (reparam γ h) = deriv h.toFun 0 • velocity e γ := by
  have hγ := γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)
  have hd := ((contMDiffAt_of_mem_maximalAtlas he hp).comp_of_eq hγ γ.at_zero).contDiffAt
  have hdh := h.smooth.contDiffAt (h.domain_open.mem_nhds h.zero_mem)
  exact (HasDerivAt.scomp_of_eq 0 (hd.differentiableAt (by simp)).hasDerivAt
    (hdh.differentiableAt (by simp)).hasDerivAt h.at_zero.symm).deriv

/-- Math Workspace anchor: h-b44739247667a3e6
The curve class is rescaled by the real derivative of the reparametrization. -/
theorem reparam_class {p : M} (γ : Curve E p) (h : Parameter γ) :
    cls (reparam γ h) = deriv h.toFun 0 • cls γ := by
  let e := chartAt E p
  have he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E p
  let C := coordinateLinearEquiv he hp
  apply C.injective
  rw [C.map_smul]
  exact reparam_velocity γ h he hp

/-- Math Workspace anchor: h-b44739247667a3e6
The exact equivalence criterion includes a zero original velocity. -/
theorem reparam_equiv_iff {p : M} (γ : Curve E p) (h : Parameter γ) :
    cls (reparam γ h) = cls γ ↔ cls γ = 0 ∨ deriv h.toFun 0 = 1 := by
  rw [reparam_class]
  let C := coordinateLinearEquiv
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p) (mem_chart_source E p)
  constructor
  · intro heq
    have H := congrArg C heq
    rw [C.map_smul] at H
    have H' : (deriv h.toFun 0 - 1) • C (cls γ) = 0 := by
      rw [sub_smul, one_smul, H, sub_self]
    rcases smul_eq_zero.mp H' with h0 | hv
    · exact Or.inr (sub_eq_zero.mp h0)
    · exact Or.inl (C.injective (hv.trans C.map_zero.symm))
  · rintro (h0 | h1)
    · simp [h0]
    · simp [h1]

def parabola : Curve (ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) where
  domain := univ
  domain_open := isOpen_univ
  domain_interval := ordConnected_univ
  zero_mem := mem_univ _
  toFun := fun t => (t,t^2)
  at_zero := by simp
  smooth := (contDiff_id.prodMk (contDiff_id.pow 2)).contMDiff.contMDiffOn

def fullParameter (h : ℝ → ℝ) (hz : h 0 = 0) (hs : ContDiff ℝ ∞ h) :
    Parameter parabola where
  domain := univ
  domain_open := isOpen_univ
  domain_interval := ordConnected_univ
  zero_mem := mem_univ _
  toFun := h
  at_zero := hz
  smooth := hs.contDiffOn
  mapsTo := mapsTo_univ _ _

def hplus : Parameter parabola :=
  fullParameter (fun t => t + t^2) (by simp) (contDiff_id.add (contDiff_id.pow 2))
def hneg : Parameter parabola :=
  fullParameter (fun t => -t) (by simp) contDiff_id.neg
def hcub : Parameter parabola :=
  fullParameter (fun t => t^3) (by simp) (contDiff_id.pow 3)

private theorem hplus_deriv : deriv hplus.toFun 0 = 1 := by
  simp [hplus,fullParameter]
private theorem hneg_deriv : deriv hneg.toFun 0 = -1 := by
  simp [hneg,fullParameter]
private theorem hcub_deriv : deriv hcub.toFun 0 = 0 := by
  simp [hcub,fullParameter]

private theorem parabola_velocity : velocity (chartAt (ℝ × ℝ) ((0 : ℝ),(0 : ℝ))) parabola =
    ((1 : ℝ),(0 : ℝ)) := by
  simpa [velocity, chartAt_self_eq, parabola] using
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_pow 2 0)).deriv

/-- Math Workspace anchor: h-b44739247667a3e6
The three actual representatives have the requested standard-coordinate velocities. -/
theorem concrete_velocities :
    let e := chartAt (ℝ × ℝ) ((0 : ℝ),(0 : ℝ))
    velocity e parabola = ((1 : ℝ),(0 : ℝ)) ∧
    velocity e (reparam parabola hplus) = ((1 : ℝ),(0 : ℝ)) ∧
    velocity e (reparam parabola hneg) = ((-1 : ℝ),(0 : ℝ)) ∧
    velocity e (reparam parabola hcub) = ((0 : ℝ),(0 : ℝ)) := by
  let e := chartAt (ℝ × ℝ) ((0 : ℝ),(0 : ℝ))
  have he : e ∈ maximalAtlas (𝓘(ℝ,ℝ × ℝ)) ∞ (ℝ × ℝ) := chart_mem_maximalAtlas _
  have hp : ((0 : ℝ),(0 : ℝ)) ∈ e.source := mem_chart_source _ _
  change velocity e parabola = _ ∧ _
  refine ⟨parabola_velocity, ?_, ?_, ?_⟩
  · rw [reparam_velocity parabola hplus he hp, hplus_deriv, parabola_velocity, one_smul]
  · rw [reparam_velocity parabola hneg he hp, hneg_deriv, parabola_velocity]
    norm_num
  · rw [reparam_velocity parabola hcub he hp, hcub_deriv, zero_smul]
    rfl

/-- Math Workspace anchor: h-1badbbddce876164
Only the first curve has the original class; the cubic reparametrization is
not constant on its interval despite giving the zero class. -/
theorem concrete_equivalence :
    cls (reparam parabola hplus) = cls parabola ∧
    cls (reparam parabola hneg) ≠ cls parabola ∧
    cls (reparam parabola hcub) ≠ cls parabola ∧
    cls (reparam parabola hcub) = 0 ∧
    (∃ a b, a ∈ (reparam parabola hcub).domain ∧ b ∈ (reparam parabola hcub).domain ∧
      (reparam parabola hcub).toFun a ≠ (reparam parabola hcub).toFun b) := by
  let C := coordinateLinearEquiv
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ × ℝ)) (n := ∞) ((0 : ℝ),(0 : ℝ)))
    (mem_chart_source (ℝ × ℝ) ((0 : ℝ),(0 : ℝ)))
  have hnonzero : cls parabola ≠ 0 := by
    intro h
    have H := congrArg C h
    rw [C.map_zero] at H
    change velocity (chartAt (ℝ × ℝ) ((0 : ℝ),(0 : ℝ))) parabola = _ at H
    rw [parabola_velocity] at H
    have := congrArg Prod.fst H
    norm_num at this
  refine ⟨(reparam_equiv_iff parabola hplus).mpr (Or.inr hplus_deriv), ?_, ?_, ?_, ?_⟩
  · intro h
    rw [reparam_equiv_iff, hneg_deriv] at h
    exact h.elim hnonzero (by norm_num)
  · intro h
    rw [reparam_equiv_iff, hcub_deriv] at h
    exact h.elim hnonzero (by norm_num)
  · rw [reparam_class, hcub_deriv, zero_smul]
  · refine ⟨0,1,mem_univ _,mem_univ _,?_⟩
    simp [reparam,parabola,hcub,fullParameter]

end Reparametrization


section Bundle

attribute [local instance] Classical.propDecidable

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- The actual dependent sum of the quotient spaces of smooth curves. -/
def CurveBundle := Σ p : M, Tangent E p

variable {E M}
variable [IsManifold (𝓘(ℝ,E)) ∞ M]

def proj (z : CurveBundle E M) : M := z.1

/-- Genuine local chart, recording the base point and its curve-class component.
Values outside the two domains are arbitrary and do not affect the partial equivalence. -/
noncomputable def bundlePartial (e : OpenPartialHomeomorph M E)
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    PartialEquiv (CurveBundle E M) (E × E) where
  toFun z := (e z.1, if hz : z.1 ∈ e.source then coordinate he hz z.2 else 0)
  invFun x := ⟨e.symm x.1, if hx : x.1 ∈ e.target then
    (coordinateEquiv he (e.map_target hx)).symm x.2 else
    (baseEquiv (e.symm x.1)).symm x.2⟩
  source := {z | z.1 ∈ e.source}
  target := {x | x.1 ∈ e.target}
  map_source' := by intro z hz; exact e.map_source hz
  map_target' := by intro x hx; exact e.map_target hx
  left_inv' := by
    rintro ⟨p,v⟩ hp
    change p ∈ e.source at hp
    dsimp
    simp only [dif_pos hp, dif_pos (e.map_source hp)]
    have aux : ∀ q (hq : q ∈ e.source), q = p →
        (⟨q,(coordinateEquiv he hq).symm (coordinate he hp v)⟩ : CurveBundle E M) =
          ⟨p,v⟩ := by
      intro q hq H
      subst q
      congr
      exact (coordinateEquiv he hp).symm_apply_apply v
    exact aux _ _ (e.left_inv hp)
  right_inv' := by
    rintro ⟨x,a⟩ hx
    change x ∈ e.target at hx
    dsimp
    simp only [dif_pos hx, dif_pos (e.map_target hx), e.right_inv hx]
    congr
    exact (coordinateEquiv he (e.map_target hx)).apply_symm_apply a

/-- The exact double chart domain in the coordinates of the first chart. -/
def overlap (e f : OpenPartialHomeomorph M E) : Set E :=
  e.target ∩ e.symm ⁻¹' f.source

omit [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M] in
private theorem overlap_open (e f : OpenPartialHomeomorph M E) : IsOpen (overlap e f) :=
  e.continuousOn_symm.isOpen_inter_preimage e.open_target f.open_source

noncomputable def transition (e f : OpenPartialHomeomorph M E) (x : E × E) : E × E :=
  (f (e.symm x.1), fderiv ℝ (f ∘ e.symm) x.1 x.2)

private theorem coord_switch {p : M} {e f : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hq : p ∈ f.source)
    (v : Tangent E p) :
    coordinate hf hq v = fderiv ℝ (f ∘ e.symm) (e p) (coordinate he hp v) :=
  Quotient.inductionOn v fun γ => velocity_switch γ he hp hf hq

/-- Math Workspace anchor: h-949a6928050e5df1
Actual bundle coordinates have the required transition formula on the exact overlap. -/
theorem transition_formula {e f : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    {x : E × E} (hx : x.1 ∈ overlap e f) :
    bundlePartial f hf ((bundlePartial e he).symm x) = transition e f x := by
  rcases x with ⟨x,a⟩
  have h₁ : x ∈ e.target := hx.1
  have h₂ : e.symm x ∈ f.source := hx.2
  have h₃ := e.map_target h₁
  change (f (e.symm x), (if hq : e.symm x ∈ f.source then coordinate hf hq
    (if hx : x ∈ e.target then (coordinateEquiv he (e.map_target hx)).symm a else
      (baseEquiv (e.symm x)).symm a) else 0)) = _
  rw [dif_pos h₁,dif_pos h₂,coord_switch he h₃ hf h₂,e.right_inv h₁]
  change (f (e.symm x), fderiv ℝ (f ∘ e.symm) x
    ((coordinateEquiv he h₃) ((coordinateEquiv he h₃).symm a))) = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem transition_base_smooth {e f : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    ContDiffOn ℝ ∞ (f ∘ e.symm) (overlap e f) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_of_mem_maximalAtlas hf).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) inter_subset_right

/-- Math Workspace anchor: h-949a6928050e5df1
The true coordinate transition, including its derivative applied to the
fiber vector, is smooth over its entire open overlap. -/
theorem transition_smooth {e f : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    ContDiffOn ℝ ∞ (transition e f) (Prod.fst ⁻¹' overlap e f) := by
  have H := transition_base_smooth he hf
  have HD := H.fderiv_of_isOpen (overlap_open e f) (m := ∞) (by simp)
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : E × E → E) (Prod.fst ⁻¹' overlap e f) := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : E × E → E) (Prod.fst ⁻¹' overlap e f) := contDiff_snd.contDiffOn
  exact (H.comp hfst (fun _ hx => hx)).prodMk
    ((HD.comp hfst (fun _ hx => hx)).clm_apply hsnd)

/-- The topology specified in the textbook: a set is open precisely when
its intersection with every bundle-chart domain has open coordinate image. -/
noncomputable instance bundleTopology : TopologicalSpace (CurveBundle E M) where
  IsOpen B := ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M),
    IsOpen ((bundlePartial e he).target ∩ (bundlePartial e he).symm ⁻¹' B)
  isOpen_univ := by
    intro e he
    change IsOpen ((Prod.fst : E × E → E) ⁻¹' e.target ∩ _)
    simpa using (e.open_target.preimage (continuous_fst : Continuous (Prod.fst : E × E → E)))
  isOpen_inter := by
    intro s t hs ht e he
    have H := (hs e he).inter (ht e he)
    convert H using 1
    ext x
    simp only [mem_inter_iff, mem_preimage]
    tauto
  isOpen_sUnion := by
    intro S hS e he
    have H := isOpen_iUnion (fun s : S => hS s.1 s.2 e he)
    convert H using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_sUnion, mem_iUnion, Subtype.exists]
    tauto

/-- Math Workspace anchor: h-949a6928050e5df1
Preimage of an open coordinate set, restricted to its source, is open
for the actual curve-bundle topology. -/
theorem chart_restricted_preimage_open {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M)
    {U : Set (E × E)} (hU : IsOpen U) :
    IsOpen ((bundlePartial e he).source ∩ bundlePartial e he ⁻¹' U) := by
  intro f hf
  have HO : IsOpen ((Prod.fst : E × E → E) ⁻¹' overlap f e) := (overlap_open f e).preimage continuous_fst
  have H := (transition_smooth hf he).continuousOn.isOpen_inter_preimage HO hU
  convert H using 1
  ext x
  change (x.1 ∈ f.target ∧ (f.symm x.1 ∈ e.source ∧
    bundlePartial e he ((bundlePartial f hf).symm x) ∈ U)) ↔
    (x.1 ∈ overlap f e ∧ transition f e x ∈ U)
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩, (transition_formula hf he ⟨h₁,h₂⟩) ▸ h₃⟩
  · rintro ⟨h,hx⟩
    exact ⟨h.1,h.2,(transition_formula hf he h).symm ▸ hx⟩

private theorem bundle_source_open {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) : IsOpen (bundlePartial e he).source := by
  simpa using chart_restricted_preimage_open he (U := univ) isOpen_univ

/-- Math Workspace anchor: h-949a6928050e5df1
Every original compatible chart induces an actual open partial homeomorphism
on the dependent sum of curve classes, on the full fiberwise inverse image. -/
noncomputable def bundleChart (e : OpenPartialHomeomorph M E)
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    OpenPartialHomeomorph (CurveBundle E M) (E × E) where
  toPartialEquiv := bundlePartial e he
  open_source := bundle_source_open he
  open_target := by
    change IsOpen ((Prod.fst : E × E → E) ⁻¹' e.target)
    exact e.open_target.preimage continuous_fst
  continuousOn_toFun := by
    apply continuousOn_iff'.mpr
    intro U hU
    refine ⟨(bundlePartial e he).source ∩ bundlePartial e he ⁻¹' U,
      chart_restricted_preimage_open he hU,?_⟩
    ext z
    simp only [mem_inter_iff,mem_preimage]
    tauto
  continuousOn_invFun := by
    apply continuousOn_iff'.mpr
    intro U hU
    refine ⟨(bundlePartial e he).target ∩ (bundlePartial e he).symm ⁻¹' U,
      hU e he,?_⟩
    ext z
    simp only [mem_inter_iff,mem_preimage]
    tauto


private theorem chart_source_eq {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    (bundleChart e he).source = proj ⁻¹' e.source := rfl

private theorem chart_target_eq {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    (bundleChart e he).target = e.target ×ˢ univ := by
  ext x
  simp [bundleChart,bundlePartial]

/-- Math Workspace anchor: h-949a6928050e5df1
The curve-bundle topology satisfies precisely the open-image criterion. -/
theorem bundle_open_iff (B : Set (CurveBundle E M)) :
    IsOpen B ↔ ∀ (e : OpenPartialHomeomorph M E)
      (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M),
      IsOpen ((bundleChart e he) '' (B ∩ (bundleChart e he).source)) := by
  change (∀ e he, IsOpen ((bundlePartial e he).target ∩ (bundlePartial e he).symm ⁻¹' B)) ↔ _
  have H : ∀ (e : OpenPartialHomeomorph M E)
      (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M),
      (bundleChart e he) '' (B ∩ (bundleChart e he).source) =
        (bundlePartial e he).target ∩ (bundlePartial e he).symm ⁻¹' B := by
    intro e he
    ext x
    constructor
    · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      refine ⟨(bundleChart e he).map_source hz',?_⟩
      change (bundleChart e he).symm (bundleChart e he z) ∈ B
      rwa [(bundleChart e he).left_inv hz']
    · rintro ⟨hx,hx'⟩
      exact ⟨(bundleChart e he).symm x,⟨hx',(bundleChart e he).map_target hx⟩,
        (bundleChart e he).right_inv hx⟩
  simp_rw [H]

/-- Math Workspace anchor: h-949a6928050e5df1
These charts cover the actual dependent sum, and constitute its atlas. -/
noncomputable instance bundleChartedSpace :
    ChartedSpace (E × E) (CurveBundle E M) where
  atlas := {b | ∃ (e : OpenPartialHomeomorph M E)
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M), b = bundleChart e he}
  chartAt z := bundleChart (chartAt E z.1) (chart_mem_maximalAtlas z.1)
  mem_chart_source z := mem_chart_source E z.1
  chart_mem_atlas z := ⟨chartAt E z.1,chart_mem_maximalAtlas z.1,rfl⟩

theorem bundle_chart_mem_atlas {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    bundleChart e he ∈ atlas (E × E) (CurveBundle E M) := ⟨e,he,rfl⟩

/-- Math Workspace anchor: h-949a6928050e5df1
The actual curve-bundle with its coordinate-image topology is a smooth manifold. -/
instance bundleManifold :
    IsManifold (𝓘(ℝ,E × E)) ∞ (CurveBundle E M) := by
  apply isManifold_of_contDiffOn
  rintro b b' ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,range_id,inter_univ,preimage_id]
  have HH := transition_smooth he hf
  have HS : ((bundleChart e he).symm.trans (bundleChart f hf)).source =
      (Prod.fst : E × E → E) ⁻¹' overlap e f := by
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
    rfl
  rw [HS]
  exact HH.congr (fun x hx => transition_formula he hf hx)

/-- Math Workspace anchor: h-949a6928050e5df1
Each local chart is exactly the textbook pair, and its source/target are exact. -/
theorem bundle_chart_formula {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) :
    (bundleChart e he).source = proj ⁻¹' e.source ∧
    (bundleChart e he).target = e.target ×ˢ univ ∧
    ∀ (p : M) (hp : p ∈ e.source) (v : Tangent E p),
      bundleChart e he (⟨p,v⟩ : CurveBundle E M) = (e p,coordinateLinearEquiv he hp v) := by
  refine ⟨rfl,chart_target_eq he,?_⟩
  intro p hp v
  change (e p, if hz : p ∈ e.source then coordinate he hz v else 0) = _
  rw [dif_pos hp]
  rfl

private theorem proj_continuous : Continuous (proj : CurveBundle E M → M) := by
  rw [continuous_def]
  intro U hU e he
  change IsOpen ((Prod.fst : E × E → E) ⁻¹' (e.target ∩ e.symm ⁻¹' U))
  exact (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU).preimage continuous_fst

/-- Math Workspace anchor: h-949a6928050e5df1
The bundle projection is genuinely smooth for the constructed topology
and atlas, since in bundle coordinates it is first projection. -/
theorem projection_smooth :
    ContMDiff (𝓘(ℝ,E × E)) (𝓘(ℝ,E)) ∞ (proj : CurveBundle E M → M) := by
  intro z
  have hsource : z ∈ (chartAt (E × E) z).source := mem_chart_source _ _
  have htarget : proj z ∈ (chartAt E (proj z)).source := mem_chart_source E _
  refine (contMDiffAt_iff_of_mem_source hsource htarget).mpr ⟨proj_continuous.continuousAt,?_⟩
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    range_id,contDiffWithinAt_univ]
  let e := chartAt E z.1
  let b := bundleChart e (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) z.1)
  change ContDiffAt ℝ ∞ (e ∘ proj ∘ b.symm) (b z)
  have hn : b.target ∈ 𝓝 (b z) := b.open_target.mem_nhds
    (b.map_source (mem_chart_source E z.1))
  apply contDiff_fst.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hn] with x hx
  exact e.right_inv hx

/-- Math Workspace anchor: h-949a6928050e5df1
Hausdorffness of the true bundle follows by separating distinct base points
or, for a common base point, separating their incompatible chart coordinates. -/
instance bundleT2 [T2Space M] : T2Space (CurveBundle E M) where
  t2 := by
    intro z w hzw
    by_cases h : z.1 = w.1
    · let e := chartAt E z.1
      have he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M := chart_mem_maximalAtlas _
      let b := bundleChart e he
      have hz : z ∈ b.source := mem_chart_source E z.1
      have hw : w ∈ b.source := by change w.1 ∈ e.source; rw [← h]; exact hz
      have hne : b z ≠ b w := fun H => hzw (b.injOn hz hw H)
      obtain ⟨U,V,hU,hV,hu,hv,hD⟩ := t2_separation hne
      refine ⟨b.source ∩ b ⁻¹' U,b.source ∩ b ⁻¹' V,chart_restricted_preimage_open he hU,
        chart_restricted_preimage_open he hV,⟨hz,hu⟩,⟨hw,hv⟩,?_⟩
      exact disjoint_left.mpr (fun _ ha hb => disjoint_left.mp hD ha.2 hb.2)
    · obtain ⟨U,V,hU,hV,hu,hv,hD⟩ := t2_separation h
      refine ⟨proj ⁻¹' U,proj ⁻¹' V,hU.preimage proj_continuous,hV.preimage proj_continuous,hu,hv,?_⟩
      exact disjoint_left.mpr (fun _ ha hb => disjoint_left.mp hD ha hb)

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-949a6928050e5df1
Second countability follows from a countable subcover of the base chart
domains and the second-countable Euclidean bundle-chart targets. -/
instance bundleSecondCountable [SecondCountableTopology E] [SecondCountableTopology M] :
    SecondCountableTopology (CurveBundle E M) := by
  let S : M → Set M := fun p => (chartAt E p).source
  obtain ⟨C,hC,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable S (fun p => (chartAt E p).open_source)
  letI : Countable C := hC.to_subtype
  let U : C → Set (CurveBundle E M) := fun p =>
    (bundleChart (chartAt E p.1) (chart_mem_maximalAtlas p.1)).source
  letI (p : C) : SecondCountableTopology (U p) :=
    (bundleChart (chartAt E p.1) (chart_mem_maximalAtlas p.1)).secondCountableTopology_source
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun p => (bundleChart (chartAt E p.1) (chart_mem_maximalAtlas p.1)).open_source)
  apply eq_univ_of_forall
  intro z
  have H : z.1 ∈ ⋃ p, S p := mem_iUnion.mpr ⟨z.1,mem_chart_source E z.1⟩
  rw [← hcover] at H
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp H
  exact mem_iUnion.mpr ⟨⟨p,hp⟩,hz⟩

omit [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M] in
/-- Math Workspace anchor: h-949a6928050e5df1
The actual overlap is precisely the textbook image of the intersection. -/
theorem overlap_image (e f : OpenPartialHomeomorph M E) :
    overlap e f = e '' (e.source ∩ f.source) := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨e.symm x,⟨e.map_target hx,hx'⟩,e.right_inv hx⟩
  · rintro ⟨p,⟨hp,hp'⟩,rfl⟩
    refine ⟨e.map_source hp,?_⟩
    change e.symm (e p) ∈ f.source
    rwa [e.left_inv hp]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M] in
/-- Math Workspace anchor: h-949a6928050e5df1
The doubled real coordinate model has exactly twice the original dimension. -/
theorem bundle_model_dimension [Module.Finite ℝ E] :
    Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E := by
  rw [Module.finrank_prod,two_mul]

end Bundle
end MathLibrary.DifferentialGeometry.CurveTangentBundle
