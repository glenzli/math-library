import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Maximal atlases and invariance under all genuine coordinate charts. -/
namespace MathLibrary.DifferentialGeometry.SmoothAtlases

open Set Filter Manifold
open scoped Topology ContDiff

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The standard smooth groupoid on an actual model vector space. -/
noncomputable def smooth_groupoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StructureGroupoid E := contDiffGroupoid ∞ (𝓘(ℝ, E))

/-- In the self model, groupoid membership says exactly that the maps
in both directions are smooth on their open domains. -/
theorem mem_smooth_groupoid_iff {e : OpenPartialHomeomorph E E} :
    e ∈ smooth_groupoid E ↔ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  rw [smooth_groupoid, contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]

/-- Both directions are included in a single groupoid assertion. -/
def compatible (e e' : OpenPartialHomeomorph M E) : Prop :=
  e.symm.trans e' ∈ smooth_groupoid E

/-- A covering atlas of nonempty open coordinate charts with smooth transitions. -/
def IsSmoothAtlas (A : Set (OpenPartialHomeomorph M E)) : Prop :=
  (∀ e ∈ A, e.source.Nonempty) ∧
  (∀ x : M, ∃ e ∈ A, x ∈ e.source) ∧
  ∀ e ∈ A, ∀ e' ∈ A, compatible e e'

/-- Every nonempty chart compatible with a covering atlas. -/
def smooth_candidates (A : Set (OpenPartialHomeomorph M E)) : Set (OpenPartialHomeomorph M E) :=
  {e | e.source.Nonempty ∧ ∀ e' ∈ A, compatible e e' ∧ compatible e' e}

@[reducible] private noncomputable def charted_space_of_atlas (A : Set (OpenPartialHomeomorph M E))
    (hA : IsSmoothAtlas A) : ChartedSpace E M :=
  { atlas := A
    chartAt := fun x => Classical.choose (hA.2.1 x)
    mem_chart_source := fun x => (Classical.choose_spec (hA.2.1 x)).2
    chart_mem_atlas := fun x => (Classical.choose_spec (hA.2.1 x)).1 }

/-- Math Workspace anchor: h-2a22e293c55cd371
The compatible enlargement is the greatest smooth atlas containing the
original atlas, hence in particular the unique maximal enlargement. -/
theorem candidates_greatest {A : Set (OpenPartialHomeomorph M E)} (hA : IsSmoothAtlas A) :
    IsGreatest {B : Set (OpenPartialHomeomorph M E) | IsSmoothAtlas B ∧ A ⊆ B}
      (smooth_candidates A) := by
  have hAsub : A ⊆ smooth_candidates A := fun e he =>
    ⟨hA.1 e he, fun e' he' => ⟨hA.2.2 e he e' he',hA.2.2 e' he' e he⟩⟩
  letI : ChartedSpace E M := charted_space_of_atlas A hA
  have ha : atlas E M = A := rfl
  letI : HasGroupoid M (smooth_groupoid E) := ⟨fun {e e'} he he' =>
      hA.2.2 e he e' he'⟩
  have hmax : ∀ e ∈ smooth_candidates A, e ∈ (smooth_groupoid E).maximalAtlas M := by
    intro e he
    refine mem_maximalAtlas_iff.mpr ?_
    intro e' he'
    exact he.2 e' (ha ▸ he')
  refine ⟨⟨⟨fun _ he => he.1, ?_, ?_⟩, hAsub⟩, ?_⟩
  · intro x
    obtain ⟨e,he,hx⟩ := hA.2.1 x
    exact ⟨e,hAsub he,hx⟩
  · intro e he e' he'
    exact StructureGroupoid.compatible_of_mem_maximalAtlas (hmax e he) (hmax e' he')
  · intro B hB e he
    exact ⟨hB.1.1 e he, fun e' he' =>
      ⟨hB.1.2.2 e he e' (hB.2 he'),hB.1.2.2 e' (hB.2 he') e he⟩⟩

/-- Math Workspace anchor: h-2a22e293c55cd371
Covering smooth atlases generate exactly the same maximal structure
if and only if every mixed pair of charts is smoothly compatible. -/
theorem same_structure_iff {A B : Set (OpenPartialHomeomorph M E)}
    (hA : IsSmoothAtlas A) (hB : IsSmoothAtlas B) :
    smooth_candidates A = smooth_candidates B ↔
      ∀ e ∈ A, ∀ e' ∈ B, compatible e e' ∧ compatible e' e := by
  have hGA := candidates_greatest hA
  have hGB := candidates_greatest hB
  constructor
  · intro h e he e' he'
    have hb : e' ∈ smooth_candidates B := hGB.1.2 he'
    rw [← h] at hb
    exact ⟨(hb.2 e he).2,(hb.2 e he).1⟩
  · intro h
    apply le_antisymm
    · apply hGB.2
      exact ⟨hGA.1.1, fun e he =>
        ⟨hB.1 e he, fun e' he' => ⟨(h e' he' e he).2,(h e' he' e he).1⟩⟩⟩
    · apply hGA.2
      exact ⟨hGB.1.1, fun e he =>
        ⟨hA.1 e he, fun e' he' => h e he e' he'⟩⟩

section Map

variable [ChartedSpace E M] [ChartedSpace E' N]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N]

/-- The exact chartwise domain used by the textbook, before taking its image. -/
def chart_restriction (f : M → N) (e : OpenPartialHomeomorph M E)
    (e' : OpenPartialHomeomorph N E') : Set M :=
  e.source ∩ f ⁻¹' e'.source

/-- A coordinate representation is smooth on its exact domain if and
only if the original map is smooth there in the manifold sense. -/
theorem smooth_on_chart_iff {f : M → N} {e : OpenPartialHomeomorph M E}
    {e' : OpenPartialHomeomorph N E'}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N) :
    ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ f (chart_restriction f e e') ↔
      ContDiffOn ℝ ∞ (e' ∘ f ∘ e.symm) (e '' chart_restriction f e e') := by
  have hi := contMDiffOn_iff_of_mem_maximalAtlas' he he'
    (s := chart_restriction f e e') inter_subset_left
    (fun _ hx => hx.2)
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id] using hi

/-- Math Workspace anchor: h-989e3ff02758d26c
At any point of the chartwise domain, smoothness in this actual pair
of charts is equivalent to the intrinsic smoothness condition. -/
theorem smooth_at_chart_iff {f : M → N} {e : OpenPartialHomeomorph M E}
    {e' : OpenPartialHomeomorph N E'} {p : M} (hf : Continuous f)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N)
    (hp : p ∈ e.source) (hp' : f p ∈ e'.source) :
    ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ f p ↔
      ContDiffAt ℝ ∞ (e' ∘ f ∘ e.symm) (e p) := by
  let s := chart_restriction f e e'
  have hso : IsOpen s := e.open_source.inter (e'.open_source.preimage hf)
  have hsp : p ∈ s := ⟨hp,hp'⟩
  have hsi : IsOpen (e '' s) := e.isOpen_image_of_subset_source hso inter_subset_left
  have hsm : e p ∈ e '' s := mem_image_of_mem e hsp
  have hiff := contMDiffWithinAt_iff_image (f := f) he he' (s := s) inter_subset_left hp hp'
  have hx : ContMDiffWithinAt (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ f s p ↔
      ContinuousWithinAt f s p ∧ ContDiffWithinAt ℝ ∞ (e' ∘ f ∘ e.symm) (e '' s) (e p) := by
    simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
      using hiff
  exact ⟨fun h => (hx.mp h.contMDiffWithinAt).2.contDiffAt (hsi.mem_nhds hsm),
    fun h => (hx.mpr ⟨hf.continuousAt.continuousWithinAt,h.contDiffWithinAt⟩).contMDiffAt
      (hso.mem_nhds hsp)⟩

/-- Math Workspace anchor: h-989e3ff02758d26c
Switching to any other chart pair containing the corresponding points
preserves local smoothness. -/
theorem smooth_switch_charts {f : M → N} {p : M} (hf : Continuous f)
    {e u : OpenPartialHomeomorph M E} {e' u' : OpenPartialHomeomorph N E'}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N)
    (hu : u ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hu' : u' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N)
    (hp : p ∈ e.source) (hp' : f p ∈ e'.source)
    (hq : p ∈ u.source) (hq' : f p ∈ u'.source) :
    ContDiffAt ℝ ∞ (e' ∘ f ∘ e.symm) (e p) ↔
      ContDiffAt ℝ ∞ (u' ∘ f ∘ u.symm) (u p) :=
  (smooth_at_chart_iff hf he he' hp hp').symm.trans (smooth_at_chart_iff hf hu hu' hq hq')

/-- Math Workspace anchor: h-989e3ff02758d26c
The pointwise existence of a smooth pair of charts is equivalent to
smoothness on every pair's entire coordinate domain. -/
theorem smooth_exists_iff_all {f : M → N} (hf : Continuous f) :
    (∀ p, ∃ e : OpenPartialHomeomorph M E, ∃ e' : OpenPartialHomeomorph N E',
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M ∧
      e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N ∧
      p ∈ e.source ∧ f p ∈ e'.source ∧ ContDiffAt ℝ ∞ (e' ∘ f ∘ e.symm) (e p)) ↔
    (∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M,
      ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N,
      ContDiffOn ℝ ∞ (e' ∘ f ∘ e.symm) (e '' chart_restriction f e e')) := by
  constructor
  · intro hex e he e' he'
    apply (smooth_on_chart_iff he he').mp
    intro p hp
    obtain ⟨u,u',hu,hu',hpu,hpu',hd⟩ := hex p
    exact ((smooth_at_chart_iff hf hu hu' hpu hpu').mpr hd).contMDiffWithinAt
  · intro hall p
    let e := chartAt E p
    let e' := chartAt E' (f p)
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M := IsManifold.chart_mem_maximalAtlas p
    have he' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N := IsManifold.chart_mem_maximalAtlas (f p)
    have hp : p ∈ e.source := mem_chart_source E p
    have hp' : f p ∈ e'.source := mem_chart_source E' (f p)
    have hs : IsOpen (chart_restriction f e e') := e.open_source.inter (e'.open_source.preimage hf)
    have hn := (hs.mem_nhds (show p ∈ chart_restriction f e e' from ⟨hp,hp'⟩))
    have hd := ((smooth_on_chart_iff he he').mpr (hall e he e' he')).contMDiffAt hn
    exact ⟨e,e',he,he',hp,hp',(smooth_at_chart_iff hf he he' hp hp').mp hd⟩

omit [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N] in
/-- Math Workspace anchor: h-989e3ff02758d26c
The Fréchet derivative of the new coordinate expression is the product
of the actual target transition, old expression and source transition
derivatives at the corresponding points. -/
theorem coordinate_derivative_switch {f : M → N} {p : M} (hf : Continuous f)
    {e u : OpenPartialHomeomorph M E} {e' u' : OpenPartialHomeomorph N E'}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N)
    (hu : u ∈ IsManifold.maximalAtlas (𝓘(ℝ,E)) ∞ M)
    (hu' : u' ∈ IsManifold.maximalAtlas (𝓘(ℝ,E')) ∞ N)
    (hp : p ∈ e.source) (hp' : f p ∈ e'.source)
    (hq : p ∈ u.source) (hq' : f p ∈ u'.source)
    (hd : ContDiffAt ℝ ∞ (e' ∘ f ∘ e.symm) (e p)) :
    fderiv ℝ (u' ∘ f ∘ u.symm) (u p) =
      (fderiv ℝ (u' ∘ e'.symm) (e' (f p))).comp
        ((fderiv ℝ (e' ∘ f ∘ e.symm) (e p)).comp (fderiv ℝ (e ∘ u.symm) (u p))) := by
  let A : E → E := e ∘ u.symm
  let B : E' → E' := u' ∘ e'.symm
  let G : E → E' := e' ∘ f ∘ e.symm
  have hA : A (u p) = e p := by simp [A, Function.comp_def, u.left_inv hq]
  have hG : G (e p) = e' (f p) := by simp [G, Function.comp_def, e.left_inv hp]
  have hma : u.symm.trans e ∈ smooth_groupoid E :=
    IsManifold.compatible_of_mem_maximalAtlas hu he
  have hmb : e'.symm.trans u' ∈ smooth_groupoid E' :=
    IsManifold.compatible_of_mem_maximalAtlas he' hu'
  have hx : u p ∈ (u.symm.trans e).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨u.map_source hq, by simpa [u.left_inv hq] using hp⟩
  have hy : e' (f p) ∈ (e'.symm.trans u').source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨e'.map_source hp', by simpa [e'.left_inv hp'] using hq'⟩
  have hda : DifferentiableAt ℝ A (u p) := by
    have ht := ((mem_smooth_groupoid_iff.mp hma).1 _ hx).contDiffAt
      ((u.symm.trans e).open_source.mem_nhds hx)
    simpa only [A, OpenPartialHomeomorph.coe_trans] using ht.differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ B (e' (f p)) := by
    have ht := ((mem_smooth_groupoid_iff.mp hmb).1 _ hy).contDiffAt
      ((e'.symm.trans u').open_source.mem_nhds hy)
    simpa only [B, OpenPartialHomeomorph.coe_trans] using ht.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ G (A (u p)) := by
    rw [hA]
    exact hd.differentiableAt (by simp)
  have hdb' : DifferentiableAt ℝ B ((G ∘ A) (u p)) := by
    simpa only [Function.comp_apply, hA, hG] using hdb
  let W := (u.source ∩ e.source) ∩ f ⁻¹' (e'.source ∩ u'.source)
  have ho : IsOpen W := (u.open_source.inter e.open_source).inter
    ((e'.open_source.inter u'.open_source).preimage hf)
  have hW : p ∈ W := ⟨⟨hq,hp⟩,⟨hp',hq'⟩⟩
  have him : IsOpen (u '' W) := u.isOpen_image_of_subset_source ho (fun _ hx => hx.1.1)
  have hev : (u' ∘ f ∘ u.symm) =ᶠ[𝓝 (u p)] B ∘ G ∘ A := by
    filter_upwards [him.eventually_mem (mem_image_of_mem u hW)] with t ht
    obtain ⟨x,hx,rfl⟩ := ht
    simp [A,B,G,Function.comp_def,u.left_inv hx.1.1,e.left_inv hx.1.2,e'.left_inv hx.2.1]
  change fderiv ℝ (u' ∘ f ∘ u.symm) (u p) =
    (fderiv ℝ B (e' (f p))).comp ((fderiv ℝ G (e p)).comp (fderiv ℝ A (u p)))
  rw [hev.fderiv_eq]
  rw [fderiv_comp _ hdb' (hdg.comp _ hda), fderiv_comp _ hdg hda]
  simp only [Function.comp_apply,hA,hG]

end Map

end MathLibrary.DifferentialGeometry.SmoothAtlases
