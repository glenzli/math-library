import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Filter Set
open scoped ContDiff ENat Topology

namespace MathLibrary.Analysis.ParametricSard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient smooth coordinates which flatten an embedded set into the slice
with second coordinate zero. -/
structure SmoothEmbeddedChart (M : Set E) (D B : Type*)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B] where
  coordinates : OpenPartialHomeomorph E (D × B)
  smooth : ContDiffOn ℝ ∞ (coordinates : E → D × B) coordinates.source
  smooth_symm : ContDiffOn ℝ ∞ (coordinates.symm : D × B → E) coordinates.target
  mem_iff_snd_eq_zero : ∀ x ∈ coordinates.source, x ∈ M ↔ (coordinates x).2 = 0

namespace SmoothEmbeddedChart

variable {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {M : Set E}
  (C : SmoothEmbeddedChart M D B)

/-- The open part of the zero-coordinate slice inside the chart target. -/
def parameterDomain : Set D := (fun y : D => (y, (0 : B))) ⁻¹' C.coordinates.target

/-- The actual local parametrization obtained by lifting the flat slice. -/
def parametrization (y : D) : E := C.coordinates.symm (y, 0)

/-- Read off the parameters from the first ambient chart coordinate. -/
def parameters (x : E) : D := (C.coordinates x).1

@[simp]
theorem parameterDomain_open : IsOpen C.parameterDomain :=
  C.coordinates.open_target.preimage (continuous_id.prodMk continuous_const)

theorem contDiffOn_parametrization : ContDiffOn ℝ ∞ C.parametrization C.parameterDomain :=
  C.smooth_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hy => hy)

theorem contDiffOn_parameters : ContDiffOn ℝ ∞ C.parameters C.coordinates.source := C.smooth.fst

theorem parametrization_mem {y : D} (hy : y ∈ C.parameterDomain) :
    C.parametrization y ∈ M ∩ C.coordinates.source := by
  have hy' : ((y, 0) : D × B) ∈ C.coordinates.target := hy
  have hx : C.parametrization y ∈ C.coordinates.source := C.coordinates.map_target hy'
  refine ⟨(C.mem_iff_snd_eq_zero _ hx).mpr ?_, hx⟩
  change (C.coordinates (C.coordinates.symm (y, 0))).2 = 0
  rw [C.coordinates.right_inv hy']

private theorem coordinates_eq_parameters_pair {x : E} (hx : x ∈ M ∩ C.coordinates.source) :
    (C.parameters x, (0 : B)) = C.coordinates x :=
  Prod.ext rfl ((C.mem_iff_snd_eq_zero _ hx.2).mp hx.1).symm

theorem parameters_mem {x : E} (hx : x ∈ M ∩ C.coordinates.source) :
    C.parameters x ∈ C.parameterDomain := by
  change (C.parameters x, (0 : B)) ∈ C.coordinates.target
  rw [C.coordinates_eq_parameters_pair hx]
  exact C.coordinates.map_source hx.2

theorem parametrization_parameters {x : E} (hx : x ∈ M ∩ C.coordinates.source) :
    C.parametrization (C.parameters x) = x := by
  change C.coordinates.symm (C.parameters x, 0) = x
  rw [C.coordinates_eq_parameters_pair hx, C.coordinates.left_inv hx.2]

theorem parameters_parametrization {y : D} (hy : y ∈ C.parameterDomain) :
    C.parameters (C.parametrization y) = y := by
  change (C.coordinates (C.coordinates.symm (y, 0))).1 = y
  rw [C.coordinates.right_inv (show (y, (0 : B)) ∈ C.coordinates.target from hy)]

theorem image_parametrization_eq : C.parametrization '' C.parameterDomain =
    M ∩ C.coordinates.source := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact C.parametrization_mem hy
  · intro hx
    exact ⟨C.parameters x, C.parameters_mem hx, C.parametrization_parameters hx⟩

/-- The parameterized patch is open for the subspace topology of the embedded set. -/
theorem isOpen_relative_image_parametrization :
    IsOpen ((Subtype.val : M → E) ⁻¹' (C.parametrization '' C.parameterDomain)) := by
  rw [C.image_parametrization_eq]
  have hEq : (Subtype.val : M → E) ⁻¹' (M ∩ C.coordinates.source) =
      Subtype.val ⁻¹' C.coordinates.source := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
  rw [hEq]
  exact C.coordinates.open_source.preimage continuous_subtype_val

private theorem parametrization_contDiffAt {y : D} (hy : y ∈ C.parameterDomain) :
    ContDiffAt ℝ ∞ C.parametrization y :=
  C.contDiffOn_parametrization.contDiffAt (C.parameterDomain_open.mem_nhds hy)

private theorem parameters_contDiffAt {x : E} (hx : x ∈ C.coordinates.source) :
    ContDiffAt ℝ ∞ C.parameters x :=
  C.contDiffOn_parameters.contDiffAt (C.coordinates.open_source.mem_nhds hx)

/-- Differentiating the actual local inverse identity gives a left inverse to
the derivative of the parametrization. -/
theorem fderiv_parameters_comp_parametrization {y : D} (hy : y ∈ C.parameterDomain) :
    (fderiv ℝ C.parameters (C.parametrization y)).comp (fderiv ℝ C.parametrization y) =
      ContinuousLinearMap.id ℝ D := by
  have hφ := (C.parametrization_contDiffAt hy).differentiableAt (by simp)
  have hρ := (C.parameters_contDiffAt (C.parametrization_mem hy).2).differentiableAt (by simp)
  have hIdentity : C.parameters ∘ C.parametrization =ᶠ[𝓝 y] id := by
    filter_upwards [C.parameterDomain_open.mem_nhds hy] with z hz
    exact C.parameters_parametrization hz
  exact (hρ.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv.symm.trans
    (hIdentity.fderiv_eq.trans fderiv_id)

/-- All chart parametrizations are immersions on their actual open domains. -/
theorem injective_fderiv_parametrization {y : D} (hy : y ∈ C.parameterDomain) :
    Function.Injective (fderiv ℝ C.parametrization y) :=
  (ContinuousLinearMap.leftInverse_of_comp (C.fderiv_parameters_comp_parametrization hy)).injective

variable {D' B' Y : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup B'] [NormedSpace ℝ B'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem transition_differentiableAt (C' : SmoothEmbeddedChart M D' B')
    {x : E} (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source) :
    DifferentiableAt ℝ (C'.parameters ∘ C.parametrization) (C.parameters x) := by
  have hAt : ContDiffAt ℝ ∞ C'.parameters (C.parametrization (C.parameters x)) := by
    rw [C.parametrization_parameters hx]
    exact C'.parameters_contDiffAt hx'.2
  exact (hAt.differentiableAt (by simp)).comp _
    ((C.parametrization_contDiffAt (C.parameters_mem hx)).differentiableAt (by simp))

private theorem eventually_transition_parametrization_eq (C' : SmoothEmbeddedChart M D' B')
    {x : E} (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source) :
    C'.parametrization ∘ (C'.parameters ∘ C.parametrization) =ᶠ[𝓝 (C.parameters x)]
      C.parametrization := by
  have hy := C.parameters_mem hx
  have hAt := (C.parametrization_contDiffAt hy).continuousAt
  have hxMem : C.parametrization (C.parameters x) ∈ C'.coordinates.source := by
    rw [C.parametrization_parameters hx]
    exact hx'.2
  filter_upwards [C.parameterDomain_open.mem_nhds hy,
    hAt.preimage_mem_nhds (C'.coordinates.open_source.mem_nhds hxMem)] with y hyV hyS
  exact C'.parametrization_parameters ⟨(C.parametrization_mem hyV).1, hyS⟩

/-- The two actual overlap transitions have mutually inverse derivatives. -/
theorem fderiv_transition_comp_reverse (C' : SmoothEmbeddedChart M D' B')
    {x : E} (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source) :
    (fderiv ℝ (C.parameters ∘ C'.parametrization) (C'.parameters x)).comp
        (fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters x)) =
      ContinuousLinearMap.id ℝ D := by
  let τ := C'.parameters ∘ C.parametrization
  let σ := C.parameters ∘ C'.parametrization
  have hPoint : τ (C.parameters x) = C'.parameters x :=
    congrArg C'.parameters (C.parametrization_parameters hx)
  have hσ : DifferentiableAt ℝ σ (τ (C.parameters x)) := by
    rw [hPoint]
    exact C'.transition_differentiableAt C hx' hx
  have hIdentity : σ ∘ τ =ᶠ[𝓝 (C.parameters x)] id := by
    filter_upwards [C.eventually_transition_parametrization_eq C' hx hx',
      C.parameterDomain_open.mem_nhds (C.parameters_mem hx)] with y hEq hy
    change C.parameters (C'.parametrization (C'.parameters (C.parametrization y))) = y
    rw [show C'.parametrization (C'.parameters (C.parametrization y)) = C.parametrization y from hEq]
    exact C.parameters_parametrization hy
  have hComposition := (hσ.hasFDerivAt.comp _
    (C.transition_differentiableAt C' hx hx').hasFDerivAt).fderiv
  rw [hPoint] at hComposition
  exact hComposition.symm.trans (hIdentity.fderiv_eq.trans fderiv_id)

theorem bijective_fderiv_transition (C' : SmoothEmbeddedChart M D' B')
    {x : E} (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source) :
    Function.Bijective (fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters x)) :=
  ⟨(ContinuousLinearMap.leftInverse_of_comp (C.fderiv_transition_comp_reverse C' hx hx')).injective,
    (ContinuousLinearMap.rightInverse_of_comp (C'.fderiv_transition_comp_reverse C hx' hx)).surjective⟩

/-- The derivative in one chart is the derivative in the other chart composed
with the derivative of the actual coordinate transition. -/
theorem fderiv_parametrized_comp_of_overlap (C' : SmoothEmbeddedChart M D' B')
    {x : E} (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source)
    {g : E → Y} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (g ∘ C.parametrization) (C.parameters x) =
      (fderiv ℝ (g ∘ C'.parametrization) (C'.parameters x)).comp
        (fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters x)) := by
  let τ := C'.parameters ∘ C.parametrization
  have hPoint : τ (C.parameters x) = C'.parameters x :=
    congrArg C'.parameters (C.parametrization_parameters hx)
  have hg' : DifferentiableAt ℝ (g ∘ C'.parametrization) (τ (C.parameters x)) := by
    rw [hPoint]
    have hgAt : DifferentiableAt ℝ g (C'.parametrization (C'.parameters x)) := by
      rwa [C'.parametrization_parameters hx']
    exact hgAt.comp _
      ((C'.parametrization_contDiffAt (C'.parameters_mem hx')).differentiableAt (by simp))
  have hSame : (g ∘ C'.parametrization) ∘ τ =ᶠ[𝓝 (C.parameters x)] g ∘ C.parametrization := by
    filter_upwards [C.eventually_transition_parametrization_eq C' hx hx'] with y h
    exact congrArg g h
  have hComposition := (hg'.hasFDerivAt.comp _
    (C.transition_differentiableAt C' hx hx').hasFDerivAt).fderiv
  rw [hPoint] at hComposition
  exact hSame.fderiv_eq.symm.trans hComposition

/-- The chartwise critical condition is independent of the flattening chart. -/
theorem critical_iff_of_chart_overlap (C' : SmoothEmbeddedChart M D' B')
    {x : E} (hx : x ∈ M ∩ C.coordinates.source) (hx' : x ∈ M ∩ C'.coordinates.source)
    {g : E → ℝ} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (g ∘ C.parametrization) (C.parameters x) = 0 ↔
      fderiv ℝ (g ∘ C'.parametrization) (C'.parameters x) = 0 := by
  constructor
  · intro hZero
    rw [C'.fderiv_parametrized_comp_of_overlap C hx' hx hg, hZero, ContinuousLinearMap.zero_comp]
  · intro hZero
    rw [C.fderiv_parametrized_comp_of_overlap C' hx hx' hg, hZero, ContinuousLinearMap.zero_comp]

end SmoothEmbeddedChart

end MathLibrary.Analysis.ParametricSard
