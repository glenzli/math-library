import MathLibrary.DifferentialGeometry.TangentCurves
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! True real duals of curve-quotient tangent spaces, coordinate dual bases,
and the chart-independent smoothness criterion for one-forms. -/
namespace MathLibrary.DifferentialGeometry.CotangentOneForms
open Set Filter Manifold ChartedSpace IsManifold Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves

section General

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold (𝓘(ℝ,E)) ∞ M]

/-- The cotangent space is the algebraic real linear dual of the actual
curve-quotient tangent space, and not an inner-product-dependent vector. -/
abbrev Cotangent (p : M) := Tangent E p →ₗ[ℝ] ℝ

/-- A covector field chooses a genuine cotangent vector at every point. -/
abbrev CovectorField := ∀ p : M, Cotangent E p

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ ι) M]
variable [IsManifold (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M]

/-- The Euclidean standard basis, transported along the actual
coordinate isomorphism of curve classes. -/
noncomputable def coordBasis {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source) :
    Basis ι ℝ (Tangent (EuclideanSpace ℝ ι) p) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.map (coordinateLinearEquiv he hp).symm

/-- Math Workspace anchor: h-d0b4c5537729aaa0
The actual covector basis is the dual of the transported coordinate basis. -/
noncomputable def dx {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source) :
    Basis ι ℝ (Cotangent (EuclideanSpace ℝ ι) p) := (coordBasis he hp).dualBasis

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-d0b4c5537729aaa0
Actual coordinate basis vectors have the Euclidean unit vector components. -/
theorem coordBasis_component {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source) (i : ι) :
    coordinateLinearEquiv he hp (coordBasis he hp i) = EuclideanSpace.basisFun ι ℝ i := by
  rw [coordBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
  rfl

/-- Math Workspace anchor: h-d0b4c5537729aaa0
Dual bases evaluate to the actual Kronecker delta. -/
theorem dx_on_basis {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source) (i j : ι) :
    dx he hp i (coordBasis he hp j) = if i = j then 1 else 0 :=
  by simpa only [eq_comm] using (coordBasis he hp).dualBasis_apply_self i j

/-- Math Workspace anchor: h-d0b4c5537729aaa0
The functional really reads the elementary coordinate of the genuine quotient tangent. -/
theorem dx_component {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source) (i : ι)
    (v : Tangent (EuclideanSpace ℝ ι) p) :
    dx he hp i v = coordinateLinearEquiv he hp v i := by
  rw [dx,Basis.dualBasis_apply]
  change (EuclideanSpace.basisFun ι ℝ).toBasis.repr (coordinateLinearEquiv he hp v) i = _
  rw [EuclideanSpace.basisFun_toBasis,PiLp.basisFun_repr]

/-- Math Workspace anchor: h-d0b4c5537729aaa0
The specified readings determine each covector uniquely. -/
theorem dx_unique {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (i : ι) (l : Cotangent (EuclideanSpace ℝ ι) p)
    (hl : ∀ j, l (coordBasis he hp j) = if i = j then 1 else 0) :
    l = dx he hp i := by
  exact (coordBasis he hp).ext (fun j => (hl j).trans (dx_on_basis he hp i j).symm)

/-- Math Workspace anchor: h-d0b4c5537729aaa0
Every real linear functional has the full finite dual-basis expansion. -/
theorem covector_expansion {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source) (l : Cotangent (EuclideanSpace ℝ ι) p) :
    l = ∑ i, l (coordBasis he hp i) • dx he hp i := by
  simpa only [dx,Basis.dualBasis_repr] using ((dx he hp).sum_repr l).symm

/-- Math Workspace anchor: h-d0b4c5537729aaa0
The coordinate formula acts on any actual tangent vector by the stated readings. -/
theorem covector_reading {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (l : Cotangent (EuclideanSpace ℝ ι) p) (v : Tangent (EuclideanSpace ℝ ι) p) :
    l v = ∑ i, l (coordBasis he hp i) * coordinateLinearEquiv he hp v i := by
  have h := congrArg (fun k : Cotangent (EuclideanSpace ℝ ι) p => k v) (covector_expansion he hp l)
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,dx_component] using h

/-- Jacobian coefficient from chart y to chart x, using the true
Fréchet derivative along the Euclidean standard basis vector. -/
noncomputable def jacobian (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)) (p : M) (i a : ι) : ℝ :=
  fderiv ℝ (e ∘ f.symm) (f p) (EuclideanSpace.basisFun ι ℝ a) i

omit [DecidableEq ι] in
private theorem coord_change {p : M} {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hq : p ∈ f.source) (v : Tangent (EuclideanSpace ℝ ι) p) :
    coordinateLinearEquiv he hp v =
      fderiv ℝ (e ∘ f.symm) (f p) (coordinateLinearEquiv hf hq v) := by
  have h := differential_linear_coordinate_formula
    (F := id) (contMDiff_id (I := 𝓘(ℝ,(EuclideanSpace ℝ ι))) (n := ∞)) hf hq he hp v
  rw [differential_id] at h
  simpa using h

/-- Math Workspace anchor: h-a3d720aae3bbed3c
The old coordinate functional on the new coordinate vector is the actual
Jacobian coefficient of the change of coordinates. -/
theorem dx_on_other_basis {p : M} {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hq : p ∈ f.source) (i a : ι) :
    dx he hp i (coordBasis hf hq a) = jacobian e f p i a := by
  rw [dx_component,coord_change he hp hf hq,coordBasis_component]
  rfl

/-- Math Workspace anchor: h-a3d720aae3bbed3c
Dual coordinate bases transform by the claimed Jacobian. -/
theorem dx_change {p : M} {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hq : p ∈ f.source) (i : ι) :
    dx he hp i = ∑ a, jacobian e f p i a • dx hf hq a := by
  simpa only [dx_on_other_basis he hp hf hq] using
    covector_expansion hf hq (dx he hp i)

/-- Math Workspace anchor: h-a3d720aae3bbed3c
The coefficient components of an arbitrary common covector transform by
the same Jacobian; the covector itself is not changed. -/
theorem coefficient_change {p : M} {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hq : p ∈ f.source)
    (l : Cotangent (EuclideanSpace ℝ ι) p) (a : ι) :
    l (coordBasis hf hq a) = ∑ i, l (coordBasis he hp i) * jacobian e f p i a := by
  rw [covector_reading he hp l (coordBasis hf hq a)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← dx_component,dx_on_other_basis he hp hf hq]

/-- Math Workspace anchor: h-a3d720aae3bbed3c
The vector-coordinate transformation is the actual finite matrix action. -/
theorem vector_component_change {p : M} {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hq : p ∈ f.source)
    (v : Tangent (EuclideanSpace ℝ ι) p) (i : ι) :
    coordinateLinearEquiv he hp v i =
      ∑ a, jacobian e f p i a * coordinateLinearEquiv hf hq v a := by
  have H := congrArg (fun k : Cotangent (EuclideanSpace ℝ ι) p => k v)
    (dx_change he hp hf hq i)
  simpa only [dx_component,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using H

/-- Math Workspace anchor: h-a3d720aae3bbed3c
The equality of actual numerical readings in both coordinate systems. -/
theorem reading_invariant {p : M} {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) (hq : p ∈ f.source)
    (l : Cotangent (EuclideanSpace ℝ ι) p) (v : Tangent (EuclideanSpace ℝ ι) p) :
    (∑ i, l (coordBasis he hp i) * coordinateLinearEquiv he hp v i) =
      ∑ a, l (coordBasis hf hq a) * coordinateLinearEquiv hf hq v a :=
  (covector_reading he hp l v).symm.trans (covector_reading hf hq l v)

/-- The smoothness definition uses the actual local coefficient function in the
chart's open Euclidean target, with irrelevant values outside that set. -/
noncomputable def coordinateCoeff (omega : CovectorField (M := M) (EuclideanSpace ℝ ι))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)) (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    (i : ι) (x : (EuclideanSpace ℝ ι)) : ℝ := by
  classical
  exact if hx : x ∈ e.target then
    omega (e.symm x) (coordBasis he (e.map_target hx) i) else 0

def SmoothOnChart (omega : CovectorField (M := M) (EuclideanSpace ℝ ι))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)) (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (coordinateCoeff omega e he i) e.target

/-- The exact textbook notion of a smooth one-form. -/
def SmoothOneForm (omega : CovectorField (M := M) (EuclideanSpace ℝ ι)) : Prop :=
  ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)) (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M),
    SmoothOnChart omega e he

omit [DecidableEq ι] in
private theorem coordinateCoeff_eq {omega : CovectorField (M := M) (EuclideanSpace ℝ ι)}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)} (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    {x : (EuclideanSpace ℝ ι)} (hx : x ∈ e.target) (i : ι) :
    coordinateCoeff omega e he i x = omega (e.symm x) (coordBasis he (e.map_target hx) i) := by
  classical
  simp only [coordinateCoeff,dif_pos hx]

private def overlap (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι) :=
  f.target ∩ f.symm ⁻¹' e.source

omit [Fintype ι] [DecidableEq ι] [ChartedSpace (EuclideanSpace ℝ ι) M] [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M] in
private theorem overlap_open (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)) : IsOpen (overlap e f) :=
  f.continuousOn_symm.isOpen_inter_preimage f.open_target e.open_source

omit [DecidableEq ι] in
private theorem transition_smooth {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M) :
    ContDiffOn ℝ ∞ (e ∘ f.symm) (overlap e f) :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hf).mono inter_subset_left) inter_subset_right)

private theorem coordinateCoeff_change {omega : CovectorField (M := M) (EuclideanSpace ℝ ι)}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    {x : (EuclideanSpace ℝ ι)} (hx : x ∈ overlap e f) (a : ι) :
    coordinateCoeff omega f hf a x =
      ∑ i, coordinateCoeff omega e he i (e (f.symm x)) *
        fderiv ℝ (e ∘ f.symm) x (EuclideanSpace.basisFun ι ℝ a) i := by
  have hp : f.symm x ∈ e.source := hx.2
  have hq : f.symm x ∈ f.source := f.map_target hx.1
  rw [coordinateCoeff_eq hf hx.1,coefficient_change he hp hf hq]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateCoeff_eq he (e.map_source hp)]
  have hcoef : omega (e.symm (e (f.symm x))) (coordBasis he (e.map_target (e.map_source hp)) i) =
      omega (f.symm x) (coordBasis he hp i) := by
    have H : ∀ (p : M) (hp' : p ∈ e.source), p = f.symm x →
        omega p (coordBasis he hp' i) = omega (f.symm x) (coordBasis he hp i) := by
      intro p hp' h
      subst p
      rfl
    exact H _ _ (e.left_inv hp)
  rw [hcoef]
  simp only [jacobian,f.right_inv hx.1]

/-- Math Workspace anchor: h-a3d720aae3bbed3c
Smoothness in one chart transfers to every overlapping chart on the entire
overlap, by smoothness of the actual Jacobian and finite coefficient sums. -/
theorem coefficient_smooth_overlap {omega : CovectorField (M := M) (EuclideanSpace ℝ ι)}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ ι)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M)
    (H : SmoothOnChart omega e he) (a : ι) :
    ContDiffOn ℝ ∞ (coordinateCoeff omega f hf a) (overlap e f) := by
  have Hg := transition_smooth he hf
  have HD := Hg.fderiv_of_isOpen (overlap_open e f) (m := ∞) (by simp)
  have HJ (i : ι) : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (e ∘ f.symm) x (EuclideanSpace.basisFun ι ℝ a) i) (overlap e f) := by
    let pr : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    have HC : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (e ∘ f.symm) x
        (EuclideanSpace.basisFun ι ℝ a)) (overlap e f) := HD.clm_apply contDiffOn_const
    exact pr.contDiff.comp_contDiffOn HC
  have HA (i : ι) : ContDiffOn ℝ ∞
      (fun x => coordinateCoeff omega e he i (e (f.symm x))) (overlap e f) :=
    (H i).comp Hg (fun _ hx => e.map_source hx.2)
  have HS : ContDiffOn ℝ ∞
      (fun x => ∑ i, coordinateCoeff omega e he i (e (f.symm x)) *
        fderiv ℝ (e ∘ f.symm) x (EuclideanSpace.basisFun ι ℝ a) i) (overlap e f) :=
    ContDiffOn.sum (fun i _ => (HA i).mul (HJ i))
  exact HS.congr (fun x hx => coordinateCoeff_change he hf hx a)

/-- Math Workspace anchor: h-a3d720aae3bbed3c
Checking coefficients on any covering family (equivalently, a chart through
every point) is sufficient and necessary for smoothness of the one-form. -/
theorem smooth_iff_cover (omega : CovectorField (M := M) (EuclideanSpace ℝ ι)) :
    SmoothOneForm omega ↔ ∀ p : M, ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ ι))
      (he : e ∈ maximalAtlas (𝓘(ℝ,(EuclideanSpace ℝ ι))) ∞ M), p ∈ e.source ∧ SmoothOnChart omega e he := by
  constructor
  · intro h p
    exact ⟨chartAt (EuclideanSpace ℝ ι) p,chart_mem_maximalAtlas p,mem_chart_source (EuclideanSpace ℝ ι) p,h _ _⟩
  · intro h f hf a x hx
    obtain ⟨e,he,hp,hS⟩ := h (f.symm x)
    have hx' : x ∈ overlap e f := ⟨hx,hp⟩
    exact ((coefficient_smooth_overlap he hf hS a).contDiffAt
      ((overlap_open e f).mem_nhds hx')).contDiffWithinAt


section PlaneExercise

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def planeSingle (i : Fin 2) (a : ℝ) : Plane := PiLp.single 2 (β := fun _ => ℝ) i a

noncomputable def shear (z : Plane) : Plane :=
  z + (z 0)^2 • planeSingle 1 1

noncomputable def unshear (z : Plane) : Plane :=
  z - (z 0)^2 • planeSingle 1 1

private theorem shear_zero (z : Plane) : shear z 0 = z 0 := by
  simp [shear,planeSingle]

private theorem unshear_zero (z : Plane) : unshear z 0 = z 0 := by
  simp [unshear,planeSingle]

private theorem shear_one (z : Plane) : shear z 1 = z 1 + (z 0)^2 := by
  simp [shear,planeSingle]

private theorem unshear_one (z : Plane) : unshear z 1 = z 1 - (z 0)^2 := by
  simp [unshear,planeSingle]

private theorem inverse_left (z : Plane) : unshear (shear z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change unshear (shear z) 0 = z 0
    rw [unshear_zero,shear_zero]
  · change unshear (shear z) 1 = z 1
    rw [unshear_one,shear_zero,shear_one]
    ring

private theorem inverse_right (z : Plane) : shear (unshear z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change shear (unshear z) 0 = z 0
    rw [shear_zero,unshear_zero]
  · change shear (unshear z) 1 = z 1
    rw [shear_one,unshear_zero,unshear_one]
    ring

private theorem shear_smooth : ContDiff ℝ ∞ shear := by
  let r : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have Hr : ContDiff ℝ ∞ (fun z : Plane => z 0) := r.contDiff
  have Hc : ContDiff ℝ ∞ (fun _ : Plane => planeSingle 1 1) := contDiff_const
  exact contDiff_id.add ((Hr.pow 2).smul Hc)

private theorem unshear_smooth : ContDiff ℝ ∞ unshear := by
  let r : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have Hr : ContDiff ℝ ∞ (fun z : Plane => z 0) := r.contDiff
  have Hc : ContDiff ℝ ∞ (fun _ : Plane => planeSingle 1 1) := contDiff_const
  exact contDiff_id.sub ((Hr.pow 2).smul Hc)

/-- Math Workspace anchor: h-bd17521cb5ed6aec
Actual mutually inverse coordinate maps, continuous in both directions,
not merely the algebraic substitution of formal differential symbols. -/
noncomputable def shearHomeomorph : Plane ≃ₜ Plane where
  toFun := shear
  invFun := unshear
  left_inv := inverse_left
  right_inv := inverse_right
  continuous_toFun := shear_smooth.continuous
  continuous_invFun := unshear_smooth.continuous

noncomputable def xyChart : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.refl Plane
noncomputable def uvChart : OpenPartialHomeomorph Plane Plane := shearHomeomorph.toOpenPartialHomeomorph

theorem xy_mem : xyChart ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane :=
  chart_mem_maximalAtlas (0 : Plane)

/-- Math Workspace anchor: h-bd17521cb5ed6aec
The new genuine global chart belongs to the same smooth maximal atlas. -/
theorem uv_mem : uvChart ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane := by
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  exact ⟨shear_smooth.contDiffOn,unshear_smooth.contDiffOn⟩

theorem xy_source (p : Plane) : p ∈ xyChart.source := mem_univ _
theorem uv_source (p : Plane) : p ∈ uvChart.source := mem_univ _

private theorem shear_derivative (p a : Plane) :
    fderiv ℝ shear p a = a + (2 * p 0 * a 0) • planeSingle 1 1 := by
  let r : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have Hr : HasFDerivAt (fun x : Plane => x 0) r p := r.hasFDerivAt
  have Hd := (hasFDerivAt_id (𝕜 := ℝ) p).add
    ((Hr.pow 2).smul_const (planeSingle 1 1 : Plane))
  change fderiv ℝ (id + fun z : Plane => (z 0)^2 • planeSingle 1 1) p a = _
  rw [Hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul]
  rw [show (2-1 : ℕ) = 1 by decide,pow_one]
  rfl

noncomputable def dx0 (p : Plane) : Cotangent Plane p := dx xy_mem (xy_source p) 0
noncomputable def dy1 (p : Plane) : Cotangent Plane p := dx xy_mem (xy_source p) 1
noncomputable def du0 (p : Plane) : Cotangent Plane p := dx uv_mem (uv_source p) 0
noncomputable def dv1 (p : Plane) : Cotangent Plane p := dx uv_mem (uv_source p) 1

private theorem shear_covector_components (p : Plane) (w : Tangent Plane p) :
    du0 p w = dx0 p w ∧ dv1 p w = dy1 p w + 2 * p 0 * dx0 p w := by
  let a := coordinateLinearEquiv xy_mem (xy_source p) w
  have H := coord_change uv_mem (uv_source p) xy_mem (xy_source p) w
  change coordinateLinearEquiv uv_mem (uv_source p) w = fderiv ℝ shear p a at H
  rw [shear_derivative] at H
  constructor
  · simp only [du0,dx0,dx_component,H]
    change (a + (2*p 0*a 0) • planeSingle 1 1) 0 = a 0
    simp [planeSingle]
  · simp only [dv1,dy1,dx0,dx_component,H]
    change (a + (2*p 0*a 0) • planeSingle 1 1) 1 =
      a 1 + 2*p 0*a 0
    simp [planeSingle]

/-- Math Workspace anchor: h-79ef194a9a51574e
The true dual coordinate covectors obey the forward and inverse differential
identities on the whole plane. -/
theorem shear_covectors (p : Plane) :
    du0 p = dx0 p ∧
    dv1 p = dy1 p + (2 * p 0) • dx0 p ∧
    dy1 p = dv1 p - (2 * shear p 0) • du0 p := by
  refine ⟨LinearMap.ext (fun w => (shear_covector_components p w).1),
    LinearMap.ext (fun w => (shear_covector_components p w).2),?_⟩
  apply LinearMap.ext
  intro w
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,shear_zero,
    (shear_covector_components p w).1,(shear_covector_components p w).2]
  ring

noncomputable def omegaPlane (p : Plane) : Cotangent Plane p :=
  p 1 • dx0 p + (2 * p 0) • dy1 p

/-- Math Workspace anchor: h-bd17521cb5ed6aec
The given field is genuinely a smooth one-form in the actual chart-independent sense. -/
theorem omegaPlane_smooth : SmoothOneForm omegaPlane := by
  apply (smooth_iff_cover omegaPlane).mpr
  intro p
  refine ⟨xyChart,xy_mem,xy_source p,?_⟩
  intro i
  have hc (x : Plane) : coordinateCoeff omegaPlane xyChart xy_mem i x =
      x 1 * (if (0 : Fin 2) = i then 1 else 0) +
      (2*x 0) * (if (1 : Fin 2) = i then 1 else 0) := by
    have hx : x ∈ xyChart.target := mem_univ _
    rw [coordinateCoeff_eq xy_mem hx]
    change (omegaPlane x) (coordBasis xy_mem (xy_source x) i) = _
    simp only [omegaPlane,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      dx0,dy1,dx_on_basis]
  have h0 : ContDiff ℝ ∞ (fun x : Plane => x 0) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Plane => x 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
  have H : ContDiff ℝ ∞ (fun x : Plane => x 1 * (if (0 : Fin 2) = i then 1 else 0) +
      (2*x 0) * (if (1 : Fin 2) = i then 1 else 0)) :=
    (h1.mul contDiff_const).add ((contDiff_const.mul h0).mul contDiff_const)
  exact H.contDiffOn.congr (fun x _ => hc x)

/-- Math Workspace anchor: h-bd17521cb5ed6aec
The actual one-form in the new coordinates is the claimed expression. -/
theorem omega_new_coordinates (p : Plane) :
    omegaPlane p = (shear p 1 - 5*(shear p 0)^2) • du0 p + (2*shear p 0) • dv1 p := by
  apply LinearMap.ext
  intro w
  simp only [omegaPlane,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,shear_zero,shear_one,
    (shear_covector_components p w).1,(shear_covector_components p w).2]
  ring

noncomputable def testPoint : Plane :=
  planeSingle 0 1 + planeSingle 1 2

noncomputable def testVector : Tangent Plane testPoint :=
  (2 : ℝ) • coordBasis xy_mem (xy_source testPoint) 0 -
    coordBasis xy_mem (xy_source testPoint) 1

private theorem testPoint_components : testPoint 0 = 1 ∧ testPoint 1 = 2 := by
  simp [testPoint,planeSingle]

private theorem testVector_components :
    dx0 testPoint testVector = 2 ∧ dy1 testPoint testVector = -1 := by
  constructor <;> simp [dx0,dy1,testVector,map_sub,map_smul,dx_on_basis]

/-- Math Workspace anchor: h-79ef194a9a51574e
The specified point and actual quotient tangent have exactly the two given
coordinate descriptions. -/
theorem exercise_coordinates :
    testPoint 0 = 1 ∧ testPoint 1 = 2 ∧ shear testPoint 0 = 1 ∧ shear testPoint 1 = 3 ∧
    dx0 testPoint testVector = 2 ∧ dy1 testPoint testVector = -1 ∧
    du0 testPoint testVector = 2 ∧ dv1 testPoint testVector = 3 := by
  rcases testPoint_components with ⟨hx,hy⟩
  rcases testVector_components with ⟨ha,hb⟩
  rcases shear_covector_components testPoint testVector with ⟨hc,hd⟩
  simp only [hx,hy,ha,hb,shear_zero,shear_one,hc,hd]
  norm_num

/-- Math Workspace anchor: h-79ef194a9a51574e
Both numerical computations are the same real evaluation on the actual vector,
not just equal unrelated scalar expressions. -/
theorem exercise_readings :
    omegaPlane testPoint testVector = 2 ∧
    testPoint 1 * dx0 testPoint testVector + (2*testPoint 0)*dy1 testPoint testVector = 2 ∧
    (shear testPoint 1 - 5*(shear testPoint 0)^2)*du0 testPoint testVector +
      (2*shear testPoint 0)*dv1 testPoint testVector = 2 := by
  rcases exercise_coordinates with ⟨hx,hy,hu,hv,ha,hb,hc,hd⟩
  simp [omegaPlane,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hx,hy,hu,hv,ha,hb,hc,hd]
  norm_num

end PlaneExercise
end MathLibrary.DifferentialGeometry.CotangentOneForms
