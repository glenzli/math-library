import MathLibrary.DifferentialGeometry.CylinderCenter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MathLibrary.DifferentialGeometry.SphericalFoci
open Set Metric Module
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace Real

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment (E)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (normalBasis)
open MathLibrary.DifferentialGeometry.CliffordShape
  (spherePath spherePath_zero spherePath_norm spherePath_derivative)

abbrev Ambient (p q : ℕ) := WithLp 2 (E p × E q)
variable {p q : ℕ}

def first (a : E p) : Ambient p q := WithLp.toLp 2 (a,0)
def second (b : E q) : Ambient p q := WithLp.toLp 2 (0,b)

def position (α : ℝ) (u : E p) (v : E q) : Ambient p q :=
  WithLp.toLp 2 (Real.cos α • u,Real.sin α • v)

def normal (α : ℝ) (u : E p) (v : E q) : Ambient p q :=
  WithLp.toLp 2 (Real.sin α • u,(-Real.cos α) • v)

def productSurface (p q : ℕ) (α : ℝ) : Set (Ambient p q) :=
  {w|‖w.fst‖=Real.cos α ∧ ‖w.snd‖=Real.sin α}

theorem cos_pos {α : ℝ} (hα : 0<α) (hα' : α<π/2) : 0<Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα'⟩

theorem sin_pos {α : ℝ} (hα : 0<α) (hα' : α<π/2) : 0<Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])

theorem position_mem (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    position α u v∈productSurface p q α := by
  change ‖Real.cos α • u‖=Real.cos α ∧ ‖Real.sin α • v‖=Real.sin α
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (cos_pos hα hα'),abs_of_pos (sin_pos hα hα'),hu,hv,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem position_unit (α : ℝ) (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖position α u v‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.cos α • u‖^2+‖Real.sin α • v‖^2=1^2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hu,hv,mul_one,mul_one,
    sq_abs,sq_abs,Real.cos_sq_add_sin_sq,one_pow]

theorem normal_unit (α : ℝ) (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖normal α u v‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sin α • u‖^2+‖(-Real.cos α) • v‖^2=1^2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,hu,hv,mul_one,mul_one,
    sq_abs,sq_abs,Real.sin_sq_add_cos_sq,one_pow]

theorem position_normal_orthogonal (α : ℝ) (u : E p) (v : E q)
    (hu : ‖u‖=1) (hv : ‖v‖=1) : ⟪position α u v,normal α u v⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪Real.cos α • u,Real.sin α • u⟫_ℝ+⟪Real.sin α • v,(-Real.cos α) • v⟫_ℝ=0
  simp [real_inner_smul_left,real_inner_smul_right,hu,hv]
  ring

/-- Actual round-sphere normal exponential, not a proposed focal coefficient. -/
def parallel (α t : ℝ) (u : E p) (v : E q) : Ambient p q :=
  Real.cos t • position α u v+Real.sin t • normal α u v

theorem parallel_formula (α t : ℝ) (u : E p) (v : E q) :
    parallel α t u v=position (α-t) u v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change Real.cos t • (Real.cos α • u)+Real.sin t • (Real.sin α • u)=Real.cos (α-t) • u
    rw [Real.cos_sub]
    module
  · change Real.cos t • (Real.sin α • v)+Real.sin t • ((-Real.cos α) • v)=Real.sin (α-t) • v
    rw [Real.sin_sub]
    module

theorem parallel_unit (α t : ℝ) (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖parallel α t u v‖=1 := by
  rw [parallel_formula]
  exact position_unit _ u v hu hv

def factorTangent (u : E p) (v : E q) (w : Ambient p q) : Prop :=
  ⟪u,w.fst⟫_ℝ=0 ∧ ⟪v,w.snd⟫_ℝ=0

def actualTangent (α : ℝ) (u : E p) (v : E q) (w : Ambient p q) : Prop :=
  ∃ γ : ℝ→Ambient p q,(∀ t,γ t∈productSurface p q α) ∧
    γ 0=position α u v ∧ HasDerivAt γ w 0

theorem tangent_realized (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (w : Ambient p q) (hw : factorTangent u v w) : actualTangent α u v w := by
  let γ : ℝ→Ambient p q := fun t=>WithLp.toLp 2
    (spherePath (Real.cos α) u w.fst t,spherePath (Real.sin α) v w.snd t)
  refine ⟨γ,?_,?_,?_⟩
  · intro t
    exact ⟨spherePath_norm (cos_pos hα hα') u w.fst hu hw.1 t,
      spherePath_norm (sin_pos hα hα') v w.snd hv hw.2 t⟩
  · change WithLp.toLp 2 (spherePath (Real.cos α) u w.fst 0,
      spherePath (Real.sin α) v w.snd 0)=position α u v
    rw [spherePath_zero,spherePath_zero]
    rfl
  · have H := (spherePath_derivative (cos_pos hα hα') u w.fst).prodMk
      (spherePath_derivative (sin_pos hα hα') v w.snd)
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (E p) (E q)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 H

theorem tangent_necessary (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (w : Ambient p q) (hw : actualTangent α u v w) :
    factorTangent u v w := by
  obtain ⟨γ,hγ,h0,hD⟩ := hw
  have h₁ : HasDerivAt (fun t=>(γ t).fst) w.fst 0 :=
    (WithLp.fstL 2 ℝ (E p) (E q)).hasFDerivAt.comp_hasDerivAt 0 hD
  have h₂ : HasDerivAt (fun t=>(γ t).snd) w.snd 0 :=
    (WithLp.sndL 2 ℝ (E p) (E q)).hasFDerivAt.comp_hasDerivAt 0 hD
  have HA : (fun t=>‖(γ t).fst‖^2)=(fun _ : ℝ=>(Real.cos α)^2) := funext (fun t=>by rw [(hγ t).1])
  have HB : (fun t=>‖(γ t).snd‖^2)=(fun _ : ℝ=>(Real.sin α)^2) := funext (fun t=>by rw [(hγ t).2])
  have h₁' := h₁.norm_sq
  have h₂' := h₂.norm_sq
  rw [HA] at h₁'
  rw [HB] at h₂'
  have hA := h₁'.unique (hasDerivAt_const (0:ℝ) ((Real.cos α)^2))
  have hB := h₂'.unique (hasDerivAt_const (0:ℝ) ((Real.sin α)^2))
  rw [h0] at hA hB
  change 2*⟪Real.cos α • u,w.fst⟫_ℝ=0 at hA
  change 2*⟪Real.sin α • v,w.snd⟫_ℝ=0 at hB
  rw [real_inner_smul_left] at hA hB
  have A : Real.cos α*⟪u,w.fst⟫_ℝ=0 := by linarith
  have B : Real.sin α*⟪v,w.snd⟫_ℝ=0 := by linarith
  exact ⟨(mul_eq_zero.mp A).resolve_left (cos_pos hα hα').ne',
    (mul_eq_zero.mp B).resolve_left (sin_pos hα hα').ne'⟩

theorem tangent_iff (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) (w : Ambient p q) :
    actualTangent α u v w ↔ factorTangent u v w :=
  ⟨tangent_necessary α hα hα' u v w,tangent_realized α hα hα' u v hu hv w⟩

theorem normal_perpendicular (α : ℝ) (u : E p) (v : E q) (w : Ambient p q)
    (hw : factorTangent u v w) : ⟪normal α u v,w⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪Real.sin α • u,w.fst⟫_ℝ+⟪(-Real.cos α) • v,w.snd⟫_ℝ=0
  simp [real_inner_smul_left,hw.1,hw.2]

/-- Continuous linear extension of the parallel map on the initial
actual product. Its derivative acts on the actual tangent vectors. -/
def parallelMap (p q : ℕ) (α t : ℝ) : Ambient p q→L[ℝ] Ambient p q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E p) (E q)).symm.toContinuousLinearMap.comp
    (((Real.cos (α-t)/Real.cos α) • WithLp.fstL 2 ℝ (E p) (E q)).prod
     ((Real.sin (α-t)/Real.sin α) • WithLp.sndL 2 ℝ (E p) (E q)))

theorem parallelMap_read (α t : ℝ) (w : Ambient p q) :
    parallelMap p q α t w=WithLp.toLp 2
      ((Real.cos (α-t)/Real.cos α) • w.fst,(Real.sin (α-t)/Real.sin α) • w.snd) := rfl

theorem parallelMap_position (α t : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) : parallelMap p q α t (position α u v)=parallel α t u v := by
  rw [parallel_formula,parallelMap_read]
  change WithLp.toLp 2
    ((Real.cos (α-t)/Real.cos α) • (Real.cos α • u),
     (Real.sin (α-t)/Real.sin α) • (Real.sin α • v))=position (α-t) u v
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ (cos_pos hα hα').ne',
    div_mul_cancel₀ _ (sin_pos hα hα').ne']
  rfl

theorem derivative_parallel (α t : ℝ) (w z : Ambient p q) :
    fderiv ℝ (parallelMap p q α t) w z=parallelMap p q α t z := by
  rw [(parallelMap p q α t).hasFDerivAt.fderiv]

theorem along_curve_parallel (α t : ℝ) (γ : ℝ→Ambient p q) (w : Ambient p q) (a : ℝ)
    (h : HasDerivAt γ w a) :
    HasDerivAt (fun s=>parallelMap p q α t (γ s)) (parallelMap p q α t w) a :=
  (parallelMap p q α t).hasFDerivAt.comp_hasDerivAt a h

def singularAt (p q : ℕ) (α t : ℝ) (u : E p) (v : E q) : Prop :=
  ∃ w : Ambient p q,actualTangent α u v w ∧ w≠0 ∧
    fderiv ℝ (parallelMap p q α t) (position α u v) w=0

theorem nonsingular_between (α t : ℝ) (hα : 0<α) (hα' : α<π/2)
    (ht : α-π/2<t) (ht' : t<α) (w : Ambient p q)
    (hw : parallelMap p q α t w=0) : w=0 := by
  rw [parallelMap_read] at hw
  have H₁ := congrArg WithLp.fst hw
  have H₂ := congrArg WithLp.snd hw
  change (Real.cos (α-t)/Real.cos α) • w.fst=0 at H₁
  change (Real.sin (α-t)/Real.sin α) • w.snd=0 at H₂
  have h₁ : Real.cos (α-t)/Real.cos α≠0 :=
    (div_pos (cos_pos (by linarith) (by linarith)) (cos_pos hα hα')).ne'
  have h₂ : Real.sin (α-t)/Real.sin α≠0 :=
    (div_pos (sin_pos (by linarith) (by linarith)) (sin_pos hα hα')).ne'
  apply WithLp.ofLp_injective
  exact Prod.ext ((smul_eq_zero.mp H₁).resolve_left h₁) ((smul_eq_zero.mp H₂).resolve_left h₂)

theorem at_positive_focus (α : ℝ) (u : E p) (v : E q) :
    parallel α α u v=first u := by
  rw [parallel_formula,sub_self]
  simp [position,first]

theorem at_negative_focus (α : ℝ) (u : E p) (v : E q) :
    parallel α (α-π/2) u v=second v := by
  rw [parallel_formula,show α-(α-π/2)=π/2 by ring]
  simp [position,second]

def unitPoint (m : ℕ) : {u : E m // ‖u‖=1} :=
  ⟨EuclideanSpace.single 0 1,by simp [EuclideanSpace.single,PiLp.norm_single]⟩

def focalImage (p q : ℕ) (α t : ℝ) : Set (Ambient p q) :=
  Set.range (fun z : {u : E p // ‖u‖=1} × {v : E q // ‖v‖=1}=>
    parallel α t z.1.val z.2.val)

theorem positive_image (α : ℝ) : focalImage p q α α=
    Set.range (fun u : {u : E p // ‖u‖=1} => (first u.val : Ambient p q)) := by
  ext w
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    change parallel α α u.val v.val=w at h
    rw [at_positive_focus] at h
    exact ⟨u,h⟩
  · rintro ⟨u,hu⟩
    refine ⟨(u,unitPoint q),?_⟩
    change parallel α α u.val (unitPoint q).val=w
    rw [at_positive_focus]
    exact hu

theorem negative_image (α : ℝ) : focalImage p q α (α-π/2)=
    Set.range (fun v : {v : E q // ‖v‖=1} => (second v.val : Ambient p q)) := by
  ext w
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    change parallel α (α-π/2) u.val v.val=w at h
    rw [at_negative_focus] at h
    exact ⟨v,h⟩
  · rintro ⟨v,hv⟩
    refine ⟨(unitPoint p,v),?_⟩
    change parallel α (α-π/2) (unitPoint p).val v.val=w
    rw [at_negative_focus]
    exact hv

theorem positive_kernel (α : ℝ) (hα : 0<α) (hα' : α<π/2) (w : Ambient p q) :
    parallelMap p q α α w=0 ↔ w.fst=0 := by
  rw [parallelMap_read,sub_self,Real.cos_zero,Real.sin_zero,zero_div,zero_smul]
  constructor
  · intro h
    have H := congrArg WithLp.fst h
    change (1/Real.cos α) • w.fst=0 at H
    exact (smul_eq_zero.mp H).resolve_left (div_ne_zero one_ne_zero (cos_pos hα hα').ne')
  · intro h
    rw [h,smul_zero]
    rfl

theorem negative_kernel (α : ℝ) (hα : 0<α) (hα' : α<π/2) (w : Ambient p q) :
    parallelMap p q α (α-π/2) w=0 ↔ w.snd=0 := by
  rw [parallelMap_read,show α-(α-π/2)=π/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_div,zero_smul]
  constructor
  · intro h
    have H := congrArg WithLp.snd h
    change (1/Real.sin α) • w.snd=0 at H
    exact (smul_eq_zero.mp H).resolve_left (div_ne_zero one_ne_zero (sin_pos hα hα').ne')
  · intro h
    rw [h,smul_zero]
    rfl

theorem tangent_factor_dimension {m : ℕ} (u : E m) (hu : ‖u‖=1) :
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ (E m))=m := by
  simpa using Module.finrank_eq_card_basis (normalBasis u hu).toBasis

/-- Derivative kernels *on actual tangent vectors*, identified with
the entire angular space of the collapsed factor by the coordinate
linear inclusions. These equalities distinguish the focal image
dimension from the derivative kernel dimension. -/
theorem positive_tangent_kernel (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    {w : Ambient p q|actualTangent α u v w ∧ parallelMap p q α α w=0}=
    Set.range (fun b : (ℝ ∙ v)ᗮ => (second b.val : Ambient p q)) := by
  ext w
  constructor
  · rintro ⟨hw,hk⟩
    have hz := (positive_kernel α hα hα' w).mp hk
    have ht := (tangent_iff α hα hα' u v hu hv w).mp hw
    refine ⟨⟨w.snd,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ht.2⟩,?_⟩
    apply WithLp.ofLp_injective
    exact Prod.ext hz.symm rfl
  · rintro ⟨b,rfl⟩
    refine ⟨(tangent_iff α hα hα' u v hu hv _).mpr ?_,(positive_kernel α hα hα' _).mpr rfl⟩
    change ⟪u,(0:E p)⟫_ℝ=0 ∧ ⟪v,b.val⟫_ℝ=0
    exact ⟨inner_zero_right _,Submodule.mem_orthogonal_singleton_iff_inner_right.mp b.property⟩

theorem negative_tangent_kernel (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    {w : Ambient p q|actualTangent α u v w ∧ parallelMap p q α (α-π/2) w=0}=
    Set.range (fun a : (ℝ ∙ u)ᗮ => (first a.val : Ambient p q)) := by
  ext w
  constructor
  · rintro ⟨hw,hk⟩
    have hz := (negative_kernel α hα hα' w).mp hk
    have ht := (tangent_iff α hα hα' u v hu hv w).mp hw
    refine ⟨⟨w.fst,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ht.1⟩,?_⟩
    apply WithLp.ofLp_injective
    exact Prod.ext rfl hz.symm
  · rintro ⟨a,rfl⟩
    refine ⟨(tangent_iff α hα hα' u v hu hv _).mpr ?_,(negative_kernel α hα hα' _).mpr rfl⟩
    change ⟪u,a.val⟫_ℝ=0 ∧ ⟪v,(0:E q)⟫_ℝ=0
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.property,inner_zero_right _⟩

theorem positive_singular (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hq : 0<q) : singularAt p q α α u v := by
  let b := normalBasis v hv ⟨0,hq⟩
  have hn : ‖b.val‖=1 := (normalBasis v hv).orthonormal.1 ⟨0,hq⟩
  refine ⟨second b.val,?_,?_,?_⟩
  · apply (tangent_iff α hα hα' u v hu hv _).mpr
    change ⟪u,(0:E p)⟫_ℝ=0 ∧ ⟪v,b.val⟫_ℝ=0
    exact ⟨inner_zero_right _,Submodule.mem_orthogonal_singleton_iff_inner_right.mp b.property⟩
  · intro h
    have H := congrArg WithLp.snd h
    change b.val=0 at H
    simp [H] at hn
  · rw [derivative_parallel]
    exact (positive_kernel α hα hα' _).mpr rfl

theorem negative_singular (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hp : 0<p) : singularAt p q α (α-π/2) u v := by
  let a := normalBasis u hu ⟨0,hp⟩
  have hn : ‖a.val‖=1 := (normalBasis u hu).orthonormal.1 ⟨0,hp⟩
  refine ⟨first a.val,?_,?_,?_⟩
  · apply (tangent_iff α hα hα' u v hu hv _).mpr
    change ⟪u,a.val⟫_ℝ=0 ∧ ⟪v,(0:E q)⟫_ℝ=0
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.property,inner_zero_right _⟩
  · intro h
    have H := congrArg WithLp.fst h
    change a.val=0 at H
    simp [H] at hn
  · rw [derivative_parallel]
    exact (negative_kernel α hα hα' _).mpr rfl

theorem no_interior_focus (α t : ℝ) (hα : 0<α) (hα' : α<π/2)
    (ht : α-π/2<t) (ht' : t<α) (u : E p) (v : E q) :
    ¬singularAt p q α t u v := by
  rintro ⟨w,_,hne,hD⟩
  rw [derivative_parallel] at hD
  exact hne (nonsingular_between α t hα hα' ht ht' w hD)

/-- Actual normal derivative: unlike a formal assignment of eigenvalues,
the shape is the Fréchet differential of the linear normal extension. -/
def normalField (p q : ℕ) (α : ℝ) : Ambient p q→L[ℝ] Ambient p q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E p) (E q)).symm.toContinuousLinearMap.comp
    (((Real.sin α/Real.cos α) • WithLp.fstL 2 ℝ (E p) (E q)).prod
    ((-Real.cos α/Real.sin α) • WithLp.sndL 2 ℝ (E p) (E q)))

theorem normalField_read (α : ℝ) (w : Ambient p q) :
    normalField p q α w=WithLp.toLp 2
      ((Real.sin α/Real.cos α) • w.fst,(-Real.cos α/Real.sin α) • w.snd) := rfl

theorem normalField_at_position (α : ℝ) (hα : 0<α) (hα' : α<π/2)
    (u : E p) (v : E q) : normalField p q α (position α u v)=normal α u v := by
  rw [normalField_read]
  change WithLp.toLp 2 ((Real.sin α/Real.cos α) • (Real.cos α • u),
    (-Real.cos α/Real.sin α) • (Real.sin α • v))=normal α u v
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ (cos_pos hα hα').ne',
    div_mul_cancel₀ _ (sin_pos hα hα').ne']
  rfl

def shape (α : ℝ) (w z : Ambient p q) : Ambient p q :=
  -(fderiv ℝ (normalField p q α) w z)

theorem shape_read (α : ℝ) (w z : Ambient p q) :
    shape α w z=WithLp.toLp 2
      ((-Real.sin α/Real.cos α) • z.fst,(Real.cos α/Real.sin α) • z.snd) := by
  rw [shape,(normalField p q α).hasFDerivAt.fderiv,normalField_read]
  change WithLp.toLp 2 (-((Real.sin α/Real.cos α) • z.fst),
    -((-Real.cos α/Real.sin α) • z.snd))=_
  rw [←neg_smul,←neg_smul,neg_div,neg_div,neg_neg]

theorem shape_first (α : ℝ) (w : Ambient p q) (a : E p) :
    shape α w (first a)=(-Real.sin α/Real.cos α) • first a := by
  rw [shape_read]
  change WithLp.toLp 2 ((-Real.sin α/Real.cos α) • a,
    (Real.cos α/Real.sin α) • (0:E q))=WithLp.toLp 2
      ((-Real.sin α/Real.cos α) • a,(-Real.sin α/Real.cos α) • (0:E q))
  simp

theorem shape_second (α : ℝ) (w : Ambient p q) (b : E q) :
    shape α w (second b)=(Real.cos α/Real.sin α) • second b := by
  rw [shape_read]
  change WithLp.toLp 2 ((-Real.sin α/Real.cos α) • (0:E p),
    (Real.cos α/Real.sin α) • b)=WithLp.toLp 2
      ((Real.cos α/Real.sin α) • (0:E p),(Real.cos α/Real.sin α) • b)
  simp

/-- Trace using the two complete orthogonal principal frames of the
actual tangent space. Their dimensions are given by normalBasis. -/
def meanTrace (p q : ℕ) (α : ℝ) : ℝ :=
  (p:ℝ)*(-Real.sin α/Real.cos α)+(q:ℝ)*(Real.cos α/Real.sin α)

theorem trace_minimal_criterion (p q : ℕ) (hp : 0<p)
    (α : ℝ) (hα : 0<α) (hα' : α<π/2) :
    meanTrace p q α=0 ↔ (Real.tan α)^2=(q:ℝ)/(p:ℝ) := by
  rw [meanTrace,Real.tan_eq_sin_div_cos]
  have hc := (cos_pos hα hα').ne'
  have hs := (sin_pos hα hα').ne'
  have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  constructor
  · intro H
    field_simp [hc,hs] at H
    field_simp [hc,hp']
    nlinarith
  · intro H
    field_simp [hc,hp'] at H
    field_simp [hc,hs]
    nlinarith

theorem alpha_pos : 0<π/6 := by linarith [Real.pi_pos]
theorem alpha_lt : π/6<π/2 := by linarith [Real.pi_pos]

theorem tan_six_sq : (Real.tan (π/6))^2=1/3 := by
  rw [Real.tan_pi_div_six,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  norm_num

theorem initial_nonminimal : meanTrace 1 3 (π/6)≠0 := by
  intro h
  have H := (trace_minimal_criterion 1 3 (by decide) _ alpha_pos alpha_lt).mp h
  rw [tan_six_sq] at H
  norm_num at H

/-- Math Workspace anchor: h-95167b1f83e3528d
The genuine nearest focal parameters of the specified product, their
actual collapsed sphere images and angular dimensions, and its initial
nonminimality. -/
theorem original_example (u : E 1) (v : E 3) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    singularAt 1 3 (π/6) (π/6) u v ∧
    singularAt 1 3 (π/6) (-π/3) u v ∧
    (∀ t : ℝ,-π/3<t → t<π/6 → ¬singularAt 1 3 (π/6) t u v) ∧
    focalImage 1 3 (π/6) (π/6)=Set.range (fun a : {u : E 1 // ‖u‖=1}=>(first a.val : Ambient 1 3)) ∧
    focalImage 1 3 (π/6) (-π/3)=Set.range (fun b : {v : E 3 // ‖v‖=1}=>(second b.val : Ambient 1 3)) ∧
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ (E 1))=1 ∧
    finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ (E 3))=3 ∧
    meanTrace 1 3 (π/6)≠0 := by
  have he : π/6-π/2= -π/3 := by ring
  exact ⟨positive_singular _ alpha_pos alpha_lt u v hu hv (by decide),
    he ▸ negative_singular _ alpha_pos alpha_lt u v hu hv (by decide),
    fun t ht ht'=>no_interior_focus _ t alpha_pos alpha_lt (by rwa [he]) ht' u v,
    positive_image _,he ▸ negative_image _,
    tangent_factor_dimension u hu,tangent_factor_dimension v hv,initial_nonminimal⟩

end
end MathLibrary.DifferentialGeometry.SphericalFoci
