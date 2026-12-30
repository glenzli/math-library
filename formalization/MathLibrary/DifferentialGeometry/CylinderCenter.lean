import MathLibrary.DifferentialGeometry.PrincipalRadius
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.DifferentialGeometry.CylinderCenter
open Set Filter Metric Module
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section
section Projection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If a genuine varying orthogonal projector is differentiable, and
the derivatives of projected constant sections remain in its range,
then its true derivative vanishes. This is the fixed-subspace step
used for the ambient parallel null distribution. -/
theorem projector_derivative_zero (P : ℝ→H→L[ℝ] H) (Q : H→L[ℝ] H) (t : ℝ)
    (hD : HasDerivAt P Q t)
    (hId : ∀ w : H,(fun s=>P s (P s w))=ᶠ[𝓝 t](fun s=>P s w))
    (hSym : ∀ a b : H,(fun s=>⟪P s a,b⟫_ℝ)=ᶠ[𝓝 t](fun s=>⟪a,P s b⟫_ℝ))
    (hStable : ∀ w,P t (Q w)=Q w) : Q=0 := by
  have hApply (w : H) : HasDerivAt (fun s=>P s w) (Q w) t := by
    simpa only [map_zero,add_zero] using hD.clm_apply (hasDerivAt_const t w)
  have hQP (w : H) : Q (P t w)=0 := by
    have A := hD.clm_apply (hApply w)
    have B := (hApply w).congr_of_eventuallyEq (hId w)
    have C := A.unique B
    rw [hStable] at C
    exact add_right_cancel (C.trans (zero_add _).symm)
  have hQSym (a b : H) : ⟪Q a,b⟫_ℝ=⟪a,Q b⟫_ℝ := by
    have hL : HasDerivAt (fun s=>⟪P s a,b⟫_ℝ) ⟪Q a,b⟫_ℝ t := by
      simpa using (hApply a).inner ℝ (hasDerivAt_const t b)
    have hR : HasDerivAt (fun s=>⟪a,P s b⟫_ℝ) ⟪a,Q b⟫_ℝ t := by
      simpa using (hasDerivAt_const t a).inner ℝ (hApply b)
    exact (hL.congr_of_eventuallyEq (hSym a b).symm).unique hR
  apply ContinuousLinearMap.ext
  intro w
  have hQQ : Q (Q w)=0 := by
    calc
      _ = Q (P t (Q w)) := congrArg Q (hStable w).symm
      _ = 0 := hQP (Q w)
  have hzero : ⟪Q w,Q w⟫_ℝ=0 := by rw [hQSym,hQQ,inner_zero_right]
  exact (inner_self_eq_zero.mp hzero)

theorem projector_constant (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I)
    (P : ℝ→H→L[ℝ] H) (hD : ∀ t∈I,DifferentiableAt ℝ P t)
    (hId : ∀ t∈I,∀ w,P t (P t w)=P t w)
    (hSym : ∀ t∈I,∀ a b,⟪P t a,b⟫_ℝ=⟪a,P t b⟫_ℝ)
    (hStable : ∀ t∈I,∀ w,P t ((deriv P t) w)=(deriv P t) w) :
    ∃ P₀ : H→L[ℝ] H,∀ t∈I,P t=P₀ := by
  apply hI.exists_is_const_of_deriv_eq_zero hIc (fun t ht=>(hD t ht).differentiableWithinAt)
  intro t ht
  apply projector_derivative_zero P (deriv P t) t (hD t ht).hasDerivAt
  · intro w
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hId s hs w
  · intro a b
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hSym s hs a b
  · exact hStable t ht

theorem projected_subspaces_constant (I : Set ℝ) (P : ℝ→H→L[ℝ] H)
    (h : ∃ P₀ : H→L[ℝ] H,∀ t∈I,P t=P₀) :
    ∃ W : Set H,∀ t∈I,{w|P t w=w}=W := by
  obtain ⟨P₀,hP⟩ := h
  exact ⟨{w|P₀ w=w},fun t ht=>by rw [hP t ht]⟩

/-- Actual source center map C=x+ν/3. -/
def center (x nu : H) : H := x+(1/3:ℝ) • nu

theorem center_derivative {x nu : ℝ→H} {z₃ z₀ : H} {t : ℝ}
    (hx : HasDerivAt x (z₃+z₀) t) (hn : HasDerivAt nu ((-3:ℝ) • z₃) t) :
    HasDerivAt (fun t=>center (x t) (nu t)) z₀ t := by
  have H := hx.add (hn.const_smul (1/3:ℝ))
  have HE : z₃+z₀+(1/3:ℝ) • ((-3:ℝ) • z₃)=z₀ := by module
  rwa [HE] at H

theorem center_first {x nu : ℝ→H} {z : H} {t : ℝ}
    (hx : HasDerivAt x z t) (hn : HasDerivAt nu ((-3:ℝ) • z) t) :
    HasDerivAt (fun t=>center (x t) (nu t)) 0 t :=
  center_derivative (by simpa using hx) hn

theorem center_zero_direction {x nu : ℝ→H} {z : H} {t : ℝ}
    (hx : HasDerivAt x z t) (hn : HasDerivAt nu 0 t) :
    HasDerivAt (fun t=>center (x t) (nu t)) z t :=
  center_derivative (z₃:=(0:H)) (by simpa using hx) (by simpa using hn)

variable (W : Submodule ℝ H) [W.HasOrthogonalProjection]

theorem perp_kills_axis (z : H) (hz : z∈W) : Wᗮ.starProjection z=0 := by
  rw [Submodule.starProjection_apply,Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
    (W.le_orthogonal_orthogonal hz),Submodule.coe_zero]

/-- Once the null distribution is the fixed ambient subspace from
the preceding paragraph, its perpendicular center projection is
constant on every connected open curve interval. The full pointwise
center derivative is obtained from the actual normal derivative. -/
theorem projected_center_constant (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I)
    (x nu z₃ z₀ : ℝ→H)
    (hx : ∀ t∈I,HasDerivAt x (z₃ t+z₀ t) t)
    (hn : ∀ t∈I,HasDerivAt nu ((-3:ℝ) • z₃ t) t)
    (hAxis : ∀ t∈I,z₀ t∈W) :
    ∃ C₀ : H,∀ t∈I,Wᗮ.starProjection (center (x t) (nu t))=C₀ := by
  have hd (t : ℝ) (ht : t∈I) :
      HasDerivAt (fun t=>Wᗮ.starProjection (center (x t) (nu t))) 0 t := by
    have H := Wᗮ.starProjection.hasFDerivAt.comp_hasDerivAt t (center_derivative (hx t ht) (hn t ht))
    rw [perp_kills_axis W (z₀ t) (hAxis t ht)] at H
    exact H
  exact hI.exists_is_const_of_deriv_eq_zero hIc
    (fun t ht=>(hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hd t ht).deriv)

theorem center_radius (x nu C₀ : H) (hn : ‖nu‖=1) (horth : nu∈Wᗮ)
    (hC : Wᗮ.starProjection (center x nu)=C₀) :
    ‖Wᗮ.starProjection x-C₀‖=1/3 := by
  rw [←hC,center,map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr horth,
    sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/3),hn,mul_one]
end Projection

open MathLibrary.DifferentialGeometry.FiberMoment (E)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (normalBasis)
open MathLibrary.DifferentialGeometry.CliffordShape
  (spherePath spherePath_zero spherePath_norm spherePath_derivative)

abbrev P := E 1
abbrev Ambient := WithLp 2 (P×P)

def radius : ℝ := 1/3

theorem radius_pos : 0<radius := by norm_num [radius]

def cylinder : Set Ambient := {p|‖p.fst‖=radius}

def position (u v : P) : Ambient := WithLp.toLp 2 (radius • u,v)

def normal (u : P) : Ambient := WithLp.toLp 2 (-u,0)

theorem ambient_dimension : finrank ℝ Ambient=4 := by
  rw [(WithLp.linearEquiv 2 ℝ (P×P)).finrank_eq,Module.finrank_prod,finrank_euclideanSpace_fin]

theorem position_mem (u v : P) (hu : ‖u‖=1) : position u v∈cylinder := by
  change ‖radius • u‖=radius
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos radius_pos,hu,mul_one]

theorem normal_unit (u : P) (hu : ‖u‖=1) : ‖normal u‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖-u‖^2+‖(0:P)‖^2=_
  simp [hu]

def factorTangent (u : P) (w : Ambient) : Prop := ⟪u,w.fst⟫_ℝ=0

def actualTangent (u v : P) (w : Ambient) : Prop :=
  ∃ γ : ℝ→Ambient,(∀ t,γ t∈cylinder) ∧ γ 0=position u v ∧ HasDerivAt γ w 0

theorem tangent_realized (u v : P) (hu : ‖u‖=1) (w : Ambient) (hw : factorTangent u w) :
    actualTangent u v w := by
  let γ : ℝ→Ambient := fun t=>WithLp.toLp 2 (spherePath radius u w.fst t,v+t • w.snd)
  refine ⟨γ,?_,?_,?_⟩
  · intro t
    exact spherePath_norm radius_pos u w.fst hu hw t
  · change WithLp.toLp 2 (spherePath radius u w.fst 0,v+(0:ℝ) • w.snd)=position u v
    rw [spherePath_zero,zero_smul,add_zero]
    rfl
  · have h₂ : HasDerivAt (fun t : ℝ=>v+t • w.snd) w.snd 0 := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w.snd).const_add v
    have H := (spherePath_derivative radius_pos u w.fst).prodMk h₂
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ P P).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 H

theorem tangent_necessary (u v : P) (w : Ambient) (hw : actualTangent u v w) : factorTangent u w := by
  obtain ⟨γ,hγ,h0,hD⟩ := hw
  have H : HasDerivAt (fun t=>(γ t).fst) w.fst 0 :=
    (WithLp.fstL 2 ℝ P P).hasFDerivAt.comp_hasDerivAt 0 hD
  have HA : (fun t=>‖(γ t).fst‖^2)=(fun _ : ℝ=>radius^2) := funext (fun t=>by rw [show ‖(γ t).fst‖=radius from hγ t])
  have HD := H.norm_sq
  rw [HA] at HD
  have H0 := HD.unique (hasDerivAt_const (0:ℝ) (radius^2))
  rw [h0] at H0
  change 2*⟪radius • u,w.fst⟫_ℝ=0 at H0
  rw [real_inner_smul_left] at H0
  have H' : radius*⟪u,w.fst⟫_ℝ=0 := by linarith
  exact (mul_eq_zero.mp H').resolve_left radius_pos.ne'

theorem tangent_iff (u v : P) (hu : ‖u‖=1) (w : Ambient) :
    actualTangent u v w ↔ factorTangent u w :=
  ⟨tangent_necessary u v w,tangent_realized u v hu w⟩

theorem normal_perpendicular (u : P) (w : Ambient) (hw : factorTangent u w) :
    ⟪normal u,w⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪-u,w.fst⟫_ℝ+⟪(0:P),w.snd⟫_ℝ=0
  change ⟪u,w.fst⟫_ℝ=0 at hw
  simp [inner_neg_left,hw]

def normalField : Ambient→L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ P P).symm.toContinuousLinearMap.comp
    (((-3:ℝ) • WithLp.fstL 2 ℝ P P).prod 0)

theorem normalField_read (p : Ambient) :
    normalField p=WithLp.toLp 2 ((-3:ℝ) • p.fst,(0:P)) := rfl

theorem normalField_at_position (u v : P) : normalField (position u v)=normal u := by
  rw [normalField_read]
  change WithLp.toLp 2 ((-3:ℝ) • (radius • u),(0:P))=_
  rw [smul_smul,show (-3:ℝ)*radius= -1 by norm_num [radius],neg_one_smul]
  rfl

def shape (p w : Ambient) : Ambient := -(fderiv ℝ normalField p w)

theorem shape_read (p w : Ambient) : shape p w=WithLp.toLp 2 ((3:ℝ) • w.fst,(0:P)) := by
  rw [shape,normalField.hasFDerivAt.fderiv,normalField_read]
  change WithLp.toLp 2 (-((-3:ℝ) • w.fst),-(0:P))=_
  rw [←neg_smul,neg_neg,neg_zero]

def first (a : P) : Ambient := WithLp.toLp 2 (a,0)
def axis (b : P) : Ambient := WithLp.toLp 2 (0,b)

theorem principal_first (p : Ambient) (a : P) : shape p (first a)=(3:ℝ) • first a := by
  rw [shape_read]
  change WithLp.toLp 2 ((3:ℝ) • a,(0:P))=WithLp.toLp 2 ((3:ℝ) • a,(3:ℝ) • (0:P))
  simp

theorem principal_axis (p : Ambient) (b : P) : shape p (axis b)=0 := by
  rw [shape_read]
  change WithLp.toLp 2 ((3:ℝ) • (0:P),(0:P))=WithLp.toLp 2 ((0:P),(0:P))
  simp

theorem principal_exhaustive (p w : Ambient) (κ : ℝ) (hw : w≠0) (h : shape p w=κ • w) :
    (κ=3 ∧ w.snd=0) ∨ (κ=0 ∧ w.fst=0) := by
  rw [shape_read] at h
  have h₁ := congrArg WithLp.fst h
  have h₂ := congrArg WithLp.snd h
  change (3:ℝ) • w.fst=κ • w.fst at h₁
  change (0:P)=κ • w.snd at h₂
  have H : ((3:ℝ)-κ) • w.fst=0 := by rw [sub_smul,h₁,sub_self]
  rcases smul_eq_zero.mp H with ha|ha
  · left
    have hk : κ=3 := by linarith
    refine ⟨hk,?_⟩
    rcases smul_eq_zero.mp h₂.symm with hb|hb
    · linarith
    · exact hb
  · right
    have hb : w.snd≠0 := by
      intro hz
      apply hw
      apply WithLp.ofLp_injective
      exact Prod.ext ha hz
    exact ⟨(smul_eq_zero.mp h₂.symm).resolve_right hb,ha⟩

def W : Submodule ℝ Ambient := LinearMap.ker (WithLp.fstL 2 ℝ P P).toLinearMap

def axisEquiv : P ≃ₗ[ℝ] W where
  toFun b := ⟨axis b,rfl⟩
  invFun w := w.val.snd
  left_inv b := rfl
  right_inv w := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (0:P)=w.val.fst
      exact w.property.symm
    · rfl
  map_add' a b := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (0:P)=0+0
      simp
    · rfl
  map_smul' c b := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (0:P)=c • (0:P)
      simp
    · rfl

theorem axis_dimension : finrank ℝ W=2 := by
  rw [←axisEquiv.finrank_eq,finrank_euclideanSpace_fin]

theorem first_dimension (u : P) (hu : ‖u‖=1) :
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ P)=1 := by
  simpa using Module.finrank_eq_card_basis (normalBasis (m:=1) u hu).toBasis

theorem actual_center (u v : P) : center (position u v) (normal u)=axis v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change radius • u+(1/3:ℝ) • (-u)=0
    unfold radius
    module
  · change v+(1/3:ℝ) • (0:P)=v
    simp

theorem axis_center_coordinate (u v : P) : (center (position u v) (normal u)).fst=0 := by
  rw [actual_center]
  rfl

theorem model_normal_perp (u : P) : normal u∈Wᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  rw [WithLp.prod_inner_apply]
  have hz : w.fst=0 := hw
  change ⟪w.fst,-u⟫_ℝ+⟪w.snd,(0:P)⟫_ℝ=0
  rw [hz]
  simp

theorem model_center_radius (u v : P) (hu : ‖u‖=1) :
    ‖Wᗮ.starProjection (position u v)‖=1/3 := by
  have hC : Wᗮ.starProjection (center (position u v) (normal u))=0 := by
    rw [actual_center]
    exact perp_kills_axis W (axis v) (by rfl)
  simpa only [sub_zero] using center_radius W (position u v) (normal u) 0
    (normal_unit u hu) (model_normal_perp u) hC

/-- Math Workspace anchor: h-6066ed7e7c1d43b9
The actual radius-1/3 product of a circle and the fixed Euclidean
two-plane realizes the source's principal values +3 and 0, with
the stated center map and dimensions. -/
theorem model_example (u v : P) (hu : ‖u‖=1) :
    position u v∈cylinder ∧ ‖normal u‖=1 ∧
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ P)=1 ∧ finrank ℝ W=2 ∧
    (∀ a : P,shape (position u v) (first a)=(3:ℝ) • first a) ∧
    (∀ b : P,shape (position u v) (axis b)=0) ∧
    center (position u v) (normal u)=axis v :=
  ⟨position_mem u v hu,normal_unit u hu,first_dimension u hu,axis_dimension,
    principal_first _,principal_axis _,actual_center u v⟩

end
end MathLibrary.DifferentialGeometry.CylinderCenter
