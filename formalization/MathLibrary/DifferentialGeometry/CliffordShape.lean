import MathLibrary.DifferentialGeometry.DoubleCircleTube
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace MathLibrary.DifferentialGeometry.CliffordShape
open Set MeasureTheory Metric Module
open scoped BigOperators Topology InnerProductSpace RealInnerProductSpace

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment (E)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (normalBasis)
abbrev P := E 1
abbrev V := E 2
abbrev Ambient := WithLp 2 (P×V)

def r : ℝ := 3/5
def s : ℝ := 4/5

theorem r_pos : 0<r := by norm_num [r]
theorem s_pos : 0<s := by norm_num [s]

def productSurface : Set Ambient := {p|‖p.fst‖=r ∧ ‖p.snd‖=s}

def position (u : P) (v : V) : Ambient := WithLp.toLp 2 (r • u,s • v)

def normal (u : P) (v : V) : Ambient := WithLp.toLp 2 (s • u,-r • v)

theorem position_mem (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    position u v∈productSurface := by
  change ‖r • u‖=r ∧ ‖s • v‖=s
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos r_pos,abs_of_pos s_pos,hu,hv,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem point_in_unit_sphere {p : Ambient} (hp : p∈productSurface) : ‖p‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg p) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,hp.1,hp.2]
  norm_num [r,s]

theorem normal_unit (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) : ‖normal u v‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖s • u‖^2+‖-r • v‖^2=_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
    abs_of_pos r_pos,abs_of_pos s_pos,hu,hv]
  norm_num [r,s]

theorem position_normal_orthogonal (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ⟪position u v,normal u v⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪r • u,s • u⟫_ℝ+⟪s • v,-r • v⟫_ℝ=0
  norm_num [real_inner_smul_left,real_inner_smul_right,hu,hv,r,s]

section Paths
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Actual curves on a radius-ρ sphere realizing every vector orthogonal
to its unit radial direction, including the zero vector. -/
def spherePath (ρ : ℝ) (u a : H) (t : ℝ) : H := by
  classical
  exact if a=0 then ρ • u else
    ρ • (Real.cos (t*(‖a‖/ρ)) • u+
      Real.sin (t*(‖a‖/ρ)) • (‖a‖⁻¹ • a))

theorem spherePath_zero (ρ : ℝ) (u a : H) : spherePath ρ u a 0=ρ • u := by
  by_cases ha : a=0 <;> simp [spherePath,ha]

theorem spherePath_norm {ρ : ℝ} (hρ : 0<ρ) (u a : H) (hu : ‖u‖=1)
    (ha : ⟪u,a⟫_ℝ=0) (t : ℝ) : ‖spherePath ρ u a t‖=ρ := by
  by_cases ha0 : a=0
  · simp [spherePath,ha0,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hu]
  · let d := ‖a‖⁻¹ • a
    let θ := t*(‖a‖/ρ)
    have hn : 0<‖a‖ := norm_pos_iff.mpr ha0
    have hd : ‖d‖=1 := by
      rw [show d=‖a‖⁻¹ • a from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have hud : ⟪u,d⟫_ℝ=0 := by simp [d,real_inner_smul_right,ha]
    have hdu : ⟪d,u⟫_ℝ=0 := by rwa [real_inner_comm]
    have Hsq : ‖Real.cos θ • u+Real.sin θ • d‖^2=1^2 := by
      rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right]
      simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
        one_pow,hud,hdu,mul_zero,add_zero,zero_add]
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hu,hd,mul_one,mul_one,sq_abs,sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have Hn := (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp Hsq
    rw [spherePath,if_neg ha0]
    change ‖ρ • (Real.cos θ • u+Real.sin θ • d)‖=ρ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,Hn,mul_one]

theorem spherePath_derivative {ρ : ℝ} (hρ : 0<ρ) (u a : H) :
    HasDerivAt (spherePath ρ u a) a 0 := by
  by_cases ha0 : a=0
  · subst a
    have HF : spherePath ρ u 0=(fun _ : ℝ=>ρ • u) := by
      funext t
      simp [spherePath]
    rw [HF]
    exact hasDerivAt_const (0:ℝ) (ρ • u)
  · let d := ‖a‖⁻¹ • a
    have hn : 0<‖a‖ := norm_pos_iff.mpr ha0
    have Hθ := (hasDerivAt_id (0:ℝ)).mul_const (‖a‖/ρ)
    have Hcos := (Real.hasDerivAt_cos (0*(‖a‖/ρ))).comp (0:ℝ) Hθ
    have Hsin := (Real.hasDerivAt_sin (0*(‖a‖/ρ))).comp (0:ℝ) Hθ
    have HD := ((Hcos.smul_const u).add (Hsin.smul_const d)).const_smul ρ
    have HE : ρ • ((-Real.sin (0*(‖a‖/ρ))*(1*(‖a‖/ρ))) • u+
      (Real.cos (0*(‖a‖/ρ))*(1*(‖a‖/ρ))) • d)=a := by
      simp only [zero_mul,Real.sin_zero,neg_zero,Real.cos_zero,one_mul,zero_smul,zero_add]
      rw [show d=‖a‖⁻¹ • a from rfl,smul_smul,smul_smul]
      have Hc : ρ*(‖a‖/ρ)*‖a‖⁻¹=1 := by field_simp [hρ.ne',hn.ne']
      rw [Hc,one_smul]
    rw [HE] at HD
    have HF : spherePath ρ u a=(fun t=>ρ • (Real.cos (t*(‖a‖/ρ)) • u+
      Real.sin (t*(‖a‖/ρ)) • d)) := by
      funext t
      simp only [spherePath,if_neg ha0,d]
    rw [HF]
    exact HD
end Paths

def factorTangent (u : P) (v : V) (w : Ambient) : Prop :=
  ⟪u,w.fst⟫_ℝ=0 ∧ ⟪v,w.snd⟫_ℝ=0

def actualTangent (u : P) (v : V) (w : Ambient) : Prop :=
  ∃ γ : ℝ→Ambient, (∀ t,γ t∈productSurface) ∧ γ 0=position u v ∧ HasDerivAt γ w 0

theorem tangent_realized (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (w : Ambient) (hw : factorTangent u v w) : actualTangent u v w := by
  let γ : ℝ→Ambient := fun t=>WithLp.toLp 2 (spherePath r u w.fst t,spherePath s v w.snd t)
  refine ⟨γ,?_,?_,?_⟩
  · intro t
    exact ⟨spherePath_norm r_pos u w.fst hu hw.1 t,spherePath_norm s_pos v w.snd hv hw.2 t⟩
  · change WithLp.toLp 2 (spherePath r u w.fst 0,spherePath s v w.snd 0)=position u v
    rw [spherePath_zero,spherePath_zero]
    rfl
  · have H := (spherePath_derivative r_pos u w.fst).prodMk (spherePath_derivative s_pos v w.snd)
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ P V).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 H

theorem tangent_necessary (u : P) (v : V) (w : Ambient) (hw : actualTangent u v w) :
    factorTangent u v w := by
  obtain ⟨γ,hγ,h0,hD⟩ := hw
  have h₁ : HasDerivAt (fun t=>(γ t).fst) w.fst 0 :=
    (WithLp.fstL 2 ℝ P V).hasFDerivAt.comp_hasDerivAt 0 hD
  have h₂ : HasDerivAt (fun t=>(γ t).snd) w.snd 0 :=
    (WithLp.sndL 2 ℝ P V).hasFDerivAt.comp_hasDerivAt 0 hD
  have HA : (fun t=>‖(γ t).fst‖^2)=(fun _ : ℝ=>r^2) := funext (fun t=>by rw [(hγ t).1])
  have HB : (fun t=>‖(γ t).snd‖^2)=(fun _ : ℝ=>s^2) := funext (fun t=>by rw [(hγ t).2])
  have h₁' := h₁.norm_sq
  have h₂' := h₂.norm_sq
  rw [HA] at h₁'
  rw [HB] at h₂'
  have hA := h₁'.unique (hasDerivAt_const (0:ℝ) (r^2))
  have hB := h₂'.unique (hasDerivAt_const (0:ℝ) (s^2))
  rw [h0] at hA hB
  change 2*⟪r • u,w.fst⟫_ℝ=0 at hA
  change 2*⟪s • v,w.snd⟫_ℝ=0 at hB
  rw [real_inner_smul_left] at hA hB
  have hA' : r*⟪u,w.fst⟫_ℝ=0 := by linarith
  have hB' : s*⟪v,w.snd⟫_ℝ=0 := by linarith
  exact ⟨(mul_eq_zero.mp hA').resolve_left r_pos.ne',(mul_eq_zero.mp hB').resolve_left s_pos.ne'⟩

theorem tangent_iff (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) (w : Ambient) :
    actualTangent u v w ↔ factorTangent u v w :=
  ⟨tangent_necessary u v w,tangent_realized u v hu hv w⟩

theorem normal_perpendicular (u : P) (v : V) (w : Ambient) (hw : factorTangent u v w) :
    ⟪normal u v,w⟫_ℝ=0 ∧ ⟪position u v,w⟫_ℝ=0 := by
  constructor
  · rw [WithLp.prod_inner_apply]
    change ⟪s • u,w.fst⟫_ℝ+⟪-r • v,w.snd⟫_ℝ=0
    simp [real_inner_smul_left,hw.1,hw.2]
  · rw [WithLp.prod_inner_apply]
    change ⟪r • u,w.fst⟫_ℝ+⟪s • v,w.snd⟫_ℝ=0
    simp [real_inner_smul_left,hw.1,hw.2]

/-- The specified genuine outward normal is the restriction of this
continuous linear ambient formula. Its differential is the whole map. -/
def normalField : Ambient →L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ P V).symm.toContinuousLinearMap.comp
    (((s/r) • WithLp.fstL 2 ℝ P V).prod ((-r/s) • WithLp.sndL 2 ℝ P V))

theorem normalField_read (p : Ambient) : normalField p=
    WithLp.toLp 2 ((s/r) • p.fst,(-r/s) • p.snd) := rfl

theorem normalField_at_position (u : P) (v : V) : normalField (position u v)=normal u v := by
  rw [normalField_read]
  change WithLp.toLp 2 ((s/r) • (r • u),(-r/s) • (s • v))=_
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ r_pos.ne',div_mul_cancel₀ _ s_pos.ne']
  rfl

def shape (p w : Ambient) : Ambient := -(fderiv ℝ normalField p w)

theorem shape_read (p w : Ambient) :
    shape p w=WithLp.toLp 2 ((-s/r) • w.fst,(r/s) • w.snd) := by
  rw [shape,normalField.hasFDerivAt.fderiv,normalField_read]
  change WithLp.toLp 2 (-((s/r) • w.fst),-((-r/s) • w.snd))=_
  rw [←neg_smul,←neg_smul,neg_div,neg_div,neg_neg]

def first (a : P) : Ambient := WithLp.toLp 2 (a,0)
def second (b : V) : Ambient := WithLp.toLp 2 (0,b)

theorem principal_first (p : Ambient) (a : P) :
    shape p (first a)=(-4/3:ℝ) • first a := by
  rw [shape_read]
  change WithLp.toLp 2 ((-s/r) • a,(r/s) • (0:V))=WithLp.toLp 2 ((-4/3:ℝ) • a,(-4/3:ℝ) • (0:V))
  norm_num [r,s]

theorem principal_second (p : Ambient) (b : V) :
    shape p (second b)=(3/4:ℝ) • second b := by
  rw [shape_read]
  change WithLp.toLp 2 ((-s/r) • (0:P),(r/s) • b)=WithLp.toLp 2 ((3/4:ℝ) • (0:P),(3/4:ℝ) • b)
  norm_num [r,s]

theorem first_dimension (u : P) (hu : ‖u‖=1) :
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ P)=1 := by
  simpa using Module.finrank_eq_card_basis (normalBasis (m:=1) u hu).toBasis

theorem second_dimension (v : V) (hv : ‖v‖=1) :
    finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ V)=2 := by
  simpa using Module.finrank_eq_card_basis (normalBasis (m:=2) v hv).toBasis

theorem shape_preserves (u : P) (v : V) (p w : Ambient) (hw : factorTangent u v w) :
    factorTangent u v (shape p w) := by
  rw [shape_read]
  change ⟪u,(-s/r) • w.fst⟫_ℝ=0 ∧ ⟪v,(r/s) • w.snd⟫_ℝ=0
  simp [real_inner_smul_right,hw.1,hw.2]

/-- Every nonzero eigenvector is confined to exactly its originating
factor. This also checks the actual multiplicities above. -/
theorem principal_exhaustive (p w : Ambient) (κ : ℝ) (hw : w≠0)
    (h : shape p w=κ • w) :
    (κ= -4/3 ∧ w.snd=0) ∨ (κ=3/4 ∧ w.fst=0) := by
  rw [shape_read] at h
  have H₁ := congrArg WithLp.fst h
  have H₂ := congrArg WithLp.snd h
  change (-s/r) • w.fst=κ • w.fst at H₁
  change (r/s) • w.snd=κ • w.snd at H₂
  have A : ((-s/r)-κ) • w.fst=0 := by rw [sub_smul,H₁,sub_self]
  have B : ((r/s)-κ) • w.snd=0 := by rw [sub_smul,H₂,sub_self]
  rcases smul_eq_zero.mp A with ha|ha
  · left
    have hκ : κ= -4/3 := by norm_num [r,s] at ha; linarith
    refine ⟨hκ,?_⟩
    rcases smul_eq_zero.mp B with hb|hb
    · norm_num [r,s,hκ] at hb
    · exact hb
  · right
    have hb : w.snd≠0 := by
      intro H
      apply hw
      apply WithLp.ofLp_injective
      apply Prod.ext
      · exact ha
      · exact H
    rcases smul_eq_zero.mp B with hb'|hb'
    · exact ⟨by norm_num [r,s] at hb'; linarith,ha⟩
    · exact (hb hb').elim

theorem first_inner (a a' : P) : ⟪first a,first a'⟫_ℝ=⟪a,a'⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp [first]

theorem second_inner (b b' : V) : ⟪second b,second b'⟫_ℝ=⟪b,b'⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp [second]

theorem mixed_inner (a : P) (b : V) : ⟪first a,second b⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  simp [first,second]

/-- The source's Gauss identity on any actual orthonormal tangent pair
in a unit-sphere hypersurface. S is the derivative-defined shape above. -/
def gaussSection (p x y : Ambient) : ℝ :=
  1+⟪shape p x,x⟫_ℝ*⟪shape p y,y⟫_ℝ-⟪shape p x,y⟫_ℝ*⟪shape p y,x⟫_ℝ

/-- Actual arbitrary unit vectors in the mixed principal plane. -/
theorem mixed_section (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (a : P) (b : V) (ha : ⟪u,a⟫_ℝ=0) (hb : ⟪v,b⟫_ℝ=0)
    (ha1 : ‖a‖=1) (hb1 : ‖b‖=1) :
    actualTangent u v (first a) ∧ actualTangent u v (second b) ∧
    gaussSection (position u v) (first a) (second b)=0 := by
  have H₁ : factorTangent u v (first a) := by change ⟪u,a⟫_ℝ=0 ∧ ⟪v,0⟫_ℝ=0; simp [ha]
  have H₂ : factorTangent u v (second b) := by change ⟪u,0⟫_ℝ=0 ∧ ⟪v,b⟫_ℝ=0; simp [hb]
  refine ⟨tangent_realized u v hu hv _ H₁,tangent_realized u v hu hv _ H₂,?_⟩
  have hba : ⟪second b,first a⟫_ℝ=0 := by rw [real_inner_comm,mixed_inner]
  have haa : ⟪first a,first a⟫_ℝ=1 := by rw [first_inner,real_inner_self_eq_norm_sq,ha1,one_pow]
  have hbb : ⟪second b,second b⟫_ℝ=1 := by rw [second_inner,real_inner_self_eq_norm_sq,hb1,one_pow]
  simp only [gaussSection,principal_first,principal_second,real_inner_smul_left,mixed_inner,hba,haa,hbb]
  norm_num

/-- Every orthonormal tangent two-plane in the second sphere factor. -/
theorem second_section (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (a b : V) (ha : ⟪v,a⟫_ℝ=0) (hb : ⟪v,b⟫_ℝ=0)
    (ha1 : ‖a‖=1) (hb1 : ‖b‖=1) (hab : ⟪a,b⟫_ℝ=0) :
    actualTangent u v (second a) ∧ actualTangent u v (second b) ∧
    gaussSection (position u v) (second a) (second b)=25/16 ∧
    gaussSection (position u v) (second a) (second b)=1/s^2 := by
  have H₁ : factorTangent u v (second a) := by change ⟪u,0⟫_ℝ=0 ∧ ⟪v,a⟫_ℝ=0; simp [ha]
  have H₂ : factorTangent u v (second b) := by change ⟪u,0⟫_ℝ=0 ∧ ⟪v,b⟫_ℝ=0; simp [hb]
  have hba : ⟪b,a⟫_ℝ=0 := by rwa [real_inner_comm]
  have haa : ⟪second a,second a⟫_ℝ=1 := by rw [second_inner,real_inner_self_eq_norm_sq,ha1,one_pow]
  have hbb : ⟪second b,second b⟫_ℝ=1 := by rw [second_inner,real_inner_self_eq_norm_sq,hb1,one_pow]
  refine ⟨tangent_realized u v hu hv _ H₁,tangent_realized u v hu hv _ H₂,?_,?_⟩
  · simp only [gaussSection,principal_second,real_inner_smul_left,second_inner,
      haa,hbb,hab,hba]
    norm_num
  · simp only [gaussSection,principal_second,real_inner_smul_left,second_inner,
      haa,hbb,hab,hba]
    norm_num [s]

/-- Math Workspace anchor: h-3063a54b87134d4d
The actual specified hypersurface in the unit sphere has principal
curvatures -4/3 and 3/4 with dimensions 1 and 2, respectively. -/
theorem original_example (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖position u v‖=1 ∧ ‖normal u v‖=1 ∧ ⟪position u v,normal u v⟫_ℝ=0 ∧
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ P)=1 ∧
    finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ V)=2 ∧
    (∀ a : P, shape (position u v) (first a)=(-4/3:ℝ) • first a) ∧
    (∀ b : V, shape (position u v) (second b)=(3/4:ℝ) • second b) :=
  ⟨point_in_unit_sphere (position_mem u v hu hv),normal_unit u v hu hv,
    position_normal_orthogonal u v hu hv,first_dimension u hu,second_dimension v hv,
    principal_first _,principal_second _⟩

end
end MathLibrary.DifferentialGeometry.CliffordShape
