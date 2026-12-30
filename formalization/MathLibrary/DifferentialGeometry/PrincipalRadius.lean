import MathLibrary.DifferentialGeometry.MixedGauss
import MathLibrary.DifferentialGeometry.CliffordShape

namespace MathLibrary.DifferentialGeometry.PrincipalRadius
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean)
open MathLibrary.DifferentialGeometry.LeviCivita (Metric)
open MathLibrary.DifferentialGeometry.CodazziParallel (ShapeMatrix TwoRoots selfAdjoint codazzi)
open MathLibrary.DifferentialGeometry.MixedGauss (spaceGauss BothNonzero principal_product)

theorem other_curvature {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
    (g : Metric U) (A : ShapeMatrix U) (mu : ℝ)
    (hne : (2:ℝ)≠mu) (h : TwoRoots A 2 mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (hG : spaceGauss g A 1) (hN : BothNonzero A 2 mu) : mu= -1/2 := by
  have H := principal_product g A 2 mu 1 hne h hA hc hG hN
  linarith

def r : ℝ := 1/Real.sqrt 5
def s : ℝ := 2/Real.sqrt 5

theorem r_pos : 0<r := div_pos one_pos (Real.sqrt_pos.2 (by norm_num))
theorem s_pos : 0<s := div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

theorem r_sq : r^2=1/5 := by
  rw [r,div_pow,Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
  norm_num

theorem s_sq : s^2=4/5 := by
  rw [s,div_pow,Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
  norm_num

theorem radius_sum : r^2+s^2=1 := by rw [r_sq,s_sq]; norm_num

theorem radius_ratio : s=2*r := by unfold s r; ring

theorem radius_ratios : s/r=2 ∧ r/s=1/2 := by
  constructor
  · rw [radius_ratio,mul_div_cancel_right₀ _ r_pos.ne']
  · rw [radius_ratio]
    field_simp [r_pos.ne']

section FG
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual source vectors at λ=2 and μ=-1/2, expressed in simplified
coefficients. No local product structure is assumed in this calculation. -/
def F (x nu : H) : H := (1/5:ℝ) • x+(-2/5:ℝ) • nu

def G (x nu : H) : H := (4/5:ℝ) • x+(2/5:ℝ) • nu

theorem source_F (x nu : H) :
    F x nu=((-1/2:ℝ)-2)⁻¹ • ((-1/2:ℝ) • x+nu) := by
  unfold F
  module

theorem source_G (x nu : H) :
    G x nu=((-1/2:ℝ)-2)⁻¹ • ((-2:ℝ) • x-nu) := by
  unfold G
  module

theorem split_position (x nu : H) : F x nu+G x nu=x := by
  unfold F G
  module

theorem F_G_inner (x nu : H) (hx : ‖x‖=1) (hn : ‖nu‖=1) (horth : ⟪x,nu⟫_ℝ=0) :
    ⟪F x nu,G x nu⟫_ℝ=0 := by
  have hx' : ⟪x,x⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have hn' : ⟪nu,nu⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have hnx : ⟪nu,x⟫_ℝ=0 := by rwa [real_inner_comm]
  simp only [F,G,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hx',hn',horth,hnx]
  norm_num

theorem F_norm (x nu : H) (hx : ‖x‖=1) (hn : ‖nu‖=1) (horth : ⟪x,nu⟫_ℝ=0) :
    ‖F x nu‖=r := by
  have hx' : ⟪x,x⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have hn' : ⟪nu,nu⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have hnx : ⟪nu,x⟫_ℝ=0 := by rwa [real_inner_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) r_pos.le).mp
  rw [←real_inner_self_eq_norm_sq,r_sq]
  simp only [F,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hx',hn',horth,hnx]
  norm_num

theorem G_norm (x nu : H) (hx : ‖x‖=1) (hn : ‖nu‖=1) (horth : ⟪x,nu⟫_ℝ=0) :
    ‖G x nu‖=s := by
  have hx' : ⟪x,x⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have hn' : ⟪nu,nu⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have hnx : ⟪nu,x⟫_ℝ=0 := by rwa [real_inner_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) s_pos.le).mp
  rw [←real_inner_self_eq_norm_sq,s_sq]
  simp only [G,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hx',hn',horth,hnx]
  norm_num

theorem derivatives_F_G {x nu : ℝ→H} {w z : H} {t : ℝ}
    (hx : HasDerivAt x w t) (hn : HasDerivAt nu z t) :
    HasDerivAt (fun t=>F (x t) (nu t)) (F w z) t ∧
    HasDerivAt (fun t=>G (x t) (nu t)) (G w z) t :=
  ⟨(hx.const_smul (1/5:ℝ)).add (hn.const_smul (-2/5:ℝ)),
   (hx.const_smul (4/5:ℝ)).add (hn.const_smul (2/5:ℝ))⟩

/-- True along-curve derivatives of the source F and G on either
principal direction, using the prescribed shape convention Dν=-S. -/
theorem along_first {x nu : ℝ→H} {w : H} {t : ℝ}
    (hx : HasDerivAt x w t) (hn : HasDerivAt nu ((-2:ℝ) • w) t) :
    HasDerivAt (fun t=>F (x t) (nu t)) w t ∧
    HasDerivAt (fun t=>G (x t) (nu t)) 0 t := by
  have H := derivatives_F_G hx hn
  have H₁ : F w ((-2:ℝ) • w)=w := by unfold F; module
  have H₂ : G w ((-2:ℝ) • w)=0 := by unfold G; module
  rwa [H₁,H₂] at H

theorem along_second {x nu : ℝ→H} {w : H} {t : ℝ}
    (hx : HasDerivAt x w t) (hn : HasDerivAt nu ((1/2:ℝ) • w) t) :
    HasDerivAt (fun t=>F (x t) (nu t)) 0 t ∧
    HasDerivAt (fun t=>G (x t) (nu t)) w t := by
  have H := derivatives_F_G hx hn
  have H₁ : F w ((1/2:ℝ) • w)=0 := by unfold F; module
  have H₂ : G w ((1/2:ℝ) • w)=w := by unfold G; module
  rwa [H₁,H₂] at H

/-- In the fixed orthogonal subspaces provided by the preceding source
classification, F and G lie on the asserted spheres with the radii
computed above. The classification itself is not assumed to have been
reproved here. -/
theorem fixed_factor_radii (x nu : H) (hx : ‖x‖=1) (hn : ‖nu‖=1)
    (horth : ⟪x,nu⟫_ℝ=0) (W₁ W₂ : Submodule ℝ H)
    (hF : F x nu∈W₁) (hG : G x nu∈W₂) :
    (⟨F x nu,hF⟩:W₁)∈Metric.sphere 0 r ∧ (⟨G x nu,hG⟩:W₂)∈Metric.sphere 0 s := by
  constructor
  · rw [Metric.mem_sphere]
    change dist (F x nu) (0:H)=r
    rw [dist_zero_right]
    exact F_norm x nu hx hn horth
  · rw [Metric.mem_sphere]
    change dist (G x nu) (0:H)=s
    rw [dist_zero_right]
    exact G_norm x nu hx hn horth
end FG

open MathLibrary.DifferentialGeometry.FiberMoment (E)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (normalBasis)
open MathLibrary.DifferentialGeometry.CliffordShape
  (spherePath spherePath_zero spherePath_norm spherePath_derivative)

abbrev P := E 2
abbrev V := E 3
abbrev Ambient := WithLp 2 (P×V)

def productSurface : Set Ambient := {p|‖p.fst‖=r ∧ ‖p.snd‖=s}

def position (u : P) (v : V) : Ambient := WithLp.toLp 2 (r • u,s • v)

/-- Reverse the source standard normal so that the first principal
curvature is positive, exactly as required in Ex38.3. -/
def normal (u : P) (v : V) : Ambient := WithLp.toLp 2 ((-s) • u,r • v)

theorem ambient_dimension : finrank ℝ Ambient=7 := by
  rw [(WithLp.linearEquiv 2 ℝ (P×V)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]

theorem position_mem (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    position u v∈productSurface := by
  change ‖r • u‖=r ∧ ‖s • v‖=s
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos r_pos,abs_of_pos s_pos,hu,hv,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem surface_unit {p : Ambient} (hp : p∈productSurface) : ‖p‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg p) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,hp.1,hp.2,radius_sum,one_pow]

theorem normal_unit (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) : ‖normal u v‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(-s) • u‖^2+‖r • v‖^2=_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
    abs_of_pos r_pos,abs_of_pos s_pos,hu,hv,mul_one,mul_one,add_comm,radius_sum,one_pow]

theorem model_orthogonal (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ⟪position u v,normal u v⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪r • u,(-s) • u⟫_ℝ+⟪s • v,r • v⟫_ℝ=0
  simp [real_inner_smul_left,real_inner_smul_right,hu,hv]
  ring

def factorTangent (u : P) (v : V) (w : Ambient) : Prop :=
  ⟪u,w.fst⟫_ℝ=0 ∧ ⟪v,w.snd⟫_ℝ=0

def actualTangent (u : P) (v : V) (w : Ambient) : Prop :=
  ∃ γ : ℝ→Ambient,(∀ t,γ t∈productSurface) ∧ γ 0=position u v ∧ HasDerivAt γ w 0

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
    change ⟪(-s) • u,w.fst⟫_ℝ+⟪r • v,w.snd⟫_ℝ=0
    simp [real_inner_smul_left,hw.1,hw.2]
  · rw [WithLp.prod_inner_apply]
    change ⟪r • u,w.fst⟫_ℝ+⟪s • v,w.snd⟫_ℝ=0
    simp [real_inner_smul_left,hw.1,hw.2]

def normalField : Ambient →L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ P V).symm.toContinuousLinearMap.comp
    (((-s/r) • WithLp.fstL 2 ℝ P V).prod ((r/s) • WithLp.sndL 2 ℝ P V))

theorem normalField_read (p : Ambient) : normalField p=
    WithLp.toLp 2 ((-s/r) • p.fst,(r/s) • p.snd) := rfl

theorem normalField_at_position (u : P) (v : V) : normalField (position u v)=normal u v := by
  rw [normalField_read]
  change WithLp.toLp 2 ((-s/r) • (r • u),(r/s) • (s • v))=_
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ r_pos.ne',div_mul_cancel₀ _ s_pos.ne']
  rfl

def shape (p w : Ambient) : Ambient := -(fderiv ℝ normalField p w)

theorem shape_read (p w : Ambient) :
    shape p w=WithLp.toLp 2 ((s/r) • w.fst,(-r/s) • w.snd) := by
  rw [shape,normalField.hasFDerivAt.fderiv,normalField_read]
  change WithLp.toLp 2 (-((-s/r) • w.fst),-((r/s) • w.snd))=_
  rw [←neg_smul,←neg_smul,neg_div,neg_div,neg_neg]

def first (a : P) : Ambient := WithLp.toLp 2 (a,0)
def second (b : V) : Ambient := WithLp.toLp 2 (0,b)

theorem principal_first (p : Ambient) (a : P) :
    shape p (first a)=(2:ℝ) • first a := by
  rw [shape_read]
  change WithLp.toLp 2 ((s/r) • a,(-r/s) • (0:V))=WithLp.toLp 2 ((2:ℝ) • a,(2:ℝ) • (0:V))
  simp [radius_ratios.1]

theorem principal_second (p : Ambient) (b : V) :
    shape p (second b)=(-1/2:ℝ) • second b := by
  rw [shape_read]
  change WithLp.toLp 2 ((s/r) • (0:P),(-r/s) • b)=WithLp.toLp 2 ((-1/2:ℝ) • (0:P),(-1/2:ℝ) • b)
  have hneg : -r/s=(-1/2:ℝ) := by rw [neg_div,radius_ratios.2]; norm_num
  rw [hneg]
  simp

theorem first_dimension (u : P) (hu : ‖u‖=1) :
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ P)=2 := by
  simpa using Module.finrank_eq_card_basis (normalBasis (m:=2) u hu).toBasis

theorem second_dimension (v : V) (hv : ‖v‖=1) :
    finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ V)=3 := by
  simpa using Module.finrank_eq_card_basis (normalBasis (m:=3) v hv).toBasis

theorem principal_exhaustive (p w : Ambient) (κ : ℝ) (hw : w≠0) (h : shape p w=κ • w) :
    (κ=2 ∧ w.snd=0) ∨ (κ= -1/2 ∧ w.fst=0) := by
  rw [shape_read] at h
  have H₁ := congrArg WithLp.fst h
  have H₂ := congrArg WithLp.snd h
  change (s/r) • w.fst=κ • w.fst at H₁
  change (-r/s) • w.snd=κ • w.snd at H₂
  rw [radius_ratios.1] at H₁
  have hneg : -r/s=(-1/2:ℝ) := by rw [neg_div,radius_ratios.2]; norm_num
  rw [hneg] at H₂
  have A : ((2:ℝ)-κ) • w.fst=0 := by rw [sub_smul,H₁,sub_self]
  have B : ((-1/2:ℝ)-κ) • w.snd=0 := by rw [sub_smul,H₂,sub_self]
  rcases smul_eq_zero.mp A with ha|ha
  · left
    have hk : κ=2 := by linarith
    refine ⟨hk,?_⟩
    rcases smul_eq_zero.mp B with hb|hb
    · norm_num [hk] at hb
    · exact hb
  · right
    have hb : w.snd≠0 := by
      intro H
      apply hw
      apply WithLp.ofLp_injective
      exact Prod.ext ha H
    rcases smul_eq_zero.mp B with hb'|hb'
    · exact ⟨by linarith,ha⟩
    · exact (hb hb').elim

/-- For this actual model the two source vectors are exactly in the
fixed orthogonal summands, with the claimed radii. -/
theorem model_split (u : P) (v : V) :
    F (position u v) (normal u v)=first (r • u) ∧
    G (position u v) (normal u v)=second (s • v) := by
  constructor
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · change (1/5:ℝ) • (r • u)+(-2/5:ℝ) • ((-s) • u)=r • u
      rw [radius_ratio]
      module
    · change (1/5:ℝ) • (s • v)+(-2/5:ℝ) • (r • v)=0
      rw [radius_ratio]
      module
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · change (4/5:ℝ) • (r • u)+(2/5:ℝ) • ((-s) • u)=0
      rw [radius_ratio]
      module
    · change (4/5:ℝ) • (s • v)+(2/5:ℝ) • (r • v)=s • v
      rw [radius_ratio]
      module

/-- Math Workspace anchor: h-206c74a1afde4eaf
The true model in the source classification has S²(1/√5) and S³(2/√5)
as its orthogonal factors in a seven-dimensional ambient Euclidean
space: the computed shape has principal values 2 and -1/2. -/
theorem model_example (u : P) (v : V) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖position u v‖=1 ∧ ‖normal u v‖=1 ∧ ⟪position u v,normal u v⟫_ℝ=0 ∧
      finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ P)=2 ∧
      finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ V)=3 ∧
      (∀ a : P, shape (position u v) (first a)=(2:ℝ) • first a) ∧
      (∀ b : V, shape (position u v) (second b)=(-1/2:ℝ) • second b) ∧
      F (position u v) (normal u v)=first (r • u) ∧
      G (position u v) (normal u v)=second (s • v) :=
  ⟨surface_unit (position_mem u v hu hv),normal_unit u v hu hv,model_orthogonal u v hu hv,
    first_dimension u hu,second_dimension v hv,principal_first _,principal_second _,model_split u v⟩

end
end MathLibrary.DifferentialGeometry.PrincipalRadius
