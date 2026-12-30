import MathLibrary.DifferentialGeometry.HopfNative
import MathLibrary.DifferentialGeometry.CoshEinstein

namespace MathLibrary.DifferentialGeometry.DoubleSphereCone
open Set Metric Manifold Module
open scoped Real InnerProductSpace ContDiff Manifold
open MathLibrary.DifferentialGeometry.HopfNative (S2 T2 inc2 inc2_injective)
open MathLibrary.DifferentialGeometry.HopfDistance (R3)
open MathLibrary.DifferentialGeometry.ExponentialWarp (CurvatureTensor)

noncomputable section
local instance sphereDim : Fact (finrank ℝ R3=2+1) := ⟨finrank_euclideanSpace_fin⟩
local instance tangentFinite (p : S2) : FiniteDimensional ℝ (T2 p) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))

def radius : ℝ := 1/Real.sqrt 3
theorem radius_pos : 0<radius := one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num))
theorem radius_sq : radius^2=1/3 := by
  rw [radius,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),one_pow]

theorem radius_curvature : (radius^2)⁻¹=3 := by rw [radius_sq]; norm_num

/-- Actual radial scale of the native sphere inclusion. -/
def physical (p : S2) : R3 := radius • (p:R3)
theorem physical_mem (p : S2) : physical p∈sphere (0:R3) radius := by
  rw [mem_sphere,dist_zero_right,physical,norm_smul,Real.norm_eq_abs,abs_of_pos radius_pos]
  have H : ‖(p:R3)‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  rw [H,mul_one]

theorem physical_range : Set.range physical=sphere (0:R3) radius := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact physical_mem p
  · intro hz
    have hn : ‖z‖=radius := by simpa only [mem_sphere,dist_zero_right] using hz
    let p : S2 := ⟨radius⁻¹ • z,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr radius_pos),hn,
        inv_mul_cancel₀ radius_pos.ne']⟩
    refine ⟨p,?_⟩
    change radius • (radius⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ radius_pos.ne',one_smul]

theorem physical_tangent (p : S2) (u : T2 p) :
    mfderiv (𝓡 2) (𝓘(ℝ,R3)) physical p u=radius • inc2 p u := by
  have Hd : MDifferentiableAt (𝓡 2) (𝓘(ℝ,R3)) (Subtype.val : S2→R3) p :=
    (contMDiff_coe_sphere (m:=∞) (n:=2) (E:=R3)).mdifferentiableAt (by simp)
  change mfderiv (𝓡 2) (𝓘(ℝ,R3)) (radius • (Subtype.val : S2→R3)) p u=_
  rw [const_smul_mfderiv Hd]
  rfl

/-- Actual metric induced by the radius-1/sqrt(3) sphere embedding. -/
def b (p : S2) : LinearMap.BilinForm ℝ (T2 p) :=
  LinearMap.mk₂ ℝ (fun u v=>inner ℝ (radius • inc2 p u) (radius • inc2 p v))
    (by intro u v w; simp [map_add,smul_add,inner_add_left])
    (by intro c u v; simp [map_smul,smul_comm radius c,real_inner_smul_left])
    (by intro u v w; simp [map_add,smul_add,inner_add_right])
    (by intro c u v; simp [map_smul,smul_comm radius c,real_inner_smul_right])

theorem b_actual (p : S2) (u v : T2 p) :
    b p u v=@inner ℝ R3 _ (mfderiv (𝓡 2) (𝓘(ℝ,R3)) physical p u : R3)
      (mfderiv (𝓡 2) (𝓘(ℝ,R3)) physical p v : R3) := by
  rw [physical_tangent,physical_tangent]
  rfl

theorem b_symm (p : S2) (u v : T2 p) : b p u v=b p v u := by
  change inner ℝ (radius • inc2 p u) (radius • inc2 p v)=inner ℝ (radius • inc2 p v) (radius • inc2 p u)
  exact real_inner_comm _ _
theorem b_pos (p : S2) (u : T2 p) (hu : u≠0) : 0<b p u u := by
  change 0 < inner ℝ (radius • inc2 p u) (radius • inc2 p u)
  apply real_inner_self_pos.mpr
  intro H
  exact hu (inc2_injective p (by
    simpa using (smul_eq_zero.mp H).resolve_left radius_pos.ne'))

theorem tangent_dimension (p : S2) : finrank ℝ (T2 p)=2 := finrank_euclideanSpace_fin

@[implicit_reducible] def sphereCore (p : S2) : InnerProductSpace.Core ℝ (T2 p) where
  inner := fun u v=>b p u v
  conj_inner_symm u v := by simpa using b_symm p v u
  re_inner_nonneg u := by
    change 0≤b p u u
    by_cases H : u=0
    · simp [H]
    · exact (b_pos p u H).le
  add_left u v w := by simp [map_add,LinearMap.add_apply]
  smul_left u v c := by simp [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite u H := by
    by_contra hn
    exact (b_pos p u hn).ne' H

/-- There are genuine orthonormal bases in the actual two-dimensional
tangent spaces, not an assumed collection of unattached coordinates. -/
theorem exists_sphere_frame (p : S2) :
    ∃ e : Basis (Fin 2) ℝ (T2 p),∀ i j,b p (e i) (e j)=if i=j then 1 else 0 := by
  letI : InnerProductSpace.Core ℝ (T2 p) := sphereCore p
  letI : NormedAddCommGroup (T2 p) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ (T2 p) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (T2 p))
  let e := (stdOrthonormalBasis ℝ (T2 p)).reindex (finCongr (tangent_dimension p))
  exact ⟨e.toBasis,fun i j=>(orthonormal_iff_ite.mp e.orthonormal) i j⟩

variable {p q : S2}
local notation "F" => T2 p × T2 q
local notation "V" => ℝ × (T2 p × T2 q)

def h (p q : S2) : LinearMap.BilinForm ℝ (T2 p×T2 q) :=
  LinearMap.mk₂ ℝ (fun X Y=>b p X.1 Y.1+b q X.2 Y.2)
    (by intro X Y Z; simp [map_add,LinearMap.add_apply]; ring)
    (by intro c X Y; simp [map_smul,LinearMap.smul_apply,smul_eq_mul]; ring)
    (by intro X Y Z; simp [map_add]; ring)
    (by intro c X Y; simp [map_smul,smul_eq_mul]; ring)

theorem h_read (X Y : F) : h p q X Y=b p X.1 Y.1+b q X.2 Y.2 := rfl

def g (p q : S2) (r : ℝ) : LinearMap.BilinForm ℝ (ℝ×(T2 p×T2 q)) :=
  LinearMap.mk₂ ℝ (fun X Y=>X.1*Y.1+r^2*h p q X.2 Y.2)
    (by intro X Y Z; simp [map_add,LinearMap.add_apply]; ring)
    (by intro c X Y; simp [map_smul,LinearMap.smul_apply,smul_eq_mul]; ring)
    (by intro X Y Z; simp [map_add]; ring)
    (by intro c X Y; simp [map_smul,smul_eq_mul]; ring)

theorem g_read (r : ℝ) (A B : V) : g p q r A B=A.1*B.1+r^2*h p q A.2 B.2 := rfl

theorem g_positive (r : ℝ) (hr : 0<r) (A : V) (hA : A≠0) :
    0<g p q r A A := by
  rw [g_read,h_read]
  have h₁ : 0≤b p A.2.1 A.2.1 := by
    by_cases H : A.2.1=0
    · simp [H]
    · exact (b_pos p _ H).le
  have h₂ : 0≤b q A.2.2 A.2.2 := by
    by_cases H : A.2.2=0
    · simp [H]
    · exact (b_pos q _ H).le
  by_cases ht : A.1=0
  · rw [ht,zero_mul,zero_add]
    apply mul_pos (sq_pos_of_pos hr)
    by_cases hleft : A.2.1=0
    · have hright : A.2.2≠0 := fun hz=>hA (Prod.ext ht (Prod.ext hleft hz))
      exact add_pos_of_nonneg_of_pos h₁ (b_pos q _ hright)
    · exact add_pos_of_pos_of_nonneg (b_pos p _ hleft) h₂
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ht) (mul_nonneg (sq_nonneg _) (add_nonneg h₁ h₂))

def T (p q : S2) : ℝ×(T2 p×T2 q) := (1,0)
def L (X : F) : V := (0,X)
def left (q : S2) (x : T2 p) : ℝ×(T2 p×T2 q) := L (x,0)
def right (p : S2) (x : T2 q) : ℝ×(T2 p×T2 q) := L (0,x)

theorem decompose (A : V) : A.1 • T p q+L A.2=A := by
  apply Prod.ext <;> simp [T,L]

theorem g_TT (r : ℝ) : g p q r (T p q) (T p q)=1 := by simp [g_read,T]
theorem g_TL (r : ℝ) (X : F) : g p q r (T p q) (L X)=0 := by simp [g_read,T,L]
theorem g_LT (r : ℝ) (X : F) : g p q r (L X) (T p q)=0 := by simp [g_read,T,L]
theorem g_left (r : ℝ) (x y : T2 p) : g p q r (left q x) (left q y)=r^2*b p x y := by simp [g_read,h_read,left,L]
theorem g_right (r : ℝ) (x y : T2 q) : g p q r (right p x) (right p y)=r^2*b q x y := by simp [g_read,h_read,right,L]
theorem g_cross (r : ℝ) (x : T2 p) (y : T2 q) :
    g p q r (left q x) (right p y)=0 ∧ g p q r (right p y) (left q x)=0 := by
  simp [g_read,h_read,left,right,L]

/-- The actual source round factors have K=1/R²=3; their product
curvature is the direct sum. This is the preceding source input,
not an assumption of cone Ricci-flatness or its sectional values. -/
def round (p : S2) (X Y Z : T2 p) : T2 p := (3:ℝ) • (b p Y Z • X-b p X Z • Y)
def productR (X Y Z : F) : F := (round p X.1 Y.1 Z.1,round q X.2 Y.2 Z.2)

theorem identity_derivatives (r : ℝ) :
    deriv (fun t : ℝ=>t) r=1 ∧ deriv (deriv (fun t : ℝ=>t)) r=0 := by
  have H : deriv (fun t : ℝ=>t)=fun _=>1 := funext (fun t=>(hasDerivAt_id t).deriv)
  rw [H]
  simp

/-- Exactly the earlier warped tensor identities at f=r, f'=1,
f''=0, with the source's actual round product slice. -/
structure SourceCone (p q : S2) (R : CurvatureTensor (ℝ×(T2 p×T2 q))) : Prop where
  same : ∀ A C,R A A C=0
  skew : ∀ A B C,R A B C= -R B A C
  tXt : ∀ X : T2 p×T2 q,R (T p q) (L X) (T p q)=0
  tXY : ∀ X Y : T2 p×T2 q,R (T p q) (L X) (L Y)=0
  xyT : ∀ X Y : T2 p×T2 q,R (L X) (L Y) (T p q)=0
  xyz : ∀ X Y Z : T2 p×T2 q,R (L X) (L Y) (L Z)=
    L (productR X Y Z)-(h p q Y Z • L X-h p q X Z • L Y)

theorem cone_tensor (R : CurvatureTensor V) (H : SourceCone p q R) (A B C : V) :
    R A B C=L (productR A.2 B.2 C.2)-
      (h p q B.2 C.2 • L A.2-h p q A.2 C.2 • L B.2) := by
  let A' := A.1 • T p q+L A.2
  let B' := B.1 • T p q+L B.2
  let C' := C.1 • T p q+L C.2
  have hXT := H.skew (L A.2) (T p q) (T p q)
  have hXTY := H.skew (L A.2) (T p q) (L C.2)
  calc
    R A B C=R A' B' C' := by rw [show A'=A from decompose A,show B'=B from decompose B,show C'=C from decompose C]
    _=_ := by
      dsimp only [A',B',C']
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        H.same,hXT,hXTY,H.tXt,H.tXY,H.xyT,H.xyz,neg_zero,smul_zero,add_zero,zero_add]

def constantEndo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (Y Z : E) : E→ₗ[ℝ]E :=
  B Y Z • LinearMap.id-(B.flip Z).smulRight Y

theorem constantEndo_trace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (B : LinearMap.BilinForm ℝ E) (Y Z : E) :
    LinearMap.trace ℝ E (constantEndo B Y Z)=((finrank ℝ E:ℝ)-1)*B Y Z := by
  rw [constantEndo,map_sub,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight]
  change B Y Z*(finrank ℝ E:ℝ)-B Y Z=_
  ring

def endo (R : CurvatureTensor V) (Y Z : V) : V→ₗ[ℝ]V where
  toFun A := R A Y Z
  map_add' A B := by simp [map_add,LinearMap.add_apply]
  map_smul' c A := by simp [map_smul,LinearMap.smul_apply]

def ricci (R : CurvatureTensor V) (Y Z : V) : ℝ := LinearMap.trace ℝ V (endo R Y Z)

theorem cone_endo (R : CurvatureTensor V) (H : SourceCone p q R) (Y Z : V) :
    endo R Y Z=LinearMap.prodMap (0:ℝ→ₗ[ℝ]ℝ)
      (LinearMap.prodMap ((3:ℝ) • constantEndo (b p) Y.2.1 Z.2.1)
        ((3:ℝ) • constantEndo (b q) Y.2.2 Z.2.2)-
        constantEndo (h p q) Y.2 Z.2) := by
  apply LinearMap.ext
  intro A
  change R A Y Z=_
  rw [cone_tensor R H]
  simp only [LinearMap.prodMap_apply,LinearMap.zero_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,constantEndo,LinearMap.id_apply,LinearMap.smulRight_apply]
  apply Prod.ext <;> simp [L,productR,round]

/-- Math Workspace anchor: h-b7169b0e34030dd8
The real first-slot endomorphism trace is zero for *all* arguments;
this proves mixed Ricci components too, not only zero diagonal sums. -/
theorem cone_ricci_zero (R : CurvatureTensor V) (H : SourceCone p q R) (Y Z : V) :
    ricci R Y Z=0 := by
  rw [ricci,cone_endo R H,LinearMap.trace_prodMap',map_zero,zero_add,map_sub,
    LinearMap.trace_prodMap',map_smul,map_smul,constantEndo_trace,constantEndo_trace,constantEndo_trace]
  have Hf : finrank ℝ F=4 := by rw [Module.finrank_prod,tangent_dimension,tangent_dimension]
  rw [tangent_dimension,tangent_dimension,Hf,h_read]
  norm_num
  ring

def sectional (r : ℝ) (R : CurvatureTensor V) (A B : V) : ℝ :=
  g p q r (R A B B) A/(g p q r A A*g p q r B B-(g p q r A B)^2)

theorem sectional_scale (r : ℝ) (R : CurvatureTensor V) (A B : V)
    {c d : ℝ} (hc : c≠0) (hd : d≠0) :
    sectional r R (c • A) (d • B)=sectional r R A B := by
  unfold sectional
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have Hn : c*(d*(d*(c*g p q r (R A B B) A)))=
    (c^2*d^2)*g p q r (R A B B) A := by ring
  have Hd : (c*(c*g p q r A A))*(d*(d*g p q r B B))-(d*(c*g p q r A B))^2=
    (c^2*d^2)*(g p q r A A*g p q r B B-(g p q r A B)^2) := by ring
  rw [Hn,Hd,mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]

theorem radial_section (r : ℝ) (R : CurvatureTensor V) (H : SourceCone p q R) (X : F) :
    sectional r R (T p q) (L X)=0 := by rw [sectional,H.tXY]; simp

theorem same_left_tensor (R : CurvatureTensor V) (H : SourceCone p q R)
    (x y : T2 p) (hy : b p y y=1) (hxy : b p x y=0) :
    R (left q x) (left q y) (left q y)=(2:ℝ) • left q x := by
  rw [cone_tensor R H]
  simp [left,L,productR,round,h_read,hy,hxy]
  all_goals module

theorem same_right_tensor (R : CurvatureTensor V) (H : SourceCone p q R)
    (x y : T2 q) (hy : b q y y=1) (hxy : b q x y=0) :
    R (right p x) (right p y) (right p y)=(2:ℝ) • right p x := by
  rw [cone_tensor R H]
  simp [right,L,productR,round,h_read,hy,hxy]
  all_goals module

theorem mixed_left_tensor (R : CurvatureTensor V) (H : SourceCone p q R)
    (x : T2 p) (y : T2 q) (hy : b q y y=1) :
    R (left q x) (right p y) (right p y)=(-1:ℝ) • left q x := by
  rw [cone_tensor R H]
  simp [left,right,L,productR,round,h_read,hy]

theorem mixed_right_tensor (R : CurvatureTensor V) (H : SourceCone p q R)
    (x : T2 q) (y : T2 p) (hy : b p y y=1) :
    R (right p x) (left q y) (left q y)=(-1:ℝ) • right p x := by
  rw [cone_tensor R H]
  simp [left,right,L,productR,round,h_read,hy]

theorem sectional_from_eigen (r : ℝ) (hr : 0<r) (R : CurvatureTensor V)
    (A B : V) (k : ℝ) (hA : g p q r A A=r^2) (hB : g p q r B B=r^2)
    (hAB : g p q r A B=0) (H : R A B B=k • A) :
    sectional r R A B=k/r^2 := by
  rw [sectional,H,map_smul,LinearMap.smul_apply,smul_eq_mul,hA,hB,hAB]
  field_simp [hr.ne']
  ring

theorem left_unit_scaled (r : ℝ) (hr : 0<r) (x : T2 p) (hx : b p x x=1) :
    g p q r (r⁻¹ • left q x) (r⁻¹ • left q x)=1 := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,g_left,hx]
  field_simp [hr.ne']

theorem right_unit_scaled (r : ℝ) (hr : 0<r) (x : T2 q) (hx : b q x x=1) :
    g p q r (r⁻¹ • right p x) (r⁻¹ • right p x)=1 := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,g_right,hx]
  field_simp [hr.ne']

/-- Math Workspace anchor: h-b7169b0e34030dd8
For any actual unit factor vectors x,y and z,w drawn from the two actual
orthonormal bases, the normalized cone directions have the stated four
sectional values relative to the first factor direction. -/
theorem first_factor_sum (r : ℝ) (hr : 0<r) (R : CurvatureTensor V) (H : SourceCone p q R)
    (x y : T2 p) (z w : T2 q)
    (hx : b p x x=1) (hy : b p y y=1) (hxy : b p x y=0)
    (hz : b q z z=1) (hw : b q w w=1) :
    sectional r R (T p q) (r⁻¹ • left q x)=0 ∧
    sectional r R (r⁻¹ • left q x) (r⁻¹ • left q y)=2/r^2 ∧
    sectional r R (r⁻¹ • left q x) (r⁻¹ • right p z)= -1/r^2 ∧
    sectional r R (r⁻¹ • left q x) (r⁻¹ • right p w)= -1/r^2 ∧
    sectional r R (T p q) (r⁻¹ • left q x)+
      sectional r R (r⁻¹ • left q x) (r⁻¹ • left q y)+
      sectional r R (r⁻¹ • left q x) (r⁻¹ • right p z)+
      sectional r R (r⁻¹ • left q x) (r⁻¹ • right p w)=0 := by
  have hc := inv_ne_zero hr.ne'
  have Hrad : sectional r R (T p q) (r⁻¹ • left q x)=0 := by
    have HH := sectional_scale r R (T p q) (left q x) (c:=1) (d:=r⁻¹) one_ne_zero hc
    rw [one_smul] at HH
    exact HH.trans (radial_section r R H (x,0))
  have Hsame : sectional r R (r⁻¹ • left q x) (r⁻¹ • left q y)=2/r^2 := by
    rw [sectional_scale r R _ _ hc hc]
    apply sectional_from_eigen r hr R _ _ 2
    · simp [g_left,hx]
    · simp [g_left,hy]
    · simp [g_left,hxy]
    · exact same_left_tensor R H x y hy hxy
  have Hmixed (v : T2 q) (hv : b q v v=1) :
      sectional r R (r⁻¹ • left q x) (r⁻¹ • right p v)= -1/r^2 := by
    rw [sectional_scale r R _ _ hc hc]
    apply sectional_from_eigen r hr R _ _ (-1)
    · simp [g_left,hx]
    · simp [g_right,hv]
    · exact (g_cross r x v).1
    · exact mixed_left_tensor R H x v hv
  refine ⟨Hrad,Hsame,Hmixed z hz,Hmixed w hw,?_⟩
  rw [Hrad,Hsame,Hmixed z hz,Hmixed w hw]
  ring

/-- Math Workspace anchor: h-b7169b0e34030dd8
Both factor choices give the same three sectional types, in particular
genuinely negative curvature occurs although the full Ricci tensor vanishes. -/
theorem second_factor_sections (r : ℝ) (hr : 0<r) (R : CurvatureTensor V) (H : SourceCone p q R)
    (x y : T2 q) (z : T2 p)
    (hx : b q x x=1) (hy : b q y y=1) (hxy : b q x y=0) (hz : b p z z=1) :
    sectional r R (T p q) (r⁻¹ • right p x)=0 ∧
    sectional r R (r⁻¹ • right p x) (r⁻¹ • right p y)=2/r^2 ∧
    sectional r R (r⁻¹ • right p x) (r⁻¹ • left q z)= -1/r^2 := by
  have hc := inv_ne_zero hr.ne'
  constructor
  · rw [show T p q=(1:ℝ) • T p q by simp,sectional_scale r R _ _ one_ne_zero hc]
    exact radial_section r R H (0,x)
  constructor
  · rw [sectional_scale r R _ _ hc hc]
    apply sectional_from_eigen r hr R _ _ 2
    · simp [g_right,hx]
    · simp [g_right,hy]
    · simp [g_right,hxy]
    · exact same_right_tensor R H x y hy hxy
  · rw [sectional_scale r R _ _ hc hc]
    apply sectional_from_eigen r hr R _ _ (-1)
    · simp [g_right,hx]
    · simp [g_left,hz]
    · exact (g_cross r z x).2
    · exact mixed_right_tensor R H x z hz

/-- The negative sectional plane really exists in the actual cone tangent:
choose genuine unit vectors from each sphere and normalize the scales. -/
theorem cone_nonflat (r : ℝ) (hr : 0<r) (R : CurvatureTensor V) (H : SourceCone p q R) :
    ∃ A B : V,g p q r A A=1 ∧ g p q r B B=1 ∧ g p q r A B=0 ∧ sectional r R A B<0 := by
  obtain ⟨e,he⟩ := exists_sphere_frame p
  obtain ⟨f,hf⟩ := exists_sphere_frame q
  have hx : b p (e 0) (e 0)=1 := by simpa using he 0 0
  have hy : b p (e 1) (e 1)=1 := by simpa using he 1 1
  have hxy : b p (e 0) (e 1)=0 := by simpa using he 0 1
  have hz : b q (f 0) (f 0)=1 := by simpa using hf 0 0
  have hw : b q (f 1) (f 1)=1 := by simpa using hf 1 1
  have HH := first_factor_sum r hr R H (e 0) (e 1) (f 0) (f 1) hx hy hxy hz hw
  refine ⟨r⁻¹ • left q (e 0),r⁻¹ • right p (f 0),
    left_unit_scaled r hr _ hx,right_unit_scaled r hr _ hz,?_,?_⟩
  · simp [map_smul,LinearMap.smul_apply,(g_cross r (e 0) (f 0)).1]
  · rw [HH.2.2.1]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr)

end
end MathLibrary.DifferentialGeometry.DoubleSphereCone
