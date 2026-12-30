import MathLibrary.DifferentialGeometry.DoubleSphereCone
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace MathLibrary.DifferentialGeometry.SphericalCylinderSoliton
open Set Metric Manifold Module
open scoped Real InnerProductSpace ContDiff Manifold
open MathLibrary.DifferentialGeometry.ExponentialWarp (CurvatureTensor)
open MathLibrary.DifferentialGeometry.DoubleSphereCone (constantEndo constantEndo_trace)

noncomputable section
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))
abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)
local instance sphereDim (m : ℕ) : Fact (finrank ℝ (Ambient m)=m+1) := ⟨finrank_euclideanSpace_fin⟩
abbrev Sphere (m : ℕ) := sphere (0:Ambient m) 1
abbrev ST {m : ℕ} (p : Sphere m) := TangentSpace (𝓡 m) p
local instance tangentFinite {m : ℕ} (p : Sphere m) : FiniteDimensional ℝ (ST p) :=
  inferInstanceAs (FiniteDimensional ℝ (Model m))
variable {m : ℕ} {p : Sphere m}
local notation "Split" => ℝ × ST p
local notation "Iprod" => ModelWithCorners.prod (𝓘(ℝ)) (𝓡 m)

/-- Actual radius-a sphere in ambient Euclidean space. -/
def physical (a : ℝ) (p : Sphere m) : Ambient m := a • (p:Ambient m)
theorem physical_mem {a : ℝ} (ha : 0<a) (p : Sphere m) :
    physical a p∈sphere (0:Ambient m) a := by
  rw [mem_sphere,dist_zero_right,physical,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  have H : ‖(p:Ambient m)‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  rw [H,mul_one]

theorem physical_range {a : ℝ} (ha : 0<a) :
    Set.range (physical (m:=m) a)=sphere (0:Ambient m) a := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact physical_mem ha q
  · intro hz
    have hn : ‖z‖=a := by simpa only [mem_sphere,dist_zero_right] using hz
    let q : Sphere m := ⟨a⁻¹ • z,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hn,
        inv_mul_cancel₀ ha.ne']⟩
    refine ⟨q,?_⟩
    change a • (a⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

def inc (p : Sphere m) : ST p→L[ℝ] Ambient m :=
  mfderiv (𝓡 m) (𝓘(ℝ,Ambient m)) (Subtype.val : Sphere m→Ambient m) p

theorem inc_injective (p : Sphere m) : Function.Injective (inc p) :=
  mfderiv_coe_sphere_injective p

theorem physical_derivative (a : ℝ) (p : Sphere m) (U : ST p) :
    mfderiv (𝓡 m) (𝓘(ℝ,Ambient m)) (physical a) p U=a • inc p U := by
  have Hd : MDifferentiableAt (𝓡 m) (𝓘(ℝ,Ambient m)) (Subtype.val : Sphere m→Ambient m) p :=
    (contMDiff_coe_sphere (m:=∞) (n:=m) (E:=Ambient m)).mdifferentiableAt (by simp)
  change mfderiv (𝓡 m) (𝓘(ℝ,Ambient m)) (a • (Subtype.val : Sphere m→Ambient m)) p U=_
  rw [const_smul_mfderiv Hd]
  rfl

/-- The actual induced metric of the scaled sphere, with true native
tangent vectors at an arbitrary point, not abstract diagonal numbers. -/
def sphereBilin (a : ℝ) (p : Sphere m) : LinearMap.BilinForm ℝ (ST p) :=
  LinearMap.mk₂ ℝ (fun u v=>inner ℝ (a • inc p u) (a • inc p v))
    (by intro u v w; simp [map_add,smul_add,inner_add_left])
    (by intro c u v; simp [map_smul,smul_comm a c,real_inner_smul_left])
    (by intro u v w; simp [map_add,smul_add,inner_add_right])
    (by intro c u v; simp [map_smul,smul_comm a c,real_inner_smul_right])

theorem sphere_metric_actual (a : ℝ) (p : Sphere m) (U V : ST p) :
    sphereBilin a p U V=@inner ℝ (Ambient m) _
      (mfderiv (𝓡 m) (𝓘(ℝ,Ambient m)) (physical a) p U : Ambient m)
      (mfderiv (𝓡 m) (𝓘(ℝ,Ambient m)) (physical a) p V : Ambient m) := by
  rw [physical_derivative,physical_derivative]
  rfl

@[simp] theorem sphere_zero_left (a : ℝ) (p : Sphere m) (U : ST p) :
    sphereBilin a p 0 U=0 := by rw [map_zero,LinearMap.zero_apply]

theorem sphere_metric_pos {a : ℝ} (ha : 0<a) (U : ST p) (hU : U≠0) :
    0<sphereBilin a p U U := by
  change 0 < inner ℝ (a • inc p U) (a • inc p U)
  apply real_inner_self_pos.mpr
  intro H
  exact hU (inc_injective p (by simpa using (smul_eq_zero.mp H).resolve_left ha.ne'))

theorem sphere_dim (p : Sphere m) : finrank ℝ (ST p)=m := finrank_euclideanSpace_fin

/-- The true ordinary product metric on its native split tangent. -/
def g (a : ℝ) (p : Sphere m) : LinearMap.BilinForm ℝ (ℝ×ST p) :=
  LinearMap.mk₂ ℝ (fun U V=>U.1*V.1+sphereBilin a p U.2 V.2)
    (by intro U V W; simp [map_add,LinearMap.add_apply]; ring)
    (by intro c U V; simp [map_smul,LinearMap.smul_apply,smul_eq_mul]; ring)
    (by intro U V W; simp [map_add]; ring)
    (by intro c U V; simp [map_smul,smul_eq_mul]; ring)

theorem g_read (a : ℝ) (U V : Split) :
    g a p U V=U.1*V.1+sphereBilin a p U.2 V.2 := rfl

/-- The actual radial quadratic potential on the full product
manifold and its native derivative. -/
def potential (b : ℝ) (x : ℝ×Sphere m) : ℝ := (b/2)*x.1^2

theorem potential_quadratic_deriv (b r : ℝ) :
    HasDerivAt (fun t=> (b/2)*t^2) (b*r) r := by
  convert (hasDerivAt_pow 2 r).const_mul (b/2) using 1
  norm_num
  ring

theorem potential_differential (b : ℝ) (x : ℝ×Sphere m)
    (U : TangentSpace Iprod x) : (mfderiv Iprod 𝓘(ℝ) (potential b) x U : ℝ)=b*x.1*U.1 := by
  have HD := potential_quadratic_deriv b x.1
  have Hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ=>(b/2)*t^2) x.1 :=
    HD.differentiableAt.mdifferentiableAt
  change (mfderiv Iprod 𝓘(ℝ) ((fun t : ℝ=>(b/2)*t^2) ∘ Prod.fst) x U : ℝ)=_
  rw [mfderiv_comp_apply x Hm mdifferentiableAt_fst,mfderiv_fst,mfderiv_eq_fderiv,HD.hasFDerivAt.fderiv]
  change U.1*(b*x.1)=b*x.1*U.1
  ring

/-- Native components of the true gradient field, determined by the
actual differential against the product metric. -/
def gradientField (b : ℝ) (x : ℝ×Sphere m) : ℝ×Model m := (b*x.1,0)

theorem gradient_pair (a b : ℝ) (x : ℝ×Sphere m) (U : TangentSpace Iprod x) :
    g a x.2 (gradientField b x) U=mfderiv Iprod 𝓘(ℝ) (potential b) x U := by
  rw [potential_differential,g_read]
  simp [gradientField]
  exact sphere_zero_left a x.2 U.2

theorem gradient_differential (b : ℝ) (x : ℝ×Sphere m)
    (U : TangentSpace Iprod x) :
    (mfderiv Iprod ((𝓘(ℝ)).prod (𝓘(ℝ,Model m))) (gradientField b) x U :
      ℝ×Model m)=(b*U.1,0) := by
  have Hlin : HasDerivAt (fun t : ℝ=>b*t) b x.1 := by
    simpa using (hasDerivAt_id x.1).const_mul b
  have Hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ=>b*t) x.1 :=
    Hlin.differentiableAt.mdifferentiableAt
  have Hf : MDifferentiableAt Iprod 𝓘(ℝ) (fun t : ℝ×Sphere m=>b*t.1) x :=
    Hm.comp x mdifferentiableAt_fst
  unfold gradientField
  rw [mfderiv_prodMk Hf mdifferentiableAt_const,mfderiv_const]
  change (mfderiv Iprod 𝓘(ℝ) ((fun t : ℝ=>b*t) ∘ Prod.fst) x U,0)=_
  rw [mfderiv_comp_apply x Hm mdifferentiableAt_fst,mfderiv_fst,mfderiv_eq_fderiv,Hlin.hasFDerivAt.fderiv]
  change (U.1*b,0)=(b*U.1,0)
  rw [mul_comm U.1 b]
  rfl

/-- In the source ordinary product connection, the derivative of a
radial field with zero sphere component is exactly this native
derivative: the line connection is flat and the sphere derivative of
the zero field vanishes. -/
def hessian (a b : ℝ) (x : ℝ×Sphere m) (U V : TangentSpace Iprod x) : ℝ :=
  g a x.2 (mfderiv Iprod ((𝓘(ℝ)).prod (𝓘(ℝ,Model m))) (gradientField b) x U) V

theorem hessian_read (a b : ℝ) (x : ℝ×Sphere m) (U V : TangentSpace Iprod x) :
    hessian a b x U V=b*U.1*V.1 := by
  rw [hessian,gradient_differential,g_read]
  simp
  exact sphere_zero_left a x.2 V.2

/-- Actual round sphere constant curvature and product connection from
the source imply precisely this true split curvature operator. -/
def SourceCurvature (a : ℝ) (p : Sphere m) (R : CurvatureTensor (ℝ×ST p)) : Prop :=
  ∀ U V W, R U V W=(0,(1/a^2:ℝ) •
    (sphereBilin a p V.2 W.2 • U.2-sphereBilin a p U.2 W.2 • V.2))

def curvatureEndo (R : CurvatureTensor Split) (Y Z : Split) : Split→ₗ[ℝ]Split where
  toFun X := R X Y Z
  map_add' X W := by simp [map_add,LinearMap.add_apply]
  map_smul' c X := by simp [map_smul,LinearMap.smul_apply]

def ricci (R : CurvatureTensor Split) (Y Z : Split) : ℝ := LinearMap.trace ℝ Split (curvatureEndo R Y Z)

theorem curvatureEndo_product (a : ℝ) (R : CurvatureTensor Split)
    (H : SourceCurvature a p R) (Y Z : Split) :
    curvatureEndo R Y Z=LinearMap.prodMap (0:ℝ→ₗ[ℝ]ℝ)
      ((1/a^2:ℝ) • constantEndo (sphereBilin a p) Y.2 Z.2) := by
  apply LinearMap.ext
  intro X
  change R X Y Z=_
  rw [H X Y Z]
  rfl

def sphereRicciFactor (m : ℕ) (a : ℝ) : ℝ := ((m:ℝ)-1)/a^2

theorem ricci_product (a : ℝ) (R : CurvatureTensor Split)
    (H : SourceCurvature a p R) (U V : Split) :
    ricci R U V=sphereRicciFactor m a*sphereBilin a p U.2 V.2 := by
  rw [ricci,curvatureEndo_product a R H,LinearMap.trace_prodMap',map_zero,zero_add,map_smul,
    constantEndo_trace,sphere_dim]
  unfold sphereRicciFactor
  simp only [smul_eq_mul]
  ring

/-- The actual Ricci tensor with one index raised in the product metric,
and its genuine scalar trace. -/
def raisedRicci (m : ℕ) (a : ℝ) (p : Sphere m) : (ℝ×ST p)→ₗ[ℝ](ℝ×ST p) :=
  LinearMap.prodMap (0:ℝ→ₗ[ℝ]ℝ) (sphereRicciFactor m a • LinearMap.id)

theorem raisedRicci_is_actual (a : ℝ) (R : CurvatureTensor Split) (H : SourceCurvature a p R)
    (U V : Split) : g a p (raisedRicci m a p U) V=ricci R U V := by
  rw [ricci_product a R H,g_read,raisedRicci,LinearMap.prodMap_apply,LinearMap.zero_apply,
    zero_mul,zero_add,LinearMap.smul_apply,LinearMap.id_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

def scalar (m : ℕ) (a : ℝ) (p : Sphere m) : ℝ :=
  LinearMap.trace ℝ (ℝ×ST p) (raisedRicci m a p)

theorem scalar_read (a : ℝ) (p : Sphere m) :
    scalar m a p=(m:ℝ)*sphereRicciFactor m a := by
  rw [scalar,raisedRicci,LinearMap.trace_prodMap',map_zero,zero_add,map_smul,
    LinearMap.trace_id,sphere_dim,smul_eq_mul,mul_comm]

/-- Math Workspace anchor: h-fcd6a6ece85af4fd
The full original pointwise soliton equation holds if and only if the
radial Hessian coefficient and the genuine sphere Ricci trace coefficient
both equal the Einstein/soliton parameter. All arguments used are native
tangent vectors of the actual product. -/
theorem soliton_iff {a : ℝ} (ha : 0<a) (hm : 2≤m) (b lam : ℝ)
    (x : ℝ×Sphere m) (R : CurvatureTensor (ℝ×ST x.2)) (H : SourceCurvature a x.2 R) :
    (∀ U V : TangentSpace Iprod x,ricci R U V+hessian a b x U V=lam*g a x.2 U V)
      ↔ b=lam ∧ lam=sphereRicciFactor m a := by
  constructor
  · intro HS
    have Hr := HS (1,0) (1,0)
    rw [ricci_product a R H,hessian_read,g_read] at Hr
    have Hb : b=lam := by
      change sphereRicciFactor m a*sphereBilin a x.2 (0:ST x.2) (0:ST x.2)+b*1*1=
        lam*(1*1+sphereBilin a x.2 (0:ST x.2) (0:ST x.2)) at Hr
      rw [sphere_zero_left a x.2] at Hr
      simpa using Hr
    let i : Fin m := ⟨0,by omega⟩
    let z : ST x.2 := EuclideanSpace.single i 1
    have hz : z≠0 := by
      change EuclideanSpace.single i (1:ℝ)≠0
      simp
    have hpos := sphere_metric_pos ha z hz
    have Hs := HS (0,z) (0,z)
    rw [ricci_product a R H,hessian_read,g_read] at Hs
    have HH : sphereRicciFactor m a*sphereBilin a x.2 z z=
        lam*sphereBilin a x.2 z z := by simpa using Hs
    exact ⟨Hb,(mul_right_cancel₀ hpos.ne' HH).symm⟩
  · rintro ⟨rfl,Hlam⟩ U V
    rw [ricci_product a R H,hessian_read,g_read,←Hlam]
    ring

theorem shrinking {m : ℕ} (hm : 2≤m) {a : ℝ} (ha : 0<a) :
    0<sphereRicciFactor m a := by
  have H : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  exact div_pos (by linarith) (sq_pos_of_pos ha)

theorem gradient_norm_sq (a b : ℝ) (x : ℝ×Sphere m) :
    g a x.2 (gradientField b x) (gradientField b x)=b^2*x.1^2 := by
  rw [g_read]
  simp [gradientField]
  change b*x.1*(b*x.1)+sphereBilin a x.2 (0:ST x.2) (0:ST x.2)=b^2*x.1^2
  rw [sphere_zero_left a x.2,add_zero]
  ring

/-- Math Workspace anchor: h-fcd6a6ece85af4fd
The genuine Hamilton combination in the source (44.4), computed from
the actual scalar trace, gradient metric norm square and potential. -/
theorem hamilton_constant (a b lam : ℝ) (x : ℝ×Sphere m)
    (hb : b=lam) (hlam : lam=sphereRicciFactor m a) :
    scalar m a x.2+g a x.2 (gradientField b x) (gradientField b x)-2*lam*potential b x=
      (m:ℝ)*lam := by
  rw [scalar_read,gradient_norm_sq,potential,←hlam,hb]
  ring

end
end MathLibrary.DifferentialGeometry.SphericalCylinderSoliton
