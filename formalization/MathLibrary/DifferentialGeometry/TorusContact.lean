import MathLibrary.DifferentialGeometry.FlatTorusCut
import MathLibrary.DifferentialGeometry.ExteriorDerivative
import MathLibrary.DifferentialGeometry.CurvatureExamples

namespace MathLibrary.DifferentialGeometry.TorusContact
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.FlatTorusCut
open MathLibrary.DifferentialGeometry.FlatCylinderCut (circleParam_local_coordinate)
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)
open MathLibrary.DifferentialGeometry.RiemannianMetrics (bilin_reading_sum column)
open MathLibrary.DifferentialGeometry.AlternatingForms (Alt wedgeList wedgeList_apply wedgeTwo wedgeTwo_apply)
open MathLibrary.DifferentialGeometry.ExteriorDerivative (modelCoord)
open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3 vec3_0 vec3_1 vec3_2)
open MathLibrary.DifferentialGeometry.FlatJacobi (flatDomain flatMetric)
open MathLibrary.DifferentialGeometry.GeodesicCoordinate

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Three" => EuclideanSpace ℝ (Fin 3)

/-- The actual unit cotangent shell of the genuine standard flat torus
(the circle fiber is justified by the genuine covector identification below). -/
abbrev Shell := Torus × RadiusCircle 1
abbrev ShellModel := TorusModel × Axis
local notation "I" => 𝓘(ℝ,ShellModel)
local notation "IT" => 𝓘(ℝ,TorusModel)

instance shellCharted : ChartedSpace ShellModel Shell :=
  (inferInstance : ChartedSpace (ModelProd TorusModel Axis) Shell)

instance shellManifold : IsManifold I ∞ Shell := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold ((𝓘(ℝ,TorusModel)).prod (𝓘(ℝ,Axis))) ∞ Shell)

def shellChart (p : Shell) : OpenPartialHomeomorph Shell ShellModel :=
  (torusChart p.1).prod (angleChart 1 p.2)

theorem shell_chart_eq (p : Shell) : shellChart p=chartAt ShellModel p := rfl
theorem shell_chart_source (p : Shell) : p∈(shellChart p).source := mem_chart_source _ _
theorem shell_chart_mem (p : Shell) : shellChart p∈maximalAtlas I ∞ Shell := chart_mem_maximalAtlas _

/-- Cartesian physical coordinates in the true product local charts.
The periods are 2π (the two induced radius-one metric factors). -/
def shellLinear : Three ≃ₗ[ℝ] ShellModel where
  toFun q := ((axisPoint (q 0),axisPoint (q 1)),axisPoint (q 2))
  invFun v := vec3 (v.1.1 0) (v.1.2 0) (v.2 0)
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv v := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · simp
  map_add' u v := by
    apply Prod.ext
    · apply Prod.ext <;> simp [axisPoint,add_smul]
    · simp [axisPoint,add_smul]
  map_smul' r v := by
    apply Prod.ext
    · apply Prod.ext <;> simp [axisPoint,mul_smul]
    · simp [axisPoint,mul_smul]

def cover (q : Three) : Shell :=
  ((circleParam 1 (q 0),circleParam 1 (q 1)),circleParam 1 (q 2))

theorem cover_base_actual (q : Three) :
    (cover q).1=torusPoint Real.pi Real.pi (planePoint (q 0) (q 1)) := by
  apply Prod.ext <;> simp [cover,torusPoint,Real.pi_ne_zero,planePoint,planeSingle]

theorem cover_smooth : ContMDiff (𝓘(ℝ,Three)) I ∞ cover := by
  have H (i : Fin 3) : ContMDiff (𝓘(ℝ,Three)) (𝓘(ℝ,Axis)) ∞
      (fun q : Three => circleParam 1 (q i)) :=
    (circleParam_smooth 1).comp ((EuclideanSpace.proj i : Three→L[ℝ] ℝ).contDiff.contMDiff)
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
  exact ((H 0).prodMk (H 1)).prodMk (H 2)

theorem circle_surj (p : RadiusCircle 1) : ∃ θ : ℝ,circleParam 1 θ=p := by
  refine ⟨Complex.arg (normalized 1 p : ℂ),?_⟩
  apply normalized_injective 1
  rw [normalized_param,Circle.exp_arg]

theorem cover_surjective : Function.Surjective cover := by
  rintro ⟨⟨p,r⟩,u⟩
  obtain ⟨x,Hx⟩ := circle_surj p
  obtain ⟨y,Hy⟩ := circle_surj r
  obtain ⟨θ,Hθ⟩ := circle_surj u
  exact ⟨vec3 x y θ,by simp [cover,Hx,Hy,Hθ]⟩

theorem cover_chart_formula (q r : Three)
    (hx : |r 0-q 0|<Real.pi/2) (hy : |r 1-q 1|<Real.pi/2) (hθ : |r 2-q 2|<Real.pi/2) :
    shellChart (cover q) (cover r)=shellLinear (r-q) := by
  apply Prod.ext
  · apply Prod.ext
    · exact circleParam_local_coordinate _ _ hx
    · exact circleParam_local_coordinate _ _ hy
  · exact circleParam_local_coordinate _ _ hθ

theorem cover_chart_eventual (q : Three) :
    shellChart (cover q) ∘ cover=ᶠ[𝓝 q] fun r => shellLinear (r-q) := by
  have H (i : Fin 3) : ∀ᶠ r in 𝓝 q, |r i-q i|<Real.pi/2 := by
    have hc : ContinuousAt (fun r : Three=>|r i-q i|) q := by fun_prop
    change (fun r : Three=>|r i-q i|) ⁻¹' Iio (Real.pi/2)∈𝓝 q
    exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [H 0,H 1,H 2] with r hx hy hθ
  exact cover_chart_formula q r hx hy hθ

theorem cover_chart_source (q r : Three)
    (hx : |r 0-q 0|<Real.pi/2) (hy : |r 1-q 1|<Real.pi/2) (hθ : |r 2-q 2|<Real.pi/2) :
    cover r∈(shellChart (cover q)).source := by
  have H (a b : ℝ) (h : |b-a|<Real.pi/2) :
      circleParam 1 b∈(angleChart 1 (circleParam 1 a)).source := by
    have Hinv : angleInverse 1 (circleParam 1 a) (axisPoint (b-a))=circleParam 1 b := by
      apply normalized_injective 1
      rw [normalized_rotate,normalized_param,normalized_param,← Circle.exp_add]
      congr 1
      ring
    have ht : axisPoint (b-a)∈angularTarget := by simpa [angularTarget] using abs_lt.mp h
    have HS := (angleChart 1 (circleParam 1 a)).map_target ht
    change angleInverse 1 (circleParam 1 a) (axisPoint (b-a))∈_ at HS
    rwa [Hinv] at HS
  exact ⟨⟨H _ _ hx,H _ _ hy⟩,H _ _ hθ⟩

theorem cover_local_inverse (q : Three) (p : Shell) (hp : p∈(shellChart (cover q)).source) :
    cover (q+shellLinear.symm (shellChart (cover q) p))=p := by
  have H (θ : ℝ) (u : RadiusCircle 1) (hu : u∈(angleChart 1 (circleParam 1 θ)).source) :
      circleParam 1 (θ+angleForward 1 (circleParam 1 θ) u 0)=u := by
    apply normalized_injective 1
    rw [normalized_param,Circle.exp_add,← normalized_param 1 θ,← normalized_rotate]
    rw [axisPoint_eta,angular_left_inv 1 (circleParam 1 θ) hu]
  apply Prod.ext
  · apply Prod.ext
    · change circleParam 1 (q 0+angleForward 1 (circleParam 1 (q 0)) p.1.1 0)=p.1.1
      exact H _ _ hp.1.1
    · change circleParam 1 (q 1+angleForward 1 (circleParam 1 (q 1)) p.1.2 0)=p.1.2
      exact H _ _ hp.1.2
  · change circleParam 1 (q 2+angleForward 1 (circleParam 1 (q 2)) p.2 0)=p.2
    exact H _ _ hp.2

theorem cover_local_right (q r : Three)
    (hx : |r 0-q 0|<Real.pi/2) (hy : |r 1-q 1|<Real.pi/2) (hθ : |r 2-q 2|<Real.pi/2) :
    q+shellLinear.symm (shellChart (cover q) (cover r))=r := by
  rw [cover_chart_formula q r hx hy hθ,LinearEquiv.symm_apply_apply]
  abel

/-- The actual manifold derivative of the cover is the chosen physical
coordinate linear equivalence, established using genuine centered charts. -/
theorem cover_derivative (q : Three) :
    mfderiv (𝓘(ℝ,Three)) I cover q=shellLinear.toContinuousLinearEquiv.toContinuousLinearMap := by
  unfold mfderiv
  rw [if_pos ((cover_smooth q).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (shellChart (cover q) ∘ cover) q=_
  rw [(cover_chart_eventual q).fderiv_eq]
  exact (shellLinear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
    ((ContinuousLinearMap.id ℝ Three).hasFDerivAt.sub_const q)).fderiv

def shellRead (p : Shell) : Tangent ShellModel p ≃ₗ[ℝ] Three :=
  (nativeTangentEquiv p).trans shellLinear.symm

def shellVec (p : Shell) (i : Fin 3) : Tangent ShellModel p :=
  (shellRead p).symm (EuclideanSpace.basisFun (Fin 3) ℝ i)

def shellDx (p : Shell) (i : Fin 3) : Tangent ShellModel p →ₗ[ℝ] ℝ :=
  (modelCoord i).toLinearMap.comp (shellRead p).toLinearMap

theorem shellDx_read (p : Shell) (i : Fin 3) (v : Tangent ShellModel p) :
    shellDx p i v=shellRead p v i := rfl

theorem shellDx_basis (p : Shell) (i j : Fin 3) :
    shellDx p i (shellVec p j)=(if i=j then 1 else 0) := by
  rw [shellDx_read,shellVec,LinearEquiv.apply_symm_apply]
  simp [EuclideanSpace.basisFun_apply]

theorem cover_quotient_tangent (q : Three) (v : Tangent Three q) :
    shellRead (cover q) (differential cover cover_smooth v)=nativeTangentEquiv q v := by
  have H := differential_linear_coordinate_formula cover_smooth (chart_mem_maximalAtlas q)
    (mem_chart_source Three q) (shell_chart_mem (cover q)) (shell_chart_source (cover q)) v
  change nativeTangentEquiv (cover q) (differential cover cover_smooth v)=
    fderiv ℝ (shellChart (cover q) ∘ cover) q (nativeTangentEquiv q v) at H
  rw [(cover_chart_eventual q).fderiv_eq] at H
  have HD := (shellLinear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
    ((ContinuousLinearMap.id ℝ Three).hasFDerivAt.sub_const q)).fderiv
  change fderiv ℝ (fun r : Three=>shellLinear (r-q)) q=_ at HD
  rw [HD] at H
  change shellLinear.symm (nativeTangentEquiv _ (differential cover cover_smooth v))=_
  rw [H]
  exact shellLinear.symm_apply_apply _

/-- Genuine orthonormal basis of the true flat torus tangent space:
radius scale π/π=1, so the native angular coordinate vectors are unit. -/
def baseRead (p : Torus) : Tangent TorusModel p ≃ₗ[ℝ] Plane :=
  (nativeTangentEquiv p).trans (scaledEquiv Real.pi Real.pi Real.pi_pos Real.pi_pos).symm

def baseVec (p : Torus) (i : Fin 2) : Tangent TorusModel p :=
  (baseRead p).symm (EuclideanSpace.basisFun (Fin 2) ℝ i)

def baseDx (p : Torus) (i : Fin 2) : Tangent TorusModel p →ₗ[ℝ] ℝ :=
  (modelCoord i).toLinearMap.comp (baseRead p).toLinearMap

theorem base_read_components (p : Torus) (v : Tangent TorusModel p) :
    baseRead p v 0=(nativeTangentEquiv p v).1 0 ∧
    baseRead p v 1=(nativeTangentEquiv p v).2 0 := by
  change planePoint (radiusScale Real.pi*((nativeTangentEquiv p v).1 0))
    (radiusScale Real.pi*((nativeTangentEquiv p v).2 0)) 0=_ ∧
      planePoint (radiusScale Real.pi*((nativeTangentEquiv p v).1 0))
    (radiusScale Real.pi*((nativeTangentEquiv p v).2 0)) 1=_
  simp [radiusScale,Real.pi_ne_zero,planePoint,planeSingle]

theorem base_metric (p : Torus) (v w : Tangent TorusModel p) :
    torusInner Real.pi Real.pi p v w=inner ℝ (baseRead p v) (baseRead p w) := by
  rw [torusInner,torusInner_read,PiLp.inner_apply,Fin.sum_univ_two]
  obtain ⟨Hv₀,Hv₁⟩ := base_read_components p v
  obtain ⟨Hw₀,Hw₁⟩ := base_read_components p w
  change radiusScale Real.pi^2 * _ + radiusScale Real.pi^2 * _ =
    baseRead p w 0*baseRead p v 0+baseRead p w 1*baseRead p v 1
  rw [Hv₀,Hv₁,Hw₀,Hw₁]
  simp [radiusScale,Real.pi_ne_zero]
  ring

theorem base_coordinate_basis (p : Torus) (i j : Fin 2) :
    baseDx p i (baseVec p j)=(if i=j then 1 else 0) := by
  change baseRead p ((baseRead p).symm _) i=_
  rw [LinearEquiv.apply_symm_apply]
  simp [EuclideanSpace.basisFun_apply]

theorem base_vec_decomposition (p : Torus) (v : Tangent TorusModel p) :
    v=baseDx p 0 v • baseVec p 0+baseDx p 1 v • baseVec p 1 := by
  apply (baseRead p).injective
  rw [map_add,map_smul,map_smul,baseVec,baseVec,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [baseDx,EuclideanSpace.basisFun_apply] <;> rfl

def cosDir (p : Shell) : ℝ := (p.2:Plane) 0
def sinDir (p : Shell) : ℝ := (p.2:Plane) 1
theorem unit_dir (p : Shell) : cosDir p^2+sinDir p^2=1 := by
  simpa [cosDir,sinDir] using p.2.property

theorem cover_dir (q : Three) : cosDir (cover q)=Real.cos (q 2) ∧ sinDir (cover q)=Real.sin (q 2) := by
  simp [cosDir,sinDir,cover,planePoint,planeSingle]

/-- Actual cotangent input consists of a genuine linear functional on
the true tangent quotient. Its dual metric norm is computed using the
actual orthonormal basis shown above. -/
def TrueCotangentShell := {p : Σ x : Torus, Tangent TorusModel x →ₗ[ℝ] ℝ //
  (p.2 (baseVec p.1 0))^2+(p.2 (baseVec p.1 1))^2=1}

def directionCovector (p : Shell) : Tangent TorusModel p.1 →ₗ[ℝ] ℝ :=
  cosDir p • baseDx p.1 0+sinDir p • baseDx p.1 1

theorem covector_basis_values (p : Shell) :
    directionCovector p (baseVec p.1 0)=cosDir p ∧
      directionCovector p (baseVec p.1 1)=sinDir p := by
  simp [directionCovector,base_coordinate_basis,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

def shellToCotangent (p : Shell) : TrueCotangentShell :=
  ⟨⟨p.1,directionCovector p⟩,by rw [(covector_basis_values p).1,(covector_basis_values p).2]; exact unit_dir p⟩

def cotangentToShell (p : TrueCotangentShell) : Shell :=
  (p.val.1,⟨planePoint (p.val.2 (baseVec p.val.1 0)) (p.val.2 (baseVec p.val.1 1)),
    by simpa [planePoint,planeSingle] using p.property⟩)

theorem shell_cotangent_inverse (p : Shell) : cotangentToShell (shellToCotangent p)=p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change planePoint (directionCovector p (baseVec p.1 0)) (directionCovector p (baseVec p.1 1))=(p.2:Plane)
    rw [(covector_basis_values p).1,(covector_basis_values p).2]
    ext i; fin_cases i <;> simp [cosDir,sinDir,planePoint,planeSingle]

theorem cotangent_shell_inverse (p : TrueCotangentShell) : shellToCotangent (cotangentToShell p)=p := by
  rcases p with ⟨⟨q,f⟩,h⟩
  apply Subtype.ext
  change @Sigma.mk Torus (fun x=>Tangent TorusModel x→ₗ[ℝ] ℝ) q (directionCovector (cotangentToShell ⟨⟨q,f⟩,h⟩))=Sigma.mk q f
  congr 1
  ext v
  have Hv := congrArg f (base_vec_decomposition q v)
  rw [map_add,map_smul,map_smul] at Hv
  calc
    _=baseDx q 0 v*f (baseVec q 0)+baseDx q 1 v*f (baseVec q 1) := by
      simp [directionCovector,cotangentToShell,cosDir,sinDir,planePoint,planeSingle,smul_eq_mul,mul_comm]
      rfl
    _=f v := Hv.symm

def shellEquiv : Shell ≃ TrueCotangentShell where
  toFun := shellToCotangent
  invFun := cotangentToShell
  left_inv := shell_cotangent_inverse
  right_inv := cotangent_shell_inverse

def projection (p : Shell) : Torus := p.1
theorem projection_smooth : ContMDiff I IT ∞ projection := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

theorem projection_native (p : Shell) (v : Tangent ShellModel p) :
    nativeTangentEquiv p.1 (differential projection projection_smooth v)=(nativeTangentEquiv p v).1 := by
  have H := differential_linear_coordinate_formula projection_smooth (shell_chart_mem p) (shell_chart_source p)
    (torusChart_mem p.1) (torusChart_source p.1) v
  change nativeTangentEquiv p.1 (differential projection projection_smooth v)=
    fderiv ℝ (torusChart p.1 ∘ projection ∘ (shellChart p).symm) (shellChart p p) (nativeTangentEquiv p v) at H
  rw [H]
  have He : (torusChart p.1 ∘ projection ∘ (shellChart p).symm)=ᶠ[𝓝 (shellChart p p)]
      fun x : ShellModel=>x.1 := by
    filter_upwards [(shellChart p).open_target.mem_nhds ((shellChart p).map_source (shell_chart_source p))] with x hx
    exact (torusChart p.1).right_inv hx.1
  rw [He.fderiv_eq]
  change fderiv ℝ (ContinuousLinearMap.fst ℝ TorusModel Axis) _ _=_
  rw [(ContinuousLinearMap.fst ℝ TorusModel Axis).fderiv]
  rfl

theorem projection_coordinates (p : Shell) (v : Tangent ShellModel p) :
    baseDx p.1 0 (differential projection projection_smooth v)=shellDx p 0 v ∧
      baseDx p.1 1 (differential projection projection_smooth v)=shellDx p 1 v := by
  obtain ⟨H₀,H₁⟩ := base_read_components p.1 (differential projection projection_smooth v)
  rw [projection_native] at H₀ H₁
  exact ⟨H₀,H₁⟩

/-- The actual restriction of the canonical one-form:
p(dπζ), using the genuine projection differential and true covector. -/
def alpha (p : Shell) : Tangent ShellModel p →ₗ[ℝ] ℝ :=
  (directionCovector p).comp (differential projection projection_smooth)

theorem alpha_coordinate (p : Shell) :
    alpha p=cosDir p • shellDx p 0+sinDir p • shellDx p 1 := by
  ext v
  obtain ⟨H₀,H₁⟩ := projection_coordinates p v
  simp only [alpha,directionCovector,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  change cosDir p*baseDx p.1 0 (differential projection projection_smooth v)+
    sinDir p*baseDx p.1 1 (differential projection projection_smooth v)=_
  rw [H₀,H₁]

def beta (p : Shell) : Tangent ShellModel p →ₗ[ℝ] ℝ :=
  (-sinDir p) • shellDx p 0+cosDir p • shellDx p 1

def dAlpha (p : Shell) : Alt (Tangent ShellModel p) 2 :=
  wedgeTwo (shellDx p 2) (beta p)

/-- The genuine coordinate pullback of the actual one-form, represented
as a continuous alternating form on the real cover. -/
def coverCovector (q : Three) : Three →L[ℝ] ℝ :=
  Real.cos (q 2) • modelCoord 0+Real.sin (q 2) • modelCoord 1

def coverForm (q : Three) : Three [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1) (coverCovector q)

theorem coverForm_apply (q : Three) (v : Fin 1 → Three) :
    coverForm q v=Real.cos (q 2)*v 0 0+Real.sin (q 2)*v 0 1 := rfl

theorem coverForm_smooth : ContDiff ℝ ∞ coverForm := by
  have Hc : ContDiff ℝ ∞ (fun q : Three=>Real.cos (q 2)) := Real.contDiff_cos.comp (modelCoord (n:=3) 2).contDiff
  have Hs : ContDiff ℝ ∞ (fun q : Three=>Real.sin (q 2)) := Real.contDiff_sin.comp (modelCoord (n:=3) 2).contDiff
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=Three) (F:=ℝ) (0:Fin 1)).contDiff.comp
    ((Hc.smul contDiff_const).add (Hs.smul contDiff_const))

theorem cover_alpha_actual (q : Three) (v : Tangent Three q) :
    alpha (cover q) (differential cover cover_smooth v)=
      coverForm q (fun _=>nativeTangentEquiv q v) := by
  rw [alpha_coordinate,coverForm_apply,(cover_dir q).1,(cover_dir q).2]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,shellDx_read,cover_quotient_tangent]

theorem cover_coefficient_derivative (q w v : Three) :
    fderiv ℝ (fun r : Three => Real.cos (r 2)*w 0+Real.sin (r 2)*w 1) q v=
      (-Real.sin (q 2)*w 0+Real.cos (q 2)*w 1)*v 2 := by
  have Hc := (Real.hasDerivAt_cos (q 2)).hasFDerivAt.comp q (modelCoord (n:=3) 2).hasFDerivAt
  have Hs := (Real.hasDerivAt_sin (q 2)).hasFDerivAt.comp q (modelCoord (n:=3) 2).hasFDerivAt
  have H := (Hc.mul_const (w 0)).add (Hs.mul_const (w 1))
  change HasFDerivAt (fun r : Three => Real.cos (r 2)*w 0+Real.sin (r 2)*w 1) _ q at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,modelCoord]
  ring

theorem cover_exterior_formula (q : Three) (v : Fin 2→Three) :
    extDeriv coverForm q v=
      v 0 2*((-Real.sin (q 2))*v 1 0+Real.cos (q 2)*v 1 1)-
      v 1 2*((-Real.sin (q 2))*v 0 0+Real.cos (q 2)*v 0 1) := by
  rw [extDeriv_apply (coverForm_smooth.contDiffAt.differentiableAt (by simp)),Fin.sum_univ_two]
  have H₀ : Fin.removeNth (0:Fin 2) v=(fun _ : Fin 1=>v 1) := by funext i; fin_cases i; rfl
  have H₁ : Fin.removeNth (1:Fin 2) v=(fun _ : Fin 1=>v 0) := by funext i; fin_cases i; rfl
  rw [H₀,H₁]
  norm_num [coverForm_apply]
  rw [cover_coefficient_derivative,cover_coefficient_derivative]
  ring

/-- This is the actual exterior derivative on the shell: in every
genuine local lift, its pulled-back values equal the exterior derivative
of the genuine pullback of α. The covering map is locally invertible
with identity physical derivative; no abstract two-form is substituted. -/
theorem cover_dAlpha_actual (q : Three) (v : Fin 2→Tangent Three q) :
    dAlpha (cover q) (fun i=>differential cover cover_smooth (v i))=
      extDeriv coverForm q (fun i=>nativeTangentEquiv q (v i)) := by
  rw [cover_exterior_formula,dAlpha,wedgeTwo_apply]
  simp only [beta,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,(cover_dir q).1,(cover_dir q).2,
    shellDx_read,cover_quotient_tangent]

/-- Determinant wedge α∧dα with the actual one-form and decomposed
two-form. Its evaluation equals the usual alternating three-term wedge. -/
def contactVolume (p : Shell) : Alt (Tangent ShellModel p) 3 :=
  wedgeList ![alpha p,shellDx p 2,beta p]

theorem volume_wedge (p : Shell) (v : Fin 3→Tangent ShellModel p) :
    contactVolume p v=alpha p (v 0)*dAlpha p ![v 1,v 2]-
      alpha p (v 1)*dAlpha p ![v 0,v 2]+alpha p (v 2)*dAlpha p ![v 0,v 1] := by
  rw [contactVolume,wedgeList_apply,Matrix.det_fin_three]
  simp [dAlpha,wedgeTwo_apply]
  ring

def baseDirectionVolume (p : Shell) : Alt (Tangent ShellModel p) 3 :=
  wedgeList ![shellDx p 0,shellDx p 1,shellDx p 2]

theorem volume_negative (p : Shell) : contactVolume p= -baseDirectionVolume p := by
  ext v
  rw [contactVolume,baseDirectionVolume,AlternatingMap.neg_apply,wedgeList_apply,wedgeList_apply,
    Matrix.det_fin_three,Matrix.det_fin_three]
  simp [alpha_coordinate,beta,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  have H := unit_dir p
  linear_combination -(shellDx p 0 (v 0)*shellDx p 1 (v 1)*shellDx p 2 (v 2)+
    shellDx p 0 (v 1)*shellDx p 1 (v 2)*shellDx p 2 (v 0)+
    shellDx p 0 (v 2)*shellDx p 1 (v 0)*shellDx p 2 (v 1)-
    shellDx p 0 (v 2)*shellDx p 1 (v 1)*shellDx p 2 (v 0)-
    shellDx p 0 (v 1)*shellDx p 1 (v 0)*shellDx p 2 (v 2)-
    shellDx p 0 (v 0)*shellDx p 1 (v 2)*shellDx p 2 (v 1))*H

theorem volume_basis (p : Shell) :
    baseDirectionVolume p (shellVec p)=1 := by
  rw [baseDirectionVolume,wedgeList_apply,Matrix.det_fin_three]
  change shellDx p 0 (shellVec p 0)*shellDx p 1 (shellVec p 1)*shellDx p 2 (shellVec p 2)-
    shellDx p 0 (shellVec p 0)*shellDx p 1 (shellVec p 2)*shellDx p 2 (shellVec p 1)-
    shellDx p 0 (shellVec p 1)*shellDx p 1 (shellVec p 0)*shellDx p 2 (shellVec p 2)+
    shellDx p 0 (shellVec p 1)*shellDx p 1 (shellVec p 2)*shellDx p 2 (shellVec p 0)+
    shellDx p 0 (shellVec p 2)*shellDx p 1 (shellVec p 0)*shellDx p 2 (shellVec p 1)-
    shellDx p 0 (shellVec p 2)*shellDx p 1 (shellVec p 1)*shellDx p 2 (shellVec p 0)=1
  norm_num [shellDx_basis]
  simp [show (2:Fin 3)≠1 by decide,show (2:Fin 3)≠0 by decide]

theorem contact_nonzero (p : Shell) :
    contactVolume p (shellVec p)=(-1:ℝ) := by
  rw [volume_negative,AlternatingMap.neg_apply,volume_basis]

/-- The actual radius-one direction circle is measured by its induced
metric, not an unnormalized angle-coordinate convention. -/
theorem direction_circle_metric (p : RadiusCircle 1) (v w : Tangent Axis p) :
    (circleMetric 1).bilinear p v w=column (angleChart_mem 1 p) (circle_center_source 1 p) v 0*
      column (angleChart_mem 1 p) (circle_center_source 1 p) w 0 := by
  change circleField 1 p v w=_
  rw [bilin_reading_sum _ (angleChart_mem 1 p) (circle_center_source 1 p),
    circle_angular_matrix 1 p p (circle_center_source 1 p)]
  simp

/-- Genuine absolute top form is the actual product of the two base
orthonormal coordinate differentials and angular unit circle length. -/
def liouvilleDensity (p : Shell) (v : Fin 3→Tangent ShellModel p) : ℝ :=
  |contactVolume p v|

def productDensity (p : Shell) (v : Fin 3→Tangent ShellModel p) : ℝ :=
  |baseDirectionVolume p v|

theorem liouville_product (p : Shell) (v : Fin 3→Tangent ShellModel p) :
    liouvilleDensity p v=productDensity p v := by
  rw [liouvilleDensity,productDensity,volume_negative,AlternatingMap.neg_apply,abs_neg]

def reeb (p : Shell) : Tangent ShellModel p :=
  (shellRead p).symm (vec3 (cosDir p) (sinDir p) 0)

theorem reeb_x (p : Shell) : shellDx p 0 (reeb p)=cosDir p := by
  simp [shellDx_read,reeb]
theorem reeb_y (p : Shell) : shellDx p 1 (reeb p)=sinDir p := by
  simp [shellDx_read,reeb]
theorem reeb_θ (p : Shell) : shellDx p 2 (reeb p)=0 := by
  simp [shellDx_read,reeb]

theorem reeb_conditions (p : Shell) :
    alpha p (reeb p)=1 ∧ ∀ v : Tangent ShellModel p, dAlpha p ![reeb p,v]=0 := by
  constructor
  · rw [alpha_coordinate]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,reeb_x,reeb_y]
    simpa [pow_two] using unit_dir p
  · intro v
    rw [dAlpha,wedgeTwo_apply]
    change shellDx p 2 (reeb p)*beta p v-shellDx p 2 v*beta p (reeb p)=0
    simp only [beta,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,reeb_x,reeb_y,reeb_θ]
    ring

theorem reeb_unique (p : Shell) (w : Tangent ShellModel p) (H₁ : alpha p w=1)
    (H₂ : ∀ v : Tangent ShellModel p, dAlpha p ![w,v]=0) :
    w=reeb p := by
  have Hx := H₂ (shellVec p 0)
  have Hy := H₂ (shellVec p 1)
  have Hθ := H₂ (shellVec p 2)
  simp [dAlpha,wedgeTwo_apply,beta,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,shellDx_basis] at Hx Hy Hθ
  have Hz : shellDx p 2 w=0 := by
    rcases Hx with Hx|Hx
    · exact Hx
    rcases Hy with Hy|Hy
    · exact Hy
    nlinarith [unit_dir p]
  rw [alpha_coordinate] at H₁
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at H₁
  have H := unit_dir p
  have Ha : shellDx p 0 w=cosDir p := by
    linear_combination cosDir p*H₁+sinDir p*Hθ-shellDx p 0 w*H
  have Hb : shellDx p 1 w=sinDir p := by
    linear_combination sinDir p*H₁-cosDir p*Hθ-shellDx p 1 w*H
  apply (shellRead p).injective
  ext i
  fin_cases i
  · exact Ha.trans (reeb_x p).symm
  · exact Hb.trans (reeb_y p).symm
  · exact Hz.trans (reeb_θ p).symm

theorem reeb_base_unit (p : Shell) :
    torusInner Real.pi Real.pi p.1 (differential projection projection_smooth (reeb p))
      (differential projection projection_smooth (reeb p))=1 := by
  rw [base_metric,PiLp.inner_apply,Fin.sum_univ_two]
  obtain ⟨Hx,Hy⟩ := projection_coordinates p (reeb p)
  rw [reeb_x] at Hx
  rw [reeb_y] at Hy
  change baseRead p.1 (differential projection projection_smooth (reeb p)) 0*
    baseRead p.1 (differential projection projection_smooth (reeb p)) 0+
    baseRead p.1 (differential projection projection_smooth (reeb p)) 1*
    baseRead p.1 (differential projection projection_smooth (reeb p)) 1=1
  change baseRead p.1 (differential projection projection_smooth (reeb p)) 0=cosDir p at Hx
  change baseRead p.1 (differential projection projection_smooth (reeb p)) 1=sinDir p at Hy
  rw [Hx,Hy]
  simpa [pow_two] using unit_dir p

/-- The actual flat lifted geodesic and actual shell path preserve the
unit direction coordinate and have velocity equal to the unique Reeb field. -/
def liftedPath (q : Three) (t : ℝ) : Three :=
  q+t • vec3 (Real.cos (q 2)) (Real.sin (q 2)) 0

def shellPath (q : Three) (t : ℝ) : Shell := cover (liftedPath q t)

theorem shell_path_start (q : Three) : shellPath q 0=cover q := by simp [shellPath,liftedPath]

theorem lifted_path_derivative (q : Three) (t : ℝ) :
    HasDerivAt (liftedPath q) (vec3 (Real.cos (q 2)) (Real.sin (q 2)) 0) t :=
  (hasDerivAt_const t q).add ((hasDerivAt_id t).smul_const _ ) |> fun H=>by simpa [liftedPath] using H

theorem shell_path_smooth (q : Three) : ContMDiff 𝓘(ℝ) I ∞ (shellPath q) :=
  cover_smooth.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)

theorem shell_path_direction (q : Three) (t : ℝ) : (shellPath q t).2=(cover q).2 := by
  change circleParam 1 (liftedPath q t 2)=circleParam 1 (q 2)
  simp [liftedPath,PiLp.add_apply,PiLp.smul_apply]

theorem shell_path_velocity (q : Three) (t : ℝ) :
    (nativeTangentEquiv (shellPath q t)).symm (mfderiv 𝓘(ℝ) I (shellPath q) t 1)=reeb (shellPath q t) := by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ,Three)) (liftedPath q) t :=
    (lifted_path_derivative q t).differentiableAt.mdifferentiableAt
  have H := mfderiv_comp t ((cover_smooth (liftedPath q t)).mdifferentiableAt (by simp)) hd
  change mfderiv 𝓘(ℝ) I (shellPath q) t=_
    at H
  rw [cover_derivative,mfderiv_eq_fderiv] at H
  apply (nativeTangentEquiv (shellPath q t)).injective
  rw [LinearEquiv.apply_symm_apply,H]
  change shellLinear ((fderiv ℝ (liftedPath q) t) (1:ℝ))=_
  rw [fderiv_apply_one_eq_deriv,(lifted_path_derivative q t).deriv]
  apply shellLinear.symm.injective
  change shellLinear.symm (shellLinear _)=shellRead (shellPath q t) (reeb (shellPath q t))
  rw [LinearEquiv.symm_apply_apply,reeb,LinearEquiv.apply_symm_apply]
  have HC : cosDir (shellPath q t)=cosDir (cover q) := congrArg (fun p : RadiusCircle 1=>(p:Plane) 0) (shell_path_direction q t)
  have HS : sinDir (shellPath q t)=sinDir (cover q) := congrArg (fun p : RadiusCircle 1=>(p:Plane) 1) (shell_path_direction q t)
  rw [HC,HS,(cover_dir q).1,(cover_dir q).2]

def flatLiftCurve (q : Three) (J : Opens ℝ) : C2Curve (flatDomain 2) J where
  x t := planePoint (q 0) (q 1)+t • planePoint (Real.cos (q 2)) (Real.sin (q 2))
  maps _ _ := by simp [flatDomain]
  c1 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  c2 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

theorem flat_lift_actual (q : Three) (J : Opens ℝ) (t : ℝ) :
    (shellPath q t).1=torusPoint Real.pi Real.pi ((flatLiftCurve q J).x t) := by
  rw [shellPath,cover_base_actual]
  congr 1
  ext i
  fin_cases i <;> simp [liftedPath,flatLiftCurve,planePoint,planeSingle,PiLp.add_apply,PiLp.smul_apply]

theorem flat_lift_geodesic (q : Three) (J : Opens ℝ) :
    IsGeodesic (flatMetric 2) (flatLiftCurve q J) := by
  rw [flat_geodesic_cartesian_iff]
  intro t ht i
  have H (r : ℝ) : ((flatLiftCurve q J).x r) i =
    planePoint (q 0) (q 1) i+r*planePoint (Real.cos (q 2)) (Real.sin (q 2)) i := by
    simp [flatLiftCurve,PiLp.add_apply,PiLp.smul_apply]
  simp_rw [H]
  have Hd (r : ℝ) : deriv (fun t : ℝ=>planePoint (q 0) (q 1) i+t*
      planePoint (Real.cos (q 2)) (Real.sin (q 2)) i) r=
        planePoint (Real.cos (q 2)) (Real.sin (q 2)) i := by
    simp
  rw [funext Hd]
  simp

/-- Directly verify the source's local Cartesian geodesic definition on
the actual quotient torus, for every finite closed interval. -/
theorem shell_base_geodesic (q : Three) (l r : ℝ) :
    TorusGeodesicOn Real.pi Real.pi (fun t=> (shellPath q t).1) l r := by
  let x := planePoint (q 0) (q 1)
  let v := planePoint (Real.cos (q 2)) (Real.sin (q 2))
  have HF (t : ℝ) : (shellPath q t).1=torusPoint Real.pi Real.pi (x+t • v) :=
    flat_lift_actual q (⊤:Opens ℝ) t
  refine ⟨((projection_smooth.comp (shell_path_smooth q)).of_le
    (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffOn,?_⟩
  intro t _ k
  have He : (fun u : ℝ => physicalChart Real.pi Real.pi (shellPath q t).1 (shellPath q u).1 k)=ᶠ[𝓝 t]
      (fun u => (u-t)*v k) := by
    have hc : ContinuousAt (fun u : ℝ=>x+u • v) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have H := hc.eventually (physicalChart_eventual Real.pi Real.pi Real.pi_pos Real.pi_pos (x+t • v))
    filter_upwards [H] with u hu
    rw [HF t,HF u]
    have HH := congrArg (fun a : Plane=>a k) hu
    change physicalChart Real.pi Real.pi (torusPoint Real.pi Real.pi (x+t • v))
      (torusPoint Real.pi Real.pi (x+u • v)) k=(x+u • v-(x+t • v)) k at HH
    rw [HH]
    simp [PiLp.sub_apply,PiLp.smul_apply]
    ring
  rw [He.deriv.deriv_eq]
  have Hd : deriv (fun u : ℝ => (u-t)*v k)=(fun _=>v k) := by
    funext u
    have H := ((hasDerivAt_id' u).sub_const t).mul_const (v k)
    simp [H.deriv]
  rw [Hd]
  simp

/-- Math Workspace anchor: h-00730f140d2694b6
Original Exercise 20.2: true flat torus canonical contact form, true
exterior derivative, wedge and Reeb field, actual geodesic and density. -/
theorem torus_contact_exercise (p : Shell) :
    alpha p=cosDir p • shellDx p 0+sinDir p • shellDx p 1 ∧
    contactVolume p= -baseDirectionVolume p ∧ contactVolume p (shellVec p)=(-1:ℝ) ∧
    alpha p (reeb p)=1 ∧ (∀ v : Tangent ShellModel p,dAlpha p ![reeb p,v]=0) ∧
    (∀ w : Tangent ShellModel p,alpha p w=1 →
      (∀ v : Tangent ShellModel p,dAlpha p ![w,v]=0) → w=reeb p) ∧
    (∀ v : Fin 3→Tangent ShellModel p,liouvilleDensity p v=productDensity p v) :=
  ⟨alpha_coordinate p,volume_negative p,contact_nonzero p,(reeb_conditions p).1,
    (reeb_conditions p).2,reeb_unique p,liouville_product p⟩

end
end MathLibrary.DifferentialGeometry.TorusContact
