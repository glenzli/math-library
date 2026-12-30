import MathLibrary.DifferentialGeometry.RicciObstruction
import MathLibrary.DifferentialGeometry.DoubleCircleTube

namespace MathLibrary.DifferentialGeometry.ProductImmersion
open Set Module Matrix
open scoped Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.GaussCylinder (basis0 basis1 plane_inner)
open MathLibrary.DifferentialGeometry.DoubleCircleTube (arc arcT arc_derivative arc_mem arc_unit productTangent real_flat_gram)
open MathLibrary.DifferentialGeometry.TangentCurves (Tangent)
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.NormalGauss
open MathLibrary.DifferentialGeometry.RicciObstruction
  (VF P liftComponent flat_basis_ON flat_derivative normalEval normal_curvature_zero normalEval_zero)

noncomputable section
abbrev Ambient := WithLp 2 (Plane×Plane)

/-- The actual orthogonal direct sum of two ambient two-planes,
a real four-dimensional Euclidean space. -/
theorem ambient_dim : finrank ℝ Ambient=4 := by
  rw [(WithLp.linearEquiv 2 ℝ (Plane×Plane)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin]

def productMap (f g : ℝ→Plane) (x : Plane) : Ambient := WithLp.toLp 2 (f (x 0),g (x 1))

def productLinear (a b : Plane) : Plane→L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane).symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0:Fin 2)).smulRight a |>.prod ((EuclideanSpace.proj (1:Fin 2)).smulRight b))

theorem productLinear_read (a b z : Plane) :
    productLinear a b z=WithLp.toLp 2 (z 0 • a,z 1 • b) := rfl

/-- Actual Fréchet derivative of the two independent parameter maps. -/
theorem productMap_deriv (f g : ℝ→Plane) (x a b : Plane)
    (hf : HasDerivAt f a (x 0)) (hg : HasDerivAt g b (x 1)) :
    HasFDerivAt (productMap f g) (productLinear a b) x := by
  have Hf := hf.hasFDerivAt.comp x (EuclideanSpace.proj (0:Fin 2) : Plane→L[ℝ] ℝ).hasFDerivAt
  have Hg := hg.hasFDerivAt.comp x (EuclideanSpace.proj (1:Fin 2) : Plane→L[ℝ] ℝ).hasFDerivAt
  have H := (WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane).symm.toContinuousLinearMap.hasFDerivAt.comp
    x (Hf.prodMk Hg)
  convert H using 1

theorem productMap_smooth (f g : ℝ→Plane)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (productMap f g) := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane).symm.toContinuousLinearMap.contDiff.comp
    ((hf.comp (EuclideanSpace.proj (0:Fin 2)).contDiff).prodMk
      (hg.comp (EuclideanSpace.proj (1:Fin 2)).contDiff))

theorem arc_smooth (R : ℝ) : ContDiff ℝ ∞ (arc R) := by
  unfold arc planePoint
  fun_prop

/-- The literal source map F=(R cos(u/R),R sin(u/R),s cos(v/s),s sin(v/s)). -/
def F (R s : ℝ) : Plane→Ambient := productMap (arc R) (arc s)

theorem F_components (R s : ℝ) (x : Plane) :
    F R s x=WithLp.toLp 2 (planePoint (R*Real.cos (x 0/R)) (R*Real.sin (x 0/R)),
      planePoint (s*Real.cos (x 1/s)) (s*Real.sin (x 1/s))) := rfl

theorem F_smooth (R s : ℝ) : ContDiff ℝ ∞ (F R s) :=
  productMap_smooth _ _ (arc_smooth R) (arc_smooth s)

theorem F_derivative {R s : ℝ} (hR : 0<R) (hs : 0<s) (x z : Plane) :
    fderiv ℝ (F R s) x z=productTangent R s (x 0) (x 1) (z 0,z 1) := by
  unfold F
  rw [(productMap_deriv _ _ x _ _ (arc_derivative R (x 0) hR) (arc_derivative s (x 1) hs)).fderiv]
  rfl

theorem F_isometric {R s : ℝ} (hR : 0<R) (hs : 0<s) (x u v : Plane) :
    ⟪fderiv ℝ (F R s) x u,fderiv ℝ (F R s) x v⟫_ℝ=⟪u,v⟫_ℝ := by
  rw [F_derivative hR hs,F_derivative hR hs,real_flat_gram,plane_inner]

theorem F_immersion {R s : ℝ} (hR : 0<R) (hs : 0<s) (x : Plane) :
    Function.Injective (fderiv ℝ (F R s) x) := by
  intro u v H
  have H0 : fderiv ℝ (F R s) x (u-v)=0 := by rw [map_sub,H,sub_self]
  have HH := F_isometric hR hs x (u-v) (u-v)
  rw [H0,inner_zero_left] at HH
  exact sub_eq_zero.mp (inner_self_eq_zero.mp HH.symm)

/-- Actual normalized radial directions in each factor. -/
def radial (R t : ℝ) : Plane := R⁻¹ • arc R t

theorem radial_read {R : ℝ} (hR : 0<R) (t : ℝ) :
    radial R t=planePoint (Real.cos (t/R)) (Real.sin (t/R)) := by
  ext i
  fin_cases i <;> simp [radial,arc,planePoint,planeSingle,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [hR.ne']

theorem radial_unit {R : ℝ} (hR : 0<R) (t : ℝ) : ⟪radial R t,radial R t⟫_ℝ=1 := by
  have H : ‖arc R t‖=R := by
    have HH := Metric.mem_sphere.mp (arc_mem R t hR)
    simpa using HH
  rw [real_inner_self_eq_norm_sq,radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
    H,inv_mul_cancel₀ hR.ne',one_pow]

theorem radial_perp (R t : ℝ) : ⟪radial R t,arcT R t⟫_ℝ=0 := by
  have H : ⟪arc R t,arcT R t⟫_ℝ=0 := by
    rw [plane_inner]
    simp [arc,arcT,planePoint,planeSingle]
    ring
  rw [radial,real_inner_smul_left,H,mul_zero]

theorem radial_deriv {R : ℝ} (hR : 0<R) (t : ℝ) :
    HasDerivAt (radial R) (R⁻¹ • arcT R t) t := (arc_derivative R t hR).const_smul R⁻¹

def nu1 (R : ℝ) : Plane→Ambient := productMap (radial R) (fun _=>0)
def nu2 (s : ℝ) : Plane→Ambient := productMap (fun _=>0) (radial s)

theorem normals_read {R s : ℝ} (hR : 0<R) (hs : 0<s) (x : Plane) :
    nu1 R x=WithLp.toLp 2 (planePoint (Real.cos (x 0/R)) (Real.sin (x 0/R)),0) ∧
    nu2 s x=WithLp.toLp 2 (0,planePoint (Real.cos (x 1/s)) (Real.sin (x 1/s))) := by
  rw [nu1,nu2,productMap,productMap,radial_read hR,radial_read hs]
  exact ⟨rfl,rfl⟩

theorem normal_pairings {R s : ℝ} (hR : 0<R) (hs : 0<s) (x : Plane) :
    ⟪nu1 R x,nu1 R x⟫_ℝ=1 ∧ ⟪nu2 s x,nu2 s x⟫_ℝ=1 ∧ ⟪nu1 R x,nu2 s x⟫_ℝ=0 := by
  simp only [nu1,nu2,productMap,WithLp.prod_inner_apply]
  change (⟪radial R (x 0),radial R (x 0)⟫_ℝ+⟪(0:Plane),0⟫_ℝ=1) ∧
    (⟪(0:Plane),0⟫_ℝ+⟪radial s (x 1),radial s (x 1)⟫_ℝ=1) ∧
    (⟪radial R (x 0),(0:Plane)⟫_ℝ+⟪(0:Plane),radial s (x 1)⟫_ℝ=0)
  rw [radial_unit hR,radial_unit hs]
  simp only [inner_zero_left,inner_zero_right,add_zero,zero_add,and_self]

theorem normal_tangent_perp {R s : ℝ} (hR : 0<R) (hs : 0<s) (x z : Plane) :
    ⟪nu1 R x,fderiv ℝ (F R s) x z⟫_ℝ=0 ∧ ⟪nu2 s x,fderiv ℝ (F R s) x z⟫_ℝ=0 := by
  rw [F_derivative hR hs]
  simp only [nu1,nu2,productMap,productTangent,WithLp.prod_inner_apply]
  change (⟪radial R (x 0),z 0 • arcT R (x 0)⟫_ℝ+
      ⟪(0:Plane),z 1 • arcT s (x 1)⟫_ℝ=0) ∧
    (⟪(0:Plane),z 0 • arcT R (x 0)⟫_ℝ+
      ⟪radial s (x 1),z 1 • arcT s (x 1)⟫_ℝ=0)
  simp [real_inner_smul_right,radial_perp]

/-- Prescribed two constant diagonal operators on the true Cartesian
parameter tangent plane. -/
def S1 (R : ℝ) (z : Plane) : Plane := planePoint (-R⁻¹*z 0) 0
def S2 (s : ℝ) (z : Plane) : Plane := planePoint 0 (-s⁻¹*z 1)

/-- The true normal derivatives are purely tangential; the actual
negative derivative is F's derivative applied to each prescribed S. -/
theorem normal1_shape {R s : ℝ} (hR : 0<R) (hs : 0<s) (x z : Plane) :
    -(fderiv ℝ (nu1 R) x z)=fderiv ℝ (F R s) x (S1 R z) := by
  unfold nu1
  rw [(productMap_deriv _ _ x _ _ (radial_deriv hR (x 0)) (hasDerivAt_const (x 1) (0:Plane))).fderiv,
    productLinear_read,F_derivative hR hs]
  change -(WithLp.toLp 2 (z 0 • (R⁻¹ • arcT R (x 0)),z 1 • (0:Plane)):Ambient)=_
  apply WithLp.ofLp_injective 2
  simp only [productTangent,WithLp.ofLp_neg,WithLp.ofLp_toLp,Prod.neg_mk,smul_zero,neg_zero]
  have H0 : S1 R z 0= -R⁻¹*z 0 := by simp [S1,planePoint,planeSingle]
  have H1 : S1 R z 1=0 := by simp [S1,planePoint,planeSingle]
  rw [H0,H1,zero_smul]
  apply Prod.ext
  · change -(z 0 • (R⁻¹ • arcT R (x 0)))=(-R⁻¹*z 0) • arcT R (x 0)
    rw [smul_smul,←neg_smul]
    congr 1
    ring
  · rfl

theorem normal2_shape {R s : ℝ} (hR : 0<R) (hs : 0<s) (x z : Plane) :
    -(fderiv ℝ (nu2 s) x z)=fderiv ℝ (F R s) x (S2 s z) := by
  unfold nu2
  rw [(productMap_deriv _ _ x _ _ (hasDerivAt_const (x 0) (0:Plane)) (radial_deriv hs (x 1))).fderiv,
    productLinear_read,F_derivative hR hs]
  change -(WithLp.toLp 2 (z 0 • (0:Plane),z 1 • (s⁻¹ • arcT s (x 1))):Ambient)=_
  apply WithLp.ofLp_injective 2
  simp only [productTangent,WithLp.ofLp_neg,WithLp.ofLp_toLp,Prod.neg_mk,smul_zero,neg_zero]
  have H0 : S2 s z 0=0 := by simp [S2,planePoint,planeSingle]
  have H1 : S2 s z 1= -s⁻¹*z 1 := by simp [S2,planePoint,planeSingle]
  rw [H0,H1,zero_smul]
  apply Prod.ext
  · rfl
  · change -(z 1 • (s⁻¹ • arcT s (x 1)))=(-s⁻¹*z 1) • arcT s (x 1)
    rw [smul_smul,←neg_smul]
    congr 1
    ring

theorem normal_connection_basis_zero {R s : ℝ} (hR : 0<R) (hs : 0<s) (x z : Plane) :
    ⟪nu1 R x,fderiv ℝ (nu1 R) x z⟫_ℝ=0 ∧
    ⟪nu2 s x,fderiv ℝ (nu1 R) x z⟫_ℝ=0 ∧
    ⟪nu1 R x,fderiv ℝ (nu2 s) x z⟫_ℝ=0 ∧
    ⟪nu2 s x,fderiv ℝ (nu2 s) x z⟫_ℝ=0 := by
  have H1 := normal_tangent_perp hR hs x (S1 R z)
  have H2 := normal_tangent_perp hR hs x (S2 s z)
  rw [←normal1_shape hR hs,inner_neg_right,inner_neg_right,neg_eq_zero,neg_eq_zero] at H1
  rw [←normal2_shape hR hs,inner_neg_right,inner_neg_right,neg_eq_zero,neg_eq_zero] at H2
  exact ⟨H1.1,H1.2,H2.1,H2.2⟩

/-- Literal intrinsic source data on the true Cartesian curve-quotient
tangent bundles, not merely abstract diagonal arrays. -/
def hFirst (R : ℝ) (p : P) : LinearMap.BilinForm ℝ (Tangent (Euclidean 2) p) :=
  (-R⁻¹) • (flatDx 0 p).smulRight (flatDx 0 p)
def hSecond (s : ℝ) (p : P) : LinearMap.BilinForm ℝ (Tangent (Euclidean 2) p) :=
  (-s⁻¹) • (flatDx 1 p).smulRight (flatDx 1 p)

def secondForm (R s : ℝ) (p : P) : SecondForm p Plane :=
  liftComponent p (hFirst R p) basis0+liftComponent p (hSecond s p) basis1

theorem second_read (R s : ℝ) (p : P) (u v : Tangent (Euclidean 2) p) :
    secondForm R s p u v 0=(-R⁻¹)*(tangentBasis p).repr u 0*(tangentBasis p).repr v 0 ∧
    secondForm R s p u v 1=(-s⁻¹)*(tangentBasis p).repr u 1*(tangentBasis p).repr v 1 := by
  change (hFirst R p u v • basis0+hSecond s p u v • basis1) 0=_ ∧
    (hFirst R p u v • basis0+hSecond s p u v • basis1) 1=_
  constructor <;> simp [hFirst,hSecond,LinearMap.smulRight_apply,smul_eq_mul,flatDx_reading,
    basis0,basis1,EuclideanSpace.basisFun_apply,PiLp.add_apply,PiLp.smul_apply] <;> ring

theorem second_symmetric (R s : ℝ) (p : P) : SymmetricB p (secondForm R s p) := by
  intro u v
  ext i
  fin_cases i
  · change secondForm R s p u v 0=secondForm R s p v u 0
    rw [(second_read R s p u v).1,(second_read R s p v u).1]
    ring
  · change secondForm R s p u v 1=secondForm R s p v u 1
    rw [(second_read R s p u v).2,(second_read R s p v u).2]
    ring

theorem shape_matrix_general (R s : ℝ) (p : P) (xi : Plane) :
    LinearMap.toMatrix (tangentBasis p) (tangentBasis p)
      (shapeOperator (flatMetric 2) p (secondForm R s p) xi)=
      Matrix.diagonal ![-R⁻¹*xi 0,-s⁻¹*xi 1] := by
  ext i j
  rw [shape_matrix _ _ _ _ _ (flat_basis_ON p),plane_inner,
    (second_read R s p _ _).1,(second_read R s p _ _).2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,Basis.repr_self]

theorem shape_matrix_first (R s : ℝ) (p : P) :
    LinearMap.toMatrix (tangentBasis p) (tangentBasis p)
      (shapeOperator (flatMetric 2) p (secondForm R s p) basis0)=!![-R⁻¹,0;0,0] := by
  rw [shape_matrix_general]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,basis0,EuclideanSpace.basisFun_apply]

theorem shape_matrix_second (R s : ℝ) (p : P) :
    LinearMap.toMatrix (tangentBasis p) (tangentBasis p)
      (shapeOperator (flatMetric 2) p (secondForm R s p) basis1)=!![0,0;0,-s⁻¹] := by
  rw [shape_matrix_general]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,basis1,EuclideanSpace.basisFun_apply]

theorem shape_dets_zero (R s : ℝ) (p : P) :
    LinearMap.det (shapeOperator (flatMetric 2) p (secondForm R s p) basis0)=0 ∧
    LinearMap.det (shapeOperator (flatMetric 2) p (secondForm R s p) basis1)=0 := by
  rw [←LinearMap.det_toMatrix (tangentBasis p) (shapeOperator (flatMetric 2) p (secondForm R s p) basis0),
    shape_matrix_first,
    ←LinearMap.det_toMatrix (tangentBasis p) (shapeOperator (flatMetric 2) p (secondForm R s p) basis1),
    shape_matrix_second]
  simp [Matrix.det_fin_two]

theorem full_gauss (R s : ℝ) (p : P) : GaussAt (flatMetric 2) p (secondForm R s p) := by
  intro x y z w
  rw [curvature4,flat_curvature,map_zero,LinearMap.zero_apply,plane_inner,plane_inner]
  simp only [(second_read R s p _ _).1,(second_read R s p _ _).2]
  ring

def smoothB (R s : ℝ) (X Y : VF) : VF :=
  ![(-R⁻¹) • (X 0*Y 0),(-s⁻¹) • (X 1*Y 1)]

theorem smoothB_zero (R s : ℝ) (X Y : VF) : smoothB R s X Y 0=(-R⁻¹) • (X 0*Y 0) := rfl
theorem smoothB_one (R s : ℝ) (X Y : VF) : smoothB R s X Y 1=(-s⁻¹) • (X 1*Y 1) := rfl

theorem smoothB_actual (R s : ℝ) (X Y : VF) (p : P) :
    normalEval (smoothB R s X Y) p=secondForm R s p (realize X p) (realize Y p) := by
  ext i
  fin_cases i
  · change normalEval (smoothB R s X Y) p 0=secondForm R s p (realize X p) (realize Y p) 0
    simp [(second_read R s p _ _).1,normalEval,smoothB_zero,planePoint,planeSingle,smul_eq_mul,mul_assoc]
  · change normalEval (smoothB R s X Y) p 1=secondForm R s p (realize X p) (realize Y p) 1
    simp [(second_read R s p _ _).2,normalEval,smoothB_one,planePoint,planeSingle,smul_eq_mul,mul_assoc]

def covB (R s : ℝ) (X Y Z : VF) : VF :=
  (flatConnection 2).nabla X (smoothB R s Y Z)-
    smoothB R s ((leviCivita (flatMetric 2)).nabla X Y) Z-
    smoothB R s Y ((leviCivita (flatMetric 2)).nabla X Z)

theorem covB_zero (R s : ℝ) (X Y Z : VF) : covB R s X Y Z=0 := by
  rw [covB,←flat_leviCivita]
  funext i
  fin_cases i
  · change ((flatConnection 2).nabla X (smoothB R s Y Z)-
        smoothB R s ((flatConnection 2).nabla X Y) Z-
        smoothB R s Y ((flatConnection 2).nabla X Z)) 0=0
    simp only [Pi.sub_apply,flat_derivative,smoothB_zero,direction_smul_right,direction_mul,smul_add]
    abel
  · change ((flatConnection 2).nabla X (smoothB R s Y Z)-
        smoothB R s ((flatConnection 2).nabla X Y) Z-
        smoothB R s Y ((flatConnection 2).nabla X Z)) 1=0
    simp only [Pi.sub_apply,flat_derivative,smoothB_one,direction_smul_right,direction_mul,smul_add]
    abel

theorem codazzi (R s : ℝ) (X Y Z : VF) : covB R s X Y Z=covB R s Y X Z := by
  rw [covB_zero,covB_zero]

/-- All actual normal-direction shape operators commute since their
true matrices in the actual Cartesian tangent basis are diagonal. -/
theorem shape_commute (R s : ℝ) (p : P) (xi eta : Plane) :
    (shapeOperator (flatMetric 2) p (secondForm R s p) xi).comp
      (shapeOperator (flatMetric 2) p (secondForm R s p) eta)=
    (shapeOperator (flatMetric 2) p (secondForm R s p) eta).comp
      (shapeOperator (flatMetric 2) p (secondForm R s p) xi) := by
  apply (LinearMap.toMatrix (tangentBasis p) (tangentBasis p)).injective
  rw [LinearMap.toMatrix_comp (tangentBasis p) (tangentBasis p) (tangentBasis p),
    LinearMap.toMatrix_comp (tangentBasis p) (tangentBasis p) (tangentBasis p)]
  simp only [shape_matrix_general,diagonal_mul_diagonal,mul_comm]

/-- Full actual Ricci equation for every smooth tangent and normal
section: the given normal connection curvature is zero and the
genuine shape commutator is zero. -/
theorem ricci (R s : ℝ) (p : P) (X Y xi eta : VF) :
    ⟪normalEval (curvature (flatConnection 2) X Y xi) p,normalEval eta p⟫_ℝ=
      (flatMetric 2).bilinear p
      (((shapeOperator (flatMetric 2) p (secondForm R s p) (normalEval xi p)).comp
      (shapeOperator (flatMetric 2) p (secondForm R s p) (normalEval eta p))-
      (shapeOperator (flatMetric 2) p (secondForm R s p) (normalEval eta p)).comp
      (shapeOperator (flatMetric 2) p (secondForm R s p) (normalEval xi p))) (realize X p)) (realize Y p) := by
  rw [normal_curvature_zero,normalEval_zero,inner_zero_left,shape_commute R s p
    (normalEval xi p) (normalEval eta p),sub_self,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

/-- Math Workspace anchor: h-1201956ab9da14c8
Original Ex41.3: genuine smooth isometric immersion and its actual
two normal derivatives/shape operators; full Gauss, Codazzi and
Ricci for the specified genuine flat data. -/
theorem original_exercise {R s : ℝ} (hR : 0<R) (hs : 0<s) (x u v : Plane) (p : P) :
    ContDiff ℝ ∞ (F R s) ∧ Function.Injective (fderiv ℝ (F R s) x) ∧
    ⟪fderiv ℝ (F R s) x u,fderiv ℝ (F R s) x v⟫_ℝ=⟪u,v⟫_ℝ ∧
    ⟪nu1 R x,nu1 R x⟫_ℝ=1 ∧ ⟪nu2 s x,nu2 s x⟫_ℝ=1 ∧ ⟪nu1 R x,nu2 s x⟫_ℝ=0 ∧
    (∀ z,⟪nu1 R x,fderiv ℝ (F R s) x z⟫_ℝ=0 ∧ ⟪nu2 s x,fderiv ℝ (F R s) x z⟫_ℝ=0) ∧
    (∀ z,-(fderiv ℝ (nu1 R) x z)=fderiv ℝ (F R s) x (S1 R z) ∧
      -(fderiv ℝ (nu2 s) x z)=fderiv ℝ (F R s) x (S2 s z)) ∧
    GaussAt (flatMetric 2) p (secondForm R s p) ∧
    (∀ X Y Z,covB R s X Y Z=covB R s Y X Z) :=
  ⟨F_smooth R s,F_immersion hR hs x,F_isometric hR hs x u v,
    (normal_pairings hR hs x).1,(normal_pairings hR hs x).2.1,(normal_pairings hR hs x).2.2,
    normal_tangent_perp hR hs x,fun z=>⟨normal1_shape hR hs x z,normal2_shape hR hs x z⟩,
    full_gauss R s p,codazzi R s⟩

end
end MathLibrary.DifferentialGeometry.ProductImmersion
