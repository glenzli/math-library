import MathLibrary.DifferentialGeometry.ConformalCurvature
import MathLibrary.DifferentialGeometry.PuncturedConeMetric
import MathLibrary.DifferentialGeometry.PuncturedPlaneForm
import MathLibrary.DifferentialGeometry.FlatJacobi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.AddCircle

namespace MathLibrary.DifferentialGeometry.PolarHolonomy
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff BigOperators Matrix Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.PuncturedConeMetric (puncturedDomain radius radial radial_sq radial_pos radius_smooth eastPoint)
open MathLibrary.DifferentialGeometry.PuncturedPlaneForm (circle circle_mem circle_smooth circle_deriv circle_endpoints circle_radius circle_x circle_y coeffP coeffQ radiusSq)
open MathLibrary.DifferentialGeometry.ConformalCurvature (partialD_neg)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
section General
variable {U : Opens Plane} [Nonempty ↥U]

/-- The actual Euclidean metric on any open subdomain, via actual
Cartesian coordinate differentials on its curve-quotient tangent fibers. -/
def cartDx (i : Fin 2) (p : U) : Cotangent Plane p :=
  dFunction (targetCoordinate i) (targetCoordinate i).contMDiff p

theorem cartDx_read (i : Fin 2) (p : U) (v : Tangent Plane p) :
    cartDx i p v=(tangentBasis p).repr v i := targetCoordinate_differential p v i

def cartTensor (p : U) : TangentBilin (ι:=Fin 2) p :=
  ∑ i, (cartDx i p).smulRight (cartDx i p)

theorem cartTensor_read (p : U) (v w : Tangent Plane p) :
    cartTensor p v w=(tangentBasis p).repr v 0*(tangentBasis p).repr w 0+
      (tangentBasis p).repr v 1*(tangentBasis p).repr w 1 := by
  simp [cartTensor,smul_eq_mul,cartDx_read,Fin.sum_univ_two]

theorem cartTensor_matrix (p : U) :
    matrixOf (cartTensor p) coordinates_mem (coordinates_source p)=1 := by
  ext i j
  rw [matrix_apply]
  change cartTensor p (tangentBasis p i) (tangentBasis p j)=_
  fin_cases i <;> fin_cases j <;> simp [cartTensor_read,Basis.repr_self]

omit [Nonempty ↥U] in
theorem cartTensor_smooth : SmoothBilinField (cartTensor (U:=U)) := by
  rw [smooth_field_iff]
  intro e he i j
  have H : ContDiffOn ℝ ∞ (fun x => ∑ l : Fin 2,
      coordinateCoeff (dFunction (targetCoordinate l) (targetCoordinate l).contMDiff) e he i x *
      coordinateCoeff (dFunction (targetCoordinate l) (targetCoordinate l).contMDiff) e he j x) e.target := by
    exact ContDiffOn.sum (fun l _ => (dFunction_smooth (targetCoordinate l).contMDiff e he i).mul
      (dFunction_smooth (targetCoordinate l).contMDiff e he j))
  apply H.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply]
  simp only [cartTensor,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul,cartDx,
    coordinateCoeff,dif_pos hx]

def cartMetric : Metric U where
  bilinear := cartTensor
  symmetric p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [cartTensor_matrix]; exact Matrix.PosDef.one)).1
  positive p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [cartTensor_matrix]; exact Matrix.PosDef.one)).2
  smooth := cartTensor_smooth

theorem cart_matrix (i j : Fin 2) :
    metricMatrix (cartMetric (U:=U)) i j=if i=j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  change cartTensor p (tangentBasis p i) (tangentBasis p j)=_
  fin_cases i <;> fin_cases j <;> simp [cartTensor_read,Basis.repr_self]

theorem cart_christoffel (k i j : Fin 2) : christoffel (cartMetric (U:=U)) k i j=0 := by
  rw [christoffel_formula]
  have H (a b : Fin 2) : metricCoeff (metricTensor (cartMetric (U:=U))) a b=if a=b then 1 else 0 :=
    cart_matrix a b
  fin_cases i <;> fin_cases j <;> simp [H,Fin.sum_univ_two]

theorem cart_coeff (k i j : Fin 2) : coefficients (leviCivita (cartMetric (U:=U))) k i j=0 := by
  rw [leviCivita_coefficients,cart_christoffel]

theorem cart_nabla (X Y : CoordinateConnection.Field U) (k : Fin 2) :
    (leviCivita (cartMetric (U:=U))).nabla X Y k=direction X (Y k) := by
  rw [nabla_formula]
  simp [connectionFormula,cart_coeff]

/-- A rotation is represented by its actual smooth real cosine and sine
functions. Unit norm is always verified, not an implicit assumption. -/
abbrev Pair (U : Opens Plane) := Scalar U × Scalar U

def pairNorm (A : Pair U) : Scalar U := A.1^2+A.2^2

def pairMul (A B : Pair U) : Pair U :=
  (A.1*B.1-A.2*B.2,A.2*B.1+A.1*B.2)

def pairConj (A : Pair U) : Pair U := (A.1,-A.2)

def pairOne : Pair U := (1,0)

omit [Nonempty ↥U] in
theorem pairMul_norm (A B : Pair U) : pairNorm (pairMul A B)=pairNorm A*pairNorm B := by
  unfold pairNorm pairMul
  dsimp only
  ring

omit [Nonempty ↥U] in
theorem pairConj_norm (A : Pair U) : pairNorm (pairConj A)=pairNorm A := by
  unfold pairNorm pairConj
  dsimp only
  ring

omit [Nonempty ↥U] in
theorem pairOne_norm : pairNorm (pairOne (U:=U))=1 := by simp [pairOne,pairNorm]

/-- The derivative component represented by d(angle) for a rotating
unit frame, using actual derivatives of smooth scalars. -/
def angular (A : Pair U) (i : Fin 2) : Scalar U :=
  A.1*partialD i A.2-A.2*partialD i A.1

theorem partial_sub (i : Fin 2) (f g : Scalar U) :
    partialD i (f-g)=partialD i f-partialD i g := map_sub (partialLinear i) f g

theorem angular_mul (A B : Pair U) (i : Fin 2) :
    angular (pairMul A B) i=angular A i*pairNorm B+pairNorm A*angular B i := by
  unfold angular pairMul pairNorm
  dsimp only
  rw [partial_add,partial_sub]
  simp only [partial_mul]
  ring

theorem angular_conj (A : Pair U) (i : Fin 2) :
    angular (pairConj A) i= -angular A i := by
  simp only [angular,pairConj,partialD_neg]
  ring

theorem angular_one (i : Fin 2) : angular (pairOne (U:=U)) i=0 := by
  simp [angular,pairOne]

def pairNat (A : Pair U) : ℕ→Pair U
  | 0 => pairOne
  | n+1 => pairMul (pairNat A n) A

def pairInt (A : Pair U) : ℤ→Pair U
  | .ofNat n => pairNat A n
  | .negSucc n => pairConj (pairNat A (n+1))

omit [Nonempty ↥U] in
theorem pairNat_norm (A : Pair U) (h : pairNorm A=1) (n : ℕ) :
    pairNorm (pairNat A n)=1 := by
  induction n with
  | zero => exact pairOne_norm
  | succ n ih => rw [pairNat,pairMul_norm,ih,h,one_mul]

omit [Nonempty ↥U] in
theorem pairInt_norm (A : Pair U) (h : pairNorm A=1) (m : ℤ) :
    pairNorm (pairInt A m)=1 := by
  cases m with
  | ofNat n => exact pairNat_norm A h n
  | negSucc n => rw [pairInt,pairConj_norm,pairNat_norm A h]

theorem angular_nat (A : Pair U) (h : pairNorm A=1) (n : ℕ) (i : Fin 2) :
    angular (pairNat A n) i=(n:ℝ) • angular A i := by
  induction n with
  | zero => simp [pairNat,angular_one]
  | succ n ih =>
    rw [pairNat,angular_mul,ih,h,pairNat_norm A h,one_mul,mul_one,Nat.cast_succ,add_smul,one_smul]

theorem angular_int (A : Pair U) (h : pairNorm A=1) (m : ℤ) (i : Fin 2) :
    angular (pairInt A m) i=(m:ℝ) • angular A i := by
  cases m with
  | ofNat n => simpa [pairInt] using angular_nat A h n i
  | negSucc n =>
    rw [pairInt,angular_conj,angular_nat A h,Int.cast_negSucc,neg_smul]

omit [Nonempty ↥U] in
/-- Every unit pair really has a real angle representative at each
point, although the representative need not be globally smooth. -/
theorem pair_angle_exists (A : Pair U) (h : pairNorm A=1) (p : U) :
    ∃ θ : ℝ, A.1 p=Real.cos θ ∧ A.2 p=Real.sin θ := by
  let z : ℂ := (A.1 p:ℂ)+(A.2 p:ℂ)*Complex.I
  have Hzr : z.re=A.1 p := by simp [z]
  have Hzi : z.im=A.2 p := by simp [z]
  have Hn : ‖z‖=1 := by
    have H := Complex.sq_norm z
    rw [Complex.normSq_apply,Hzr,Hzi] at H
    have HA := congrArg (fun f : Scalar U => f p) h
    change A.1 p^2+A.2 p^2=1 at HA
    nlinarith [norm_nonneg z]
  have Hne : z≠0 := by
    intro H
    rw [H,norm_zero] at Hn
    norm_num at Hn
  refine ⟨Complex.arg z,?_⟩
  constructor
  · rw [Complex.cos_arg Hne,Hzr,Hn,div_one]
  · rw [Complex.sin_arg,Hzi,Hn,div_one]

/-- Genuine orthonormal oriented frame given by the two columns of the
rotation. The determinant and orthonormality are separately verified. -/
def frame (A : Pair U) (i : Fin 2) : CoordinateConnection.Field U :=
  fun j => if i=0 then (if j=0 then A.1 else A.2) else (if j=0 then -A.2 else A.1)

omit [Nonempty ↥U] in
theorem frame_orientation (A : Pair U) (h : pairNorm A=1) (p : U) :
    frame A 0 0 p*frame A 1 1 p-frame A 0 1 p*frame A 1 0 p=1 := by
  have H := congrArg (fun f : Scalar U => f p) h
  change A.1 p^2+A.2 p^2=1 at H
  simp [frame]
  nlinarith

theorem frame_orthonormal (A : Pair U) (h : pairNorm A=1) (p : U) (i j : Fin 2) :
    (cartMetric (U:=U)).bilinear p (realize (frame A i) p) (realize (frame A j) p)=
      if i=j then 1 else 0 := by
  change cartTensor p _ _=_
  rw [cartTensor_read]
  simp only [realize_coordinate]
  have H := congrArg (fun f : Scalar U => f p) h
  change A.1 p^2+A.2 p^2=1 at H
  fin_cases i <;> fin_cases j <;> simp [frame] <;> nlinarith

def connectionForm (A : Pair U) (p : U) : Cotangent Plane p :=
  angular A 0 p • dx coordinates_mem (coordinates_source p) 0+
    angular A 1 p • dx coordinates_mem (coordinates_source p) 1

theorem connectionForm_basis (A : Pair U) (p : U) (i : Fin 2) :
    connectionForm A p (tangentBasis p i)=angular A i p := by
  fin_cases i <;> simp [connectionForm,tangentBasis,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,dx_on_basis]

theorem connectionForm_read (A : Pair U) (p : U) (v : Tangent Plane p) :
    connectionForm A p v=angular A 0 p*(tangentBasis p).repr v 0+
      angular A 1 p*(tangentBasis p).repr v 1 := by
  simp [connectionForm,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx,tangentBasis]

/-- This is the actual connection one-form, not just a prescribed
covector: it is the actual Levi-Civita derivative paired with the
second frame vector on the actual tangent space. -/
theorem connectionForm_actual (A : Pair U) (p : U) (X : CoordinateConnection.Field U) :
    connectionForm A p (realize X p)=(cartMetric (U:=U)).bilinear p
      (realize ((leviCivita (cartMetric (U:=U))).nabla X (frame A 0)) p)
      (realize (frame A 1) p) := by
  change _=cartTensor p _ _
  rw [connectionForm_read,cartTensor_read]
  simp only [realize_coordinate,cart_nabla]
  simp [angular,direction,Fin.sum_univ_two,frame,ContMDiffMap.coe_add,ContMDiffMap.coe_mul,
    ContMDiffMap.coe_sub]
  ring

theorem connectionForm_smooth (A : Pair U) : SmoothOneForm (connectionForm A) := by
  rw [smooth_iff_cover]
  intro p
  refine ⟨coordinates U,coordinates_mem,coordinates_source p,?_⟩
  intro i
  have H := chartFunction_smooth (angular A i)
  rw [← coordinates_target] at H
  apply H.congr
  intro x hx
  simp only [coordinateCoeff,dif_pos hx]
  change connectionForm A ((coordinates U).symm x) (tangentBasis ((coordinates U).symm x) i)=_
  rw [connectionForm_basis]
  rfl

theorem connectionForm_cartesian (p : U) : connectionForm (pairOne (U:=U)) p=0 := by
  simp [connectionForm,angular_one]

theorem connectionForm_rotated (A : Pair U) (h : pairNorm A=1) (m : ℤ) (p : U) :
    connectionForm (pairInt A m) p=(m:ℝ) • connectionForm A p := by
  apply (tangentBasis p).ext
  intro i
  rw [connectionForm_basis,LinearMap.smul_apply,connectionForm_basis,angular_int A h]
  simp [ContMDiffMap.coe_smul]

omit [Nonempty ↥U] in
/-- Verify that multiplication of the smooth pairs really is the angular
rotation by nθ in every real angle representative, with no global angle
required. Negative rotation uses the actual conjugate. -/
theorem pairNat_reads (A : Pair U) (n : ℕ) (p : U) (θ : ℝ)
    (hc : A.1 p=Real.cos θ) (hs : A.2 p=Real.sin θ) :
    (pairNat A n).1 p=Real.cos ((n:ℝ)*θ) ∧
    (pairNat A n).2 p=Real.sin ((n:ℝ)*θ) := by
  induction n with
  | zero => simp [pairNat,pairOne]
  | succ n ih =>
    rw [pairNat]
    obtain ⟨Hc,Hs⟩ := ih
    have he : ((n+1:ℕ):ℝ)*θ=(n:ℝ)*θ+θ := by push_cast; ring
    simp only [pairMul,ContMDiffMap.coe_add,ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Hc,Hs,hc,hs,he,
      Real.cos_add,Real.sin_add,and_self]

omit [Nonempty ↥U] in
theorem pairInt_reads (A : Pair U) (m : ℤ) (p : U) (θ : ℝ)
    (hc : A.1 p=Real.cos θ) (hs : A.2 p=Real.sin θ) :
    (pairInt A m).1 p=Real.cos ((m:ℝ)*θ) ∧
    (pairInt A m).2 p=Real.sin ((m:ℝ)*θ) := by
  cases m with
  | ofNat n => simpa [pairInt] using pairNat_reads A n p θ hc hs
  | negSucc n =>
    obtain ⟨Hc,Hs⟩ := pairNat_reads A (n+1) p θ hc hs
    have he : ((Int.negSucc n:ℤ):ℝ)*θ= -(((n+1:ℕ):ℝ)*θ) := by push_cast; ring
    simp only [pairInt,pairConj,ContMDiffMap.coe_neg,Pi.neg_apply,Hc,Hs,
      he,Real.cos_neg,Real.sin_neg,and_self]

end General

section Punctured
variable {U : Opens Plane} [Nonempty ↥U]
variable (hU : (U:Set Plane)⊆(puncturedDomain:Set Plane))

/-- The genuine radial length, restricted to an arbitrary actual open
subdomain of the punctured plane (in particular every annulus). -/
def radScalar (hU : (U:Set Plane)⊆(puncturedDomain:Set Plane)) : Scalar U :=
  ⟨fun p => radius (p:Plane),by
    rw [← contMDiffOn_univ]
    exact radius_smooth.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
      (fun p _ => hU p.property)⟩

omit [Nonempty ↥U] in
theorem radScalar_pos (p : U) : 0<radScalar hU p :=
  radial_pos ⟨p,hU p.property⟩

omit [Nonempty ↥U] in
theorem radScalar_sq (p : U) : radScalar hU p^2=((p:Plane) 0)^2+((p:Plane) 1)^2 :=
  radial_sq ⟨p,hU p.property⟩

def radInv (hU : (U:Set Plane)⊆(puncturedDomain:Set Plane)) : Scalar U :=
  ⟨fun p => (radScalar hU p)⁻¹,(radScalar hU).contMDiff.inv₀ (fun p => (radScalar_pos hU p).ne')⟩

def radialPair (hU : (U:Set Plane)⊆(puncturedDomain:Set Plane)) : Pair U :=
  (targetCoordinate 0*radInv hU,targetCoordinate 1*radInv hU)

omit [Nonempty ↥U] in
theorem radialPair_read (p : U) :
    (radialPair hU).1 p=(p:Plane) 0/radius (p:Plane) ∧
    (radialPair hU).2 p=(p:Plane) 1/radius (p:Plane) := by
  constructor <;> rfl

omit [Nonempty ↥U] in
theorem radialPair_norm : pairNorm (radialPair hU)=1 := by
  apply ContMDiffMap.ext
  intro p
  change ((p:Plane) 0*(radScalar hU p)⁻¹)^2+
    ((p:Plane) 1*(radScalar hU p)⁻¹)^2=1
  field_simp [(radScalar_pos hU p).ne']
  rw [radScalar_sq hU p]

/-- The previously verified genuine punctured-plane dθ formula in the
actual coordinate cotangent fibers of any open subdomain. -/
def etaForm (p : U) : Cotangent Plane p :=
  coeffP (p:Plane) • dx coordinates_mem (coordinates_source p) 0+
    coeffQ (p:Plane) • dx coordinates_mem (coordinates_source p) 1

theorem etaForm_basis (p : U) (i : Fin 2) :
    etaForm p (tangentBasis p i)=if i=0 then coeffP (p:Plane) else coeffQ (p:Plane) := by
  fin_cases i <;> simp [etaForm,tangentBasis,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx_on_basis]

theorem radial_angular (p : U) (i : Fin 2) :
    angular (radialPair hU) i p=if i=0 then coeffP (p:Plane) else coeffQ (p:Plane) := by
  simp only [angular,radialPair,partial_mul,targetCoordinate_partial]
  fin_cases i <;>
    simp [ContMDiffMap.coe_add,ContMDiffMap.coe_mul,ContMDiffMap.coe_sub,targetCoordinate,coeffP,coeffQ,
      radInv]
  all_goals
    have H := radScalar_sq hU p
    change (radScalar hU p)^2=radiusSq (p:Plane) at H
    rw [← H]
    field_simp [(radScalar_pos hU p).ne']
    ring

theorem radial_connectionForm (p : U) : connectionForm (radialPair hU) p=etaForm p := by
  apply (tangentBasis p).ext
  intro i
  rw [connectionForm_basis,radial_angular hU p,etaForm_basis]

theorem winding_connectionForm (m : ℤ) (p : U) :
    connectionForm (pairInt (radialPair hU) m) p-connectionForm (pairOne (U:=U)) p=
      (m:ℝ) • etaForm p := by
  rw [connectionForm_cartesian,sub_zero,connectionForm_rotated _ (radialPair_norm hU) m p,
    radial_connectionForm hU p]

/-- All circles of radius ρ, with the standard positive direction.
The curve is genuine, smooth, and its tangent is computed by its true
ordinary derivative in Cartesian coordinates. -/
def centeredCircle (ρ : ℝ) (t : ℝ) : Plane := ρ • circle t

theorem centeredCircle_smooth (ρ : ℝ) : ContDiff ℝ ∞ (centeredCircle ρ) :=
  circle_smooth.const_smul ρ

theorem centeredCircle_deriv (ρ t : ℝ) :
    HasDerivAt (centeredCircle ρ) (ρ • planePoint (-Real.sin t) (Real.cos t)) t :=
  (circle_deriv t).const_smul ρ

theorem centeredCircle_xy (ρ t : ℝ) :
    centeredCircle ρ t 0=ρ*Real.cos t ∧ centeredCircle ρ t 1=ρ*Real.sin t := by
  simp [centeredCircle,circle_x,circle_y]

theorem centeredCircle_radiusSq (ρ t : ℝ) : radiusSq (centeredCircle ρ t)=ρ^2 := by
  obtain ⟨H₀,H₁⟩ := centeredCircle_xy ρ t
  rw [radiusSq,H₀,H₁]
  calc
    _ = ρ^2*(Real.sin t^2+Real.cos t^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem centeredCircle_radius (ρ t : ℝ) (hρ : 0<ρ) : radius (centeredCircle ρ t)=ρ := by
  change Real.sqrt (radiusSq (centeredCircle ρ t))=ρ
  rw [centeredCircle_radiusSq,Real.sqrt_sq hρ.le]

theorem centeredCircle_endpoints (ρ : ℝ) : centeredCircle ρ (2*Real.pi)=centeredCircle ρ 0 := by
  rw [centeredCircle,centeredCircle,circle_endpoints]

def loopCurve (ρ : ℝ) (hloop : ∀ t, centeredCircle ρ t∈U) : C1Curve U (⊤:Opens ℝ) where
  x := centeredCircle ρ
  maps t _ := hloop t
  c1 := ((centeredCircle_smooth ρ).of_le (by simp)).contDiffOn

def loopTime (t : ℝ) : ↥(⊤:Opens ℝ) := ⟨t,by simp⟩

theorem loop_velocity (ρ : ℝ) (hloop : ∀ t, centeredCircle ρ t∈U) (t : ℝ) :
    (tangentBasis (point (loopCurve ρ hloop) (loopTime t))).repr
      (curveVelocity (loopCurve ρ hloop) (loopTime t)) 0= -ρ*Real.sin t ∧
    (tangentBasis (point (loopCurve ρ hloop) (loopTime t))).repr
      (curveVelocity (loopCurve ρ hloop) (loopTime t)) 1=ρ*Real.cos t := by
  rw [velocity_reading,velocity_reading]
  change deriv (centeredCircle ρ) t 0= _ ∧ deriv (centeredCircle ρ) t 1=_
  rw [(centeredCircle_deriv ρ t).deriv]
  simp [planePoint,planeSingle]

theorem loop_eta (ρ : ℝ) (hρ : 0<ρ) (hloop : ∀ t, centeredCircle ρ t∈U) (t : ℝ) :
    etaForm (point (loopCurve ρ hloop) (loopTime t))
      (curveVelocity (loopCurve ρ hloop) (loopTime t))=1 := by
  obtain ⟨V₀,V₁⟩ := loop_velocity ρ hloop t
  simp only [etaForm,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx,Basis.dualBasis_apply]
  change coeffP (centeredCircle ρ t) * _ + coeffQ (centeredCircle ρ t) * _=_
  rw [show (coordBasis coordinates_mem (coordinates_source (point (loopCurve ρ hloop) (loopTime t)))).repr
      (curveVelocity (loopCurve ρ hloop) (loopTime t)) 0= -ρ*Real.sin t from V₀,
    show (coordBasis coordinates_mem (coordinates_source (point (loopCurve ρ hloop) (loopTime t)))).repr
      (curveVelocity (loopCurve ρ hloop) (loopTime t)) 1=ρ*Real.cos t from V₁]
  obtain ⟨H₀,H₁⟩ := centeredCircle_xy ρ t
  rw [coeffP,coeffQ,H₀,H₁,centeredCircle_radiusSq]
  field_simp [hρ.ne']
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The true integral of the connection difference on a genuine loop. -/
theorem winding_integral (ρ : ℝ) (hρ : 0<ρ) (hloop : ∀ t, centeredCircle ρ t∈U) (m : ℤ) :
    (∫ t in (0:ℝ)..2*Real.pi,
      (connectionForm (pairInt (radialPair hU) m) (point (loopCurve ρ hloop) (loopTime t))-
       connectionForm (pairOne (U:=U)) (point (loopCurve ρ hloop) (loopTime t)))
       (curveVelocity (loopCurve ρ hloop) (loopTime t)))=2*Real.pi*(m:ℝ) := by
  simp only [winding_connectionForm hU,LinearMap.smul_apply,smul_eq_mul,loop_eta ρ hρ hloop,mul_one,
    intervalIntegral.integral_const,sub_zero]

/-- Exactness obstruction uses the genuine derivative of a real smooth
function on the actual annulus (not a multivalued angle derivative). -/
theorem winding_exact_iff (ρ : ℝ) (hρ : 0<ρ) (hloop : ∀ t, centeredCircle ρ t∈U) (m : ℤ) :
    (∃ f : Scalar U, ∀ p : U, dFunction f f.contMDiff p=
      connectionForm (pairInt (radialPair hU) m) p-connectionForm (pairOne (U:=U)) p) ↔ m=0 := by
  constructor
  · rintro ⟨f,Hf⟩
    have HP (p : U) (i : Fin 2) : partialD i f p=
      (m:ℝ)*(if i=0 then coeffP (p:Plane) else coeffQ (p:Plane)) := by
      rw [partial_actual,Hf,winding_connectionForm hU,LinearMap.smul_apply,smul_eq_mul,etaForm_basis]
    let γ := loopCurve ρ hloop
    have HD (t : ℝ) : HasDerivAt (alongScalar γ f) (m:ℝ) t := by
      have HD := alongScalar_deriv γ f (loopTime t)
      have he : (∑ i, deriv γ.x t i * partialD i f (point γ (loopTime t)))=(m:ℝ) := by
        rw [Fin.sum_univ_two,HP,HP]
        change deriv (centeredCircle ρ) t 0*((m:ℝ)*coeffP (centeredCircle ρ t))+
          deriv (centeredCircle ρ) t 1*((m:ℝ)*coeffQ (centeredCircle ρ t))=_
        obtain ⟨H₀,H₁⟩ := centeredCircle_xy ρ t
        rw [(centeredCircle_deriv ρ t).deriv,coeffP,coeffQ,H₀,H₁,centeredCircle_radiusSq]
        simp [planePoint,planeSingle]
        field_simp [hρ.ne']
        linear_combination (m:ℝ) * (Real.sin_sq_add_cos_sq t)
      change HasDerivAt (alongScalar γ f)
        (∑ i, deriv γ.x t i * partialD i f (point γ (loopTime t))) t at HD
      rwa [he] at HD
    have HI : IntervalIntegrable (fun _ : ℝ => (m:ℝ)) volume 0 (2*Real.pi) := continuous_const.intervalIntegrable _ _
    have HC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => HD t) HI
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at HC
    change 2*Real.pi*(m:ℝ)=chartFunction f (centeredCircle ρ (2*Real.pi))-chartFunction f (centeredCircle ρ 0) at HC
    rw [centeredCircle_endpoints,sub_self] at HC
    have Hm : (m:ℝ)=0 := (mul_eq_zero.mp HC).resolve_left (by positivity)
    exact_mod_cast Hm
  · intro hm
    subst m
    refine ⟨0,fun p=>?_⟩
    rw [winding_connectionForm hU]
    apply (tangentBasis p).ext
    intro i
    rw [← partial_actual,partial_zero]
    simp

/-- Since the actual Cartesian connection has zero coefficients, the
true covariant derivative of every actual along-section is its ordinary
Cartesian component derivative. -/
theorem cart_parallel_component {I : Opens ℝ} (γ : C1Curve U I) (V : AlongField γ)
    (t : ↥I) (i : Fin 2) :
    covComponent (leviCivita (cartMetric (U:=U))) γ V t i=deriv (alongCoord γ V.toFun i) t := by
  simp [covComponent,cart_coeff]

theorem cart_parallel_constant (ρ : ℝ) (hloop : ∀ t, centeredCircle ρ t∈U)
    (v : Plane) :
    let γ := loopCurve ρ hloop
    let V := fieldFromComponents γ (fun i _=>v i) (fun _=>contDiffOn_const)
    ∀ t : ↥(⊤:Opens ℝ), ∀ i, covComponent (leviCivita (cartMetric (U:=U))) γ V t i=0 := by
  dsimp only
  intro t i
  rw [cart_parallel_component]
  change deriv (alongCoord (loopCurve ρ hloop) (sectionFromComponents _ (fun i _=>v i)) i) t=_
  rw [component_deriv]
  simp

theorem cart_parallel_returns (ρ : ℝ) (hloop : ∀ t, centeredCircle ρ t∈U)
    (V : AlongField (loopCurve ρ hloop))
    (hV : ∀ t : ↥(⊤:Opens ℝ), ∀ i,
      covComponent (leviCivita (cartMetric (U:=U))) (loopCurve ρ hloop) V t i=0) :
    (∀ i, alongCoord (loopCurve ρ hloop) V.toFun i (2*Real.pi)=
      alongCoord (loopCurve ρ hloop) V.toFun i 0) ∧
    point (loopCurve ρ hloop) (loopTime (2*Real.pi))=point (loopCurve ρ hloop) (loopTime 0) := by
  constructor
  · intro i
    let f := alongCoord (loopCurve ρ hloop) V.toFun i
    have HD (t : ℝ) : HasDerivAt f 0 t := by
      have H := hV (loopTime t) i
      rw [cart_parallel_component] at H
      have HH : DifferentiableAt ℝ f t := ((V.c1 i).contDiffAt (by simp)).differentiableAt (by norm_num)
      exact H ▸ HH.hasDerivAt
    have HI : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 (2*Real.pi) := continuous_const.intervalIntegrable _ _
    have HC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>HD t) HI
    have he : f (2*Real.pi)-f 0=0 := by simpa using HC.symm
    exact sub_eq_zero.mp he
  · apply Subtype.ext
    exact centeredCircle_endpoints ρ

/-- Whole-turn relative angles represent the identity rotation. -/
theorem winding_turn_zero (m : ℤ) :
    ((-(2*Real.pi*(m:ℝ)):ℝ):AddCircle (2*Real.pi))=0 := by
  rw [show -(2*Real.pi*(m:ℝ))=(-m) • (2*Real.pi) by simp [zsmul_eq_mul]; ring,
    AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]

end Punctured

/-- A genuine annulus with arbitrary positive radial width; its middle
circle is an actual smooth closed curve inside the same open domain. -/
def annulus (a b : ℝ) : Opens Plane :=
  ⟨{p | a<radius p ∧ radius p<b}, by
    have H : Continuous radius := by unfold radius; fun_prop
    exact (isOpen_lt continuous_const H).inter (isOpen_lt H continuous_const)⟩

theorem annulus_punctured (a b : ℝ) (ha : 0≤a) : (annulus a b:Set Plane)⊆(puncturedDomain:Set Plane) := by
  intro p hp
  change p≠0
  intro h
  subst p
  change a<radius 0 ∧ radius 0<b at hp
  simp [radius] at hp
  linarith [hp.1]

theorem annulus_circle (a b : ℝ) (ha : 0≤a) (hab : a<b) (t : ℝ) :
    centeredCircle ((a+b)/2) t∈annulus a b := by
  have hρ : 0<(a+b)/2 := by linarith
  change a<radius (centeredCircle ((a+b)/2) t) ∧ radius (centeredCircle ((a+b)/2) t)<b
  rw [centeredCircle_radius _ _ hρ]
  constructor <;> linarith

theorem punctured_circle (ρ : ℝ) (hρ : 0<ρ) (t : ℝ) :
    centeredCircle ρ t∈puncturedDomain := by
  intro hh
  have H := centeredCircle_radius ρ t hρ
  rw [hh] at H
  simp [radius] at H
  linarith


section Relative
variable {U : Opens Plane} [Nonempty ↥U]
variable (hU : (U:Set Plane)⊆(puncturedDomain:Set Plane))

omit [Nonempty ↥U] in
theorem loop_radial_frame_angle (ρ : ℝ) (hρ : 0<ρ) (hloop : ∀ t, centeredCircle ρ t∈U) (t : ℝ) :
    (radialPair hU).1 (point (loopCurve ρ hloop) (loopTime t))=Real.cos t ∧
    (radialPair hU).2 (point (loopCurve ρ hloop) (loopTime t))=Real.sin t := by
  obtain ⟨H₁,H₂⟩ := radialPair_read hU (point (loopCurve ρ hloop) (loopTime t))
  obtain ⟨H₀,H₃⟩ := centeredCircle_xy ρ t
  change _=centeredCircle ρ t 0/radius (centeredCircle ρ t) at H₁
  change _=centeredCircle ρ t 1/radius (centeredCircle ρ t) at H₂
  rw [centeredCircle_radius ρ t hρ,H₀,mul_div_cancel_left₀ _ hρ.ne'] at H₁
  rw [centeredCircle_radius ρ t hρ,H₃,mul_div_cancel_left₀ _ hρ.ne'] at H₂
  exact ⟨H₁,H₂⟩

/-- In the moving frame, the actual constant Cartesian parallel vector
has real angular reading φ−m t. This follows from the actual inner
products of the true tangent sections; the vector is not itself rotating. -/
theorem actual_relative_angle (ρ : ℝ) (hρ : 0<ρ) (hloop : ∀ t, centeredCircle ρ t∈U)
    (φ t : ℝ) (m : ℤ) :
    let γ := loopCurve ρ hloop
    let p := point γ (loopTime t)
    let V := sectionFromComponents γ (fun i _ => planePoint (Real.cos φ) (Real.sin φ) i) (loopTime t)
    let A := pairInt (radialPair hU) m
    (cartMetric (U:=U)).bilinear p V (realize (frame A 0) p)=Real.cos (φ-(m:ℝ)*t) ∧
    (cartMetric (U:=U)).bilinear p V (realize (frame A 1) p)=Real.sin (φ-(m:ℝ)*t) := by
  dsimp only
  obtain ⟨H₀,H₁⟩ := loop_radial_frame_angle hU ρ hρ hloop t
  obtain ⟨Hc,Hs⟩ := pairInt_reads (radialPair hU) m (point (loopCurve ρ hloop) (loopTime t)) t H₀ H₁
  constructor
  · change cartTensor _ _ _=_
    rw [cartTensor_read,section_component,section_component,realize_coordinate,realize_coordinate]
    simp [frame,planePoint,planeSingle,Hc,Hs,Real.cos_sub]
  · change cartTensor _ _ _=_
    rw [cartTensor_read,section_component,section_component,realize_coordinate,realize_coordinate]
    simp [frame,planePoint,planeSingle,Hc,Hs,Real.sin_sub]
    ring

theorem radial_circle_integral (ρ : ℝ) (hρ : 0<ρ) (hloop : ∀ t, centeredCircle ρ t∈U) :
    (∫ t in (0:ℝ)..2*Real.pi,
      connectionForm (radialPair hU) (point (loopCurve ρ hloop) (loopTime t))
        (curveVelocity (loopCurve ρ hloop) (loopTime t)))=2*Real.pi := by
  simp only [radial_connectionForm hU,loop_eta ρ hρ hloop,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

end Relative

local instance puncturedNonempty : Nonempty ↥puncturedDomain := ⟨eastPoint⟩

/-- Math Workspace anchor: h-920f574749a3e032
Original Ex18.1: the genuine radial frame on the punctured Euclidean
plane has the genuine dθ connection form and the real period 2π.
The actual Cartesian parallel section nevertheless returns unchanged
at the same point (equivalently the angle −2π is zero mod 2π). -/
theorem radial_frame_holonomy (ρ : ℝ) (hρ : 0<ρ) :
    (∀ p : ↥puncturedDomain,
      connectionForm (radialPair (U:=puncturedDomain) (Subset.rfl)) p=etaForm p) ∧
    (∫ t in (0:ℝ)..2*Real.pi,
      connectionForm (radialPair (U:=puncturedDomain) (Subset.rfl))
        (point (loopCurve ρ (punctured_circle ρ hρ)) (loopTime t))
        (curveVelocity (loopCurve ρ (punctured_circle ρ hρ)) (loopTime t)))=2*Real.pi ∧
    (∀ (V : AlongField (loopCurve ρ (punctured_circle ρ hρ))),
       (∀ t : ↥(⊤:Opens ℝ), ∀ i,
        covComponent (leviCivita (cartMetric (U:=puncturedDomain)))
          (loopCurve ρ (punctured_circle ρ hρ)) V t i=0) →
       ∀ i, alongCoord (loopCurve ρ (punctured_circle ρ hρ)) V.toFun i (2*Real.pi)=
        alongCoord (loopCurve ρ (punctured_circle ρ hρ)) V.toFun i 0) ∧
    ((-(2*Real.pi):ℝ):AddCircle (2*Real.pi))=0 := by
  refine ⟨radial_connectionForm (U:=puncturedDomain) Subset.rfl,
    radial_circle_integral (U:=puncturedDomain) Subset.rfl ρ hρ (punctured_circle ρ hρ),
    fun V H => (cart_parallel_returns ρ (punctured_circle ρ hρ) V H).1,?_⟩
  simp

theorem annulus_nonempty (a b : ℝ) (ha : 0≤a) (hab : a<b) :
    Nonempty ↥(annulus a b) :=
  ⟨⟨centeredCircle ((a+b)/2) 0,annulus_circle a b ha hab 0⟩⟩

/-- Math Workspace anchor: h-d94771864b610eab
Original Ex18.4: the actual integer-wound frame difference on the
annulus, exact period, global real primitive iff m=0, and unchanged
rotation modulo a whole turn. Nonempty is guaranteed by annulus_nonempty. -/
theorem annulus_winding_holonomy (a b : ℝ) (ha : 0≤a) (hab : a<b)
    [Nonempty ↥(annulus a b)] (m : ℤ) :
    let hU := annulus_punctured a b ha
    let A := radialPair (U:=annulus a b) hU
    let ρ := (a+b)/2
    let γ := loopCurve ρ (annulus_circle a b ha hab)
    (∀ p : ↥(annulus a b), connectionForm (pairInt A m) p-
      connectionForm pairOne p=(m:ℝ) • etaForm p) ∧
    (∫ t in (0:ℝ)..2*Real.pi, (connectionForm (pairInt A m) (point γ (loopTime t))-
      connectionForm pairOne (point γ (loopTime t))) (curveVelocity γ (loopTime t)))=
        2*Real.pi*(m:ℝ) ∧
    ((∃ f : Scalar (annulus a b), ∀ p : ↥(annulus a b), dFunction f f.contMDiff p=
      connectionForm (pairInt A m) p-connectionForm pairOne p) ↔ m=0) ∧
    ((-(2*Real.pi*(m:ℝ)):ℝ):AddCircle (2*Real.pi))=0 := by
  dsimp only
  have hρ : 0<(a+b)/2 := by linarith
  exact ⟨winding_connectionForm (annulus_punctured a b ha) m,
    winding_integral (annulus_punctured a b ha) _ hρ (annulus_circle a b ha hab) m,
    winding_exact_iff (annulus_punctured a b ha) _ hρ (annulus_circle a b ha hab) m,
    winding_turn_zero m⟩

end
end MathLibrary.DifferentialGeometry.PolarHolonomy
