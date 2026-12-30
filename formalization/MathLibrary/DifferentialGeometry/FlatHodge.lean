import MathLibrary.DifferentialGeometry.ProjectiveNonmetric
import MathLibrary.DifferentialGeometry.ExteriorDerivative

namespace MathLibrary.DifferentialGeometry.FlatHodge
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.ConnectionExamples hiding J
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.AlternatingForms
open MathLibrary.DifferentialGeometry.ExteriorDerivative
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.CurvatureSymmetries

noncomputable section
abbrev S := Scalar wholeDomain
abbrev F := CoordinateConnection.Field wholeDomain

/-- Math Workspace anchor: h-c6616c99643f123c
The actual two coordinate functions on the entire Euclidean plane. -/
def X : S := wholeCoord 0
def Y : S := wholeCoord 1
def P : S := X * X * Y
def Q : S := X * Y * Y

theorem X_partial0 : partialD 0 X=1 := by simp [X,whole_partial_coord]
theorem X_partial1 : partialD 1 X=0 := by simp [X,whole_partial_coord]
theorem Y_partial0 : partialD 0 Y=0 := by simp [Y,whole_partial_coord]
theorem Y_partial1 : partialD 1 Y=1 := by simp [Y,whole_partial_coord]

theorem scalar_partial_sub (i : Fin 2) (f g : S) :
    partialD i (f-g)=partialD i f-partialD i g := by
  change (partialLinear i) (f-g) = (partialLinear i) f-(partialLinear i) g
  exact map_sub _ _ _

theorem scalar_partial_neg (i : Fin 2) (f : S) :
    partialD i (-f)= -partialD i f := by
  change (partialLinear i) (-f) = -(partialLinear i) f
  exact map_neg _ _

@[simp] theorem eval_nat (m : ℕ) (p : Whole) : (m:S) p=(m:ℝ) :=
  map_natCast (ContMDiffMap.evalRingHom p) m

@[simp] theorem partial_nat (i : Fin 2) (m : ℕ) : partialD i (m:S)=0 := by
  have h : (m:S) = (m:ℝ) • (1:S) := by
    apply ContMDiffMap.ext
    intro p
    simp [eval_nat,ContMDiffMap.coe_smul,smul_eq_mul]
  rw [h,partial_smul,partial_one,smul_zero]

@[simp] theorem eval_two (p : Whole) : (2:S) p=2 := eval_nat 2 p
@[simp] theorem eval_four (p : Whole) : (4:S) p=4 := eval_nat 4 p
@[simp] theorem partial_two (i : Fin 2) : partialD i (2:S)=0 := partial_nat i 2
@[simp] theorem partial_four (i : Fin 2) : partialD i (4:S)=0 := partial_nat i 4

theorem P_partial0 : partialD 0 P=2*X*Y := by
  simp only [P,partial_mul,X_partial0,Y_partial0,one_mul,mul_one,mul_zero,add_zero]
  ring

theorem P_partial1 : partialD 1 P=X*X := by
  simp [P,partial_mul,X_partial1,Y_partial1]

theorem Q_partial0 : partialD 0 Q=Y*Y := by
  simp [Q,partial_mul,X_partial0,Y_partial0]

theorem Q_partial1 : partialD 1 Q=2*X*Y := by
  simp only [Q,partial_mul,X_partial1,Y_partial1,zero_mul,mul_one,zero_add]
  ring

/-- The coordinate expression with the actual chart inverse is an actual
smooth function of the ambient Euclidean point. -/
def raw (f : S) : Plane → ℝ := chartFunction f

theorem raw_read (f : S) (p : Whole) : raw f (p:Plane)=f p := by
  unfold raw chartFunction
  change f ((coordinates wholeDomain).symm (coordinates wholeDomain p))=f p
  rw [(coordinates wholeDomain).left_inv (coordinates_source p)]

theorem raw_smooth (f : S) : ContDiff ℝ ∞ (raw f) := by
  rw [← contDiffOn_univ]
  simpa [raw,wholeDomain] using chartFunction_smooth f

theorem raw_partial (f : S) (i : Fin 2) (p : Whole) :
    fderiv ℝ (raw f) (p:Plane) (unitVec i) = partialD i f p := rfl

def ambientPoint (z : Plane) : Whole := ⟨z,by simp [wholeDomain]⟩

theorem raw_X (z : Plane) : raw X z=z 0 := by
  simpa [X,wholeCoord,ambientPoint] using raw_read X (ambientPoint z)

theorem raw_Y (z : Plane) : raw Y z=z 1 := by
  simpa [Y,wholeCoord,ambientPoint] using raw_read Y (ambientPoint z)

theorem raw_P (z : Plane) : raw P z=(z 0)^2*z 1 := by
  rw [show z=(ambientPoint z : Plane) by rfl,raw_read]
  simp [P,X,Y,wholeCoord,pow_two,ambientPoint]

theorem raw_Q (z : Plane) : raw Q z=z 0*(z 1)^2 := by
  rw [show z=(ambientPoint z : Plane) by rfl,raw_read]
  simp [Q,X,Y,wholeCoord,pow_two,ambientPoint,mul_assoc]

/-- Actual exterior form, not a pair of abstract coefficient variables. -/
def alpha : KForm (M:=Plane) (n:=2) 1 := planeForm (raw P) (raw Q)

theorem alpha_exact : alpha =
    planeForm (fun z => (z 0)^2*z 1) (fun z => z 0*(z 1)^2) := by
  rw [alpha,funext raw_P,funext raw_Q]

def q : S := Y*Y-X*X

theorem q_partial0 : partialD 0 q = -(2*X) := by
  rw [q,scalar_partial_sub]
  simp [partial_mul,X_partial0,Y_partial0]
  ring

theorem q_partial1 : partialD 1 q = 2*Y := by
  rw [q,scalar_partial_sub]
  simp [partial_mul,X_partial1,Y_partial1]
  ring

theorem exterior_alpha (z : Plane) :
    exterior alpha z = raw q z • wedgeTwo (dx0 z) (dy1 z) := by
  rw [alpha,plane_exterior_formula _ _ isOpen_univ (raw_smooth P).contDiffOn
    (raw_smooth Q).contDiffOn (mem_univ z)]
  change (fderiv ℝ (raw Q) (ambientPoint z : Plane) (unitVec 0) -
    fderiv ℝ (raw P) (ambientPoint z : Plane) (unitVec 1)) • _ = _
  rw [raw_partial,raw_partial,Q_partial0,P_partial1,
    show z=(ambientPoint z : Plane) by rfl,raw_read]
  rfl

theorem exterior_alpha_explicit (z : Plane) :
    exterior alpha z = ((z 1)^2-(z 0)^2) • wedgeTwo (dx0 z) (dy1 z) := by
  rw [exterior_alpha,show z=(ambientPoint z : Plane) by rfl,raw_read]
  simp [q,X,Y,wholeCoord,pow_two,ambientPoint]

/-- Reading actual one- and two-covectors on genuine smooth tangent fields. -/
def oneOn (u v : S) (Z : F) : S := u*Z 0+v*Z 1
def twoOn (u : S) (V W : F) : S := u*(V 0*W 1-V 1*W 0)

def wholeCov (u v : S) (p : Whole) : Tangent Plane p →ₗ[ℝ] ℝ :=
  u p • wholeDx 0 p+v p • wholeDx 1 p

theorem wholeDx_repr (i : Fin 2) (p : Whole) (v : Tangent Plane p) :
    wholeDx i p v=(tangentBasis p).repr v i := by
  rw [wholeDx_actual,dx_component,tangent_reading]

theorem oneOn_actual (u v : S) (Z : F) (p : Whole) :
    oneOn u v Z p = wholeCov u v p (realize Z p) := by
  simp [oneOn,wholeCov,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    wholeDx_repr,realize_coordinate]

theorem twoOn_actual (u : S) (V W : F) (p : Whole) :
    twoOn u V W p =
      (u p • wedgeTwo (wholeDx 0 p) (wholeDx 1 p)) ![realize V p,realize W p] := by
  simp [twoOn,wedgeTwo_apply,AlternatingMap.smul_apply,smul_eq_mul,
    wholeDx_repr,realize_coordinate]
  exact Or.inl (mul_comm _ _)

/-- Actual dual covariant derivative, with the genuine Euclidean Levi-Civita
connection D proved in the previous chapter, and the true Leibniz correction. -/
def covOne (u v : S) (A Z : F) : S :=
  direction A (oneOn u v Z)-oneOn u v (D.nabla A Z)

def covTwo (u : S) (A V W : F) : S :=
  direction A (twoOn u V W)-
  twoOn u (D.nabla A V) W-twoOn u V (D.nabla A W)

theorem actual_cartesian_lc : D=leviCivita wholeMetric := D_leviCivita

theorem cartesian_orthonormal (p : Whole) (i j : Fin 2) :
    wholeMetric.bilinear p (tangentBasis p i) (tangentBasis p j)=
      if i=j then 1 else 0 := by
  change (metricCoeff (metricTensor wholeMetric) i j) p = _
  rw [whole_metric_coeff]
  split_ifs <;> simp

theorem D_unit (i j : Fin 2) : D.nabla (unit i) (unit j)=0 := by
  funext k
  rw [D_formula,direction_unit_component]
  rfl

theorem covOne_units (u v : S) (i k : Fin 2) :
    covOne u v (unit i) (unit k)=if k=0 then partialD i u else partialD i v := by
  rw [covOne,D_unit]
  fin_cases k <;> simp [oneOn,unit,direction_unit]

theorem covTwo_00 (u : S) (i : Fin 2) :
    covTwo u (unit i) (unit 0) (unit 0)=0 := by
  simp [covTwo,D_unit,twoOn,unit,direction_unit]

theorem covTwo_11 (u : S) (i : Fin 2) :
    covTwo u (unit i) (unit 1) (unit 1)=0 := by
  simp [covTwo,D_unit,twoOn,unit,direction_unit]

theorem covTwo_01 (u : S) (i : Fin 2) :
    covTwo u (unit i) (unit 0) (unit 1)=partialD i u := by
  simp [covTwo,D_unit,twoOn,unit,direction_unit]

theorem covTwo_10 (u : S) (i : Fin 2) :
    covTwo u (unit i) (unit 1) (unit 0)= -partialD i u := by
  simp [covTwo,D_unit,twoOn,unit,direction_unit]
  exact (partialLinear i).map_neg u

/-- The signed orthonormal contraction of the true dual covariant derivative,
exactly (30.1) in the genuine flat orthonormal Cartesian frame. -/
def deltaOne (u v : S) : S :=
  -(covOne u v (unit 0) (unit 0)+covOne u v (unit 1) (unit 1))

def deltaTwo (u : S) (k : Fin 2) : S :=
  -(covTwo u (unit 0) (unit 0) (unit k)+covTwo u (unit 1) (unit 1) (unit k))

theorem deltaOne_formula (u v : S) :
    deltaOne u v= -(partialD 0 u+partialD 1 v) := by
  rw [deltaOne,covOne_units,covOne_units]
  simp

theorem deltaTwo_formula0 (u : S) : deltaTwo u 0=partialD 1 u := by
  rw [deltaTwo,covTwo_00,covTwo_10]
  simp

theorem deltaTwo_formula1 (u : S) : deltaTwo u 1= -partialD 0 u := by
  rw [deltaTwo,covTwo_01,covTwo_11]
  simp

theorem deltaAlpha : deltaOne P Q= -(4*X*Y) := by
  rw [deltaOne_formula,P_partial0,Q_partial1]
  ring

theorem deltaAlpha_value (z : Plane) : raw (deltaOne P Q) z= -4*(z 0)*(z 1) := by
  rw [deltaAlpha,show z=(ambientPoint z : Plane) by rfl,raw_read]
  simp [X,Y,wholeCoord,ambientPoint]

theorem dDelta0 : partialD 0 (deltaOne P Q)= -(4*Y) := by
  rw [deltaAlpha,scalar_partial_neg]
  simp [partial_mul,X_partial0,Y_partial0]

theorem dDelta1 : partialD 1 (deltaOne P Q)= -(4*X) := by
  rw [deltaAlpha,scalar_partial_neg]
  simp [partial_mul,X_partial1,Y_partial1]

/-- The actual differential of the computed scalar codifferential, in the
true Euclidean coordinate cotangent basis. -/
theorem d_delta_actual (z : Plane) :
    dFunction (raw (deltaOne P Q)) (raw_smooth (deltaOne P Q)).contMDiff z =
      abForm (raw (partialD 0 (deltaOne P Q))) (raw (partialD 1 (deltaOne P Q))) z := by
  rw [dFunction_coordinates (raw_smooth (deltaOne P Q)).contMDiff xy_mem (xy_source z)]
  simp only [Fin.sum_univ_two,xyChart,OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply,Function.comp_id,abForm,dx0,dy1]
  change fderiv ℝ (raw (deltaOne P Q)) (ambientPoint z : Plane) (unitVec 0) • _ +
    fderiv ℝ (raw (deltaOne P Q)) (ambientPoint z : Plane) (unitVec 1) • _ = _
  rw [raw_partial,raw_partial]
  rw [show z=(ambientPoint z : Plane) by rfl,raw_read,raw_read]
  rfl

theorem deltaD0 : deltaTwo q 0=2*Y := by rw [deltaTwo_formula0,q_partial1]
theorem deltaD1 : deltaTwo q 1=2*X := by rw [deltaTwo_formula1,q_partial0,neg_neg]

def dDeltaAlpha : KForm (M:=Plane) (n:=2) 1 :=
  planeForm (raw (partialD 0 (deltaOne P Q))) (raw (partialD 1 (deltaOne P Q)))

def deltaDAlpha : KForm (M:=Plane) (n:=2) 1 :=
  planeForm (raw (deltaTwo q 0)) (raw (deltaTwo q 1))

theorem d_deltaAlpha_explicit (z : Plane) :
    dDeltaAlpha z = planeForm (fun p => -4*p 1) (fun p => -4*p 0) z := by
  rw [dDeltaAlpha,dDelta0,dDelta1]
  have h (i : Fin 2) : raw (-(4*wholeCoord i)) = fun p => -4*p i := by
    funext z
    rw [show z=(ambientPoint z : Plane) by rfl,raw_read]
    simp [wholeCoord,ambientPoint]
  rw [show Y=wholeCoord 1 from rfl,show X=wholeCoord 0 from rfl,h,h]

theorem delta_dAlpha_explicit (z : Plane) :
    deltaDAlpha z = planeForm (fun p => 2*p 1) (fun p => 2*p 0) z := by
  rw [deltaDAlpha,deltaD0,deltaD1]
  have h (i : Fin 2) : raw (2*wholeCoord i) = fun p => 2*p i := by
    funext z
    rw [show z=(ambientPoint z : Plane) by rfl,raw_read]
    simp [wholeCoord,ambientPoint]
  rw [show Y=wholeCoord 1 from rfl,show X=wholeCoord 0 from rfl,h,h]

def hodgeAlpha : KForm (M:=Plane) (n:=2) 1 := fun p => dDeltaAlpha p+deltaDAlpha p

theorem raw_add (u v : S) (z : Plane) : raw (u+v) z=raw u z+raw v z := rfl

theorem planeForm_add (u v f g : S) (z : Plane) :
    planeForm (raw u) (raw v) z + planeForm (raw f) (raw g) z =
      planeForm (raw (u+f)) (raw (v+g)) z := by
  ext w
  simp [planeForm,abForm,raw_add,add_smul,LinearMap.add_apply,LinearMap.smul_apply]
  ring

theorem hodge_components :
    partialD 0 (deltaOne P Q)+deltaTwo q 0= -(2*Y) ∧
    partialD 1 (deltaOne P Q)+deltaTwo q 1= -(2*X) := by
  rw [dDelta0,dDelta1,deltaD0,deltaD1]
  constructor <;> ring

theorem hodge_alpha (z : Plane) :
    hodgeAlpha z=planeForm (fun p => -2*p 1) (fun p => -2*p 0) z := by
  rw [hodgeAlpha,dDeltaAlpha,deltaDAlpha,planeForm_add,(hodge_components).1,(hodge_components).2]
  have h (i : Fin 2) : raw (-(2*wholeCoord i)) = fun p => -2*p i := by
    funext z
    rw [show z=(ambientPoint z : Plane) by rfl,raw_read]
    simp [wholeCoord,ambientPoint]
  rw [show Y=wholeCoord 1 from rfl,show X=wholeCoord 0 from rfl,h,h]

def negativeLaplace (f : S) : S :=
  -(partialD 0 (partialD 0 f)+partialD 1 (partialD 1 f))

theorem negativeLaplace_P : negativeLaplace P= -(2*Y) := by
  rw [negativeLaplace,P_partial0,P_partial1]
  simp [partial_mul,X_partial0,X_partial1,Y_partial0]

theorem negativeLaplace_Q : negativeLaplace Q= -(2*X) := by
  rw [negativeLaplace,Q_partial0,Q_partial1]
  simp [partial_mul,X_partial1,Y_partial0,Y_partial1]

theorem hodge_is_component_negative_laplace (z : Plane) :
    hodgeAlpha z = planeForm (raw (negativeLaplace P)) (raw (negativeLaplace Q)) z := by
  rw [hodgeAlpha,dDeltaAlpha,deltaDAlpha,planeForm_add,(hodge_components).1,
    (hodge_components).2,negativeLaplace_P,negativeLaplace_Q]

end
end MathLibrary.DifferentialGeometry.FlatHodge
