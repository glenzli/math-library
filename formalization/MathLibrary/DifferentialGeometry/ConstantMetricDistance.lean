import MathLibrary.DifferentialGeometry.ConjugatePoints
import MathLibrary.DifferentialGeometry.GeodesicSpeed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.DifferentialGeometry.ConstantMetricDistance
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix MeasureTheory
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (point_x point_y plane_hasDeriv)

noncomputable section

structure MetricData where
  a : ℝ
  b : ℝ
  c : ℝ
  a_pos : 0<a
  c_pos : 0<c
  det_pos : b^2<a^2*c^2

variable (m : MetricData)

def secondScale : ℝ := Real.sqrt (m.c^2-(m.b/m.a)^2)

theorem secondScale_argument_pos : 0<m.c^2-(m.b/m.a)^2 := by
  have ha : 0<m.a^2 := sq_pos_of_pos m.a_pos
  apply (mul_pos_iff_of_pos_left ha).mp
  rw [mul_sub,div_pow]
  have he : m.a^2*(m.b^2/m.a^2)=m.b^2 := by field_simp [m.a_pos.ne']
  rw [he]
  linarith [m.det_pos]

theorem secondScale_pos : 0<secondScale m := Real.sqrt_pos.2 (secondScale_argument_pos m)

theorem secondScale_square : secondScale m ^ 2 = m.c^2-(m.b/m.a)^2 :=
  Real.sq_sqrt (le_of_lt (secondScale_argument_pos m))

/-- The genuine two-coordinate linear factor of the given positive
matrix. It is an invertible real linear map, used only to measure the
actual Euclidean norm of the transformed velocity. -/
def normTransform : Plane →L[ℝ] Plane :=
  ((m.a • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) +
    (m.b/m.a) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)).smulRight (planeSingle 0 1)) +
  ((secondScale m) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)).smulRight (planeSingle 1 1)

theorem normTransform_read (v : Plane) :
    normTransform m v=planePoint (m.a*v 0+(m.b/m.a)*v 1) (secondScale m*v 1) := by
  ext k
  fin_cases k <;> simp [normTransform,ContinuousLinearMap.smulRight_apply,planePoint,planeSingle]

theorem normTransform_injective : Function.Injective (normTransform m) := by
  intro v w h
  have h0 := congrArg (fun q : Plane => q 0) h
  have h1 := congrArg (fun q : Plane => q 1) h
  simp only [normTransform_read,point_x,point_y] at h0 h1
  have hy := mul_left_cancel₀ (secondScale_pos m).ne' h1
  rw [hy] at h0
  have hx := mul_left_cancel₀ m.a_pos.ne' (add_right_cancel h0)
  ext k
  fin_cases k <;> assumption

def weightedNorm (v : Plane) : ℝ := ‖normTransform m v‖

theorem weightedNorm_sq (v : Plane) :
    weightedNorm m v ^ 2 = m.a^2*(v 0)^2+2*m.b*(v 0)*(v 1)+m.c^2*(v 1)^2 := by
  rw [weightedNorm,EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two,normTransform_read,point_x,point_y,Real.norm_eq_abs,sq_abs]
  have hz := secondScale_square m
  have hcross : m.a*(m.b/m.a)=m.b := by field_simp [m.a_pos.ne']
  nlinarith [congrArg (fun r : ℝ => r*(v 1)^2) hz,
    congrArg (fun r : ℝ => r*(v 0)*(v 1)) hcross]

theorem weightedNorm_read (v : Plane) :
    weightedNorm m v = Real.sqrt (m.a^2*(v 0)^2+2*m.b*(v 0)*(v 1)+m.c^2*(v 1)^2) := by
  rw [← weightedNorm_sq]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

theorem weightedNorm_triangle (v w : Plane) :
    weightedNorm m (v+w)≤weightedNorm m v+weightedNorm m w := by
  simp only [weightedNorm,map_add]
  exact norm_add_le _ _

/-- Actual linear covector on the actual tangent space, the first row of
the metric factor. -/
def rowX (p : flatDomain 2) : Tangent Plane p →ₗ[ℝ] ℝ :=
  m.a • flatDx 0 p + (m.b/m.a) • flatDx 1 p

def rowY (p : flatDomain 2) : Tangent Plane p →ₗ[ℝ] ℝ :=
  secondScale m • flatDx 1 p

def constTensor (p : flatDomain 2) : TangentBilin (ι := Fin 2) p :=
  (rowX m p).smulRight (rowX m p)+(rowY m p).smulRight (rowY m p)

theorem constTensor_factor (p : flatDomain 2) (v w : Tangent Plane p) :
    constTensor m p v w =
      (m.a*flatDx 0 p v+(m.b/m.a)*flatDx 1 p v)*(m.a*flatDx 0 p w+(m.b/m.a)*flatDx 1 p w) +
      (secondScale m*flatDx 1 p v)*(secondScale m*flatDx 1 p w) := by
  simp [constTensor,rowX,rowY,smul_eq_mul]
  ring

theorem constTensor_read (p : flatDomain 2) (v w : Tangent Plane p) :
    constTensor m p v w = m.a^2*flatDx 0 p v*flatDx 0 p w +
      m.b*flatDx 0 p v*flatDx 1 p w +
      m.b*flatDx 1 p v*flatDx 0 p w +
      m.c^2*flatDx 1 p v*flatDx 1 p w := by
  rw [constTensor_factor]
  have hs := secondScale_square m
  have hcross : m.a*(m.b/m.a)=m.b := by field_simp [m.a_pos.ne']
  nlinarith [congrArg (fun r : ℝ => r*flatDx 1 p v*flatDx 1 p w) hs,
    congrArg (fun r : ℝ => r*flatDx 0 p v*flatDx 1 p w) hcross,
    congrArg (fun r : ℝ => r*flatDx 1 p v*flatDx 0 p w) hcross]

theorem constTensor_smooth : SmoothBilinField (constTensor m) := by
  rw [smooth_field_iff]
  intro e he i j
  let X := fun k x => m.a * coordinateCoeff (dFunction (targetCoordinate 0) (targetCoordinate 0).contMDiff) e he k x +
    (m.b/m.a) * coordinateCoeff (dFunction (targetCoordinate 1) (targetCoordinate 1).contMDiff) e he k x
  let Y := fun k x => secondScale m * coordinateCoeff (dFunction (targetCoordinate 1) (targetCoordinate 1).contMDiff) e he k x
  have hx (k : Fin 2) : ContDiffOn ℝ ∞ (X k) e.target := (contDiffOn_const.mul
    (dFunction_smooth (targetCoordinate 0).contMDiff e he k)).add (contDiffOn_const.mul
    (dFunction_smooth (targetCoordinate 1).contMDiff e he k))
  have hy (k : Fin 2) : ContDiffOn ℝ ∞ (Y k) e.target :=
    contDiffOn_const.mul (dFunction_smooth (targetCoordinate 1).contMDiff e he k)
  have H := ((hx i).mul (hx j)).add ((hy i).mul (hy j))
  apply H.congr
  intro x hx'
  rw [chartCoeff,dif_pos hx',matrix_apply,constTensor_factor]
  simp only [X,Y,flatDx,coordinateCoeff,dif_pos hx']

theorem constTensor_positive (p : flatDomain 2) (v : Tangent Plane p) (hv : v≠0) :
    0<constTensor m p v v := by
  rw [constTensor_factor,← sq,← sq]
  by_contra h
  have hy : flatDx 1 p v=0 := by
    have hzero : secondScale m*flatDx 1 p v=0 := by nlinarith [sq_nonneg (m.a*flatDx 0 p v+(m.b/m.a)*flatDx 1 p v)]
    exact (mul_eq_zero.mp hzero).resolve_left (secondScale_pos m).ne'
  have hx : flatDx 0 p v=0 := by
    have hzero : m.a*flatDx 0 p v+(m.b/m.a)*flatDx 1 p v=0 := by nlinarith [sq_nonneg (secondScale m*flatDx 1 p v)]
    rw [hy,mul_zero,add_zero] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left m.a_pos.ne'
  apply hv
  apply (tangentBasis p).repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply,← flatDx_reading]
  fin_cases i <;> assumption

/-- The actual positive-definite metric stated in the exercise. -/
def constMetric : Metric (flatDomain 2) where
  bilinear := constTensor m
  symmetric p v w := by rw [constTensor_read,constTensor_read]; ring
  positive := constTensor_positive m
  smooth := constTensor_smooth m

def constCoeff (i j : Fin 2) : ℝ :=
  if i=0 ∧ j=0 then m.a^2 else if i=1 ∧ j=1 then m.c^2 else m.b

theorem constMetric_coeff (i j : Fin 2) :
    metricCoeff (metricTensor (constMetric m)) i j = realScalar (constCoeff m i j) := by
  apply ContMDiffMap.ext
  intro p
  change constTensor m p (tangentBasis p i) (tangentBasis p j) = _
  rw [constTensor_read,realScalar_apply]
  simp only [flatDx_reading,Basis.repr_self,Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> simp [constCoeff]

theorem constMetric_compatible : MetricCompatible (flatConnection 2) (metricTensor (constMetric m)) := by
  apply (compatibility_iff _ _).mpr
  intro i j k
  rw [constMetric_coeff,lowered_formula,lowered_formula,flat_coeff]
  simp [realScalar,partial_smul,partial_one]

theorem constMetric_leviCivita : flatConnection 2 = leviCivita (constMetric m) :=
  (existsUnique_leviCivita (constMetric m)).unique ⟨flat_torsion,constMetric_compatible m⟩
    (leviCivita_properties _)

theorem constMetric_christoffel (k i j : Fin 2) : christoffel (constMetric m) k i j=0 := by
  rw [← leviCivita_coefficients,← constMetric_leviCivita,flat_coeff]
  rfl

theorem constMetric_line (p v : Plane) : IsGeodesic (constMetric m) (flatLine p v) := by
  rw [geodesic_equation]
  intro t k
  simp [flatLine_velocity,constMetric_christoffel]

theorem constMetric_speed {I : Opens ℝ} (γ : C1Curve (flatDomain 2) I) (t : ↥I) :
    speed (constMetric m) γ t=weightedNorm m (deriv γ.x t) := by
  rw [speed,speedSquared_actual]
  change Real.sqrt (constTensor m (point γ t) (curveVelocity γ t) (curveVelocity γ t))=_
  rw [constTensor_read,weightedNorm_read]
  simp only [flatDx_reading,velocity_reading]
  congr 1
  ring


/-- Any actual affinely parametrized geodesic through the same point
and with the same velocity follows the same straight line throughout
its connected actual domain. -/
theorem constMetric_unique_line {I : Opens ℝ} (γ : C2Curve (flatDomain 2) I)
    (hg : IsGeodesic (constMetric m) γ) (hI : (I:Set ℝ).OrdConnected)
    (t₀ : I) (t : I) :
    γ.x t = γ.x t₀+((t:ℝ)-t₀) • deriv γ.x t₀ := by
  have hG := (geodesic_equation (constMetric m) γ).mp hg
  ext k
  let f : ℝ→ℝ := fun r => γ.x r k
  have hf := (contDiffOn_piLp 2).mp γ.c2 k
  have hv := velocity_c1 γ k
  have hv₁ (r : I) : HasDerivAt f (deriv γ.x r k) r :=
    (EuclideanSpace.proj k : Euclidean 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (r:ℝ) (curve_hasDeriv γ.toC1Curve r)
  have hc : ∀ r∈I, deriv γ.x r k=deriv γ.x t₀ k := by
    obtain ⟨C,hC⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
      (hv.differentiableOn (by norm_num))
      (fun r hr => by simpa [constMetric_christoffel] using hG ⟨r,hr⟩ k)
    intro r hr
    rw [hC r hr,hC t₀ t₀.property]
  have hL (r : ℝ) : HasDerivAt (fun r => f t₀+(r-t₀)*deriv γ.x t₀ k) (deriv γ.x t₀ k) r := by
    convert (hasDerivAt_const r (f t₀)).add (((hasDerivAt_id' r).sub_const (t₀:ℝ)).mul_const (deriv γ.x t₀ k)) using 1
    ring
  have H := I.isOpen.eqOn_of_deriv_eq hI.isPreconnected
    (hf.differentiableOn (by norm_num))
    (fun r _ => (hL r).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(hv₁ ⟨r,hr⟩).deriv,hc r hr,(hL r).deriv])
    t₀.property (by simp [f]) t.property
  exact H

/-- Actual endpoint at time 1 of the entire real-line geodesic, with true
initial tangent vector read by the actual Cartesian tangent equivalence. -/
def constExp (p : flatDomain 2) (v : Tangent Plane p) : ↥(flatDomain 2) :=
  ⟨p.val + coordinateLinearEquiv coordinates_mem (coordinates_source p) v,by simp [flatDomain]⟩

theorem constExp_line (p : flatDomain 2) (v : Tangent Plane p) :
    let w := coordinateLinearEquiv coordinates_mem (coordinates_source p) v
    let γ := flatLine p.val w
    IsGeodesic (constMetric m) γ ∧ point γ.toC1Curve zeroTime=p ∧
      HEq (curveVelocity γ.toC1Curve zeroTime) v ∧
      (point γ.toC1Curve ⟨1,by simp [allTime]⟩)=constExp p v := by
  dsimp only
  let w := coordinateLinearEquiv coordinates_mem (coordinates_source p) v
  let γ := flatLine p.val w
  have hp : γ.x 0 = p.val := by simp [γ,flatLine]
  have hv : deriv γ.x 0=w := flatLine_velocity _ _ _
  have he := MathLibrary.DifferentialGeometry.GeodesicODE.actual_initial γ zeroTime p v hp hv
  refine ⟨constMetric_line m _ _,he.1,he.2,?_⟩
  apply Subtype.ext
  change p.val+(1:ℝ) • w=p.val+w
  rw [one_smul]

/-- Each true geodesic defined through time 0 and time 1 with the
prescribed initial point and tangent gives this same exponential value. -/
theorem constExp_unique {I : Opens ℝ} (γ : C2Curve (flatDomain 2) I)
    (hg : IsGeodesic (constMetric m) γ) (hI : (I:Set ℝ).OrdConnected)
    (h₀ : (0:ℝ)∈I) (h₁ : (1:ℝ)∈I) (p : flatDomain 2) (v : Tangent Plane p)
    (hp : point γ.toC1Curve ⟨0,h₀⟩=p)
    (hv : HEq (curveVelocity γ.toC1Curve ⟨0,h₀⟩) v) :
    point γ.toC1Curve ⟨1,h₁⟩=constExp p v := by
  have h := constMetric_unique_line m γ hg hI ⟨0,h₀⟩ ⟨1,h₁⟩
  subst p
  have hw := congrArg (coordinateLinearEquiv coordinates_mem
    (coordinates_source (point γ.toC1Curve ⟨0,h₀⟩))) (eq_of_heq hv)
  rw [curveVelocity,LinearEquiv.apply_symm_apply] at hw
  apply Subtype.ext
  change γ.x 1=γ.x 0+coordinateLinearEquiv coordinates_mem (coordinates_source (point γ.toC1Curve ⟨0,h₀⟩)) v
  rw [show γ.x 1=γ.x 0+(1-0:ℝ) • deriv γ.x 0 from h]
  rw [hw,sub_zero,one_smul]

/-- A closed positive-length C¹ piece with one-sided derivative at its
endpoints. ContDiffOn on the closed interval is used, not smoothness
beyond the interval and not C∞. Finite pieces can have unrelated
endpoint derivatives; the original curve values agree at shared points. -/
structure ClosedC1Piece (σ : ℝ → Plane) (l u : ℝ) where
  positive : l<u
  c1 : ContDiffOn ℝ 1 σ (Icc l u)

def closedSpeed (σ : ℝ → Plane) (l u t : ℝ) : ℝ :=
  weightedNorm m (derivWithin σ (Icc l u) t)

def closedLength (σ : ℝ → Plane) (l u : ℝ) : ℝ :=
  ∫ t in l..u, closedSpeed m σ l u t

def pieceCurve {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u) :
    C1Curve (flatDomain 2) ⟨Ioo l u,isOpen_Ioo⟩ where
  x := σ
  maps := fun _ _ => by simp [flatDomain]
  c1 := P.c1.mono Ioo_subset_Icc_self

/-- The integral really uses the source's true metric velocity on each
actual piece interior, with no two-sided derivative demanded at either end. -/
theorem closedSpeed_actual {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u)
    (t : ℝ) (ht : t∈Ioo l u) :
    closedSpeed m σ l u t = speed (constMetric m) (pieceCurve P) t := by
  rw [constMetric_speed m (pieceCurve P) ⟨t,ht⟩]
  unfold closedSpeed
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  rfl

/-- Endpoint choices cannot change the actual metric length integral. -/
theorem closedLength_actual {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u) :
    closedLength m σ l u = pathLength (constMetric m) (pieceCurve P) l u := by
  unfold closedLength pathLength
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne u] with t ht hmem
  rw [uIoc_of_le P.positive.le] at hmem
  exact closedSpeed_actual m P t ⟨hmem.1,lt_of_le_of_ne hmem.2 ht⟩

theorem piece_deriv_continuous {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u) :
    ContinuousOn (derivWithin σ (Icc l u)) (Icc l u) :=
  P.c1.continuousOn_derivWithin (uniqueDiffOn_Icc P.positive) (by norm_num)

theorem closedSpeed_continuous {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u) :
    ContinuousOn (closedSpeed m σ l u) (Icc l u) :=
  ((normTransform m).continuous.comp_continuousOn (piece_deriv_continuous P)).norm

theorem piece_deriv_transform {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u) :
    ∫ t in l..u, normTransform m (derivWithin σ (Icc l u) t) =
      normTransform m (σ u-σ l) := by
  have HC : ContinuousOn (normTransform m ∘ σ) (Icc l u) :=
    (normTransform m).continuous.comp_continuousOn P.c1.continuousOn
  have HD (t : ℝ) (ht : t∈Ioo l u) :
      HasDerivAt (normTransform m ∘ σ) (normTransform m (derivWithin σ (Icc l u) t)) t := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (normTransform m).hasFDerivAt.comp_hasDerivAt t
      (((P.c1.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num)).hasDerivAt)
  have HI : IntervalIntegrable (fun t => normTransform m (derivWithin σ (Icc l u) t)) volume l u := by
    exact ((normTransform m).continuous.comp_continuousOn (piece_deriv_continuous P)).intervalIntegrable_of_Icc P.positive.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.positive.le HC HD HI,map_sub]
  rfl

theorem closedLength_lower {σ : ℝ→Plane} {l u : ℝ} (P : ClosedC1Piece σ l u) :
    weightedNorm m (σ u-σ l) ≤ closedLength m σ l u := by
  unfold weightedNorm closedLength closedSpeed
  rw [← piece_deriv_transform m P]
  exact intervalIntegral.norm_integral_le_integral_norm P.positive.le

/-- Finite true subdivision, permitting arbitrary numbers of pieces and
distinct one-sided velocities at the joining times. -/
inductive C1Pieces (σ : ℝ→Plane) : ℝ → ℝ → Type
  | single (l : ℝ) : C1Pieces σ l l
  | cons {l u r : ℝ} : ClosedC1Piece σ l u → C1Pieces σ u r → C1Pieces σ l r

def pieceLengthSum {σ : ℝ→Plane} {l u : ℝ} : C1Pieces σ l u → ℝ
  | .single _ => 0
  | .cons (l:=l) (u:=u) P Q => closedLength m σ l u+pieceLengthSum Q

/-- Universal true length lower bound over each finite piecewise C¹ curve,
by the transformed integral norm inequality and telescoping displacements. -/
theorem pieceLengthSum_lower {σ : ℝ→Plane} {l u : ℝ} (P : C1Pieces σ l u) :
    weightedNorm m (σ u-σ l) ≤ pieceLengthSum m P := by
  induction P with
  | single => simp [weightedNorm,pieceLengthSum]
  | @cons l u r P Q ih =>
    change weightedNorm m (σ r-σ l) ≤ closedLength m σ l u+pieceLengthSum m Q
    rw [show σ r-σ l=(σ u-σ l)+(σ r-σ u) by abel]
    exact (weightedNorm_triangle m _ _).trans (add_le_add (closedLength_lower m P) ih)

def linePiece (p v : Plane) : ClosedC1Piece (fun t => p+t • v) 0 1 :=
  ⟨by norm_num,(contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn⟩

theorem linePiece_length (p v : Plane) :
    closedLength m (fun t => p+t • v) 0 1=weightedNorm m v := by
  unfold closedLength
  have H : EqOn (closedSpeed m (fun t => p+t • v) 0 1) (fun _ => weightedNorm m v) (Icc 0 1) := by
    intro t ht
    unfold closedSpeed
    have h := (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const v)
    have hd := h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht)
    change derivWithin (fun t : ℝ => p+t • v) (Icc 0 1) t=0+1 • v at hd
    rw [hd,one_smul,zero_add]
  rw [intervalIntegral.integral_congr (fun t ht => H (by rwa [uIcc_of_le zero_le_one] at ht)),
    intervalIntegral.integral_const]
  simp

/-- Actual set of lengths of all finite piecewise C¹ paths from p to q,
with arbitrary finite closed parameter intervals. -/
def lengthSet (p q : Plane) : Set ℝ :=
  {ℓ | ∃ σ : ℝ→Plane, ∃ l u : ℝ, ∃ P : C1Pieces σ l u,
    σ l=p ∧ σ u=q ∧ ℓ=pieceLengthSum m P}

def constDistance (p q : Plane) : ℝ := sInf (lengthSet m p q)

theorem lineLength_mem (p v : Plane) : weightedNorm m v∈lengthSet m p (p+v) := by
  let σ := fun t : ℝ => p+t • v
  let P : C1Pieces σ 0 1 := .cons (linePiece p v) (.single 1)
  refine ⟨σ,0,1,P,by simp [σ],by simp [σ],?_⟩
  change weightedNorm m v=closedLength m (fun t => p+t • v) 0 1+0
  rw [linePiece_length,add_zero]

/-- Math Workspace anchor: h-50ae442f3ead2532
Exact distance, the infimum of all genuine finite piecewise C¹ lengths,
with realization by an actual geodesic segment. -/
theorem constDistance_eq (p v : Plane) :
    constDistance m p (p+v) = weightedNorm m v := by
  have hmem := lineLength_mem m p v
  have hLower : ∀ ℓ∈lengthSet m p (p+v), weightedNorm m v≤ℓ := by
    rintro ℓ ⟨σ,l,u,P,hp,hq,rfl⟩
    have H := pieceLengthSum_lower m P
    rw [hp,hq,add_sub_cancel_left] at H
    exact H
  unfold constDistance
  exact le_antisymm (csInf_le ⟨weightedNorm m v,hLower⟩ hmem)
    (le_csInf ⟨weightedNorm m v,hmem⟩ hLower)

theorem constDistance_formula (p v : Plane) :
    constDistance m p (p+v) =
      Real.sqrt (m.a^2*(v 0)^2+2*m.b*(v 0)*(v 1)+m.c^2*(v 1)^2) := by
  rw [constDistance_eq,weightedNorm_read]

end
end MathLibrary.DifferentialGeometry.ConstantMetricDistance
