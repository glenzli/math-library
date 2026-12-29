import MathLibrary.DifferentialGeometry.ConnectionCurvature
import MathLibrary.DifferentialGeometry.LeviCivita
import MathLibrary.DifferentialGeometry.PolarMetrics

namespace MathLibrary.DifferentialGeometry.ConnectionExamples
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature

noncomputable section

/-- The actual entire Euclidean plane, as the open coordinate domain. -/
def wholeDomain : Opens Plane := ⊤
abbrev Whole := ↥wholeDomain
def zeroPoint : Whole := ⟨0,by simp [wholeDomain]⟩
instance wholeNonempty : Nonempty Whole := ⟨zeroPoint⟩

def embedding (p : Whole) : Plane := p.val

theorem embedding_smooth :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ embedding := contMDiff_subtype_val

def wholeCoord (i : Fin 2) : Scalar wholeDomain :=
  ⟨fun p => (p : Plane) i,
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

theorem whole_partial_coord (i j : Fin 2) :
    partialD i (wholeCoord j) = if i = j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  have h : chartFunction (wholeCoord j) = (fun x : Plane => x j) := by
    funext x
    have hx : x ∈ (coordinates wholeDomain).target := by simp [coordinates_target,wholeDomain]
    change ((coordinates wholeDomain).symm x : Plane) j = x j
    rw [← coordinates_apply ((coordinates wholeDomain).symm x),(coordinates wholeDomain).right_inv hx]
  change fderiv ℝ (chartFunction (wholeCoord j)) (p : Plane) _ = _
  rw [h]
  change fderiv ℝ (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) (p : Plane)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases hij : i = j <;> simp [hij,eq_comm]

def wholeDx (i : Fin 2) (p : Whole) : Tangent Plane p →ₗ[ℝ] ℝ :=
  dFunction (wholeCoord i) (wholeCoord i).contMDiff p

theorem wholeDx_basis (i j : Fin 2) (p : Whole) :
    wholeDx i p (tangentBasis p j) = if i = j then 1 else 0 := by
  rw [wholeDx,← partial_actual,whole_partial_coord]
  by_cases hij : i = j <;> simp [eq_comm,hij]

theorem wholeDx_actual (i : Fin 2) (p : Whole) :
    wholeDx i p = dx coordinates_mem (coordinates_source p) i := by
  apply (tangentBasis p).ext
  intro j
  rw [wholeDx_basis]
  exact (dx_on_basis coordinates_mem (coordinates_source p) i j).symm

def wholeTensor (p : Whole) : TangentBilin (ι := Fin 2) p :=
  ∑ i, (wholeDx i p).smulRight (wholeDx i p)

theorem wholeTensor_reading (p : Whole) (v w : Tangent Plane p) :
    wholeTensor p v w = ∑ i, wholeDx i p v * wholeDx i p w := by
  simp [wholeTensor,LinearMap.smulRight_apply,smul_eq_mul]

/-- Exact true Euclidean metric pullback by the actual inclusion. -/
theorem wholeTensor_euclidean (p : Whole) (v w : Tangent Plane p) :
    wholeTensor p v w = euclideanField (embedding p) (differential embedding embedding_smooth v)
      (differential embedding embedding_smooth w) := by
  have h (a : Tangent Plane p) :
      coordinateLinearEquiv xy_mem (xy_source (embedding p)) (differential embedding embedding_smooth a) =
        coordinateLinearEquiv coordinates_mem (coordinates_source p) a := by
    rw [differential_linear_coordinate_formula embedding_smooth coordinates_mem
      (coordinates_source p) xy_mem (xy_source (embedding p))]
    have hF : xyChart ∘ embedding ∘ (coordinates wholeDomain).symm = id := by
      funext x
      change (↑((coordinates wholeDomain).symm x) : Plane) = x
      rw [← coordinates_apply ((coordinates wholeDomain).symm x), (coordinates wholeDomain).right_inv]
      simp [coordinates_target,wholeDomain]
    rw [hF,fderiv_id]
    rfl
  rw [wholeTensor_reading,euclidean_reading]
  simp [Fin.sum_univ_two,wholeDx_actual,dx0,dy1,dx_component,h]

theorem wholeTensor_matrix (p : Whole) :
    matrixOf (wholeTensor p) coordinates_mem (coordinates_source p) = 1 := by
  ext i j
  rw [matrix_apply]
  change wholeTensor p (tangentBasis p i) (tangentBasis p j) = _
  simp only [wholeTensor_reading,wholeDx_basis,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

theorem wholeTensor_smooth : SmoothBilinField wholeTensor := by
  rw [smooth_field_iff]
  intro e he i j
  have H : ContDiffOn ℝ ∞ (fun x => ∑ l : Fin 2,
      coordinateCoeff (dFunction (wholeCoord l) (wholeCoord l).contMDiff) e he i x *
      coordinateCoeff (dFunction (wholeCoord l) (wholeCoord l).contMDiff) e he j x) e.target := by
    exact ContDiffOn.sum (fun l _ => (dFunction_smooth (wholeCoord l).contMDiff e he i).mul
      (dFunction_smooth (wholeCoord l).contMDiff e he j))
  apply H.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,wholeTensor_reading]
  simp only [wholeDx,coordinateCoeff,dif_pos hx]

/-- The genuine constant Euclidean metric on all of R². -/
def wholeMetric : Metric wholeDomain where
  bilinear := wholeTensor
  symmetric p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [wholeTensor_matrix]; exact Matrix.PosDef.one)).1
  positive p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [wholeTensor_matrix]; exact Matrix.PosDef.one)).2
  smooth := wholeTensor_smooth

theorem whole_metric_coeff (i j : Fin 2) :
    metricCoeff (metricTensor wholeMetric) i j = if i = j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  change wholeTensor p (tangentBasis p i) (tangentBasis p j) = _
  unfold tangentBasis
  rw [← matrix_apply _ coordinates_mem (coordinates_source p),wholeTensor_matrix]
  by_cases hij : i = j <;> simp [hij,Matrix.one_apply]

theorem whole_pairing (Y Z : VField wholeDomain) :
    pairing (metricTensor wholeMetric) Y Z = Y 0*Z 0 + Y 1*Z 1 := by
  simp [pairing,Fin.sum_univ_two,whole_metric_coeff]

/-- The actual flat coordinate derivative D. -/
def D : Connection wholeDomain := ofCoefficients 0

theorem D_formula (X Y : VField wholeDomain) (k : Fin 2) :
    D.nabla X Y k = direction X (Y k) := by
  simp [D,connectionFormula]

theorem D_coeff : coefficients D = 0 := ofCoefficients_coefficients 0

theorem D_torsion : TorsionFree D := by
  apply (torsion_iff D).mpr
  rw [D_coeff]
  intro i j k
  rfl

theorem D_metric : MetricCompatible D (metricTensor wholeMetric) := by
  apply (compatibility_iff _ _).mpr
  intro i j k
  rw [whole_metric_coeff,lowered_formula,lowered_formula,D_coeff]
  by_cases h : j=k <;> simp [h]

theorem D_leviCivita : D = leviCivita wholeMetric :=
  (existsUnique_leviCivita wholeMetric).unique ⟨D_torsion,D_metric⟩ (leviCivita_properties wholeMetric)

/-- Actual smooth scalar constant. -/
def constant (a : ℝ) : Scalar wholeDomain := ContMDiffMap.const a

@[simp] theorem constant_zero : constant 0 = 0 := rfl

/-- The actual field rotation, corresponding to +π/2 in the true coordinate
basis. -/
def J (Y : VField wholeDomain) : VField wholeDomain :=
  fun k => if k=0 then -Y 1 else Y 0

@[simp] theorem J0 (Y : VField wholeDomain) : J Y 0 = -Y 1 := rfl
@[simp] theorem J1 (Y : VField wholeDomain) : J Y 1 = Y 0 := rfl

theorem J_unit0 : J (unit (U := wholeDomain) 0) = unit 1 := by
  funext k
  fin_cases k <;> simp [J]

theorem J_unit1 : J (unit (U := wholeDomain) 1) = -unit 0 := by
  funext k
  fin_cases k <;> simp [J]

private theorem J_coordinate0 (Y : VField wholeDomain) (p : Whole) :
    realize (J Y) p = -Y 1 p • tangentBasis p 0 + Y 0 p • tangentBasis p 1 := by
  simp [realize,Fin.sum_univ_two,ContMDiffMap.coe_neg]

/-- Actual pointwise rotation on the true curve-class tangent space. -/
def JFiber (p : Whole) : Tangent Plane p →ₗ[ℝ] Tangent Plane p :=
  (tangentBasis p).constr ℝ (fun i => if i = 0 then tangentBasis p 1 else -tangentBasis p 0)

theorem JFiber_unit0 (p : Whole) : JFiber p (tangentBasis p 0) = tangentBasis p 1 := by
  simp [JFiber]

theorem JFiber_unit1 (p : Whole) : JFiber p (tangentBasis p 1) = -tangentBasis p 0 := by
  simp [JFiber]

theorem JFiber_realize (Y : VField wholeDomain) (p : Whole) :
    JFiber p (realize Y p) = realize (J Y) p := by
  rw [J_coordinate0]
  simp [realize,Fin.sum_univ_two,JFiber_unit0,JFiber_unit1,smul_neg,neg_smul,add_comm]

theorem J_skew (Y Z : VField wholeDomain) :
    pairing (metricTensor wholeMetric) (J Y) Z = -pairing (metricTensor wholeMetric) Y (J Z) := by
  simp only [whole_pairing,J0,J1]
  ring

def twistCoeff (a : ℝ) : Coefficients wholeDomain :=
  fun k i j => if i=0 then constant a * J (unit j) k else 0

/-- Math Workspace anchor: h-8bb41a709ff0ab7a
The actual connection with D plus a X¹ JY, constructed from real smooth
coefficients, so the two connection laws hold on every smooth field. -/
def twisted (a : ℝ) : Connection wholeDomain := ofCoefficients (twistCoeff a)

theorem twisted_coeff (a : ℝ) : coefficients (twisted a) = twistCoeff a :=
  ofCoefficients_coefficients _

theorem twisted_formula (a : ℝ) (X Y : VField wholeDomain) :
    (twisted a).nabla X Y = D.nabla X Y + scale (constant a * X 0) (J Y) := by
  funext k
  rw [Pi.add_apply,D_formula,scale_apply]
  change connectionFormula (twistCoeff a) X Y k = _
  fin_cases k <;> simp [connectionFormula,twistCoeff,J] <;> ring

/-- Math Workspace anchor: h-8bb41a709ff0ab7a
The entire family is metric compatible by cancellation of the two true
skew-rotation terms. -/
theorem twisted_compatible (a : ℝ) : MetricCompatible (twisted a) (metricTensor wholeMetric) := by
  intro X Y Z
  rw [twisted_formula,twisted_formula,pairing_add_left,pairing_add_right,
    pairing_scale_left,pairing_scale_right,D_metric X Y Z,J_skew]
  ring

/-- The actual source torsion test on e₁,e₂ gives the stated −a e₁. -/
theorem twisted_torsion_test (a : ℝ) :
    (twisted a).nabla (unit 0) (unit 1) - (twisted a).nabla (unit 1) (unit 0) =
      scale (-constant a) (unit 0) := by
  funext k
  change coefficients (twisted a) k 0 1 - coefficients (twisted a) k 1 0 = _
  rw [twisted_coeff]
  fin_cases k <;> simp [twistCoeff]

/-- Math Workspace anchor: h-8bb41a709ff0ab7a
Exactly a=0 is torsion-free. -/
theorem twisted_torsion_iff (a : ℝ) : TorsionFree (twisted a) ↔ a=0 := by
  constructor
  · intro h
    have H := h (unit 0) (unit 1)
    rw [bracket_units,twisted_torsion_test] at H
    have h0 := congrArg (fun X : VField wholeDomain => X 0 zeroPoint) H
    simpa [scale,unit,constant] using h0
  · rintro rfl
    apply (torsion_iff _).mpr
    rw [twisted_coeff]
    intro i j k
    simp [twistCoeff]

/-- The actual torsion-free but nonmetric connection D+X¹Y¹e₁. -/
def nonmetricCoeff (k i j : Fin 2) : Scalar wholeDomain :=
  if k=0 ∧ i=0 ∧ j=0 then 1 else 0

def nonmetric : Connection wholeDomain := ofCoefficients nonmetricCoeff

theorem nonmetric_coeff : coefficients nonmetric = nonmetricCoeff :=
  ofCoefficients_coefficients _

theorem nonmetric_formula (X Y : VField wholeDomain) :
    nonmetric.nabla X Y = D.nabla X Y + scale (X 0*Y 0) (unit 0) := by
  funext k
  rw [Pi.add_apply,D_formula,scale_apply]
  change connectionFormula nonmetricCoeff X Y k = _
  fin_cases k <;> simp [connectionFormula,nonmetricCoeff,Fin.sum_univ_two]

theorem nonmetric_torsion : TorsionFree nonmetric := by
  apply (torsion_iff _).mpr
  rw [nonmetric_coeff]
  intro i j k
  simp [nonmetricCoeff,and_comm]

/-- Math Workspace anchor: h-8bb41a709ff0ab7a
The source actual compatible derivative test fails (0 versus 2). -/
theorem nonmetric_incompatible : ¬ MetricCompatible nonmetric (metricTensor wholeMetric) := by
  intro h
  have H := (compatibility_iff _ _).mp h 0 0 0
  rw [whole_metric_coeff,lowered_formula,nonmetric_coeff] at H
  simp [nonmetricCoeff,whole_metric_coeff] at H
  have h0 := congrArg (fun f : Scalar wholeDomain => f zeroPoint) H
  change (0:ℝ) = 1+1 at h0
  norm_num at h0

section Difference
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- Math Workspace anchor: h-2e3c0b91d2f7b32a
The actual difference of two genuine connections, not a newly assumed tensor. -/
def difference (c d : Connection U) (X Y : VField U) : VField U :=
  c.nabla X Y - d.nabla X Y

theorem difference_add_first (c d : Connection U) (X X' Y : VField U) :
    difference c d (X+X') Y = difference c d X Y + difference c d X' Y := by
  simp only [difference,map_add,LinearMap.add_apply]
  abel

theorem difference_add_second (c d : Connection U) (X Y Y' : VField U) :
    difference c d X (Y+Y') = difference c d X Y + difference c d X Y' := by
  simp only [difference,map_add]
  abel

theorem difference_scale_first (c d : Connection U) (f : Scalar U) (X Y : VField U) :
    difference c d (scale f X) Y = scale f (difference c d X Y) := by
  rw [difference,c.first_module,d.first_module]
  funext k
  simp only [scale_apply,Pi.sub_apply,difference,mul_sub]

theorem difference_scale_second (c d : Connection U) (f : Scalar U) (X Y : VField U) :
    difference c d X (scale f Y) = scale f (difference c d X Y) := by
  rw [difference,c.leibniz,d.leibniz]
  funext k
  simp only [scale_apply,Pi.sub_apply,Pi.add_apply,difference,mul_sub]
  ring

/-- Math Workspace anchor: h-2e3c0b91d2f7b32a
Both arguments are actually linear over the whole smooth function ring. -/
def differenceLinear (c d : Connection U) :
    VField U →ₗ[Scalar U] VField U →ₗ[Scalar U] VField U where
  toFun X := {
    toFun Y := difference c d X Y
    map_add' Y Y' := difference_add_second c d X Y Y'
    map_smul' f Y := difference_scale_second c d f X Y }
  map_add' X X' := LinearMap.ext (difference_add_first c d X X')
  map_smul' f X := LinearMap.ext (difference_scale_first c d f X)

omit [Nonempty ↥U] in
private theorem linear_expand (L : VField U →ₗ[Scalar U] VField U) (X : VField U) :
    L X = ∑ i, X i • L (unit i) := by
  conv_lhs => rw [field_expand X]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul L _ _

private def differenceFirst (c d : Connection U) (Y : VField U) : VField U →ₗ[Scalar U] VField U where
  toFun X := difference c d X Y
  map_add' X X' := difference_add_first c d X X' Y
  map_smul' f X := difference_scale_first c d f X Y

private def differenceSecond (c d : Connection U) (X : VField U) : VField U →ₗ[Scalar U] VField U where
  toFun Y := difference c d X Y
  map_add' Y Y' := difference_add_second c d X Y Y'
  map_smul' f Y := difference_scale_second c d f X Y

theorem difference_expand (c d : Connection U) (X Y : VField U) :
    difference c d X Y = ∑ i, ∑ j, scale (X i*Y j) (difference c d (unit i) (unit j)) := by
  change differenceFirst c d Y X = _
  rw [linear_expand]
  apply Finset.sum_congr rfl
  intro i _
  change X i • differenceSecond c d (unit i) Y = _
  rw [linear_expand,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change X i • (Y j • difference c d (unit i) (unit j)) =
    (X i*Y j) • difference c d (unit i) (unit j)
  rw [smul_smul]

/-- The exact pointwise coordinate expansion in the preceding real tangent
model, verified using the actual smooth evaluation map. -/
theorem difference_component (c d : Connection U) (X Y : VField U) (p : U) (k : Fin n) :
    difference c d X Y k p = ∑ i, ∑ j, X i p * Y j p * difference c d (unit i) (unit j) k p := by
  rw [difference_expand]
  simp only [Finset.sum_apply,scale_apply]
  change (ContMDiffMap.evalRingHom p) (∑ i, ∑ j, X i*Y j * difference c d (unit i) (unit j) k) = _
  simp only [map_sum,map_mul]
  rfl

/-- Math Workspace anchor: h-2e3c0b91d2f7b32a
The actual pointwise tangent value depends only on both true tangent values. -/
theorem difference_pointwise (c d : Connection U) (p : U)
    (X X' Y Y' : VField U)
    (hx : realize X p = realize X' p) (hy : realize Y p = realize Y' p) :
    realize (difference c d X Y) p = realize (difference c d X' Y') p := by
  have read (A B : VField U) (h : realize A p = realize B p) (i : Fin n) :
      A i p = B i p := by
    simpa only [realize_coordinate] using congrArg (fun v => (tangentBasis p).repr v i) h
  apply (tangentBasis p).repr.injective
  apply Finsupp.ext
  intro k
  rw [realize_coordinate,realize_coordinate,difference_component,difference_component]
  simp only [read X X' hx,read Y Y' hy]

theorem difference_symm (c d : Connection U) (hc : TorsionFree c) (hd : TorsionFree d)
    (X Y : VField U) :
    difference c d X Y = difference c d Y X := by
  have H : c.nabla X Y - c.nabla Y X = d.nabla X Y - d.nabla Y X :=
    (hc X Y).trans (hd X Y).symm
  unfold difference
  abel_nf at H ⊢
  exact sub_eq_zero.mp (by linear_combination H)

def loweredDifference (c d : Connection U) (g : Metric U) (X Y Z : VField U) : Scalar U :=
  pairing (metricTensor g) (difference c d X Y) Z

theorem pairing_sub_first (g : SmoothTensor U) (X Y Z : VField U) :
    pairing g (X-Y) Z = pairing g X Z - pairing g Y Z := by
  apply ContMDiffMap.ext
  intro p
  have h : realize (X-Y) p = realize X p - realize Y p := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ Y,realize_add,realize_smul,neg_one_smul,← sub_eq_add_neg]
  simp only [pairing_actual,h,map_sub,LinearMap.sub_apply,ContMDiffMap.coe_sub,Pi.sub_apply]

theorem loweredDifference_symm (c d : Connection U) (g : Metric U)
    (hc : TorsionFree c) (hd : TorsionFree d) (X Y Z : VField U) :
    loweredDifference c d g X Y Z = loweredDifference c d g Y X Z := by
  rw [loweredDifference,loweredDifference,difference_symm c d hc hd]

/-- Metric compatibility of the two actual connections implies skewness in
the final pair for their lowered difference, exactly as in the solution. -/
theorem loweredDifference_skew (c d : Connection U) (g : Metric U)
    (hc : MetricCompatible c (metricTensor g)) (hd : MetricCompatible d (metricTensor g))
    (X Y Z : VField U) :
    loweredDifference c d g X Y Z = -loweredDifference c d g X Z Y := by
  have H := (hc X Y Z).symm.trans (hd X Y Z)
  rw [pairing_symm (metricTensor g) Y (c.nabla X Z),
    pairing_symm (metricTensor g) Y (d.nabla X Z)] at H
  simp only [loweredDifference,difference,pairing_sub_first]
  linear_combination H

/-- Math Workspace anchor: h-2e3c0b91d2f7b32a
The exact alternating chain of symmetries in the paired solution forces the
lowered difference to vanish, with no Christoffel formula. -/
theorem loweredDifference_zero (c d : Connection U) (g : Metric U)
    (htc : TorsionFree c) (htd : TorsionFree d)
    (hmc : MetricCompatible c (metricTensor g)) (hmd : MetricCompatible d (metricTensor g))
    (X Y Z : VField U) : loweredDifference c d g X Y Z = 0 := by
  have H : loweredDifference c d g X Y Z = -loweredDifference c d g X Y Z := by
    calc
      _ = loweredDifference c d g Y X Z := loweredDifference_symm c d g htc htd _ _ _
      _ = -loweredDifference c d g Y Z X := loweredDifference_skew c d g hmc hmd _ _ _
      _ = -loweredDifference c d g Z Y X := by rw [loweredDifference_symm c d g htc htd Y Z X]
      _ = loweredDifference c d g Z X Y := by rw [loweredDifference_skew c d g hmc hmd Z Y X,neg_neg]
      _ = loweredDifference c d g X Z Y := loweredDifference_symm c d g htc htd _ _ _
      _ = -loweredDifference c d g X Y Z := loweredDifference_skew c d g hmc hmd _ _ _
  apply ContMDiffMap.ext
  intro p
  have h := congrArg (fun f : Scalar U => f p) H
  change loweredDifference c d g X Y Z p = -(loweredDifference c d g X Y Z p) at h
  change loweredDifference c d g X Y Z p = 0
  linarith

/-- Math Workspace anchor: h-2e3c0b91d2f7b32a
Direct uniqueness solely from torsion-freeness, metric compatibility and the
actual positive definite metric; no use of Christoffel coefficients. -/
theorem connections_equal_without_coefficients (c d : Connection U) (g : Metric U)
    (htc : TorsionFree c) (htd : TorsionFree d)
    (hmc : MetricCompatible c (metricTensor g)) (hmd : MetricCompatible d (metricTensor g)) :
    c = d := by
  have HA (X Y : VField U) : difference c d X Y = 0 := by
    have H := loweredDifference_zero c d g htc htd hmc hmd X Y (difference c d X Y)
    funext k
    apply ContMDiffMap.ext
    intro p
    have h := congrArg (fun f : Scalar U => f p) H
    change pairing (metricTensor g) (difference c d X Y) (difference c d X Y) p = 0 at h
    rw [pairing_actual] at h
    change g.bilinear p (realize (difference c d X Y) p) (realize (difference c d X Y) p) = 0 at h
    have hzero : realize (difference c d X Y) p = 0 := by
      by_contra hn
      exact (ne_of_gt (g.positive p _ hn)) h
    have hcomp := congrArg (fun v => (tangentBasis p).repr v k) hzero
    simpa only [realize_coordinate,map_zero,Finsupp.zero_apply,Pi.zero_apply,ContMDiffMap.coe_zero] using hcomp
  have hn : c.nabla = d.nabla := by
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro Y
    exact sub_eq_zero.mp (HA X Y)
  cases c
  cases d
  cases hn
  rfl

end Difference
end
end MathLibrary.DifferentialGeometry.ConnectionExamples
