import MathLibrary.DifferentialGeometry.JacobiVariation

namespace MathLibrary.DifferentialGeometry.FlatJacobi
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.JacobiVariation

noncomputable section
variable {n : ℕ}

def flatDomain (n : ℕ) : Opens (Euclidean n) := ⊤

instance flatNonempty (n : ℕ) : Nonempty ↥(flatDomain n) :=
  ⟨⟨0,by simp [flatDomain]⟩⟩

def flatDx (i : Fin n) (p : flatDomain n) : Tangent (Euclidean n) p →ₗ[ℝ] ℝ :=
  dFunction (targetCoordinate i) (targetCoordinate i).contMDiff p

theorem flatDx_reading (i : Fin n) (p : flatDomain n) (v : Tangent (Euclidean n) p) :
    flatDx i p v = (tangentBasis p).repr v i :=
  targetCoordinate_differential p v i

def flatTensor (p : flatDomain n) : TangentBilin (ι := Fin n) p :=
  ∑ i, (flatDx i p).smulRight (flatDx i p)

theorem flatTensor_reading (p : flatDomain n) (v w : Tangent (Euclidean n) p) :
    flatTensor p v w = ∑ i, (tangentBasis p).repr v i * (tangentBasis p).repr w i := by
  simp [flatTensor,smul_eq_mul,flatDx_reading]

theorem flatTensor_matrix (p : flatDomain n) :
    matrixOf (flatTensor p) coordinates_mem (coordinates_source p) = 1 := by
  ext i j
  rw [matrix_apply]
  change flatTensor p (tangentBasis p i) (tangentBasis p j) = _
  simp only [flatTensor_reading,Basis.repr_self,Finsupp.single_apply]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem flatTensor_smooth : SmoothBilinField (flatTensor (n:=n)) := by
  rw [smooth_field_iff]
  intro e he i j
  have H : ContDiffOn ℝ ∞ (fun x => ∑ l : Fin n,
      coordinateCoeff (dFunction (targetCoordinate l) (targetCoordinate l).contMDiff) e he i x *
      coordinateCoeff (dFunction (targetCoordinate l) (targetCoordinate l).contMDiff) e he j x) e.target := by
    exact ContDiffOn.sum (fun l _ => (dFunction_smooth (targetCoordinate l).contMDiff e he i).mul
      (dFunction_smooth (targetCoordinate l).contMDiff e he j))
  apply H.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply]
  simp only [flatTensor,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul,flatDx,coordinateCoeff,dif_pos hx]

/-- Actual Euclidean metric on all of R^n, defined on the real
curve-quotient tangents by the actual Cartesian coordinate differentials. -/
def flatMetric (n : ℕ) : Metric (flatDomain n) where
  bilinear := flatTensor
  symmetric p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [flatTensor_matrix]; exact Matrix.PosDef.one)).1
  positive p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [flatTensor_matrix]; exact Matrix.PosDef.one)).2
  smooth := flatTensor_smooth

theorem flat_metric_coeff (i j : Fin n) :
    metricCoeff (metricTensor (flatMetric n)) i j = if i=j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  change flatTensor p (tangentBasis p i) (tangentBasis p j) = _
  unfold tangentBasis
  rw [← matrix_apply _ coordinates_mem (coordinates_source p),flatTensor_matrix]
  by_cases h : i=j <;> simp [h,Matrix.one_apply]

def flatConnection (n : ℕ) : Connection (flatDomain n) := ofCoefficients 0

theorem flat_coeff : coefficients (flatConnection n) = 0 := ofCoefficients_coefficients 0

theorem flat_torsion : TorsionFree (flatConnection n) := by
  apply (torsion_iff _).mpr
  rw [flat_coeff]
  intro i j k
  rfl

theorem flat_compatible : MetricCompatible (flatConnection n) (metricTensor (flatMetric n)) := by
  apply (compatibility_iff _ _).mpr
  intro i j k
  rw [flat_metric_coeff,lowered_formula,lowered_formula,flat_coeff]
  by_cases h : j=k <;> simp [h]

theorem flat_leviCivita : flatConnection n = leviCivita (flatMetric n) :=
  (existsUnique_leviCivita (flatMetric n)).unique ⟨flat_torsion,flat_compatible⟩ (leviCivita_properties _)

theorem flat_christoffel (k i j : Fin n) : christoffel (flatMetric n) k i j = 0 := by
  rw [← leviCivita_coefficients,← flat_leviCivita,flat_coeff]
  rfl

theorem flat_curvatureMatrix (i j : Fin n) : curvatureMatrix (leviCivita (flatMetric n)) i j=0 := by
  have H (i : Fin n) : Gamma (leviCivita (flatMetric n)) i = 0 := by
    ext k l
    rw [Gamma,leviCivita_coefficients,flat_christoffel,Matrix.zero_apply]
  have HD (i : Fin n) : targetDelta (U:=flatDomain n) i (0 : Matrix (Fin n) (Fin n) (Scalar (flatDomain n)))=0 := by
    ext k l
    simp [targetDelta]
  simp [curvatureMatrix,H,HD]

theorem flat_curvature (p : flatDomain n) (u v w : Tangent (Euclidean n) p) :
    curvatureAt (leviCivita (flatMetric n)) p u v w=0 := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [curvatureAt_coordinate_read]
  simp [flat_curvatureMatrix]

def allTime : Opens ℝ := ⊤
instance allTimeNonempty : Nonempty ↥allTime := ⟨⟨0,by simp [allTime]⟩⟩
def zeroTime : ↥allTime := ⟨0,by simp [allTime]⟩

/-- The actual affine line, including the zero-velocity constant path. -/
def flatLine (p v : Euclidean n) : C2Curve (flatDomain n) allTime where
  x t := p+t • v
  maps := by intro t _; simp [flatDomain]
  c1 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  c2 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

theorem flatLine_velocity (p v : Euclidean n) (t : ℝ) :
    deriv (flatLine p v).x t=v := by
  have H := (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const v)
  simpa [flatLine] using H.deriv

theorem flatLine_geodesic (p v : Euclidean n) : IsGeodesic (flatMetric n) (flatLine p v) := by
  rw [geodesic_equation]
  intro t k
  simp [flatLine_velocity,flat_christoffel]

/-- The actual smooth map in the textbook solution, defined for all actual
real s,t. The ambient coordinates are p+sA+t(v+sB). -/
def variationRaw (p v A B : Euclidean n) (q : Plane) : Euclidean n :=
  p + q 0 • A + q 1 • (v + q 0 • B)

theorem variationRaw_smooth (p v A B : Euclidean n) : ContDiff ℝ ∞ (variationRaw p v A B) := by
  let pr0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (contDiff_const.add (pr0.contDiff.smul contDiff_const)).add
    (pr1.contDiff.smul (contDiff_const.add (pr0.contDiff.smul contDiff_const)))

def flatVariation (p v A B : Euclidean n) : ProductVariation allTime allTime (flatDomain n) :=
  ⟨fun q => ⟨variationRaw p v A B q,by simp [flatDomain]⟩, by
    let F : Strip allTime allTime → ↥(flatDomain n) := fun q =>
      ⟨variationRaw p v A B q,by simp [flatDomain]⟩
    have H : F=(coordinates (flatDomain n)).symm ∘ variationRaw p v A B ∘
        ((↑) : Strip allTime allTime → Plane) := by
      funext q
      apply Subtype.ext
      change variationRaw p v A B q = (((coordinates (flatDomain n)).symm (variationRaw p v A B q)):Euclidean n)
      rw [← coordinates_apply ((coordinates (flatDomain n)).symm (variationRaw p v A B q)),
        (coordinates (flatDomain n)).right_inv (by simp [coordinates_target,flatDomain])]
    change ContMDiff _ _ ∞ F
    rw [H,← contMDiffOn_univ]
    apply (contMDiffOn_symm_of_mem_maximalAtlas
      (show coordinates (flatDomain n) ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ ↥(flatDomain n) from coordinates_mem)).comp
      ((variationRaw_smooth p v A B).contMDiff.comp contMDiff_subtype_val).contMDiffOn
    intro q _
    simp [coordinates_target,flatDomain]⟩

theorem flatVariation_value (p v A B : Euclidean n) (s t : ↥allTime) :
    (flatVariation p v A B (stripPoint s t) : Euclidean n) =
    p+(s:ℝ) • A+(t:ℝ) • (v+(s:ℝ) • B) := by
  change variationRaw p v A B (planePoint s t) = _
  simp [variationRaw,planePoint,planeSingle]

theorem flatVariation_time (p v A B : Euclidean n) (s : ↥allTime) :
    (timeCurve (flatVariation p v A B) s).x =
      (flatLine (p+(s:ℝ) • A) (v+(s:ℝ) • B)).x := by
  funext t
  have ht : t∈allTime := by simp [allTime]
  change ((timeCurve (flatVariation p v A B) s).x t : Euclidean n) =
      p+(s:ℝ) • A+t • (v+(s:ℝ) • B)
  change (flatVariation p v A B (timePoint s t) : Euclidean n) = _
  rw [show timePoint s t = stripPoint s ⟨t,ht⟩ from timePoint_actual s ⟨t,ht⟩]
  exact flatVariation_value p v A B s ⟨t,ht⟩

theorem flatVariation_geodesics (p v A B : Euclidean n) (s : ↥allTime) :
    IsGeodesic (flatMetric n) (timeCurve (flatVariation p v A B) s) := by
  rw [geodesic_equation]
  intro t k
  simp [flatVariation_time,flatLine_velocity,flat_christoffel]

theorem flatVariation_central (p v A B : Euclidean n) :
    timeCurve (flatVariation p v A B) zeroTime=flatLine p v := by
  have h : (timeCurve (flatVariation p v A B) zeroTime).x = (flatLine p v).x := by
    rw [flatVariation_time]
    simp [zeroTime]
  cases a : timeCurve (flatVariation p v A B) zeroTime with
  | mk f hf =>
    cases b : flatLine p v with
    | mk w hw =>
      cases f
      cases w
      simp only [a,b] at h
      cases h
      rfl

theorem flatVariation_s_component (p v A B : Euclidean n) (t : ↥allTime) (k : Fin n) :
    velocity (flatVariation p v A B) 0 k (stripPoint zeroTime t) = A k+(t:ℝ)*B k := by
  let q := stripPoint zeroTime t
  let F := flatVariation p v A B
  let f := pullScalar F (targetCoordinate k)
  have hq : sliceRaw q 0 0∈stripDomain allTime allTime := by simp [sliceRaw,stripDomain,allTime]
  have h := sliceScalar_derivative q 0 f 0 hq
  rw [slicePoint_zero] at h
  have H (s : ℝ) : sliceScalar q 0 f s =
      p k+s*A k+(t:ℝ)*(v k+s*B k) := by
    rw [sliceScalar_value]
    change (F (slicePoint q 0 s) : Euclidean n) k = _
    have hs : s∈allTime := by simp [allTime]
    have hP : slicePoint q 0 s = stripPoint ⟨s,hs⟩ t := by
      apply Subtype.ext
      rw [slicePoint_reading q 0 s (by simp [stripDomain,allTime])]
      change planePoint 0 t+s • EuclideanSpace.basisFun (Fin 2) ℝ 0 = planePoint s t
      ext i
      fin_cases i <;> simp [planePoint,planeSingle,EuclideanSpace.basisFun_apply]
    rw [hP]
    simp [F,flatVariation_value,mul_add]
  have hD : HasDerivAt (fun s : ℝ => p k+s*A k+(t:ℝ)*(v k+s*B k))
      (A k+(t:ℝ)*B k) 0 := by
    simpa using ((hasDerivAt_const 0 (p k)).add ((hasDerivAt_id' 0).mul_const (A k))).add
      (((hasDerivAt_const 0 (v k)).add ((hasDerivAt_id' 0).mul_const (B k))).const_mul (t:ℝ))
  have he : sliceScalar q 0 f = fun s : ℝ => p k+s*A k+(t:ℝ)*(v k+s*B k) := funext H
  rw [he,hD.deriv] at h
  exact h.symm

/-- Math Workspace anchor: h-2aa1b72e4a95f564
The true variation for the original arbitrary-dimensional Euclidean line;
its actual s-derivative is the required Jacobi field. -/
def flatJacobi (p v A B : Euclidean n) :
    SmoothAlongField (timeCurve (flatVariation p v A B) zeroTime).toC1Curve :=
  timeAlong (flatVariation p v A B) zeroTime (velocity (flatVariation p v A B) 0)

theorem flatJacobi_actual (p v A B : Euclidean n) :
    IsJacobi (flatMetric n) (timeCurve (flatVariation p v A B) zeroTime)
      (flatVariation_geodesics p v A B zeroTime) (flatJacobi p v A B) :=
  variation_jacobi _ _ (flatVariation_geodesics p v A B) zeroTime.property

theorem flatJacobi_coordinate (p v A B : Euclidean n) (t : ↥allTime) (k : Fin n) :
    alongCoord (timeCurve (flatVariation p v A B) zeroTime).toC1Curve
      (flatJacobi p v A B).toFun k t = A k+(t:ℝ)*B k := by
  rw [flatJacobi,timeAlong_reading,flatVariation_s_component]

theorem flatJacobi_cov_coordinate (p v A B : Euclidean n) (t : ↥allTime) (k : Fin n) :
    alongCoord (timeCurve (flatVariation p v A B) zeroTime).toC1Curve
      (covSmooth (leviCivita (flatMetric n)) _ (timeCurve_smooth (flatVariation p v A B) zeroTime)
        (flatJacobi p v A B)).toFun k t = B k := by
  rw [covSmooth_reading]
  unfold smoothCovComponent
  simp only [leviCivita_coefficients,flat_christoffel,alongScalar_value,ContMDiffMap.coe_zero,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have he : (alongCoord (timeCurve (flatVariation p v A B) zeroTime).toC1Curve
      (flatJacobi p v A B).toFun k) = fun r => A k+r*B k := by
    funext r
    exact flatJacobi_coordinate p v A B ⟨r,by simp [allTime]⟩ k
  rw [he]
  simp

theorem flatJacobi_initial (p v A B : Euclidean n) (k : Fin n) :
    alongCoord (timeCurve (flatVariation p v A B) zeroTime).toC1Curve (flatJacobi p v A B).toFun k zeroTime = A k ∧
    alongCoord (timeCurve (flatVariation p v A B) zeroTime).toC1Curve
      (covSmooth (leviCivita (flatMetric n)) _ (timeCurve_smooth (flatVariation p v A B) zeroTime)
        (flatJacobi p v A B)).toFun k zeroTime = B k := by
  rw [flatJacobi_coordinate,flatJacobi_cov_coordinate]
  simp [zeroTime]


/-- In genuine Euclidean Cartesian coordinates covariant differentiation
is ordinary differentiation, for every smooth section along every path. -/
theorem flat_cov_read (γ : C1Curve (flatDomain n) allTime)
    (hγ : ContDiffOn ℝ ∞ γ.x allTime) (Y : SmoothAlongField γ) (t : ↥allTime) (k : Fin n) :
    alongCoord γ (covSmooth (leviCivita (flatMetric n)) γ hγ Y).toFun k t =
      deriv (alongCoord γ Y.toFun k) t := by
  rw [covSmooth_reading]
  simp [smoothCovComponent,leviCivita_coefficients,flat_christoffel,alongScalar_value]

/-- The exact reduction to the ordinary equation Y''=0 on the true
entire Euclidean affine line. -/
theorem flat_jacobi_iff (γ : C2Curve (flatDomain n) allTime)
    (hγ : IsGeodesic (flatMetric n) γ) (Y : SmoothAlongField γ.toC1Curve) :
    IsJacobi (flatMetric n) γ hγ Y ↔ ∀ t : ℝ, ∀ k : Fin n,
      deriv (deriv (alongCoord γ.toC1Curve Y.toFun k)) t=0 := by
  let Z := covSmooth (leviCivita (flatMetric n)) γ.toC1Curve (geodesic_smooth _ γ hγ) Y
  have hZ (k : Fin n) : alongCoord γ.toC1Curve Z.toFun k = deriv (alongCoord γ.toC1Curve Y.toFun k) := by
    funext t
    exact flat_cov_read γ.toC1Curve _ Y ⟨t,by simp [allTime]⟩ k
  have he (t : ↥allTime) (k : Fin n) : smoothCovComponent (leviCivita (flatMetric n)) γ.toC1Curve Z k t =
      deriv (deriv (alongCoord γ.toC1Curve Y.toFun k)) t := by
    rw [← covSmooth_reading _ _ (geodesic_smooth _ γ hγ),flat_cov_read,hZ]
  rw [jacobi_coordinate_iff]
  constructor
  · intro H t k
    have hh := H ⟨t,by simp [allTime]⟩ k
    change smoothCovComponent (leviCivita (flatMetric n)) γ.toC1Curve Z k t + _ = 0 at hh
    simpa only [flat_curvatureMatrix,Matrix.zero_apply,ContMDiffMap.coe_zero,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero,he ⟨t,by simp [allTime]⟩ k] using hh
  · intro H t k
    change smoothCovComponent (leviCivita (flatMetric n)) γ.toC1Curve Z k t + _ = 0
    simpa only [flat_curvatureMatrix,Matrix.zero_apply,ContMDiffMap.coe_zero,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero,he t k] using H t k

theorem flat_jacobi_affine (γ : C2Curve (flatDomain n) allTime)
    (hγ : IsGeodesic (flatMetric n) γ) (Y : SmoothAlongField γ.toC1Curve)
    (hY : IsJacobi (flatMetric n) γ hγ Y) (t : ℝ) (k : Fin n) :
    alongCoord γ.toC1Curve Y.toFun k t = alongCoord γ.toC1Curve Y.toFun k 0 +
      t * alongCoord γ.toC1Curve
        (covSmooth (leviCivita (flatMetric n)) γ.toC1Curve (geodesic_smooth _ γ hγ) Y).toFun k 0 := by
  let f := alongCoord γ.toC1Curve Y.toFun k
  have hf : ContDiff ℝ ∞ f := by
    rw [← contDiffOn_univ]
    exact Y.smooth k
  have hD := (flat_jacobi_iff γ hγ Y).mp hY
  have hc : ∀ r, deriv f r = deriv f 0 := by
    have hDD : Differentiable ℝ (deriv f) := (show ContDiff ℝ ∞ (deriv f) from (show ContDiff ℝ (∞+1) f from hf).deriv').differentiable (by simp)
    obtain ⟨c,hc⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero isPreconnected_univ
      hDD.differentiableOn (fun r _ => hD r k)
    intro r
    rw [hc r (mem_univ _),hc 0 (mem_univ _)]
  have h0 := flat_cov_read γ.toC1Curve (geodesic_smooth (flatMetric n) γ hγ) Y zeroTime k
  change alongCoord γ.toC1Curve (covSmooth (leviCivita (flatMetric n)) γ.toC1Curve
    (geodesic_smooth _ γ hγ) Y).toFun k 0 = deriv f 0 at h0
  rw [h0]
  change f t = f 0 + t*deriv f 0
  have hL : ∀ r : ℝ, HasDerivAt (fun r => f 0+r*deriv f 0) (deriv f 0) r := by
    intro r
    convert (hasDerivAt_const r (f 0)).add ((hasDerivAt_id' r).mul_const (deriv f 0)) using 1
    ring
  apply isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ (hf.differentiable (by simp)).differentiableOn
    (fun r _ => (hL r).differentiableAt.differentiableWithinAt)
    (fun r _ => by rw [hc r,(hL r).deriv]) (mem_univ (0:ℝ)) (by simp) (mem_univ t)

end
end MathLibrary.DifferentialGeometry.FlatJacobi
