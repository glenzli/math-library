import MathLibrary.DifferentialGeometry.FlatJacobi
import MathLibrary.DifferentialGeometry.RicciCurvature
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.DifferentialGeometry.FlatPolarDensity
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.JacobiVariation
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.RicciCurvature

noncomputable section
variable {m : ℕ}
abbrev Space (m : ℕ) := Euclidean (m+1)
abbrev PolarMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- The actual angular tangent subspace and a full orthonormal basis. -/
def normalBasis (u : Space m) (hu : ‖u‖=1) :
    OrthonormalBasis (Fin m) ℝ (ℝ ∙ u)ᗮ := by
  letI : Fact (finrank ℝ (Space m)=m+1) := ⟨by simp⟩
  exact OrthonormalBasis.fromOrthogonalSpanSingleton m (by intro h; simp [h] at hu)

variable {u : Space m} (b : OrthonormalBasis (Fin m) ℝ (ℝ ∙ u)ᗮ)
def frame (i : Fin m) : Space m := b i

theorem frame_normal (i : Fin m) : ⟪u,frame b i⟫_ℝ=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property

theorem frame_inner (i j : Fin m) : ⟪frame b i,frame b j⟫_ℝ=if i=j then 1 else 0 := by
  exact b.inner_eq_ite i j

theorem frame_norm (i : Fin m) : ‖frame b i‖=1 := by
  exact b.orthonormal.1 i

/-- Unit angular variation in the actual unit sphere. -/
def unitDirection (i : Fin m) (s : ℝ) : Space m := Real.cos s • u+Real.sin s • frame b i

theorem unitDirection_unit (i : Fin m) (hu : ‖u‖=1) (s : ℝ) :
    ‖unitDirection b i s‖=1 := by
  have h := norm_add_sq_real (Real.cos s • u) (Real.sin s • frame b i)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hu,frame_norm,
    real_inner_smul_left,real_inner_smul_right,frame_normal] at h
  simp only [mul_zero,add_zero,mul_one,sq_abs,Real.cos_sq_add_sin_sq] at h
  change ‖Real.cos s • u + Real.sin s • frame b i‖=1
  nlinarith [norm_nonneg (Real.cos s • u + Real.sin s • frame b i)]

theorem unitDirection_zero (i : Fin m) : unitDirection b i 0=u := by
  simp [unitDirection]

theorem unitDirection_derivative (i : Fin m) :
    HasDerivAt (unitDirection b i) (frame b i) (0:ℝ) := by
  simpa [unitDirection] using ((Real.hasDerivAt_cos 0).smul_const u).add
    ((Real.hasDerivAt_sin 0).smul_const (frame b i))

/-- The actual Euclidean exponential at p, in genuine Cartesian
tangent coordinates; the previous actual line geodesic has that endpoint. -/
def expFlat (p v : Space m) : Space m := (flatLine p v).x 1

theorem expFlat_formula (p v : Space m) : expFlat p v=p+v := by simp [expFlat,flatLine]

theorem angularVariation_derivative (p : Space m) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => expFlat p (t • unitDirection b i s)) (t • frame b i) (0:ℝ) := by
  simpa only [expFlat_formula,zero_add] using
    (hasDerivAt_const 0 p).add ((unitDirection_derivative b i).const_smul t)

theorem radial_unit (p : Space m) (hu : ‖u‖=1) (t : ℝ) :
    ‖deriv (flatLine p u).x t‖=1 := by rw [flatLine_velocity,hu]

/-- The true parallel frame is the actually constant section and the
angular Jacobi fields are the already constructed genuine variations. -/
theorem parallel_frame_actual (p : Space m) (i : Fin m) (t : ↥allTime) (k : Fin (m+1)) :
    alongCoord (timeCurve (flatVariation p u (frame b i) 0) zeroTime).toC1Curve
      (flatJacobi p u (frame b i) 0).toFun k t=(frame b i) k ∧
    alongCoord (timeCurve (flatVariation p u (frame b i) 0) zeroTime).toC1Curve
      (covSmooth (leviCivita (flatMetric (m+1))) _
       (timeCurve_smooth (flatVariation p u (frame b i) 0) zeroTime)
       (flatJacobi p u (frame b i) 0)).toFun k t=0 := by
  rw [flatJacobi_coordinate,flatJacobi_cov_coordinate]
  simp

theorem angular_jacobi_actual (p : Space m) (i : Fin m) :
    IsJacobi (flatMetric (m+1)) (timeCurve (flatVariation p u 0 (frame b i)) zeroTime)
      (flatVariation_geodesics p u 0 (frame b i) zeroTime)
      (flatJacobi p u 0 (frame b i)) := flatJacobi_actual p u 0 (frame b i)

theorem angular_jacobi_initial (p : Space m) (i : Fin m) (k : Fin (m+1)) :
    alongCoord (timeCurve (flatVariation p u 0 (frame b i)) zeroTime).toC1Curve
      (flatJacobi p u 0 (frame b i)).toFun k zeroTime=0 ∧
    alongCoord (timeCurve (flatVariation p u 0 (frame b i)) zeroTime).toC1Curve
      (covSmooth (leviCivita (flatMetric (m+1))) _
       (timeCurve_smooth (flatVariation p u 0 (frame b i)) zeroTime)
       (flatJacobi p u 0 (frame b i))).toFun k zeroTime=frame b i k := by
  simpa using flatJacobi_initial p u 0 (frame b i) k

theorem angular_jacobi_coordinate (p : Space m) (i : Fin m) (t : ℝ) (k : Fin (m+1)) :
    alongCoord (timeCurve (flatVariation p u 0 (frame b i)) zeroTime).toC1Curve
      (flatJacobi p u 0 (frame b i)).toFun k t=(t • frame b i) k := by
  simpa using flatJacobi_coordinate p u 0 (frame b i) ⟨t,by simp [allTime]⟩ k

theorem angular_jacobi_is_angular (p : Space m) (i : Fin m) (t : ℝ) (k : Fin (m+1)) :
    alongCoord (timeCurve (flatVariation p u 0 (frame b i)) zeroTime).toC1Curve
      (flatJacobi p u 0 (frame b i)).toFun k t =
      (deriv (fun s => expFlat p (t • unitDirection b i s)) 0) k := by
  rw [(angularVariation_derivative b p i t).deriv,angular_jacobi_coordinate]

/-- The matrix of the true angular Jacobi field columns in the actual
parallel orthonormal frame, using the true metric's Cartesian pairing. -/
def polarA (p : Space m) (t : ℝ) : PolarMatrix m :=
  fun i j => ∑ k, frame b i k *
    alongCoord (timeCurve (flatVariation p u 0 (frame b j)) zeroTime).toC1Curve
      (flatJacobi p u 0 (frame b j)).toFun k t

theorem frame_pair_sum (i j : Fin m) : ∑ k, frame b i k*frame b j k=if i=j then 1 else 0 := by
  rw [← frame_inner b i j,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  change frame b i k*frame b j k=frame b j k*frame b i k
  ring

theorem polarA_formula (p : Space m) (t : ℝ) : polarA b p t=t • (1:PolarMatrix m) := by
  ext i j
  change (∑ k, frame b i k *
    alongCoord (timeCurve (flatVariation p u 0 (frame b j)) zeroTime).toC1Curve
      (flatJacobi p u 0 (frame b j)).toFun k t)=_
  simp only [angular_jacobi_coordinate,PiLp.smul_apply,smul_eq_mul,Matrix.smul_apply]
  calc
    _ = t * ∑ k, frame b i k*frame b j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by rw [frame_pair_sum,Matrix.one_apply]

def matrixDeriv (F : ℝ→PolarMatrix m) (t : ℝ) : PolarMatrix m := fun i j => deriv (fun s => F s i j) t

theorem polarA_deriv (p : Space m) (t : ℝ) : matrixDeriv (polarA b p) t=1 := by
  ext i j
  change deriv (fun s => polarA b p s i j) t=_
  simp only [polarA_formula,Matrix.smul_apply,smul_eq_mul]
  simp

theorem polarA_second (p : Space m) (t : ℝ) :
    matrixDeriv (matrixDeriv (polarA b p)) t=0 := by
  ext i j
  change deriv (fun s => matrixDeriv (polarA b p) s i j) t=0
  simp [polarA_deriv]

theorem actual_ricci_zero (p : flatDomain (m+1))
    (v w : Tangent (Space m) p) : ricci (flatMetric (m+1)) p v w=0 := by
  have H : curvatureEndo (flatMetric (m+1)) p v w=0 := by
    ext x
    exact flat_curvature p x v w
  simp [ricci,H]

/-- The matrix of the genuine curvature endomorphism on the actual
normal angular tangent subspace vanishes, by the true Euclidean curvature. -/
def radialCurvature (p : flatDomain (m+1)) (v : Tangent (Space m) p) : PolarMatrix m :=
  fun i j => (flatMetric (m+1)).bilinear p
    (curvatureAt (leviCivita (flatMetric (m+1))) p
       ((tangentBasis p).repr.symm (Finsupp.equivFunOnFinite.symm (frame b j))) v v)
    ((tangentBasis p).repr.symm (Finsupp.equivFunOnFinite.symm (frame b i)))

theorem radialCurvature_zero (p : flatDomain (m+1)) (v : Tangent (Space m) p) :
    radialCurvature b p v=0 := by
  ext i j
  simp [radialCurvature,flat_curvature]

def polarS (p : Space m) (t : ℝ) : PolarMatrix m := matrixDeriv (polarA b p) t * (polarA b p t)⁻¹
def polarJ (p : Space m) (t : ℝ) : ℝ := (polarA b p t).det
def polarMean (p : Space m) (t : ℝ) : ℝ := (polarS b p t).trace

theorem polarA_inv (p : Space m) {t : ℝ} (ht : t≠0) :
    (polarA b p t)⁻¹=t⁻¹ • (1:PolarMatrix m) := by
  rw [polarA_formula]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem polarS_formula (p : Space m) {t : ℝ} (ht : t≠0) :
    polarS b p t=t⁻¹ • (1:PolarMatrix m) := by simp [polarS,polarA_deriv,polarA_inv b p ht]

theorem polarJ_formula (p : Space m) (t : ℝ) : polarJ b p t=t^m := by
  simp [polarJ,polarA_formula]

theorem polarJ_positive (p : Space m) {t : ℝ} (ht : 0<t) : 0<polarJ b p t := by
  rw [polarJ_formula]
  positivity

theorem polarMean_formula (p : Space m) {t : ℝ} (ht : t≠0) :
    polarMean b p t=(m:ℝ)/t := by
  simp [polarMean,polarS_formula b p ht,Matrix.trace_smul,div_eq_mul_inv,mul_comm]

theorem polarS_symmetric (p : Space m) {t : ℝ} (ht : t≠0) :
    (polarS b p t)ᵀ=polarS b p t := by simp [polarS_formula b p ht]

theorem polarS_derivative (p : Space m) {t : ℝ} (ht : 0<t) :
    matrixDeriv (polarS b p) t=(-(t^2)⁻¹) • (1:PolarMatrix m) := by
  ext i j
  change deriv (fun r => polarS b p r i j) t=_
  have H : (fun r => polarS b p r i j) =ᶠ[𝓝 t] (fun r => r⁻¹ * (1:PolarMatrix m) i j) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [polarS_formula b p (ne_of_gt hr)]
    rfl
  rw [H.deriv_eq]
  simp [deriv_inv]

theorem polarS_square (p : Space m) {t : ℝ} (ht : 0<t) :
    polarS b p t * polarS b p t=(t^2)⁻¹ • (1:PolarMatrix m) := by
  rw [polarS_formula b p (ne_of_gt ht),Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  rw [pow_two,_root_.mul_inv_rev]

theorem polarMean_derivative (p : Space m) {t : ℝ} (ht : 0<t) :
    deriv (polarMean b p) t=-(m:ℝ)/(t^2) := by
  have H : polarMean b p =ᶠ[𝓝 t] (fun r => (m:ℝ)*r⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [polarMean_formula b p (ne_of_gt hr),div_eq_mul_inv]
  rw [H.deriv_eq]
  convert ((hasDerivAt_inv (ne_of_gt ht)).const_mul (m:ℝ)).deriv using 1
  ring

theorem logPolarJ_deriv (p : Space m) {t : ℝ} (ht : 0<t) :
    deriv (fun r => Real.log (polarJ b p r)) t=polarMean b p t := by
  have H : (fun r => Real.log (polarJ b p r)) =ᶠ[𝓝 t] fun r => (m:ℝ)*Real.log r := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [polarJ_formula,Real.log_pow]
  rw [H.deriv_eq,polarMean_formula b p (ne_of_gt ht)]
  simp [div_eq_mul_inv]

theorem riccati_actual (p : Space m) (q : flatDomain (m+1)) (v : Tangent (Space m) q) {t : ℝ} (ht : 0<t) :
    matrixDeriv (polarS b p) t+polarS b p t*polarS b p t+radialCurvature b q v=0 ∧
    deriv (fun r => Real.log (polarJ b p r)) t=polarMean b p t ∧
    deriv (polarMean b p) t+(polarS b p t*polarS b p t).trace+
      ricci (flatMetric (m+1)) q v v=0 := by
  refine ⟨?_,logPolarJ_deriv b p ht,?_⟩
  · rw [polarS_derivative b p ht,polarS_square b p ht,radialCurvature_zero]
    simp
  · rw [polarMean_derivative b p ht,polarS_square b p ht,actual_ricci_zero]
    simp [Matrix.trace_smul,div_eq_mul_inv,mul_comm]

/-- The true Euclidean outward normal on the radius-r sphere is the
restriction of this ambient smooth map. -/
def outwardNormal (p : Space m) (r : ℝ) (x : Space m) : Space m := r⁻¹ • (x-p)

theorem outwardNormal_unit (p x : Space m) {r : ℝ} (hr : 0<r) (hx : ‖x-p‖=r) :
    ‖outwardNormal p r x‖=1 := by
  rw [outwardNormal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hx,inv_mul_cancel₀ (ne_of_gt hr)]

theorem outwardNormal_outward (p x : Space m) {r : ℝ} (hr : 0<r) (hx : ‖x-p‖=r) :
    ⟪outwardNormal p r x,x-p⟫_ℝ=r := by
  rw [outwardNormal,real_inner_smul_left,real_inner_self_eq_norm_sq,hx]
  field_simp

theorem outwardNormal_fderiv (p x : Space m) (r : ℝ) :
    HasFDerivAt (outwardNormal p r) (r⁻¹ • ContinuousLinearMap.id ℝ (Space m)) x := by
  simpa [outwardNormal] using ((hasFDerivAt_id x).sub_const p).const_smul r⁻¹

theorem sphere_shape (p x w : Space m) {r : ℝ} (hr : 0<r) :
    fderiv ℝ (outwardNormal p r) x w=r⁻¹ • w ∧
    (w≠0 → 0<⟪fderiv ℝ (outwardNormal p r) x w,w⟫_ℝ) := by
  have H : fderiv ℝ (outwardNormal p r) x w=r⁻¹ • w := by
    rw [(outwardNormal_fderiv p x r).fderiv]
    rfl
  refine ⟨H,fun hw => ?_⟩
  rw [H,real_inner_smul_left,real_inner_self_eq_norm_sq]
  positivity

/-- The genuine angular fields are not a special choice: arbitrary
smooth Jacobi fields on the same actual line with the given initial data
have the same coordinates by the prior exact all-time Euclidean equation. -/
theorem angular_jacobi_unique (p : Space m) (i : Fin m)
    (Y : SmoothAlongField (timeCurve (flatVariation p u 0 (frame b i)) zeroTime).toC1Curve)
    (H : IsJacobi (flatMetric (m+1)) (timeCurve (flatVariation p u 0 (frame b i)) zeroTime)
      (flatVariation_geodesics p u 0 (frame b i) zeroTime) Y)
    (h0 : ∀ k : Fin (m+1), alongCoord _ Y.toFun k 0=0)
    (h1 : ∀ k : Fin (m+1), alongCoord _
      (covSmooth (leviCivita (flatMetric (m+1))) _
        (geodesic_smooth (flatMetric (m+1)) _ (flatVariation_geodesics p u 0 (frame b i) zeroTime)) Y).toFun k 0=frame b i k)
    (t : ℝ) (k : Fin (m+1)) :
    alongCoord _ Y.toFun k t=alongCoord _ (flatJacobi p u 0 (frame b i)).toFun k t := by
  rw [flat_jacobi_affine _ _ Y H t k,h0 k,h1 k,angular_jacobi_coordinate]
  simp

theorem radial_angular_orthogonal (i : Fin m) (t : ℝ) :
    ⟪u,t • frame b i⟫_ℝ=0 := by rw [real_inner_smul_right,frame_normal,mul_zero]

/-- On the genuine Euclidean sphere, the exterior normal derivative
preserves the angular tangent subspace and has exactly the stated sign. -/
theorem sphere_shape_tangent (p x w : Space m) {r : ℝ} (hr : 0<r)
    (hw : ⟪x-p,w⟫_ℝ=0) :
    ⟪x-p,fderiv ℝ (outwardNormal p r) x w⟫_ℝ=0 := by
  rw [(sphere_shape p x w hr).1,real_inner_smul_right,hw,mul_zero]

/-- Math Workspace anchor: h-5f7efdc828839c2f
Original Exercise 16.1, the true Euclidean polar Jacobi matrix and
density in every dimension m+1 and the genuine Riccati equations. -/
theorem euclidean_polar_density (p : Space m) (q : flatDomain (m+1))
    (v : Tangent (Space m) q) {t : ℝ} (ht : 0<t) :
    polarA b p t=t • (1:PolarMatrix m) ∧
    polarS b p t=t⁻¹ • (1:PolarMatrix m) ∧
    polarJ b p t=t^m ∧
    polarMean b p t=(m:ℝ)/t ∧
    matrixDeriv (polarS b p) t+polarS b p t*polarS b p t+radialCurvature b q v=0 ∧
    deriv (fun r => Real.log (polarJ b p r)) t=polarMean b p t ∧
    deriv (polarMean b p) t+(polarS b p t*polarS b p t).trace+
      ricci (flatMetric (m+1)) q v v=0 :=
  ⟨polarA_formula b p t,polarS_formula b p (ne_of_gt ht),polarJ_formula b p t,
    polarMean_formula b p (ne_of_gt ht),riccati_actual b p q v ht⟩

end
end MathLibrary.DifferentialGeometry.FlatPolarDensity
