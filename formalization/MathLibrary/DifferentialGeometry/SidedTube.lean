import MathLibrary.DifferentialGeometry.SphereTube
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.DifferentialGeometry.SidedTube

open Set MeasureTheory Metric Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology Interval
open MathLibrary.DifferentialGeometry.SphereTube
open MathLibrary.DifferentialGeometry.FlatPolarDensity (Space outwardNormal outwardNormal_unit sphere_shape normalBasis frame frame_inner)

noncomputable section
local notation "V" => Space 2

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The actual area Jacobian determinant of the normal-offset derivative
in an orthonormal tangent basis, as in the source (34.2). -/
def density (S : Mat) (t : ℝ) : ℝ := Matrix.det (1-t • S)

theorem density_expand (S : Mat) (t : ℝ) :
    density S t=1-t*Matrix.trace S+t^2*Matrix.det S := by
  rw [density,Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two]
  simp [Matrix.smul_apply]
  ring

def primitive (S : Mat) (t : ℝ) : ℝ :=
  t-Matrix.trace S*t^2/2+Matrix.det S*t^3/3

theorem primitive_deriv (S : Mat) (t : ℝ) :
    HasDerivAt (primitive S) (density S t) t := by
  have H := ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul (Matrix.trace S)).div_const 2)).add
    (((hasDerivAt_pow 3 t).const_mul (Matrix.det S)).div_const 3)
  convert H using 1
  rw [density_expand]
  ring

theorem integral_density (S : Mat) (a b : ℝ) :
    (∫ t in a..b,density S t)=primitive S b-primitive S a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    exact primitive_deriv S t
  · have H : Continuous (density S) := by
      rw [show density S=(fun t=>1-t*Matrix.trace S+t^2*Matrix.det S) from funext (density_expand S)]
      fun_prop
    exact H.intervalIntegrable a b

theorem plus_integral (S : Mat) (ε : ℝ) :
    (∫ t in (0:ℝ)..ε,density S t)=ε-ε^2/2*Matrix.trace S+ε^3/3*Matrix.det S := by
  rw [integral_density]
  unfold primitive
  ring

theorem minus_integral (S : Mat) (ε : ℝ) :
    (∫ t in -ε..(0:ℝ),density S t)=ε+ε^2/2*Matrix.trace S+ε^3/3*Matrix.det S := by
  rw [integral_density]
  unfold primitive
  ring

/-- Math Workspace anchor: h-c4e35e56dac44c58
The two side volumes obtained from the given source normal-coordinate
area factor (34.2), integrated over the actual surface measure. The
true shape operator field is represented by its two-by-two matrices. -/
def positiveSide {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X→Mat) (ε : ℝ) : ℝ :=
  ∫ x, (∫ t in (0:ℝ)..ε,density (S x) t) ∂μ

def negativeSide {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X→Mat) (ε : ℝ) : ℝ :=
  ∫ x, (∫ t in -ε..(0:ℝ),density (S x) t) ∂μ

theorem plus_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    Integrable (fun x=>∫ t in (0:ℝ)..ε,density (S x) t) μ := by
  simp_rw [plus_integral]
  exact ((integrable_const ε).sub (hτ.const_mul (ε^2/2))).add (hK.const_mul (ε^3/3))

theorem minus_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    Integrable (fun x=>∫ t in -ε..(0:ℝ),density (S x) t) μ := by
  simp_rw [minus_integral]
  exact ((integrable_const ε).add (hτ.const_mul (ε^2/2))).add (hK.const_mul (ε^3/3))

/-- The odd part is the signed mean-curvature trace; the even terms
cancel exactly, with no asymptotic approximation. This is the original
direct integration of the already given volume factor. -/
theorem side_difference {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    positiveSide μ S ε-negativeSide μ S ε =
      -ε^2*(∫ x,Matrix.trace (S x) ∂μ) := by
  rw [positiveSide,negativeSide,← integral_sub (plus_integrable μ S ε hτ hK)
    (minus_integrable μ S ε hτ hK)]
  have H : (fun x=> (∫ t in (0:ℝ)..ε,density (S x) t) -
      (∫ t in -ε..(0:ℝ),density (S x) t)) =
      (fun x=> -ε^2*Matrix.trace (S x)) := by
    funext x
    rw [plus_integral,minus_integral]
    ring
  rw [H,integral_const_mul]

/-- The actual orthonormal frame of the genuine radius sphere's exterior
normal complement. The sign convention is S=−Dν. -/
def sphereFrame (c : V) (R : ℝ) (hR : 0<R) (x : RadiusSphere c R) (i : Fin 2) : V :=
  frame (normalBasis (outwardNormal c R x)
    (outwardNormal_unit c x hR (by simpa [Metric.mem_sphere,dist_eq_norm] using x.property))) i

theorem sphere_frame_inner (c : V) (R : ℝ) (hR : 0<R) (x : RadiusSphere c R) (i j : Fin 2) :
    ⟪sphereFrame c R hR x i,sphereFrame c R hR x j⟫_ℝ=if i=j then 1 else 0 :=
  frame_inner _ i j

def sphereS (c : V) (R : ℝ) (hR : 0<R) (x : RadiusSphere c R) : Mat :=
  fun i j => ⟪sphereFrame c R hR x i, -(fderiv ℝ (outwardNormal c R) x (sphereFrame c R hR x j))⟫_ℝ

def sphereMatrix (R : ℝ) : Mat := (-R⁻¹) • 1

theorem sphere_shape_actual (c : V) (R : ℝ) (hR : 0<R) (x : RadiusSphere c R) :
    sphereS c R hR x=sphereMatrix R := by
  ext i j
  rw [sphereS,sphereMatrix,(sphere_shape c x (sphereFrame c R hR x j) hR).1,
    inner_neg_right,real_inner_smul_right,sphere_frame_inner]
  by_cases h : i=j
  · simp [h]
  · simp [h]

theorem sphere_trace_matrix (R : ℝ) :
    Matrix.trace (sphereMatrix R)= -2/R := by
  rw [sphereMatrix,Matrix.trace_fin_two]
  simp [div_eq_mul_inv]
  ring

theorem sphere_det_matrix (R : ℝ) :
    Matrix.det (sphereMatrix R)=(R⁻¹)^2 := by
  rw [sphereMatrix,Matrix.det_fin_two]
  simp
  ring

theorem sphere_trace_read (c : V) (R : ℝ) (hR : 0<R) (x : RadiusSphere c R) :
    Matrix.trace (sphereS c R hR x)= -2/R := by
  rw [sphere_shape_actual,sphere_trace_matrix]

theorem sphere_det_read (c : V) (R : ℝ) (hR : 0<R) (x : RadiusSphere c R) :
    Matrix.det (sphereS c R hR x)=(R⁻¹)^2 := by
  rw [sphere_shape_actual,sphere_det_matrix]

theorem sphere_trace_integral (c : V) (R : ℝ) (hR : 0<R) :
    (∫ x,Matrix.trace (sphereS c R hR x) ∂(radiusSurface c R hR)) = -8*Real.pi*R := by
  simp_rw [sphere_trace_read]
  rw [integral_const,smul_eq_mul,sphere_area c hR]
  field_simp [hR.ne']
  ring

theorem sphere_predicted_difference (c : V) {R : ℝ} (hR : 0<R) (ε : ℝ) :
    positiveSide (radiusSurface c R hR) (sphereS c R hR) ε-
      negativeSide (radiusSurface c R hR) (sphereS c R hR) ε=8*Real.pi*R*ε^2 := by
  letI : IsFiniteMeasure unitSurface := by unfold unitSurface; infer_instance
  letI : IsFiniteMeasure (radiusSurface c R hR) := ⟨by
    rw [radiusSurface,Measure.smul_apply,
      Measure.map_apply (radiusHomeo c R hR).continuous.measurable MeasurableSet.univ,preimage_univ]
    change ENNReal.ofReal (R^2)*unitSurface univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hτ : Integrable (fun x=>Matrix.trace (sphereS c R hR x)) (radiusSurface c R hR) := by
    simp_rw [sphere_trace_read]
    exact integrable_const _
  have hK : Integrable (fun x=>Matrix.det (sphereS c R hR x)) (radiusSurface c R hR) := by
    simp_rw [sphere_det_read]
    exact integrable_const _
  rw [side_difference _ _ _ hτ hK,sphere_trace_integral]
  ring

/-- The actual geometric two sides of the radius tube. These are sets
of real points, selected by which side of the original sphere they lie. -/
def outerTube (c : V) (R ε : ℝ) : Set V := tube c R ε ∩ {x | R<dist x c}

def innerTube (c : V) (R ε : ℝ) : Set V := tube c R ε ∩ {x | dist x c<R}

theorem outer_shell (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    outerTube c R ε=Metric.ball c (R+ε) \ Metric.closedBall c R := by
  rw [outerTube,tube_shell c (lt_trans hε hεR)]
  ext x
  simp only [mem_inter_iff,mem_diff,Metric.mem_ball,Metric.mem_closedBall,mem_setOf_eq,not_le]
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩

theorem inner_shell (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    innerTube c R ε=Metric.ball c R \ Metric.closedBall c (R-ε) := by
  rw [innerTube,tube_shell c (lt_trans hε hεR)]
  ext x
  simp only [mem_inter_iff,mem_diff,Metric.mem_ball,Metric.mem_closedBall,mem_setOf_eq,not_le]
  constructor
  · exact fun h=>⟨h.2,h.1.2⟩
  · intro h
    exact ⟨⟨by linarith [h.1],h.2⟩,h.1⟩

theorem volume_shell (c : V) {r s : ℝ} (hr : 0<r) (hrs : r<s) :
    (volume : Measure V).real (Metric.ball c s \ Metric.closedBall c r)=4*Real.pi/3*(s^3-r^3) := by
  have hsub : Metric.closedBall c r ⊆ Metric.ball c s := by
    intro x hx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hrs)
  have H : (volume : Measure V) (Metric.ball c s)≠⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  rw [measureReal_diff hsub measurableSet_closedBall H,ball_volume c (lt_trans hr hrs),
    closed_ball_volume c hr]
  ring

theorem outer_volume (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (outerTube c R ε)=4*Real.pi/3*((R+ε)^3-R^3) := by
  rw [outer_shell c hε hεR]
  exact volume_shell c (lt_trans hε hεR) (by linarith)

theorem inner_volume (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (innerTube c R ε)=4*Real.pi/3*(R^3-(R-ε)^3) := by
  rw [inner_shell c hε hεR]
  exact volume_shell c (by linarith) (by linarith)

theorem actual_sphere_difference (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (outerTube c R ε)-(volume : Measure V).real (innerTube c R ε)=
      4*Real.pi/3*((R+ε)^3+(R-ε)^3-2*R^3) := by
  rw [outer_volume c hε hεR,inner_volume c hε hεR]
  ring

theorem sphere_sign_check (c : V) {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (outerTube c R ε)-(volume : Measure V).real (innerTube c R ε)=
      positiveSide (radiusSurface c R hR) (sphereS c R hR) ε-
        negativeSide (radiusSurface c R hR) (sphereS c R hR) ε ∧
    (volume : Measure V).real (outerTube c R ε)-(volume : Measure V).real (innerTube c R ε)=
      8*Real.pi*R*ε^2 ∧ 0<8*Real.pi*R*ε^2 := by
  rw [actual_sphere_difference c hε hεR,sphere_predicted_difference c hR]
  have H : 4*Real.pi/3*((R+ε)^3+(R-ε)^3-2*R^3)=8*Real.pi*R*ε^2 := by ring
  exact ⟨H,H,by positivity⟩

end
end MathLibrary.DifferentialGeometry.SidedTube
