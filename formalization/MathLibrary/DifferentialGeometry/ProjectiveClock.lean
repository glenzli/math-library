import MathLibrary.DifferentialGeometry.ProjectiveDifference
import MathLibrary.DifferentialGeometry.FlatJacobi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.DifferentialGeometry.ProjectiveClock
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicReparam
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (realTime)
open MathLibrary.DifferentialGeometry.FlatJacobi

noncomputable section

variable {n : ℕ} (a : ℝ)

/-- Math Workspace anchor: h-72d025d26bc83f5a
The actual projective change of the Euclidean flat connection in dimension n+2. -/
def formCoeff (i : Fin (n+2)) : ℝ := if i=0 then a else 0

def entry (k i j : Fin (n+2)) : ℝ :=
  formCoeff a i * (if k=j then 1 else 0) + formCoeff a j * (if k=i then 1 else 0)

def newConnection (n : ℕ) : Connection (flatDomain (n+2)) :=
  ofCoefficients (fun k i j => realScalar (entry a k i j))

theorem coeff_reading (p : flatDomain (n+2)) (k i j : Fin (n+2)) :
    coefficients (newConnection a n) k i j p = entry a k i j := by
  rw [newConnection,ofCoefficients_coefficients,realScalar_apply]

theorem new_torsion : TorsionFree (newConnection a n) := by
  apply (torsion_iff _).mpr
  intro i j k
  apply ContMDiffMap.ext
  intro p
  rw [coeff_reading,coeff_reading,entry,entry,add_comm]

def psi (p : flatDomain (n+2)) : Tangent (Euclidean (n+2)) p →ₗ[ℝ] ℝ :=
  a • flatDx 0 p

theorem psi_reading (p : flatDomain (n+2)) (v : Tangent (Euclidean (n+2)) p) :
    psi a p v = a * (tangentBasis p).repr v 0 := by
  simp [psi,flatDx_reading,smul_eq_mul]

theorem pure_trace_actual (p : flatDomain (n+2))
    (X Y : CoordinateConnection.Field (flatDomain (n+2))) :
    realize ((newConnection a n).nabla X Y) p -
    realize ((flatConnection (n+2)).nabla X Y) p =
    psi a p (realize X p) • realize Y p + psi a p (realize Y p) • realize X p := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [map_sub,Finsupp.sub_apply,realize_coordinate,realize_coordinate,
    nabla_formula,nabla_formula,flat_coeff]
  simp only [connectionFormula,ContMDiffMap.coe_add,Pi.add_apply,map_add,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,psi_reading,realize_coordinate]
  change direction X (Y k) p + (∑ i, ∑ j, X i * Y j * coefficients (newConnection a n) k i j) p -
    (direction X (Y k) p + (∑ i, ∑ j, X i * Y j * (0 : Coefficients (flatDomain (n+2))) k i j) p) = _
  have h (c : Coefficients (flatDomain (n+2))) :
      (∑ i, ∑ j, X i * Y j * c k i j) p = ∑ i, ∑ j, X i p * Y j p * c k i j p := by
    change (ContMDiffMap.evalRingHom p) (∑ i, ∑ j, X i * Y j * c k i j) = _
    simp only [map_sum,map_mul]
    rfl
  rw [h,h]
  simp only [coeff_reading,Pi.zero_apply,ContMDiffMap.coe_zero,mul_zero,Finset.sum_const_zero,add_zero,
    add_sub_cancel_left]
  simp only [entry,mul_add,Finset.sum_add_distrib]
  congr 1
  · calc
      (∑ i : Fin (n+2), ∑ j : Fin (n+2), X i p * Y j p *
        (formCoeff a i * if k=j then 1 else 0)) =
          ∑ i : Fin (n+2), X i p * Y k p * formCoeff a i := by
            apply Finset.sum_congr rfl
            intro i _
            simp [mul_ite]
      _ = _ := by simp [formCoeff,mul_ite,eq_comm]; ring
  · rw [Finset.sum_comm]
    calc
      (∑ j : Fin (n+2), ∑ i : Fin (n+2), X i p * Y j p *
        (formCoeff a j * if k=i then 1 else 0)) =
          ∑ j : Fin (n+2), X k p * Y j p * formCoeff a j := by
            apply Finset.sum_congr rfl
            intro j _
            simp [mul_ite]
      _ = _ := by simp [formCoeff,mul_ite,eq_comm]; ring

def clock (t : ℝ) : ℝ := (Real.exp (2*a*t)-1)/(2*a)

theorem clock_hasDeriv (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (clock a) (Real.exp (2*a*t)) t := by
  have H := (((hasDerivAt_id t).const_mul (2*a)).exp.sub_const 1).div_const (2*a)
  convert H using 1; simp only [id_eq]; field_simp

theorem clock_deriv (ha : a ≠ 0) (t : ℝ) :
    deriv (clock a) t = Real.exp (2*a*t) := (clock_hasDeriv a ha t).deriv

theorem clock_ODE (ha : a ≠ 0) (t : ℝ) :
    deriv (deriv (clock a)) t = 2*a*deriv (clock a) t := by
  rw [funext (clock_deriv a ha)]
  have H := ((hasDerivAt_id t).const_mul (2*a)).exp
  have H' := H.deriv
  simp only [id_eq,mul_one] at H'
  rw [H']
  ring

theorem clock_initial (ha : a ≠ 0) :
    clock a 0 = 0 ∧ deriv (clock a) 0 = 1 := by
  simp [clock,clock_deriv a ha]

theorem clock_increasing (ha : a ≠ 0) (t : ℝ) :
    0 < deriv (clock a) t := by rw [clock_deriv a ha]; positivity

theorem clock_unique (ha : a ≠ 0) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (h0 : f 0=0) (h1 : deriv f 0=1)
    (hODE : ∀ t, deriv (deriv f) t=2*a*deriv f t) : f = clock a := by
  have hd : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  let q : ℝ → ℝ := fun t => deriv f t * Real.exp (-(2*a)*t)
  have hq (t : ℝ) : HasDerivAt q 0 t := by
    have H := (hd t).hasDerivAt.mul (((hasDerivAt_id t).const_mul (-(2*a))).exp)
    convert H using 1
    simp only [id_eq]
    rw [hODE]
    ring
  have hqc (t : ℝ) : q t=q 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun t _ => (hq t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hq t).deriv) (mem_univ t) (mem_univ 0)
  have hd' (t : ℝ) : deriv f t=Real.exp (2*a*t) := by
    have H := hqc t
    dsimp [q] at H
    rw [h1] at H
    simp only [mul_zero,Real.exp_zero,one_mul] at H
    rw [neg_mul,Real.exp_neg] at H
    exact (mul_inv_eq_one₀ (Real.exp_ne_zero _)).mp H
  have E := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (hf.differentiable (by norm_num)).differentiableOn
    (fun t _ => (clock_hasDeriv a ha t).differentiableAt.differentiableWithinAt)
    (fun t _ => by rw [hd',clock_deriv a ha])
    (mem_univ (0:ℝ)) (h0.trans (clock_initial a ha).1.symm)
  funext t
  exact E (mem_univ t)

def domain : Opens ℝ :=
  ⟨{s | 0<1+2*a*s}, isOpen_lt continuous_const (by fun_prop)⟩

def inverseClock (s : ℝ) : ℝ := Real.log (1+2*a*s)/(2*a)

theorem clock_linear (ha : a ≠ 0) (t : ℝ) :
    1+2*a*clock a t=Real.exp (2*a*t) := by
  unfold clock
  field_simp
  ring

theorem clock_mem (ha : a ≠ 0) (t : ℝ) : clock a t ∈ domain a := by
  change 0<1+2*a*clock a t
  rw [clock_linear a ha]
  positivity

theorem inverse_left (ha : a ≠ 0) (t : ℝ) :
    inverseClock a (clock a t)=t := by
  rw [inverseClock,clock_linear a ha,Real.log_exp]
  field_simp

theorem inverse_right (ha : a ≠ 0) (s : ↥(domain a)) :
    clock a (inverseClock a s)=s := by
  have hs : 0<1+2*a*(s:ℝ) := s.property
  unfold clock inverseClock
  rw [show 2*a*(Real.log (1+2*a*(s:ℝ))/(2*a))=Real.log (1+2*a*(s:ℝ)) by field_simp,
    Real.exp_log hs]
  field_simp
  ring

theorem clock_range (ha : a ≠ 0) : Set.range (clock a) = (domain a : Set ℝ) := by
  ext s
  constructor
  · rintro ⟨t,rfl⟩
    exact clock_mem a ha t
  · intro hs
    exact ⟨inverseClock a s, inverse_right a ha ⟨s,hs⟩⟩

theorem inverse_smooth : ContDiffOn ℝ 2 (inverseClock a) (domain a) := by
  have H : ContDiffOn ℝ 2 (fun s : ℝ => 1+2*a*s) (domain a) := by fun_prop
  exact (H.log (fun s hs => ne_of_gt (show 0<1+2*a*s from hs))).div_const _

theorem inverse_hasDeriv (ha : a ≠ 0) (s : ↥(domain a)) :
    HasDerivAt (inverseClock a) (1+2*a*(s:ℝ))⁻¹ s := by
  have h := ne_of_gt (show 0 < 1+2*a*(s:ℝ) from s.property)
  have H := (((hasDerivAt_id (s:ℝ)).const_mul (2*a)).const_add 1).log h
  convert H.div_const (2*a) using 1; simp only [id_eq]; field_simp

theorem inverse_second (ha : a ≠ 0) (s : ↥(domain a)) :
    deriv (deriv (inverseClock a)) s = -(2*a) / (1+2*a*(s:ℝ))^2 := by
  have E : deriv (inverseClock a) =ᶠ[𝓝 (s:ℝ)] fun r => (1+2*a*r)⁻¹ := by
    filter_upwards [(domain a).isOpen.mem_nhds s.property] with r hr
    exact (inverse_hasDeriv a ha ⟨r,hr⟩).deriv
  rw [E.deriv_eq]
  have h := ne_of_gt (show 0<1+2*a*(s:ℝ) from s.property)
  have H := (((hasDerivAt_id (s:ℝ)).const_mul (2*a)).const_add 1).inv h
  simpa using H.deriv

def axis (n : ℕ) : Euclidean (n+2) := EuclideanSpace.basisFun (Fin (n+2)) ℝ 0

theorem axis_component (i : Fin (n+2)) : axis n i = if i=0 then 1 else 0 := by
  simp [axis,EuclideanSpace.basisFun_apply]

def line (n : ℕ) : C2Curve (flatDomain (n+2)) realTime where
  x t := t • axis n
  maps := by intro t _; simp [flatDomain]
  c1 := (contDiff_id.smul contDiff_const).contDiffOn
  c2 := (contDiff_id.smul contDiff_const).contDiffOn

theorem line_velocity (t : ℝ) : deriv (line n).x t = axis n :=
  ((hasDerivAt_id t).smul_const (axis n)).deriv.trans (one_smul _ _)

theorem line_second (t : ℝ) (k : Fin (n+2)) :
    deriv (fun r => deriv (line n).x r k) t=0 := by
  simp only [line_velocity,deriv_const]

def inverseTime : TimeMap realTime (domain a) where
  f := inverseClock a
  maps := by intro s _; simp [realTime]
  c2 := inverse_smooth a

def affineLine (n : ℕ) : C2Curve (flatDomain (n+2)) (domain a) :=
  reparam (line n) (inverseTime a)

theorem affine_line_composition (ha : a ≠ 0) (t : ℝ) :
    (affineLine a n).x (clock a t) = (line n).x t := by
  change inverseClock a (clock a t) • axis n = t • axis n
  rw [inverse_left a ha]

theorem real_acceleration (c : Connection (flatDomain (n+2)))
    {I : Opens ℝ} (γ : C2Curve (flatDomain (n+2)) I) (t : ↥I) (k : Fin (n+2)) :
    (tangentBasis (point γ.toC1Curve t)).repr
      (covDerivative c γ.toC1Curve (velocityAlong γ) t) k =
      deriv (fun r => deriv γ.x r k) t +
        ∑ i, ∑ j, coefficients c k i j (point γ.toC1Curve t) * deriv γ.x t i * deriv γ.x t j := by
  rw [velocityAlong,covDerivative_formula]

theorem original_affine (t : ↥realTime) :
    covDerivative (flatConnection (n+2)) (line n).toC1Curve (velocityAlong (line n)) t=0 := by
  apply (tangentBasis (point (line n).toC1Curve t)).repr.injective
  ext k
  rw [real_acceleration,line_second,flat_coeff,map_zero,Finsupp.zero_apply]
  simp

theorem affine_actual (ha : a ≠ 0) (s : ↥(domain a)) :
    covDerivative (newConnection a n) (affineLine a n).toC1Curve (velocityAlong (affineLine a n)) s=0 := by
  apply (tangentBasis (point (affineLine a n).toC1Curve s)).repr.injective
  ext k
  rw [real_acceleration,map_zero,Finsupp.zero_apply]
  simp only [affineLine,reparam_second,reparam_velocity_component,line_velocity,
    inverseTime,coeff_reading,axis_component]
  rw [(inverse_hasDeriv a ha s).deriv,inverse_second a ha s]
  have hz : 1+2*a*(s:ℝ) ≠ 0 := ne_of_gt s.property
  simp [entry,formCoeff,eq_comm,mul_ite,ite_mul]
  split_ifs <;> field_simp <;> ring

def endpoint : ℝ := -1/(2*a)

theorem domain_positive (ha : 0<a) :
    (domain a : Set ℝ) = Ioi (endpoint a) := by
  ext s
  change (0<1+2*a*s ↔ -1/(2*a)<s)
  rw [div_lt_iff₀ (by positivity : 0<2*a)]
  constructor <;> intro h <;> nlinarith

theorem domain_negative (ha : a<0) :
    (domain a : Set ℝ) = Iio (endpoint a) := by
  ext s
  change (0<1+2*a*s ↔ s< -1/(2*a))
  rw [lt_div_iff_of_neg (by linarith : 2*a<0)]
  constructor <;> intro h <;> nlinarith

theorem endpoint_not_mem (ha : a ≠ 0) : endpoint a ∉ domain a := by
  change ¬ 0<1+2*a*(-1/(2*a))
  field_simp
  linarith

theorem lower_limit (ha : 0<a) :
    Tendsto (clock a) atBot (𝓝 (endpoint a)) := by
  have H := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (show 0<2*a by positivity)).mpr tendsto_id)
  simpa [clock,endpoint] using (H.sub_const 1).div_const (2*a)

theorem upper_limit (ha : a<0) :
    Tendsto (clock a) atTop (𝓝 (endpoint a)) := by
  have H := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (show 2*a<0 by linarith)).mpr tendsto_id)
  simpa [clock,endpoint] using (H.sub_const 1).div_const (2*a)

theorem affine_leaves_compact_lower (ha : a ≠ 0) (K : Set (Euclidean (n+2)))
    (hK : IsCompact K) : ∀ᶠ t : ℝ in atBot, (affineLine a n).x (clock a t) ∉ K := by
  obtain ⟨b,hb⟩ := hK.bddBelow_image
    (EuclideanSpace.proj 0 : Euclidean (n+2) →L[ℝ] ℝ).continuous.continuousOn
  filter_upwards [eventually_lt_atBot b] with t ht
  intro h
  have H := hb (mem_image_of_mem (fun x : Euclidean (n+2) => x 0) h)
  rw [affine_line_composition a ha] at H
  change b ≤ (t • axis n) 0 at H
  simp [axis_component] at H
  linarith

theorem affine_leaves_compact_upper (ha : a ≠ 0) (K : Set (Euclidean (n+2)))
    (hK : IsCompact K) : ∀ᶠ t : ℝ in atTop, (affineLine a n).x (clock a t) ∉ K := by
  obtain ⟨b,hb⟩ := hK.bddAbove_image
    (EuclideanSpace.proj 0 : Euclidean (n+2) →L[ℝ] ℝ).continuous.continuousOn
  filter_upwards [eventually_gt_atTop b] with t ht
  intro h
  have H := hb (mem_image_of_mem (fun x : Euclidean (n+2) => x 0) h)
  rw [affine_line_composition a ha] at H
  change (t • axis n) 0 ≤ b at H
  simp [axis_component] at H
  linarith

/-- The actual curve cannot be extended continuously at its finite endpoint,
so in particular it is an incomplete affine geodesic. -/
theorem no_continuous_extension (ha : a ≠ 0) :
    ¬ ∃ f : ℝ → Euclidean (n+2), ContinuousAt f (endpoint a) ∧
      ∀ s ∈ domain a, f s = (affineLine a n).x s := by
  rintro ⟨f,hf,he⟩
  have H (t : ℝ) : f (clock a t) 0=t := by
    rw [he _ (clock_mem a ha t),affine_line_composition a ha]
    change (t • axis n) 0=t
    simp [axis_component]
  have hc : ContinuousAt (fun s => f s 0) (endpoint a) :=
    (EuclideanSpace.proj 0 : Euclidean (n+2) →L[ℝ] ℝ).continuous.continuousAt.comp hf
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have L := hc.tendsto.comp (upper_limit a hneg)
    have L' : Tendsto (fun t : ℝ => t) atTop (𝓝 (f (endpoint a) 0)) := L.congr H
    exact not_tendsto_atTop_of_tendsto_nhds L' tendsto_id
  · have L := hc.tendsto.comp (lower_limit a hpos)
    have L' : Tendsto (fun t : ℝ => t) atBot (𝓝 (f (endpoint a) 0)) := L.congr H
    exact not_tendsto_atBot_of_tendsto_nhds L' tendsto_id

end
end MathLibrary.DifferentialGeometry.ProjectiveClock
