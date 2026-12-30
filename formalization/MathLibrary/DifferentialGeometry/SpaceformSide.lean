import MathLibrary.DifferentialGeometry.SphericalTubeReadout
import MathLibrary.DifferentialGeometry.SidedTube

namespace MathLibrary.DifferentialGeometry.SpaceformSide
open Set MeasureTheory Matrix
open scoped Topology Interval

noncomputable section

/-- Actual space-form scalar Jacobi functions of chapter 36 for any real
ambient curvature, with their ordinary derivative as the second function. -/
def s (c : ℝ) : ℝ→ℝ :=
  if 0<c then fun t=>Real.sin (Real.sqrt c*t)/Real.sqrt c
  else if c=0 then id
  else fun t=>Real.sinh (Real.sqrt (-c)*t)/Real.sqrt (-c)

def k (c : ℝ) : ℝ→ℝ := deriv (s c)

def kExplicit (c : ℝ) (t : ℝ) : ℝ :=
  if 0<c then Real.cos (Real.sqrt c*t)
  else if c=0 then 1 else Real.cosh (Real.sqrt (-c)*t)

theorem s_hasDeriv (c t : ℝ) : HasDerivAt (s c) (kExplicit c t) t := by
  by_cases hc : 0<c
  · rw [s,kExplicit,if_pos hc,if_pos hc]
    have H := ((Real.hasDerivAt_sin (Real.sqrt c*t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt c))).div_const (Real.sqrt c)
    convert H using 1
    field_simp [(Real.sqrt_pos_of_pos hc).ne']
  · by_cases hc0 : c=0
    · rw [s,kExplicit,if_neg hc,if_neg hc,if_pos hc0,if_pos hc0]
      exact hasDerivAt_id t
    · rw [s,kExplicit,if_neg hc,if_neg hc,if_neg hc0,if_neg hc0]
      have hn : 0< -c := by
        have hle := le_of_not_gt hc
        exact neg_pos.mpr (lt_of_le_of_ne hle hc0)
      have H := ((Real.hasDerivAt_sinh (Real.sqrt (-c)*t)).comp t
        ((hasDerivAt_id t).const_mul (Real.sqrt (-c)))).div_const (Real.sqrt (-c))
      convert H using 1
      field_simp [(Real.sqrt_pos_of_pos hn).ne']

theorem k_eq (c : ℝ) : k c=kExplicit c :=
  funext fun t=>(s_hasDeriv c t).deriv

theorem actual_deriv (c t : ℝ) : HasDerivAt (s c) (k c t) t := by
  rw [k_eq]
  exact s_hasDeriv c t

theorem s_zero (c : ℝ) : s c 0=0 := by
  by_cases hc : 0<c
  · simp [s,hc]
  · by_cases hc0 : c=0 <;> simp [s,hc,hc0]

theorem s_odd (c t : ℝ) : s c (-t)= -s c t := by
  by_cases hc : 0<c
  · simp [s,hc,mul_neg,Real.sin_neg,neg_div]
  · by_cases hc0 : c=0
    · simp [s,hc0]
    · simp [s,hc,hc0,mul_neg,Real.sinh_neg,neg_div]

theorem k_even (c t : ℝ) : k c (-t)=k c t := by
  rw [k_eq]
  by_cases hc : 0<c
  · simp [kExplicit,hc,mul_neg,Real.cos_neg]
  · by_cases hc0 : c=0
    · simp [kExplicit,hc0]
    · simp [kExplicit,hc,hc0,mul_neg,Real.cosh_neg]

theorem s_continuous (c : ℝ) : Continuous (s c) :=
  (show Differentiable ℝ (s c) from fun t=>(actual_deriv c t).differentiableAt).continuous

theorem k_continuous (c : ℝ) : Continuous (k c) := by
  rw [k_eq]
  by_cases hc : 0<c
  · have H : kExplicit c=(fun t=>Real.cos (Real.sqrt c*t)) := by
      funext t; simp [kExplicit,hc]
    rw [H]
    fun_prop
  · by_cases hc0 : c=0
    · have H : kExplicit c=(fun _=>(1:ℝ)) := by
        funext t; simp [kExplicit,hc0]
      rw [H]
      exact continuous_const
    · have H : kExplicit c=(fun t=>Real.cosh (Real.sqrt (-c)*t)) := by
        funext t; simp [kExplicit,hc,hc0]
      rw [H]
      fun_prop

theorem cross_primitive (c t : ℝ) :
    HasDerivAt (fun x=>(s c x)^2/2) (k c t*s c t) t := by
  have H := ((actual_deriv c t).pow 2).div_const 2
  convert H using 1
  ring

theorem cross_integral (c e : ℝ) :
    (∫ t in (0:ℝ)..e,k c t*s c t)=(s c e)^2/2 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>cross_primitive c t) (((k_continuous c).mul (s_continuous c)).intervalIntegrable (μ:=volume) 0 e)
  simpa [s_zero] using H

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Actual determinant of the two-dimensional normal-coordinate Jacobi
matrix kI−sS appearing in the source, before the surface integration. -/
def density (c : ℝ) (S : Mat) (t : ℝ) : ℝ :=
  Matrix.det (k c t • (1:Mat) - s c t • S)

theorem density_expand (c : ℝ) (S : Mat) (t : ℝ) :
    density c S t=(k c t)^2-Matrix.trace S*(k c t*s c t)+
      Matrix.det S*(s c t)^2 := by
  rw [density,Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two]
  simp [Matrix.smul_apply]
  ring

theorem density_flip (c : ℝ) (S : Mat) (t : ℝ) :
    density c S (-t)=density c (-S) t := by
  rw [density,density,s_odd,k_even,neg_smul,smul_neg]

theorem density_continuous (c : ℝ) (S : Mat) : Continuous (density c S) := by
  rw [show density c S=(fun t=>(k c t)^2-Matrix.trace S*(k c t*s c t)+
    Matrix.det S*(s c t)^2) from funext (density_expand c S)]
  exact (((k_continuous c).pow 2).sub
    (continuous_const.mul ((k_continuous c).mul (s_continuous c)))).add
    (continuous_const.mul ((s_continuous c).pow 2))

def evenA (c e : ℝ) := ∫ t in (0:ℝ)..e,(k c t)^2
def evenB (c e : ℝ) := ∫ t in (0:ℝ)..e,(s c t)^2

theorem plus_integral (c : ℝ) (S : Mat) (e : ℝ) :
    (∫ t in (0:ℝ)..e,density c S t)=
      evenA c e-(s c e)^2/2*Matrix.trace S+evenB c e*Matrix.det S := by
  have hA := ((k_continuous c).pow 2).intervalIntegrable (μ:=volume) 0 e
  have hM : IntervalIntegrable (fun t=>Matrix.trace S*(k c t*s c t)) volume 0 e :=
    ((continuous_const : Continuous (fun _ : ℝ=>Matrix.trace S)).mul
    ((k_continuous c).mul (s_continuous c))).intervalIntegrable (μ:=volume) 0 e
  have hD : IntervalIntegrable (fun t=>Matrix.det S*(s c t)^2) volume 0 e :=
    ((continuous_const : Continuous (fun _ : ℝ=>Matrix.det S)).mul
    ((s_continuous c).pow 2)).intervalIntegrable (μ:=volume) 0 e
  have HH : density c S=(fun t=>(k c t)^2-Matrix.trace S*(k c t*s c t)+
      Matrix.det S*(s c t)^2) := funext (density_expand c S)
  rw [HH]
  change (∫ t in (0:ℝ)..e,(k c t)^2-Matrix.trace S*(k c t*s c t)+Matrix.det S*(s c t)^2)=_
  rw [intervalIntegral.integral_add (hA.sub hM) hD,
    intervalIntegral.integral_sub hA hM,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,cross_integral,evenA,evenB]
  ring

theorem minus_as_plus (c : ℝ) (S : Mat) (e : ℝ) :
    (∫ t in -e..(0:ℝ),density c S t)=(∫ t in (0:ℝ)..e,density c (-S) t) := by
  have H := intervalIntegral.integral_comp_neg (f:=density c S) (a:=0) (b:=e)
  rw [neg_zero] at H
  simp_rw [density_flip] at H
  exact H.symm

theorem minus_integral (c : ℝ) (S : Mat) (e : ℝ) :
    (∫ t in -e..(0:ℝ),density c S t)=
      evenA c e+(s c e)^2/2*Matrix.trace S+evenB c e*Matrix.det S := by
  have H : Matrix.det (-S)=Matrix.det S := by
    rw [Matrix.det_neg]
    norm_num
  rw [minus_as_plus,plus_integral,Matrix.trace_neg,H]
  ring

section Surface
variable {X : Type*} [MeasurableSpace X]

/-- Actual normal-coordinate volume integrals against surface measure, as
given in (36.2) on an admissible normal injectivity tube. -/
def positiveSide (μ : Measure X) (c : ℝ) (S : X→Mat) (e : ℝ) : ℝ :=
  ∫ x,(∫ t in (0:ℝ)..e,density c (S x) t) ∂μ

def negativeSide (μ : Measure X) (c : ℝ) (S : X→Mat) (e : ℝ) : ℝ :=
  ∫ x,(∫ t in -e..(0:ℝ),density c (S x) t) ∂μ

theorem plus_integrable (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ)
    (S : X→Mat) (e : ℝ)
    (ht : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hd : Integrable (fun x=>Matrix.det (S x)) μ) :
    Integrable (fun x=>∫ t in (0:ℝ)..e,density c (S x) t) μ := by
  simp_rw [plus_integral]
  exact ((integrable_const (evenA c e)).sub (ht.const_mul ((s c e)^2/2))).add
    (hd.const_mul (evenB c e))

theorem minus_integrable (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ)
    (S : X→Mat) (e : ℝ)
    (ht : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hd : Integrable (fun x=>Matrix.det (S x)) μ) :
    Integrable (fun x=>∫ t in -e..(0:ℝ),density c (S x) t) μ := by
  simp_rw [minus_integral]
  exact ((integrable_const (evenA c e)).add (ht.const_mul ((s c e)^2/2))).add
    (hd.const_mul (evenB c e))

/-- Math Workspace anchor: h-dee7aa9d45478d90
The exact signed normal-coordinate tube volume difference in every real
space-form curvature, using true surface measure and determinant. -/
theorem side_difference (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ)
    (S : X→Mat) (e : ℝ)
    (ht : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hd : Integrable (fun x=>Matrix.det (S x)) μ) :
    positiveSide μ c S e-negativeSide μ c S e=
      -(s c e)^2*(∫ x,Matrix.trace (S x) ∂μ) := by
  rw [positiveSide,negativeSide,←integral_sub (plus_integrable μ c S e ht hd)
    (minus_integrable μ c S e ht hd)]
  have H : (fun x=>(∫ t in (0:ℝ)..e,density c (S x) t)-
      (∫ t in -e..(0:ℝ),density c (S x) t)) =
      (fun x=> -(s c e)^2*Matrix.trace (S x)) := by
    funext x
    rw [plus_integral,minus_integral]
    ring
  rw [H,integral_const_mul]

/-- Reversing the actual oriented shape operator reverses the principal
curvatures and swaps the two genuine normal-coordinate integrals. -/
theorem reversal (μ : Measure X) (c : ℝ) (S : X→Mat) (e : ℝ) :
    positiveSide μ c (fun x=> -S x) e=negativeSide μ c S e ∧
    negativeSide μ c (fun x=> -S x) e=positiveSide μ c S e := by
  constructor
  · unfold positiveSide negativeSide
    simp_rw [minus_as_plus]
  · unfold positiveSide negativeSide
    simp_rw [minus_as_plus]
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg (fun M : Mat=>∫ t in (0:ℝ)..e,density c M t) (neg_neg (S x))

theorem reversal_difference (μ : Measure X) (c : ℝ) (S : X→Mat) (e : ℝ) :
    positiveSide μ c (fun x=> -S x) e-negativeSide μ c (fun x=> -S x) e=
      -(positiveSide μ c S e-negativeSide μ c S e) := by
  rw [(reversal μ c S e).1,(reversal μ c S e).2]
  ring

/-- The principal-coordinate trace is the sum of the two actual principal
curvatures, as in the original exercise. -/
def principalShape (κ₁ κ₂ : ℝ) : Mat := Matrix.diagonal ![κ₁,κ₂]

theorem principal_trace (κ₁ κ₂ : ℝ) :
    Matrix.trace (principalShape κ₁ κ₂)=κ₁+κ₂ := by
  rw [principalShape,Matrix.trace_fin_two]
  simp

theorem principal_det (κ₁ κ₂ : ℝ) :
    Matrix.det (principalShape κ₁ κ₂)=κ₁*κ₂ := by
  rw [principalShape,Matrix.det_fin_two]
  simp

theorem principal_reversal (κ₁ κ₂ : ℝ) :
    principalShape (-κ₁) (-κ₂)= -principalShape κ₁ κ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [principalShape]

theorem actual_principal_difference (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ)
    (κ₁ κ₂ : X→ℝ) (e Vpos Vneg : ℝ)
    (ht : Integrable (fun x=>κ₁ x+κ₂ x) μ)
    (hd : Integrable (fun x=>κ₁ x*κ₂ x) μ)
    (hP : Vpos=positiveSide μ c (fun x=>principalShape (κ₁ x) (κ₂ x)) e)
    (hN : Vneg=negativeSide μ c (fun x=>principalShape (κ₁ x) (κ₂ x)) e) :
    Vpos-Vneg= -(s c e)^2*(∫ x,κ₁ x+κ₂ x ∂μ) := by
  have HT : Integrable (fun x=>Matrix.trace (principalShape (κ₁ x) (κ₂ x))) μ := by
    simpa only [principal_trace] using ht
  have HD : Integrable (fun x=>Matrix.det (principalShape (κ₁ x) (κ₂ x))) μ := by
    simpa only [principal_det] using hd
  rw [hP,hN,side_difference μ c (fun x=>principalShape (κ₁ x) (κ₂ x)) e HT HD]
  simp_rw [principal_trace]

end Surface
end
end MathLibrary.DifferentialGeometry.SpaceformSide
