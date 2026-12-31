import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.DifferentialGeometry.WeightedIndexSquare
open Set MeasureTheory
noncomputable section

/-- The actual finite-dimensional radial Ricci read of the smooth scalar
restriction F=f∘γ along the given unit-speed geodesic. -/
def effectiveRicci (n : ℕ) (N : ℝ) (ric F : ℝ→ℝ) (t : ℝ) : ℝ :=
  ric t+deriv (deriv F) t-(deriv F t)^2/(N-(n:ℝ))

/-- The precise integrand for the sum of index forms (51.2). -/
def indexIntegrand (n : ℕ) (ric φ : ℝ→ℝ) (t : ℝ) : ℝ :=
  ((n:ℝ)-1)*(deriv φ t)^2-ric t*(φ t)^2

def indexTrace (n : ℕ) (ric φ : ℝ→ℝ) (l : ℝ) : ℝ :=
  ∫ t in 0..l,indexIntegrand n ric φ t

/-- The model comparison integrand and the actual product derivative
that disappears because the endpoints of φ vanish. -/
def modelIntegrand (n : ℕ) (N κ : ℝ) (F φ : ℝ→ℝ) (t : ℝ) : ℝ :=
  (N-1)*((deriv φ t)^2-κ*(φ t)^2)-
    (1/(N-(n:ℝ)))*(deriv F t*φ t+(N-(n:ℝ))*deriv φ t)^2

def boundaryDerivative (F φ : ℝ→ℝ) (t : ℝ) : ℝ :=
  deriv (deriv F) t*(φ t)^2+deriv F t*(2*φ t*deriv φ t)

theorem q_smooth {F : ℝ→ℝ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (deriv F) :=
  hF.deriv'

/-- Genuine product integration; this is not an axiom or assumed
cancellation. Both endpoint values of the actual test function are zero. -/
theorem boundary_integral_zero (F φ : ℝ→ℝ) (l : ℝ)
    (hF : ContDiff ℝ 2 F) (hφ : ContDiff ℝ 1 φ) (h0 : φ 0=0) (hl : φ l=0) :
    (∫ t in 0..l,boundaryDerivative F φ t)=0 := by
  have hq := q_smooth hF
  have hφd : ∀ t : ℝ, HasDerivAt (fun s=>φ s^2) (2*φ t*deriv φ t) t := by
    intro t
    convert ((hφ.differentiable one_ne_zero t).hasDerivAt.pow 2) using 1
    ring
  have hpd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hq2 : Continuous (deriv (deriv F)) := hq.continuous_deriv le_rfl
  have hsq : Continuous (fun t=>2*φ t*deriv φ t) :=
    (continuous_const.mul hφ.continuous).mul hpd
  have H := intervalIntegral.integral_deriv_mul_eq_sub
    (u:=deriv F) (v:=fun t=>φ t^2) (u':=deriv (deriv F))
    (v':=fun t=>2*φ t*deriv φ t) (a:=0) (b:=l)
    (fun t _=>(hq.differentiable one_ne_zero t).hasDerivAt)
    (fun t _=>hφd t) (hq2.intervalIntegrable _ _) (hsq.intervalIntegrable _ _)
  simpa [boundaryDerivative,h0,hl] using H

/-- The negative sign in the paired answer's integration by parts. -/
theorem parts_sign (F φ : ℝ→ℝ) (l : ℝ)
    (hF : ContDiff ℝ 2 F) (hφ : ContDiff ℝ 1 φ) (h0 : φ 0=0) (hl : φ l=0) :
    (∫ t in 0..l,deriv (deriv F) t*(φ t)^2)=
      -2*(∫ t in 0..l,deriv F t*φ t*deriv φ t) := by
  have hq := q_smooth hF
  have hpd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hq2 : Continuous (deriv (deriv F)) := hq.continuous_deriv le_rfl
  have hA : Continuous (fun t=>deriv (deriv F) t*(φ t)^2) :=
    hq2.mul (hφ.continuous.pow 2)
  have hB : Continuous (fun t=>deriv F t*(2*φ t*deriv φ t)) :=
    hq.continuous.mul ((continuous_const.mul hφ.continuous).mul hpd)
  have H := boundary_integral_zero F φ l hF hφ h0 hl
  unfold boundaryDerivative at H
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at H
  have H2 : (∫ t in 0..l,deriv F t*(2*φ t*deriv φ t))=
      2*(∫ t in 0..l,deriv F t*φ t*deriv φ t) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [H2] at H
  linarith

/-- Exact square identity for any real finite effective dimension N. -/
theorem complete_square (n : ℕ) {N : ℝ} (hN : (n:ℝ)<N) (q p v : ℝ) :
    ((n:ℝ)-1)*v^2-2*q*p*v-q^2*p^2/(N-(n:ℝ))=
      (N-1)*v^2-(q*p+(N-(n:ℝ))*v)^2/(N-(n:ℝ)) := by
  have hd : N-(n:ℝ)≠0 := (sub_pos.mpr hN).ne'
  field_simp [hd]
  ring

/-- Before integrating, the total defect also contains the actual
nonnegative excess of the effective radial Ricci over its lower bound. -/
theorem pointwise_identity (n : ℕ) {N : ℝ} (hN : (n:ℝ)<N) (κ : ℝ)
    (ric F φ : ℝ→ℝ) (t : ℝ) :
    indexIntegrand n ric φ t=modelIntegrand n N κ F φ t+boundaryDerivative F φ t-
      (effectiveRicci n N ric F t-(N-1)*κ)*(φ t)^2 := by
  have hd : N-(n:ℝ)≠0 := (sub_pos.mpr hN).ne'
  unfold indexIntegrand modelIntegrand boundaryDerivative effectiveRicci
  field_simp [hd]
  ring

/-- Genuine integrated comparison. The source's (51.2) is explicitly
used as antecedent; this does not assert a construction of the full
Riemannian second variation or the parallel normal frame. -/
theorem index_upper (n : ℕ) {N κ l : ℝ} (hN : (n:ℝ)<N) (hl0 : 0≤l)
    (ric F φ : ℝ→ℝ) (hric : Continuous ric) (hF : ContDiff ℝ 2 F) (hφ : ContDiff ℝ 1 φ)
    (h0 : φ 0=0) (hl : φ l=0)
    (hRic : ∀ t∈Icc 0 l,(N-1)*κ≤effectiveRicci n N ric F t) :
    indexTrace n ric φ l≤(N-1)*(∫ t in 0..l,(deriv φ t)^2-κ*(φ t)^2)-
      (1/(N-(n:ℝ)))*(∫ t in 0..l,(deriv F t*φ t+(N-(n:ℝ))*deriv φ t)^2) := by
  have hq := q_smooth hF
  have hp := hφ.continuous
  have hpd := hφ.continuous_deriv le_rfl
  have hq0 := hq.continuous
  have hqd := hq.continuous_deriv le_rfl
  have hI : Continuous (indexIntegrand n ric φ) := by
    unfold indexIntegrand
    fun_prop
  have hM : Continuous (modelIntegrand n N κ F φ) := by
    unfold modelIntegrand
    fun_prop
  have hB : Continuous (boundaryDerivative F φ) := by
    unfold boundaryDerivative
    fun_prop
  have hS : Continuous (fun t=>(N-1)*((deriv φ t)^2-κ*(φ t)^2)) := by fun_prop
  have hT : Continuous (fun t=>(1/(N-(n:ℝ)))*(deriv F t*φ t+(N-(n:ℝ))*deriv φ t)^2) := by fun_prop
  have H := intervalIntegral.integral_mono_on (μ:=volume) (f:=indexIntegrand n ric φ)
    (g:=fun t=>modelIntegrand n N κ F φ t+boundaryDerivative F φ t)
    hl0 (hI.intervalIntegrable _ _) ((hM.add hB).intervalIntegrable _ _) (fun t ht=>by
      rw [pointwise_identity n hN κ ric F φ t]
      exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hRic t ht)) (sq_nonneg _)))
  rw [intervalIntegral.integral_add (hM.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    boundary_integral_zero F φ l hF hφ h0 hl,add_zero] at H
  unfold modelIntegrand at H
  rw [intervalIntegral.integral_sub (hS.intervalIntegrable _ _) (hT.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  exact H

/-- Math Workspace anchor: h-49dc950d7cdb1872
The whole original exercise from (51.2), including the actual
integration-by-parts sign and dimension coefficient. -/
theorem original_exercise (n : ℕ) (_hn : 2≤n) {N κ l : ℝ} (hN : (n:ℝ)<N)
    (_hκ : 0<κ) (hl0 : 0≤l)
    (ric F φ : ℝ→ℝ) (hric : Continuous ric) (hF : ContDiff ℝ 2 F) (hφ : ContDiff ℝ 1 φ)
    (h0 : φ 0=0) (hl : φ l=0)
    (hRic : ∀ t∈Icc 0 l,(N-1)*κ≤effectiveRicci n N ric F t)
    (hindex : 0 ≤ indexTrace n ric φ l) :
    ((∫ t in 0..l,deriv (deriv F) t*(φ t)^2)=
      -2*(∫ t in 0..l,deriv F t*φ t*deriv φ t)) ∧
    (∀ q p v : ℝ,((n:ℝ)-1)*v^2-2*q*p*v-q^2*p^2/(N-(n:ℝ))=
      (N-1)*v^2-(q*p+(N-(n:ℝ))*v)^2/(N-(n:ℝ))) ∧
    0 ≤ indexTrace n ric φ l ∧
    indexTrace n ric φ l≤(N-1)*(∫ t in 0..l,(deriv φ t)^2-κ*(φ t)^2)-
      (1/(N-(n:ℝ)))*(∫ t in 0..l,(deriv F t*φ t+(N-(n:ℝ))*deriv φ t)^2) := by
  exact ⟨parts_sign F φ l hF hφ h0 hl,complete_square n hN,hindex,
    index_upper n hN hl0 ric F φ hric hF hφ h0 hl hRic⟩

end
end MathLibrary.DifferentialGeometry.WeightedIndexSquare
