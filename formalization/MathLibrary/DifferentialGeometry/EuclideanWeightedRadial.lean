import MathLibrary.DifferentialGeometry.WeightedBishopAverage
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.DifferentialGeometry.EuclideanWeightedRadial
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology BigOperators Real InnerProductSpace ENNReal
open MathLibrary.DifferentialGeometry.WeightedBishopAverage (modelS modelWeight modelVolume acc)
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def radius (x : E n) : ℝ := ‖x‖

/-- The first derivative of the actual Euclidean distance from zero,
proved by differentiating the square norm and square root. -/
theorem radius_hasFDeriv {x : E n} (hx : x≠0) :
    HasFDerivAt radius (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
  have H := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  convert H using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext w
    simp only [Real.sqrt_sq (norm_nonneg x),ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [hn]
    simp [mul_comm]

theorem radius_fderiv {x : E n} (hx : x≠0) :
    fderiv ℝ radius x=‖x‖⁻¹ • innerSL ℝ x :=
  (radius_hasFDeriv hx).fderiv

/-- The actual second Fréchet derivative, evaluated in any pair of
directions. The nonzero hypothesis is local, not a formal singular
value at the basepoint. -/
theorem radius_hessian {x : E n} (hx : x≠0) (v w : E n) :
    iteratedFDeriv ℝ 2 radius x ![v,w]=
      inner ℝ v w/‖x‖-(inner ℝ x v*inner ℝ x w)/‖x‖^3 := by
  have hn : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
  have HE : fderiv ℝ radius =ᶠ[𝓝 x] (fun y : E n=>‖y‖⁻¹ • innerSL ℝ y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact radius_fderiv hy
  have Hi := (hasDerivAt_inv hn).comp_hasFDerivAt x (radius_hasFDeriv hx)
  have H := Hi.smul ((innerSL ℝ (E:=E n)).hasFDerivAt (x:=x))
  rw [iteratedFDeriv_two_apply,HE.fderiv_eq]
  change fderiv ℝ (fun y : E n=>‖y‖⁻¹ • innerSL ℝ y) x v w=_
  change HasFDerivAt (fun y : E n=>‖y‖⁻¹ • innerSL ℝ y) _ x at H
  rw [H.fderiv]
  change ‖x‖⁻¹*inner ℝ v w+(-(‖x‖^2)⁻¹*(‖x‖⁻¹*inner ℝ x v))*inner ℝ x w=_
  field_simp [hn]
  ring

theorem basis_hessian {x : E n} (hx : x≠0) (i : Fin n) :
    iteratedFDeriv ℝ 2 radius x
      ![EuclideanSpace.basisFun (Fin n) ℝ i,EuclideanSpace.basisFun (Fin n) ℝ i] =
      1/‖x‖-(x i)^2/‖x‖^3 := by
  rw [radius_hessian hx]
  have H : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i)=1 :=
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i i).trans (if_pos rfl)
  rw [H,EuclideanSpace.inner_basisFun_real]
  ring

/-- True Euclidean Laplacian, computed from the trace of the true
second differential. -/
theorem radial_laplacian {x : E n} (hx : x≠0) :
    Laplacian.laplacian radius x=((n:ℝ)-1)/‖x‖ := by
  have HL := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (radius (n:=n)) (EuclideanSpace.basisFun (Fin n) ℝ)) x
  rw [show Laplacian.laplacian (radius (n:=n)) x=
    ∑ i : Fin n,iteratedFDeriv ℝ 2 radius x
      ![EuclideanSpace.basisFun (Fin n) ℝ i,EuclideanSpace.basisFun (Fin n) ℝ i] from HL]
  simp_rw [basis_hessian hx]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,←Finset.sum_div]
  have H : (∑ i : Fin n,(x i)^2)=‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs,sq_abs]
  rw [H]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- The actual unweighted (f=0) drift Laplacian on the genuine norm. -/
def weightedL (x : E n) : ℝ :=
  Laplacian.laplacian radius x-
    inner ℝ (gradient (fun _ : E n=>(0:ℝ)) x) (gradient radius x)

theorem weighted_radius_read {x : E n} (hx : x≠0) :
    weightedL x=((n:ℝ)-1)/‖x‖ := by
  rw [weightedL,gradient_fun_const,inner_zero_left,sub_zero,radial_laplacian hx]

theorem radial_speed_read (u : E n) (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    weightedL (t • u)=((n:ℝ)-1)/t := by
  have H : ‖t • u‖=t := by rw [norm_smul,Real.norm_of_nonneg ht.le,hu,mul_one]
  have hx : t • u≠0 := fun hx=>by rw [hx,norm_zero] at H; linarith
  rw [weighted_radius_read hx,H]

def modelH (N t : ℝ) : ℝ := (N-1)*deriv (modelS 0) t/modelS 0 t

theorem flat_modelS : modelS 0=(fun t : ℝ=>t) := by
  funext t
  simp [modelS]

theorem flat_modelH (N t : ℝ) : modelH N t=(N-1)/t := by
  rw [modelH,flat_modelS]
  simp

theorem strict_radial {N : ℝ} (hN : (n:ℝ)<N) (u : E n) (hu : ‖u‖=1)
    {t : ℝ} (ht : 0<t) :
    weightedL (t • u)<modelH N t := by
  rw [radial_speed_read u hu ht,flat_modelH]
  exact (div_lt_div_iff_of_pos_right ht).mpr (by linarith)

/-- Genuine n-dimensional Euclidean ball volume, independent of the
effective real dimension N. -/
def omega (n : ℕ) : ℝ := (volume (Metric.ball (0:E n) 1)).toReal

theorem omega_exact (hn : 0<n) :
    omega n=(Real.sqrt Real.pi)^n/Real.Gamma ((n:ℝ)/2+1) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp : 0<Real.Gamma ((n:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
  rw [omega,EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
  exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hp.le)

theorem omega_positive (hn : 0<n) : 0<omega n := by
  rw [omega_exact hn]
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

theorem true_ball_volume (hn : 0<n) (o : E n) {R : ℝ} (hR : 0<R) :
    (volume (Metric.ball o R)).toReal=omega n*R^n := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ho := (omega_positive hn).le
  rw [omega_exact hn] at ho
  rw [EuclideanSpace.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le,Fintype.card_fin,ENNReal.toReal_ofReal ho,omega_exact hn]
  ring

/-- Compute the genuine model volume integral for κ=0, with nonintegral
effective dimension N allowed. -/
theorem flat_model_volume {N R : ℝ} (hN : 0<N) (hR : 0<R) :
    modelVolume N 0 R=R^N/N := by
  unfold modelVolume modelWeight acc
  simp_rw [flat_modelS]
  rw [←intervalIntegral.integral_of_le hR.le,integral_rpow (Or.inl (by linarith : -1<N-1)),
    sub_add_cancel,Real.zero_rpow hN.ne',sub_zero]

def volumeRatio (N : ℝ) (o : E n) (R : ℝ) : ℝ :=
  (volume (Metric.ball o R)).toReal/modelVolume N 0 R

theorem volume_ratio_exact (hn : 0<n) {N R : ℝ} (hN : (n:ℝ)<N) (hR : 0<R)
    (o : E n) : volumeRatio N o R=N*omega n*R^((n:ℝ)-N) := by
  have hN0 : 0<N := (Nat.cast_pos.mpr hn).trans hN
  have hpow : 0<R^N := Real.rpow_pos_of_pos hR _
  rw [volumeRatio,true_ball_volume hn o hR,flat_model_volume hN0 hR,
    Real.rpow_sub hR,Real.rpow_natCast]
  field_simp [hN0.ne',hpow.ne']

theorem ratio_strict (hn : 0<n) {N r R : ℝ} (hN : (n:ℝ)<N) (hr : 0<r) (hR : r<R)
    (o : E n) : volumeRatio N o R<volumeRatio N o r := by
  have hN0 : 0<N := (Nat.cast_pos.mpr hn).trans hN
  rw [volume_ratio_exact hn hN (hr.trans hR),volume_ratio_exact hn hN hr]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hr hR (sub_neg.mpr hN))
    (mul_pos hN0 (omega_positive hn))

theorem ratio_small_radius (hn : 0<n) {N : ℝ} (hN : (n:ℝ)<N) (o : E n) :
    Tendsto (volumeRatio N o) (𝓝[>] (0:ℝ)) atTop := by
  have hN0 : 0<N := (Nat.cast_pos.mpr hn).trans hN
  have H := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hN)).const_mul_atTop
    (mul_pos hN0 (omega_positive hn))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (a:= (0:ℝ)) (s:=Ioi 0)] with R hR
  exact (volume_ratio_exact hn hN hR o).symm

/-- Math Workspace anchor: h-9a261dab455c28ea
Exact original Exercise 50.2 and its complete answer, with genuine
Euclidean radius, Laplacian, ball measure, model integral, strict
comparison and positive-infinite small-radius ratio. -/
theorem original_exercise (hn : 2≤n) {N : ℝ} (hN : (n:ℝ)<N)
    (o u : E n) (hu : ‖u‖=1) :
    (∀ t>0,weightedL (t • u)=((n:ℝ)-1)/t ∧
      modelH N t=(N-1)/t ∧ weightedL (t • u)<modelH N t) ∧
    (∀ R>0,(volume (Metric.ball o R)).toReal=omega n*R^n ∧
      modelVolume N 0 R=R^N/N ∧ volumeRatio N o R=N*omega n*R^((n:ℝ)-N)) ∧
    (∀ r R : ℝ, 0 < r → r < R → volumeRatio N o R < volumeRatio N o r) ∧
    Tendsto (volumeRatio N o) (𝓝[>] (0:ℝ)) atTop := by
  have hn0 : 0<n := by omega
  have hN0 : 0<N := (Nat.cast_pos.mpr hn0).trans hN
  refine ⟨fun t ht=>⟨radial_speed_read u hu ht,flat_modelH N t,strict_radial hN u hu ht⟩,?_,?_,
    ratio_small_radius hn0 hN o⟩
  · intro R hR
    exact ⟨true_ball_volume hn0 o hR,flat_model_volume hN0 hR,volume_ratio_exact hn0 hN hR o⟩
  · intro r R hr hR
    exact ratio_strict hn0 hN hr hR o

end
end MathLibrary.DifferentialGeometry.EuclideanWeightedRadial
