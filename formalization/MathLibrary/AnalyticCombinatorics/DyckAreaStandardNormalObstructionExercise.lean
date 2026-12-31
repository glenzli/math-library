import MathLibrary.AnalyticCombinatorics.DyckAreaSharpVariance
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Dirac

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal NNReal
noncomputable section

/-- The actual finite uniform centered variance, and its (real) standard deviation. Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaVarianceReal (n:ℕ) : ℝ :=
  (dyckUniformVariance n (fun p=>(dyckPathArea p.val:ℚ)):ℝ)

/-- Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaStdDev (n:ℕ) : ℝ := Real.sqrt (dyckAreaVarianceReal n)

/-- True standardized area, on exactly the actual uniform finite sample space.
For zero variance it is immaterial how it is totalized; positivity eventually is proved. Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaStandardized (n:ℕ) (p:DyckAreaSized n) : ℝ :=
  ((dyckPathArea p.val:ℝ)-(dyckAreaMean n:ℝ))/dyckAreaStdDev n

/-- Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaStandardizedFloor (n:ℕ) : ℝ :=
  -(dyckAreaMean n:ℝ)/dyckAreaStdDev n

/-- Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaVarianceReal_nonneg (n:ℕ) : 0≤dyckAreaVarianceReal n := by
  unfold dyckAreaVarianceReal
  have h:0≤dyckUniformVariance n (fun p=>(dyckPathArea p.val:ℚ)):=by
    unfold dyckUniformVariance dyckUniformMean
    exact div_nonneg (Finset.sum_nonneg fun p _=>sq_nonneg _) (by positivity)
  exact_mod_cast h

/-- Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaVarianceReal_eventually_pos :
    ∀ᶠ n:ℕ in atTop,0<dyckAreaVarianceReal n := by
  have he := dyckAreaVariance_scaled.eventually (lt_mem_nhds dyckAreaVariance_constant_pos)
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hv hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  change 0<dyckAreaVarianceReal n/(n:ℝ)^3 at hv
  exact (div_pos_iff_of_pos_right (by positivity : 0<(n:ℝ)^3)).mp hv

/-- The actual standard deviation has the corresponding n^(3/2) normalization. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStdDev_scaled :
    Tendsto (fun n:ℕ=>dyckAreaStdDev n/((n:ℝ)*Real.sqrt (n:ℝ)))
      atTop (𝓝 (Real.sqrt (10/3-Real.pi))) := by
  have hlim : Tendsto (fun n:ℕ=>Real.sqrt (dyckAreaVarianceReal n/(n:ℝ)^3))
      atTop (𝓝 (Real.sqrt (10/3-Real.pi))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp dyckAreaVariance_scaled
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hsq:((n:ℝ)*Real.sqrt (n:ℝ))^2=(n:ℝ)^3:=by
    rw [mul_pow,Real.sq_sqrt hnR.le]; ring
  unfold dyckAreaStdDev
  rw [Real.sqrt_div (dyckAreaVarianceReal_nonneg n),←hsq,Real.sqrt_sq (by positivity : 0≤(n:ℝ)*Real.sqrt (n:ℝ))]

/-- Exact pointwise lower bound, from nonnegativity of area and nonnegative standard deviation. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardized_ge_floor (n:ℕ) (p:DyckAreaSized n) :
    dyckAreaStandardizedFloor n≤dyckAreaStandardized n p := by
  unfold dyckAreaStandardizedFloor dyckAreaStandardized dyckAreaStdDev
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h:(0:ℝ)≤(dyckPathArea p.val:ℝ):=by positivity
  linarith

/-- Exactly the finite asymptotic lower endpoint in the original paired solution,
not a statement that the standardized random variable itself converges to it. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardizedFloor_tendsto :
    Tendsto dyckAreaStandardizedFloor atTop (𝓝 (-Real.sqrt Real.pi/Real.sqrt (10/3-Real.pi))) := by
  have hS:Real.sqrt (10/3-Real.pi)≠0:=(Real.sqrt_pos.2 dyckAreaVariance_constant_pos).ne'
  have h:=dyckAreaMean_scaled_tendsto.div dyckAreaStdDev_scaled hS
  have h' := h.neg
  have hlim:Tendsto (fun n:ℕ=>-(((dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ)))/
      (dyckAreaStdDev n/((n:ℝ)*Real.sqrt (n:ℝ))))) atTop (𝓝 (-Real.sqrt Real.pi/Real.sqrt (10/3-Real.pi))):=by
    simpa only [neg_div] using h'
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),dyckAreaVarianceReal_eventually_pos] with n hn hv
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hnS:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 hnR
  have hD:0<dyckAreaStdDev n:=Real.sqrt_pos.2 hv
  unfold dyckAreaStandardizedFloor
  field_simp [hnR.ne',hnS.ne',hD.ne']

/-- Uniform empirical law of the standardized *actual* Dyck sample:
a Dirac atom of weight 1/N for every actual path, including multiplicities. Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaStandardizedMeasure (n:ℕ) : Measure ℝ :=
  ((Fintype.card (DyckAreaSized n):ℝ≥0∞)⁻¹) •
    (∑ p:DyckAreaSized n,Measure.dirac (dyckAreaStandardized n p))

/-- Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardizedMeasure_univ (n:ℕ) :
    dyckAreaStandardizedMeasure n univ=1 := by
  classical
  have hN:0<Fintype.card (DyckAreaSized n):=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact dyckAreaCatalan_pos n
  unfold dyckAreaStandardizedMeasure
  rw [Measure.smul_apply,Measure.finset_sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

/-- Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaStandardizedLaw (n:ℕ) : ProbabilityMeasure ℝ :=
  ⟨dyckAreaStandardizedMeasure n,⟨dyckAreaStandardizedMeasure_univ n⟩⟩

/-- For every fixed threshold below the finite limiting lower bound, the genuine
standardized sample CDF is eventually exactly zero. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardizedLaw_zero_Iic (b:ℝ)
    (hb:b< -Real.sqrt Real.pi/Real.sqrt (10/3-Real.pi)) :
    ∀ᶠ n:ℕ in atTop,(dyckAreaStandardizedLaw n : Measure ℝ) (Iic b)=0 := by
  classical
  filter_upwards [dyckAreaStandardizedFloor_tendsto.eventually (lt_mem_nhds hb)] with n hn
  change dyckAreaStandardizedMeasure n (Iic b)=0
  unfold dyckAreaStandardizedMeasure
  rw [Measure.smul_apply,Measure.finset_sum_apply]
  have hsum:(∑ p:DyckAreaSized n,Measure.dirac (dyckAreaStandardized n p) (Iic b))=0:=by
    apply Finset.sum_eq_zero
    intro p _
    have hp:dyckAreaStandardized n p∉Iic b:=by
      intro he
      exact (not_le_of_gt hn) ((dyckAreaStandardized_ge_floor n p).trans he)
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp [hp]
  rw [hsum,smul_zero]

/-- Mathlib's true standard Gaussian law, not merely a symbolic target CDF. Math Workspace anchor: h-424cc8e201f2470f -/
def dyckAreaStandardGaussian : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1,by infer_instance⟩

/-- The standard Gaussian assigns strictly positive mass to every lower half-line. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardGaussian_Iio_pos (b:ℝ) :
    0<(dyckAreaStandardGaussian : Measure ℝ) (Iio b) := by
  apply pos_iff_ne_zero.mpr
  intro h
  change gaussianReal 0 1 (Iio b)=0 at h
  have hz:(volume:Measure ℝ) (Iio b)=0:=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0)) h
  simp at hz

/-- The ordinary standard-normal CDF is also positive at the threshold. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardGaussian_Iic_pos (b:ℝ) :
    0<(dyckAreaStandardGaussian : Measure ℝ) (Iic b) :=
  (dyckAreaStandardGaussian_Iio_pos b).trans_le (measure_mono Iio_subset_Iic_self)

/-- Entire Ex29.5: the actual standardized empirical laws cannot converge
weakly to the standard Gaussian. The contradiction uses the open half-line
Portmanteau inequality, hence does not presuppose a weak-convergence/CDF equivalence. Math Workspace anchor: h-424cc8e201f2470f -/
theorem dyckAreaStandardizedLaw_not_gaussian :
    ¬Tendsto dyckAreaStandardizedLaw atTop (𝓝 dyckAreaStandardGaussian) := by
  intro h
  let b:ℝ:= -Real.sqrt Real.pi/Real.sqrt (10/3-Real.pi)-1
  have hb:b< -Real.sqrt Real.pi/Real.sqrt (10/3-Real.pi):=by dsimp [b]; linarith
  have hz:∀ᶠ n:ℕ in atTop,(dyckAreaStandardizedLaw n : Measure ℝ) (Iio b)=0:=by
    filter_upwards [dyckAreaStandardizedLaw_zero_Iic b hb] with n hn
    have hle:=measure_mono (μ:=(dyckAreaStandardizedLaw n : Measure ℝ)) (Iio_subset_Iic_self (a:=b))
    rw [hn] at hle
    exact le_antisymm hle bot_le
  have hp:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (isOpen_Iio (a:=b))
  have hlim:Filter.liminf (fun n:ℕ=>(dyckAreaStandardizedLaw n : Measure ℝ) (Iio b)) atTop=0:=by
    rw [liminf_congr hz,liminf_const]
  rw [hlim] at hp
  exact (not_le_of_gt (dyckAreaStandardGaussian_Iio_pos b)) hp

end
end MathLibrary.AnalyticCombinatorics
