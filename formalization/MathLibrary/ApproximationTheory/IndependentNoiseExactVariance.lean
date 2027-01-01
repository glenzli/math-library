import MathLibrary.ApproximationTheory.IndependentNoiseParseval
import MathLibrary.ApproximationTheory.OneDimensionalIndependentNoise

namespace MathLibrary.ApproximationTheory.IndependentNoiseExactVariance
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
open MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
open MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
open MathLibrary.ApproximationTheory.IndependentNoiseParseval
open MathLibrary.ApproximationTheory.OneDimensionalIndependentNoise
open MeasureTheory Filter Function Set Asymptotics ContinuousMap
open scoped BigOperators Classical Topology ENNReal
noncomputable section
local instance : Fact (0 < (2*Real.pi:ℝ)) := ⟨by positivity⟩

theorem actual_variance_constant {d : ℕ} (hd : 0<d) :
    rK d*yJ d = 1/((d-1).factorial:ℝ) := by
  rw [rK,J_exact hd,div_mul_eq_mul_div,←mul_pow]
  norm_num

theorem actual_variance_exact_limit {d : ℕ} (hd : 0<d) :
    Tendsto (fun L : ℕ=>(2:ℝ)^L*wS d L/(L:ℝ)^(d-1)) atTop
      (𝓝 (1/((d-1).factorial:ℝ))) := by
  simpa only [actual_variance_constant hd] using y_variance_limit hd

/-- Math Workspace anchor: h-32adea5bc7687b2e -/
theorem actual_variance_asymptotic {d : ℕ} (hd : 0<d) :
    (fun L : ℕ=>wS d L) ~[atTop]
      (fun L : ℕ=>(1/2:ℝ)^L*(L:ℝ)^(d-1)/((d-1).factorial:ℝ)) := by
  have hF : 0<((d-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d-1)
  have hne : ∀ᶠ L : ℕ in atTop,(1/2:ℝ)^L*(L:ℝ)^(d-1)/((d-1).factorial:ℝ)≠0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
    exact (div_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos (by exact_mod_cast (show 0<L by omega)) _)) hF).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have H := (actual_variance_exact_limit hd).mul_const ((d-1).factorial:ℝ)
  rw [one_div_mul_cancel hF.ne'] at H
  exact H.congr' (Eventually.of_forall (fun L=>by
    simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring_nf
    norm_num))

/-- Math Workspace anchor: h-7ec8beeef41a9eee -/
theorem exercise2_exact_limit_and_parseval {d : ℕ} (hd : 0<d) :
    Summable (ySquare d) ∧
    (∀ t:ℕ,ySquare d t≤nC d^2*(1+(t:ℝ))^((d-1)*2)*(1/2:ℝ)^t) ∧
    (∀ t:ℕ,Tendsto (fun L:ℕ=>pB d (L-t)/(L:ℝ)^(d-1)) atTop (𝓝 (rK d))) ∧
    (∀ L t:ℕ,1≤L → 0≤uB d L t ∧ uB d L t≤uC d) ∧
    Tendsto (fun L:ℕ=>(2:ℝ)^L*wS d L/(L:ℝ)^(d-1)) atTop (𝓝 (rK d*yJ d)) ∧
    Summable (fun n:ℕ=>‖(scaledCoeff d n • fourier (n:ℤ):C(AngleCircle,ℂ))‖) ∧
    (∀ x : AngleCircle, HasSum (fun n=>scaledCoeff d n*unitAt x^n)
      (rationalC d ((rad:ℂ)*unitAt x))) ∧
    (yJ d=(1/(2*Real.pi))*∫ θ in (0:ℝ)..2*Real.pi,
      ‖rationalC d ((rad:ℂ)*Complex.exp (Complex.I*θ))‖^2) ∧
    (∀ x:AngleCircle,‖1-(rad:ℂ)*unitAt x‖^2=2*‖1-(rad:ℂ)*unitAt x/2‖^2) ∧
    ((1/(2*Real.pi))*∫ θ in (0:ℝ)..2*Real.pi,
      ‖(1-(rad:ℂ)*Complex.exp (Complex.I*θ)/2)⁻¹‖^2)=2 ∧
    yJ d=(2:ℝ)^d ∧ rK d*yJ d=1/((d-1).factorial:ℝ) ∧
    ((fun L:ℕ=>wS d L) ~[atTop] (fun L:ℕ=>(1/2:ℝ)^L*(L:ℝ)^(d-1)/((d-1).factorial:ℝ))) ∧
    (∀ L:ℕ,wS 1 L=(1/2:ℝ)^L) := by
  refine ⟨y_square_summable hd,n_square_bound hd,t_B_shift_limit hd,
    fun L t hL=>⟨u_B_nonneg d L t,u_B_bound d L t hL⟩,y_variance_limit hd,
    circle_series_absolute (scaled_coeff_abs hd),?_,J_angle_integral hd,boundary_modulus_identity,
    geom_angle_integral,J_exact hd,actual_variance_constant hd,actual_variance_asymptotic hd,single_variance⟩
  intro x
  rw [←analytic_circle_C hd x]
  exact circle_series_pointwise (scaled_coeff_abs hd) x

end
end MathLibrary.ApproximationTheory.IndependentNoiseExactVariance
