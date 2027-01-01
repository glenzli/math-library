import MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.ApproximationTheory.IndependentNoiseStandardDeviation
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
open MeasureTheory ProbabilityTheory Set Function Filter Asymptotics
open scoped BigOperators Classical Topology ProbabilityTheory
noncomputable section

def zScale (d L:ℕ):ℝ:=Real.sqrt ((1/2:ℝ)^L*(L:ℝ)^(d-1))
def zK (d:ℕ):ℝ:=Real.sqrt (rK d*yJ d)
def zStd (d:ℕ)(σ:ℝ)(L:ℕ):ℝ:=σ*Real.sqrt (wS d L)
def zAsympt (d:ℕ)(σ:ℝ)(L:ℕ):ℝ:=
  σ*zK d*(2:ℝ)^(-(L:ℝ)/2)*(L:ℝ)^(((d-1:ℕ):ℝ)/2)

theorem z_K_pos {d:ℕ}(hd:0<d):0<zK d:=Real.sqrt_pos.mpr (y_limit_constant_pos hd)

theorem z_scale_pos (d:ℕ){L:ℕ}(hL:1≤L):0<zScale d L:=by
  have hLp:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  unfold zScale
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) (pow_pos hLp _))

theorem z_sqrt_half_pow (L:ℕ):
    Real.sqrt ((1/2:ℝ)^L)=(2:ℝ)^(-(L:ℝ)/2):=by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul (by norm_num:0≤(1/2:ℝ)),
    show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.inv_rpow (by norm_num:0≤(2:ℝ)),
    ←Real.rpow_neg (by norm_num:0≤(2:ℝ))]
  congr 1
  ring

theorem z_sqrt_nat_pow (d L:ℕ):
    Real.sqrt ((L:ℝ)^(d-1))=(L:ℝ)^(((d-1:ℕ):ℝ)/2):=by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul (by positivity:0≤(L:ℝ))]
  congr 1
  ring

theorem z_scale_formula (d L:ℕ):
    zScale d L=(2:ℝ)^(-(L:ℝ)/2)*(L:ℝ)^(((d-1:ℕ):ℝ)/2):=by
  rw [zScale,Real.sqrt_mul (by positivity:(0:ℝ)≤(1/2:ℝ)^L),z_sqrt_half_pow,z_sqrt_nat_pow]

theorem z_scaled_variance (d L:ℕ):
    wS d L/((1/2:ℝ)^L*(L:ℝ)^(d-1))=(2:ℝ)^L*wS d L/(L:ℝ)^(d-1):=by
  rw [div_eq_mul_inv, mul_inv_rev]
  have hInv:((1/2:ℝ)^L)⁻¹=(2:ℝ)^L:=by rw [←inv_pow];norm_num
  rw [hInv,div_eq_mul_inv]
  ring

theorem z_std_normalized {d:ℕ}(hd:0<d):
    Tendsto (fun L:ℕ=>Real.sqrt (wS d L)/zScale d L) atTop (𝓝 (zK d)):=by
  have H:=(y_variance_limit hd).sqrt
  exact H.congr' (Eventually.of_forall (fun L=>by
    rw [←z_scaled_variance,Real.sqrt_div (w_S_nonneg d L)]; rfl))

theorem z_std_asympt_eq (d:ℕ)(σ:ℝ)(L:ℕ):
    zAsympt d σ L=σ*zK d*zScale d L:=by rw [zAsympt,z_scale_formula];ring

theorem z_std_equiv {d:ℕ}(hd:0<d){σ:ℝ}(hσ:0<σ):
    (zStd d σ) ~[atTop] (zAsympt d σ):=by
  have hK:=z_K_pos hd
  have hne:∀ᶠ L:ℕ in atTop,zAsympt d σ L≠0:=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
    rw [z_std_asympt_eq]
    exact (mul_pos (mul_pos hσ hK) (z_scale_pos d hL)).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have H:Tendsto (fun L:ℕ=>(Real.sqrt (wS d L)/zScale d L)/zK d) atTop (𝓝 1):=by
    simpa [hK.ne'] using (z_std_normalized hd).div_const (zK d)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
  have hscale:0<zScale d L:=z_scale_pos d hL
  simp only [Pi.div_apply,zStd,z_std_asympt_eq]
  field_simp [hσ.ne',hK.ne',hscale.ne']

theorem z_zero_std (d L:ℕ):zStd d 0 L=0:=by simp [zStd]

section Probability
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {d L:ℕ} {ξ:(Fin d→ℝ)→Ω→ℝ}

/-- Math Workspace anchor: h-e50b5984f1cf5a31
等方差独立观测的真实标准差渐近，含系数、正参数与零方差边界。 -/
theorem z_observed_std (f:(Fin d→ℝ)→ℝ){σ:ℝ}(hσ:0≤σ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hind:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→IndepFun (ξ x) (ξ y) μ)
    (hv:∀ x∈rGrid d L,variance (ξ x) μ=σ^2):
    Real.sqrt (variance (wObserved L f ξ) μ)=zStd d σ L:=by
  rw [w_variance_equal f σ hLp (w_cov_of_indep hLp hind) hv,
    Real.sqrt_mul (sq_nonneg σ),Real.sqrt_sq hσ,zStd]

theorem z_error_zero_ae
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0)
    (hind:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→IndepFun (ξ x) (ξ y) μ)
    (hv:∀ x∈rGrid d L,variance (ξ x) μ=0):
    ∀ᵐ ω ∂μ,wError L ξ ω=0:=by
  have hV:variance (wError L ξ) μ=0:=by
    rw [w_error_variance hLp (w_cov_of_indep hLp hind)]
    exact Finset.sum_eq_zero (fun x hx=>by rw [hv x hx,mul_zero])
  have H:=ae_eq_integral_of_variance_eq_zero (w_error_memLp hLp) hV
  simpa [w_error_mean hLp hc] using H

/-- Math Workspace anchor: h-e50b5984f1cf5a31
等方差独立观测的真实标准差渐近，含系数、正参数与零方差边界。 -/
theorem z_zero_observed_ae (f:(Fin d→ℝ)→ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0)
    (hind:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→IndepFun (ξ x) (ξ y) μ)
    (hv:∀ x∈rGrid d L,variance (ξ x) μ=0):
    ∀ᵐ ω ∂μ,wObserved L f ξ ω=wRule L f:=by
  filter_upwards [z_error_zero_ae hLp hc hind hv] with ω hω
  rw [w_observation_identity,hω,add_zero]

end Probability

/-- Math Workspace anchor: h-e50b5984f1cf5a31
等方差独立观测的真实标准差渐近，含系数、正参数与零方差边界。 -/
theorem z_standard_deviation_complete {d:ℕ}(hd:0<d):
    (∀ L:ℕ,zScale d L=(2:ℝ)^(-(L:ℝ)/2)*(L:ℝ)^(((d-1:ℕ):ℝ)/2)) ∧
    0<zK d ∧
    (∀ σ:ℝ,0<σ→((fun L:ℕ=>σ*Real.sqrt (wS d L)) ~[atTop]
      (fun L:ℕ=>σ*Real.sqrt (rK d*yJ d)*(2:ℝ)^(-(L:ℝ)/2)*(L:ℝ)^(((d-1:ℕ):ℝ)/2)))) ∧
    (∀ L:ℕ,zStd d 0 L=0):=
  ⟨z_scale_formula d,z_K_pos hd,fun _ h=>z_std_equiv hd h,z_zero_std d⟩

end
end MathLibrary.ApproximationTheory.IndependentNoiseStandardDeviation
