import MathLibrary.OpticalCoherence.HilbertGaussianModes
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem positive_spectrum_abs_parameter {ι : Type*} (w : ι→ℝ) (hw : ∀ i,0 < w i)
    (L : ℝ) (hbound : ∀ i,w i ≤ L) (t : ℝ) (ht : |t| * L < 1) (i : ι) :
    |t*w i| < 1 := by
  rw [abs_mul,abs_of_pos (hw i)]
  exact (mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg t)).trans_lt ht

theorem positive_spectrum_parameter {ι : Type*} (w : ι→ℝ) (hw : ∀ i,0 < w i)
    (L : ℝ) (hbound : ∀ i,w i ≤ L) (t : ℝ) (ht : |t| * L < 1) (i : ι) :
    t < 1/w i := by
  apply (lt_div_iff₀ (hw i)).mpr
  exact (le_abs_self _).trans_lt (positive_spectrum_abs_parameter w hw L hbound t ht i)

theorem positive_spectrum_log_summable {ι : Type*} (w : ι→ℝ) (hw : ∀ i,0 < w i)
    (hws : Summable w) (L : ℝ) (hbound : ∀ i,w i ≤ L) (t : ℝ) (ht : |t| * L < 1) :
    Summable (fun i => -Real.log (1-t*w i)) := by
  apply ((hws.mul_left |t|).div_const (1-|t| * L)).of_norm_bounded
  intro i
  have hi := positive_spectrum_abs_parameter w hw L hbound t ht i
  have ha := Real.abs_log_sub_add_sum_range_le hi 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,pow_one] at ha
  rw [Real.norm_eq_abs,abs_neg]
  have hden : 1-|t| * L ≤ 1-|t*w i| := by
    rw [abs_mul,abs_of_pos (hw i)]
    have h := mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg t)
    linarith
  calc
    _ ≤ |t*w i|/(1-|t*w i|) := ha
    _ ≤ |t*w i|/(1-|t| * L) := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hden
    _ = _ := by rw [abs_mul,abs_of_pos (hw i)]

theorem positive_spectrum_power_summable {ι : Type*} (w : ι→ℝ) (hw : ∀ i,0 < w i)
    (hws : Summable w) (L : ℝ) (_hL : 0 < L) (hbound : ∀ i,w i ≤ L) (k : ℕ) :
    Summable (fun i => w i^(k+1)) := by
  apply Summable.of_nonneg_of_le (fun i => pow_nonneg (hw i).le _) _ (hws.mul_left (L^k))
  intro i
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw i).le (hbound i) _) (hw i).le

universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_partial_mgf_tendsto {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (L : ℝ) (hbound : ∀ i:PositiveMode lam,lam i ≤ L)
    (t : ℝ) (ht : |t| * L < 1) :
    Tendsto (fun S:Finset (PositiveMode lam) => mgf (eigenPositivePartial b A lam S) μ t) atTop
      (𝓝 (Real.exp (∑' i:PositiveMode lam,-Real.log (1-t*lam i)))) := by
  let w := fun i:PositiveMode lam => lam i
  have hw (i:PositiveMode lam) : 0 < w i := i.property
  have hws := (eigen_positive_mode_trace b hA lam he).1
  have hS (S:Finset (PositiveMode lam)) : mgf (eigenPositivePartial b A lam S) μ t =
      Real.exp (∑ i ∈ S,-Real.log (1-t*w i)) := by
    rw [eigen_positive_partial_mgf b hA lam he S t (positive_spectrum_parameter w hw L hbound t ht),
      Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have hi := positive_spectrum_abs_parameter w hw L hbound t ht i
    have hpos : 0 < 1-t*w i := by linarith [le_abs_self (t*w i)]
    rw [Real.exp_neg,Real.exp_log hpos,mul_comm t (w i)]
  simp_rw [hS]
  have hlim : Tendsto (fun S:Finset (PositiveMode lam) => ∑ i ∈ S,-Real.log (1-t*w i)) atTop
      (𝓝 (∑' i,-Real.log (1-t*w i))) :=
    (positive_spectrum_log_summable w hw hws L hbound t ht).hasSum
  exact (Real.continuous_exp.tendsto _).comp hlim

theorem eigen_partial_exp_integrable {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (S : Finset (PositiveMode lam)) (t : ℝ) (ht : ∀ i:PositiveMode lam, t<1/lam i) :
    Integrable (fun p => Real.exp (t*eigenPositivePartial b A lam S p)) μ := by
  apply mgf_pos_iff.mp
  rw [eigen_positive_partial_mgf b hA lam he S t ht]
  apply Finset.prod_pos
  intro i _
  apply inv_pos.mpr
  have h := (lt_div_iff₀ i.property).mp (ht i)
  linarith

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_actual_mgf {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (L : ℝ) (hbound : ∀ i:PositiveMode lam,lam i ≤ L)
    (t : ℝ) (ht : |t| * L < 1) :
    mgf (fun p => ‖A p‖^2) μ t =
      Real.exp (∑' i:PositiveMode lam,-Real.log (1-t*lam i)) := by
  let w := fun i:PositiveMode lam => lam i
  have hw (i:PositiveMode lam) : 0 < w i := i.property
  have hlim := eigen_partial_mgf_tendsto b hA lam he L hbound t ht
  by_cases htn : t ≤ 0
  · have h := eigen_positive_laplace_hasProd b hA lam he (-t) (neg_nonneg.mpr htn)
    change Tendsto (fun S:Finset (PositiveMode lam) => ∏ i ∈ S,(1 + -t*lam i)⁻¹) atTop _ at h
    rw [neg_neg] at h
    have hS (S:Finset (PositiveMode lam)) : (∏ i ∈ S,(1 + -t*lam i)⁻¹) =
        mgf (eigenPositivePartial b A lam S) μ t := by
      rw [eigen_positive_partial_mgf b hA lam he S t
        (positive_spectrum_parameter w hw L hbound t ht)]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    simp_rw [hS] at h
    exact tendsto_nhds_unique h hlim
  · have htp : 0 ≤ t := le_of_lt (lt_of_not_ge htn)
    let F := fun (S:Finset (PositiveMode lam)) (p:Ω) =>
      ENNReal.ofReal (Real.exp (t*eigenPositivePartial b A lam S p))
    let G := fun p:Ω => ENNReal.ofReal (Real.exp (t*‖A p‖^2))
    have hFm : ∀ S, AEMeasurable (F S) μ :=
      fun S => (Real.measurable_exp.comp_aemeasurable
        (aemeasurable_const.mul (eigen_positive_partial_measurable b hA.memLp lam S))).ennreal_ofReal
    have hmon : Monotone F := by
      intro S T hST p
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ htp
      unfold eigenPositivePartial
      exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => sq_nonneg _)
    have hconv : ∀ᵐ p ∂μ, Tendsto (fun S => F S p) atTop (𝓝 (G p)) := by
      filter_upwards [eigen_positive_energy_sum b hA lam he] with p hp
      have hlim : Tendsto (fun S:Finset (PositiveMode lam) => eigenPositivePartial b A lam S p)
          atTop (𝓝 (‖A p‖^2)) := hp
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (hlim.const_mul t))
    have hG : G =ᵐ[μ] fun p => ⨆ S,F S p := by
      filter_upwards [hconv] with p hp
      exact tendsto_nhds_unique hp (tendsto_atTop_iSup (fun S T hST => hmon hST p))
    have hsup : (∫⁻ p,G p ∂μ) = ⨆ S, ∫⁻ p,F S p ∂μ := by
      rw [lintegral_congr_ae hG,lintegral_iSup_directed hFm (fun S T => ⟨S∪T,hmon Finset.subset_union_left,hmon Finset.subset_union_right⟩)]
    have hlin : Tendsto (fun S => ∫⁻ p,F S p ∂μ) atTop (𝓝 (∫⁻ p,G p ∂μ)) := by
      rw [hsup]
      apply tendsto_atTop_iSup
      intro S T hST
      exact lintegral_mono (hmon hST)
    have hlink (S:Finset (PositiveMode lam)) : (∫⁻ p,F S p ∂μ) =
        ENNReal.ofReal (mgf (eigenPositivePartial b A lam S) μ t) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal
        (eigen_partial_exp_integrable b hA lam he S t (positive_spectrum_parameter w hw L hbound t ht))
        (Eventually.of_forall fun p => (Real.exp_pos _).le)
    simp_rw [hlink] at hlin
    have htarget : (∫⁻ p,G p ∂μ) =
        ENNReal.ofReal (Real.exp (∑' i:PositiveMode lam,-Real.log (1-t*lam i))) :=
      tendsto_nhds_unique hlin ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
    have hmeas : AEStronglyMeasurable (fun p => Real.exp (t*‖A p‖^2)) μ :=
      (Real.measurable_exp.comp_aemeasurable
        (aemeasurable_const.mul (hA.memLp.aestronglyMeasurable.norm.aemeasurable.pow_const _))).aestronglyMeasurable
    unfold mgf
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) hmeas]
    change (∫⁻ p,G p ∂μ).toReal = _
    rw [htarget,ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_actual_exp_integrable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (L : ℝ) (hbound : ∀ i:PositiveMode lam,lam i ≤ L)
    (t : ℝ) (ht : |t| * L < 1) :
    Integrable (fun p => Real.exp (t*‖A p‖^2)) μ := by
  apply mgf_pos_iff.mp
  rw [eigen_actual_mgf b hA lam he L hbound t ht]
  exact Real.exp_pos _

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_actual_cgf {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (L : ℝ) (hbound : ∀ i:PositiveMode lam,lam i ≤ L)
    (t : ℝ) (ht : |t| * L < 1) :
    cgf (fun p => ‖A p‖^2) μ t =
      ∑' i:PositiveMode lam,-Real.log (1-t*lam i) := by
  unfold cgf
  rw [eigen_actual_mgf b hA lam he L hbound t ht,Real.log_exp]


def positiveSpectrumCoeff {ι : Type*} (w : ι→ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (∑' i, w i^(k+1))/(k+1)

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_double_summable {ι : Type*} (w : ι→ℝ) (hw : ∀ i,0 < w i)
    (hws : Summable w) (L : ℝ) (hL : 0 < L) (hbound : ∀ i,w i ≤ L)
    (t : ℝ) (ht : |t| * L < 1) :
    Summable (fun z:ℕ×ι => (t*w z.2)^(z.1+1)/((z.1:ℝ)+1)) := by
  let r := |t| * L
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg _) hL.le
  have hrgeom := summable_geometric_of_lt_one hr ht
  have hbound_summable : Summable (fun z:ℕ×ι => (r^z.1*|t|)*w z.2) := by
    have hpos : 0 ≤ (fun z:ℕ×ι => (r^z.1*|t|)*w z.2) :=
      fun z => mul_nonneg (mul_nonneg (pow_nonneg hr _) (abs_nonneg _)) (hw _).le
    apply (summable_prod_of_nonneg hpos).mpr
    refine ⟨fun k=>hws.mul_left (r^k*|t|),?_⟩
    simp_rw [tsum_mul_left]
    exact (hrgeom.mul_right _).mul_right _
  apply hbound_summable.of_norm_bounded
  intro z
  have hz : 1 ≤ (z.1:ℝ)+1 := by
    have h := Nat.cast_nonneg (α:=ℝ) z.1
    linarith
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_of_pos (hw z.2),
    abs_of_nonneg (by linarith : 0 ≤ (z.1:ℝ)+1)]
  calc
    _ ≤ (|t| * w z.2)^(z.1+1) := div_le_self (pow_nonneg (mul_nonneg (abs_nonneg _) (hw _).le) _) hz
    _ = (|t| * w z.2)^z.1*(|t| *w z.2) := pow_succ _ _
    _ ≤ r^z.1*(|t| *w z.2) := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hw _).le)
        (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)) _) (mul_nonneg (abs_nonneg _) (hw _).le)
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
theorem positive_spectrum_inner_power_sum {ι : Type*} (w : ι→ℝ) (t : ℝ) (k : ℕ) :
    (∑' i, (t*w i)^(k+1)/((k:ℝ)+1)) =
      positiveSpectrumCoeff w (k+1)*t^(k+1) := by
  simp only [mul_pow,div_eq_mul_inv,positiveSpectrumCoeff]
  rw [show (fun i:ι => t^(k+1)*w i^(k+1)*((k:ℝ)+1)⁻¹) =
    fun i => (t^(k+1)*((k:ℝ)+1)⁻¹)*w i^(k+1) by
      funext i;ring,tsum_mul_left]
  ring

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_actual_cgf_series {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (L : ℝ) (hL : 0 < L) (hbound : ∀ i:PositiveMode lam,lam i ≤ L)
    (t : ℝ) (ht : |t| * L < 1) :
    HasSum (fun m => positiveSpectrumCoeff (fun i:PositiveMode lam => lam i) m*t^m)
      (cgf (fun p => ‖A p‖^2) μ t) := by
  let w := fun i:PositiveMode lam => lam i
  have hw (i:PositiveMode lam) : 0 < w i := i.property
  have hws := (eigen_positive_mode_trace b hA lam he).1
  let f : ℕ → PositiveMode lam → ℝ := fun k i => (t*w i)^(k+1)/((k:ℝ)+1)
  have hf : Summable (Function.uncurry f) :=
    positive_spectrum_double_summable w hw hws L hL hbound t ht
  have hinner (k : ℕ) : (∑' i, f k i) = positiveSpectrumCoeff w (k+1)*t^(k+1) :=
    positive_spectrum_inner_power_sum w t k
  have hout (i : PositiveMode lam) : (∑' k, f k i) = -Real.log (1-t*w i) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (positive_spectrum_abs_parameter w hw L hbound t ht i)).tsum_eq
  have hfs : Summable (fun k => ∑' i,f k i) := hf.prod
  have hs : Summable (fun k => positiveSpectrumCoeff w (k+1)*t^(k+1)) := hfs.congr hinner
  have heq : (∑' k,positiveSpectrumCoeff w (k+1)*t^(k+1)) =
      cgf (fun p => ‖A p‖^2) μ t := calc
    _ = ∑' k,∑' i,f k i := tsum_congr fun k => (hinner k).symm
    _ = ∑' i,∑' k,f k i := hf.tsum_comm.symm
    _ = ∑' i,-Real.log (1-t*w i) := tsum_congr hout
    _ = _ := (eigen_actual_cgf b hA lam he L hbound t ht).symm
  have hsum : HasSum (fun k => positiveSpectrumCoeff w (k+1)*t^(k+1))
      (cgf (fun p => ‖A p‖^2) μ t) := heq ▸ hs.hasSum
  have hh := (hasSum_nat_add_iff (f:=fun m=>positiveSpectrumCoeff w m*t^m) 1).mp hsum
  simpa [positiveSpectrumCoeff] using hh

omit [IsProbabilityMeasure μ] in
theorem positive_spectrum_coeff_nonneg {ι : Type*} (w : ι→ℝ) (hw : ∀ i,0 < w i) (m : ℕ) :
    0 ≤ positiveSpectrumCoeff w m := by
  cases m with
  | zero => simp [positiveSpectrumCoeff]
  | succ k =>
    unfold positiveSpectrumCoeff
    exact div_nonneg (tsum_nonneg fun i => pow_nonneg (hw i).le _) (by positivity)

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_actual_cgf_analytic {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (L : ℝ) (hL : 0 < L) (hbound : ∀ i:PositiveMode lam,lam i ≤ L) :
    HasFPowerSeriesOnBall (cgf (fun p => ‖A p‖^2) μ)
      (FormalMultilinearSeries.ofScalars ℝ (positiveSpectrumCoeff (fun i:PositiveMode lam=>lam i))) 0
      (ENNReal.ofReal (1/(2*L))) := by
  let w := fun i:PositiveMode lam => lam i
  have hw (i:PositiveMode lam) : 0 < w i := i.property
  let R : NNReal := ⟨1/(2*L),by positivity⟩
  have hR : 0 < (R:ℝ) := by dsimp [R];positivity
  have hRlt : |(R:ℝ)| * L < 1 := by
    rw [abs_of_pos hR]
    dsimp [R]
    field_simp [hL.ne']
    norm_num
  have hsum := (eigen_actual_cgf_series b hA lam he L hL hbound (R:ℝ) hRlt).summable
  have hrad : (R:ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ (positiveSpectrumCoeff w)).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    simpa only [FormalMultilinearSeries.ofScalars_norm,Real.norm_of_nonneg
      (positive_spectrum_coeff_nonneg w hw _)] using hsum
  refine ⟨?_,?_,?_⟩
  · rw [show ENNReal.ofReal (1/(2*L)) = (R:ℝ≥0∞) by
      change ENNReal.ofReal ((R:NNReal):ℝ) = _
      exact ENNReal.ofReal_coe_nnreal]
    exact hrad
  · exact ENNReal.ofReal_pos.mpr (by positivity)
  · intro y hy
    have hy' : |y| < 1/(2*L) := by
      rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy
      exact hy
    have hyt : |y| * L < 1 := by
      have h := (lt_div_iff₀ (show 0 < 2*L by positivity)).mp hy'
      linarith
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using
      eigen_actual_cgf_series b hA lam he L hL hbound y hyt

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_actual_cumulants {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (m : ℕ) (hm : 0 < m) :
    iteratedDeriv m (cgf (fun p => ‖A p‖^2) μ) 0 =
      ((m-1).factorial:ℝ)*(∑' i:PositiveMode lam,(lam i)^m) := by
  let w := fun i:PositiveMode lam => lam i
  have hws := (eigen_positive_mode_trace b hA lam he).1
  let L := (∑' i,w i)+1
  have hL : 0 < L := by
    have h : 0 ≤ ∑' i:PositiveMode lam,w i := tsum_nonneg fun i => i.property.le
    dsimp [L];linarith
  have hb (i:PositiveMode lam) : lam i ≤ L := by
    have hh : w i ≤ ∑' j:PositiveMode lam,w j := hws.le_tsum i (fun j _ => j.property.le)
    dsimp [L,w] at *
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [iteratedDeriv_eq_iteratedFDeriv,← (eigen_actual_cgf_analytic b hA lam he L hL hb).factorial_smul 1]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one,
    positiveSpectrumCoeff,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.succ_sub_one]
  field_simp [show (k:ℝ)+1 ≠ 0 by positivity]


theorem eigen_energy_integrableExpSet_zero_interior {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ H) {A : Ω→H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i) :
    (0:ℝ) ∈ interior (integrableExpSet (fun p=>‖A p‖^2) μ) := by
  let w := fun i:PositiveMode lam=>lam i
  have hws := (eigen_positive_mode_trace b hA lam he).1
  let L := (∑' i,w i)+1
  have hL : 0<L := by
    have hh : 0 ≤ ∑' i,w i := tsum_nonneg fun i=>i.property.le
    dsimp [L];linarith
  have hb (i:PositiveMode lam) : lam i ≤ L := by
    have hh := hws.le_tsum i (fun j _=>j.property.le)
    dsimp [L,w] at *
    linarith
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  refine ⟨1/(2*L),by positivity,?_⟩
  intro t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  have hparam : |t| * L < 1 := by
    have hh := (lt_div_iff₀ (show 0<2*L by positivity)).mp ht
    linarith
  exact eigen_actual_exp_integrable b hA lam he L hb t hparam

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem eigen_energy_mean_variance {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω→H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i) :
    deriv (cgf (fun p=>‖A p‖^2) μ) 0 = meanEnergy μ A ∧
    iteratedDeriv 2 (cgf (fun p=>‖A p‖^2) μ) 0 = Var[fun p=>‖A p‖^2;μ] ∧
    Var[fun p=>‖A p‖^2;μ] = ∑' i:PositiveMode lam,(lam i)^2 := by
  let Q := fun p:Ω => ‖A p‖^2
  have h := eigen_energy_integrableExpSet_zero_interior b hA lam he
  have hmean : deriv (cgf Q μ) 0 = μ[Q] := by
    rw [deriv_cgf_zero h]
    simp [Q]
  have hvar : iteratedDeriv 2 (cgf Q μ) 0 = Var[Q;μ] := by
    rw [iteratedDeriv_two_cgf_eq_integral h,hmean,variance_eq_integral
      (hA.memLp.aestronglyMeasurable.norm.aemeasurable.pow_const _)]
    simp [Q]
  have hc := eigen_actual_cumulants b hA lam he 2 (by decide)
  refine ⟨hmean,hvar,?_⟩
  rw [← hvar]
  simpa using hc

end MathLibrary.OpticalCoherence
