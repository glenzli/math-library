import MathLibrary.DifferentialGeometry.WeightedDimensionSquare
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace MathLibrary.DifferentialGeometry.EntropyLinearization
open Set Filter MeasureTheory Manifold ChartedSpace IsManifold
open scoped Topology ContDiff Manifold Real BigOperators
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean)
open MathLibrary.DifferentialGeometry.TangentCurves (Tangent coordinateLinearEquiv)
open MathLibrary.DifferentialGeometry.RiemannianMetrics (RiemannianMetric)
open MathLibrary.DifferentialGeometry.OneFormPullback (dFunction localDf_coordinate)
open MathLibrary.DifferentialGeometry.WeightedDimensionSquare (grad grad_pair grad_unique)
noncomputable section

/-- The uniform elementary Taylor remainder, from the actual logarithm
series bound in Mathlib, with both signs of z permitted. -/
theorem log_remainder {z : ℝ} (hz : |z|≤1/2) :
    |Real.log (1+z)-(z-z^2/2)|≤2*|z|^3 := by
  have hlt : |(-z)|<1 := by rw [abs_neg]; linarith
  have H := Real.abs_log_sub_add_sum_range_le hlt 2
  rw [abs_neg,sub_neg_eq_add] at H
  have HS : (∑ i ∈ Finset.range 2,(-z)^(i+1)/((i:ℝ)+1))= -z+z^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [HS,show -z+z^2/2+Real.log (1+z)=Real.log (1+z)-(z-z^2/2) by ring] at H
  norm_num at H
  apply H.trans
  apply (div_le_iff₀ (by linarith : 0<1-|z|)).2
  have HH : 0≤|z|^3*(1-2*|z|) := mul_nonneg (by positivity) (by linarith)
  nlinarith

theorem logsq_remainder {z : ℝ} (hz : |z|≤1/2) :
    |Real.log ((1+z)^2)-(2*z-z^2)|≤4*|z|^3 := by
  rw [Real.log_pow]
  norm_num
  rw [show (2:ℝ)*Real.log (1+z)-(2*z-z^2)=
    2*(Real.log (1+z)-(z-z^2/2)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [log_remainder hz]

/-- This is the integrand expansion used in the source answer:
(1+z)^2 log((1+z)^2)=2z+3z²+O(|z|³), uniformly. -/
theorem square_log_remainder {z : ℝ} (hz : |z|≤1/2) :
    |(1+z)^2*Real.log ((1+z)^2)-(2*z+3*z^2)|≤10*|z|^3 := by
  have hz' := abs_le.mp hz
  have hsq : (1+z)^2≤9/4 := by
    have H : 0≤(3/2-(1+z))*(3/2+(1+z)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [show (1+z)^2*Real.log ((1+z)^2)-(2*z+3*z^2)=
    (1+z)^2*(Real.log ((1+z)^2)-(2*z-z^2))-z^4 by ring]
  calc
    _≤|(1+z)^2*(Real.log ((1+z)^2)-(2*z-z^2))|+|z^4| := abs_sub _ _
    _=(1+z)^2*|Real.log ((1+z)^2)-(2*z-z^2)|+|z|^4 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_pow]
    _≤(9/4)*(4*|z|^3)+|z|^4 := by
      gcongr
      exact logsq_remainder hz
    _≤10*|z|^3 := by
      have H : 0≤|z|^3*(1-|z|) := mul_nonneg (by positivity) (by linarith)
      nlinarith

/-- x≥0 permits a particularly simple exact O(x²) bound for the
normalizing mass times its logarithm. -/
theorem normalizer_remainder {x : ℝ} (hx : 0≤x) :
    |(1+x)*Real.log (1+x)-x|≤x^2 := by
  have hp : 0<1+x := by linarith
  have H := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  have HH := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  have HL : (1+x)*(1-(1+x)⁻¹)=x := by field_simp [hp.ne']; ring
  rw [HL] at HH
  rw [abs_of_nonneg (by linarith)]
  nlinarith

section Prob
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def perturb (v : X→ℝ) (ε : ℝ) (p : X) := 1+ε*v p
def m2 (v : X→ℝ) := ∫ p,(v p)^2 ∂μ
def mass (u : X→ℝ) := ∫ p,(u p)^2 ∂μ
def numeratorEntropy (u : X→ℝ) := ∫ p,(u p)^2*Real.log ((u p)^2) ∂μ
def entropy (u : X→ℝ) := ∫ p,(u p)^2*Real.log ((u p)^2/(mass μ u)) ∂μ

omit [MeasurableSpace X] in
theorem perturb_pos {v : X→ℝ} {B ε : ℝ}
    (hvB : ∀ p,|v p|≤B) (hε : |ε| *B≤1/2) (p : X) :
    0<perturb v ε p := by
  have H : |ε*v p|≤1/2 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hvB p) (abs_nonneg _)).trans hε
  unfold perturb
  linarith [(abs_le.mp H).1]

theorem moment_integrable {v : X→ℝ} {B : ℝ} (hv : Measurable v) (_hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) :
    Integrable v μ ∧ Integrable (fun p=>(v p)^2) μ := by
  refine ⟨Integrable.of_bound hv.aestronglyMeasurable B ?_,
    Integrable.of_bound (hv.pow_const 2).aestronglyMeasurable (B^2) ?_⟩
  · filter_upwards with p
    exact hvB p
  · filter_upwards with p
    rw [Real.norm_eq_abs,abs_pow]
    gcongr
    exact hvB p

omit [IsProbabilityMeasure μ] in
theorem m2_nonneg (v : X→ℝ) : 0≤m2 μ v :=
  integral_nonneg (fun _=>sq_nonneg _)

theorem square_mass_read {v : X→ℝ} {B : ℝ} (hv : Measurable v) (hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) (hmean : (∫ p,v p ∂μ)=0) (ε : ℝ) :
    mass μ (perturb v ε)=1+ε^2*m2 μ v := by
  have HI := moment_integrable μ hv hB hvB
  unfold mass perturb m2
  simp_rw [show ∀ p, (1+ε*v p)^2 = 1+(2*ε*v p+ε^2*(v p)^2) by intro p; ring]
  have HA := integral_add (integrable_const (1:ℝ)) ((HI.1.const_mul (2*ε)).add (HI.2.const_mul (ε^2)))
  have HB := integral_add (HI.1.const_mul (2*ε)) (HI.2.const_mul (ε^2))
  simp only [Pi.add_apply] at HA HB
  rw [HA,HB,integral_const_mul,integral_const_mul,hmean,integral_const,probReal_univ,one_smul,mul_zero,zero_add]

theorem square_integrable {v : X→ℝ} {B ε : ℝ} (hv : Measurable v) (hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) : Integrable (fun p=>(perturb v ε p)^2) μ := by
  have HI := moment_integrable μ hv hB hvB
  apply ((integrable_const 1).add ((HI.1.const_mul (2*ε)).add (HI.2.const_mul (ε^2)))).congr
  filter_upwards with p
  simp [perturb,Pi.add_apply]
  ring

def poly (v : X→ℝ) (ε : ℝ) (p : X) := 2*ε*v p+3*ε^2*(v p)^2
def rem (v : X→ℝ) (ε : ℝ) (p : X) :=
  (perturb v ε p)^2*Real.log ((perturb v ε p)^2)-poly v ε p

omit [MeasurableSpace X] in
theorem rem_bound {v : X→ℝ} {B ε : ℝ}
    (hvB : ∀ p,|v p|≤B) (hε : |ε| *B≤1/2) (p : X) :
    |rem v ε p|≤10*B^3*|ε|^3 := by
  have H : |ε*v p|≤1/2 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hvB p) (abs_nonneg _)).trans hε
  have HH := square_log_remainder H
  have HE : rem v ε p=(1+ε*v p)^2*Real.log ((1+ε*v p)^2)-
    (2*(ε*v p)+3*(ε*v p)^2) := by unfold rem perturb poly; ring
  rw [HE]
  apply HH.trans
  rw [abs_mul,mul_pow]
  have HE' : |v p|^3≤B^3 := by gcongr; exact hvB p
  nlinarith [mul_le_mul_of_nonneg_right HE' (by positivity : 0≤|ε|^3)]

theorem rem_integrable {v : X→ℝ} {B ε : ℝ} (hv : Measurable v)
    (hvB : ∀ p,|v p|≤B) (hε : |ε| *B≤1/2) :
    Integrable (rem v ε) μ := by
  refine Integrable.of_bound ?_ (10*B^3*|ε|^3) ?_
  · have hu : Measurable (perturb v ε) := measurable_const.add (measurable_const.mul hv)
    have hp : Measurable (poly v ε) := (measurable_const.mul hv).add (measurable_const.mul (hv.pow_const 2))
    exact (((hu.pow_const 2).mul (Real.measurable_log.comp (hu.pow_const 2))).sub hp).aestronglyMeasurable
  · filter_upwards with p
    exact rem_bound hvB hε p

theorem numerator_integrable {v : X→ℝ} {B ε : ℝ} (hv : Measurable v) (hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) (hε : |ε| *B≤1/2) :
    Integrable (fun p=>(perturb v ε p)^2*Real.log ((perturb v ε p)^2)) μ := by
  have HI := moment_integrable μ hv hB hvB
  have hp : Integrable (poly v ε) μ :=
    (HI.1.const_mul (2*ε)).add (HI.2.const_mul (3*ε^2))
  apply ((rem_integrable μ hv hvB hε).add hp).congr
  filter_upwards with p
  simp [rem]

theorem numerator_expansion {v : X→ℝ} {B ε : ℝ} (hv : Measurable v) (hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) (hmean : (∫ p,v p ∂μ)=0) (hε : |ε| *B≤1/2) :
    |numeratorEntropy μ (perturb v ε)-3*ε^2*m2 μ v|≤10*B^3*|ε|^3 := by
  have HI := moment_integrable μ hv hB hvB
  have hp : Integrable (poly v ε) μ :=
    (HI.1.const_mul (2*ε)).add (HI.2.const_mul (3*ε^2))
  have Hpoly : (∫ p,poly v ε p ∂μ)=3*ε^2*m2 μ v := by
    unfold poly m2
    rw [integral_add (HI.1.const_mul _) (HI.2.const_mul _),integral_const_mul,integral_const_mul,hmean]
    ring
  have H : (∫ p,rem v ε p ∂μ)=numeratorEntropy μ (perturb v ε)-3*ε^2*m2 μ v := by
    unfold rem numeratorEntropy
    rw [integral_sub (numerator_integrable μ hv hB hvB hε) hp,Hpoly]
  rw [←H]
  simpa [Real.norm_eq_abs,probReal_univ] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (f:=rem v ε)
      (Eventually.of_forall (rem_bound hvB hε)))

theorem entropy_split {v : X→ℝ} {B ε : ℝ} (hv : Measurable v) (hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) (hmean : (∫ p,v p ∂μ)=0) (hε : |ε| *B≤1/2) :
    entropy μ (perturb v ε)=numeratorEntropy μ (perturb v ε)-
      mass μ (perturb v ε)*Real.log (mass μ (perturb v ε)) := by
  have hs : 0<mass μ (perturb v ε) := by
    rw [square_mass_read μ hv hB hvB hmean]
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (m2_nonneg μ v))
  unfold entropy
  have HE : ∀ p,(perturb v ε p)^2*Real.log ((perturb v ε p)^2/(mass μ (perturb v ε)))=
    (perturb v ε p)^2*Real.log ((perturb v ε p)^2)-
    (perturb v ε p)^2*Real.log (mass μ (perturb v ε)) := by
    intro p
    rw [Real.log_div (pow_ne_zero _ (perturb_pos hvB hε p).ne') hs.ne']
    ring
  simp_rw [HE]
  rw [integral_sub (numerator_integrable μ hv hB hvB hε) ((square_integrable μ hv hB hvB).mul_const _),
    integral_mul_const]
  rfl

/-- Explicit uniform cubic plus fourth-order remainder for the actual
normalized entropy integral, with exact mass normalization. -/
theorem entropy_expansion {v : X→ℝ} {B ε : ℝ} (hv : Measurable v) (hB : 1≤B)
    (hvB : ∀ p,|v p|≤B) (hmean : (∫ p,v p ∂μ)=0) (hε : |ε| *B≤1/2) :
    |entropy μ (perturb v ε)-2*ε^2*m2 μ v|≤10*B^3*|ε|^3+(ε^2*m2 μ v)^2 := by
  have H := numerator_expansion μ hv hB hvB hmean hε
  have Hn := normalizer_remainder (mul_nonneg (sq_nonneg ε) (m2_nonneg μ v))
  rw [entropy_split μ hv hB hvB hmean hε,square_mass_read μ hv hB hvB hmean]
  rw [show numeratorEntropy μ (perturb v ε)-(1+ε^2*m2 μ v)*Real.log (1+ε^2*m2 μ v)-
    2*ε^2*m2 μ v=(numeratorEntropy μ (perturb v ε)-3*ε^2*m2 μ v)-
    ((1+ε^2*m2 μ v)*Real.log (1+ε^2*m2 μ v)-ε^2*m2 μ v) by ring]
  exact (abs_sub _ _).trans (add_le_add H Hn)

end Prob

section Geometry
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]
variable (g : RiemannianMetric (ι:=Fin n) (M:=M))
variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]

omit [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem perturb_smooth (v : M→ℝ) (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v) (ε : ℝ) :
    ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ (perturb v ε) :=
  contMDiff_const.add (contMDiff_const.mul hv)

omit [MeasurableSpace M] [BorelSpace M] in
theorem perturb_df (v : M→ℝ) (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v) (ε : ℝ)
    (p : M) (w : Tangent (Euclidean n) p) :
    dFunction (perturb v ε) (perturb_smooth v hv ε) p w=ε*dFunction v hv p w := by
  let e := chartAt (Euclidean n) p
  have he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M := chart_mem_maximalAtlas p
  have hp : p∈e.source := mem_chart_source _ p
  have hcoord := ( (hv p).comp_of_eq
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)) (e.left_inv hp)).contDiffAt
  have hd := hcoord.differentiableAt (by simp)
  rw [dFunction,localDf_coordinate (he:=he) (hp:=hp),dFunction,localDf_coordinate (he:=he) (hp:=hp)]
  change fderiv ℝ (fun x=>1+ε*(v∘e.symm) x) (e p) (coordinateLinearEquiv he hp w)=_
  rw [fderiv_const_add,fderiv_const_mul hd]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
theorem perturb_gradient (v : M→ℝ) (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v) (ε : ℝ) (p : M) :
    grad g (perturb v ε) (perturb_smooth v hv ε) p=ε • grad g v hv p := by
  symm
  apply grad_unique
  intro w
  rw [map_smul,LinearMap.smul_apply,grad_pair,perturb_df]
  rfl

def energy (v : M→ℝ) (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v) :=
  ∫ p,g.bilinear p (grad g v hv p) (grad g v hv p) ∂μ

omit [IsProbabilityMeasure μ] [BorelSpace M] in
theorem perturb_energy (v : M→ℝ) (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v) (ε : ℝ) :
    energy g μ (perturb v ε) (perturb_smooth v hv ε)=ε^2*energy g μ v hv := by
  unfold energy
  simp_rw [perturb_gradient g v hv ε]
  have H : ∀ p,g.bilinear p (ε • grad g v hv p) (ε • grad g v hv p)=
    ε^2*g.bilinear p (grad g v hv p) (grad g v hv p) := by
    intro p
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  simp_rw [H,integral_const_mul]

/-- The exact positive perturbations of the actual smooth scalar, on
the actual metric's curve-quotient tangent spaces. The log-Sobolev
inequality of (49.7) is the original given input. -/
theorem poincare_from_log_sobolev {K : ℝ} (_hK : 0<K) (v : M→ℝ)
    (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v)
    (hmean : (∫ p,v p ∂μ)=0)
    {B : ℝ} (hB : 1≤B) (hvB : ∀ p,|v p|≤B)
    (hLS : ∀ (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u),
      (∀ p,0<u p)→entropy μ u≤(2/K)*energy g μ u hu) :
    m2 μ v≤K⁻¹*energy g μ v hv := by
  let m := m2 μ v
  let A := energy g μ v hv
  have hBpos : 0<B := by linarith
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ∈ Ioc 0 (1/(2*B)) :=
    Ioc_mem_nhdsGT (by positivity)
  have H : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
    m≤K⁻¹*A+5*B^3*ε+(m^2/2)*ε^2 := by
    filter_upwards [hsmall] with ε hε
    have hε0 : 0<ε := hε.1
    have heb : |ε| *B≤1/2 := by
      rw [abs_of_pos hε0]
      have HC := (le_div_iff₀ (by positivity : 0<2*B)).mp hε.2
      nlinarith
    have HB := entropy_expansion μ hv.continuous.measurable hB hvB hmean heb
    change |entropy μ (perturb v ε)-2*ε^2*m|≤10*B^3*|ε|^3+(ε^2*m)^2 at HB
    rw [abs_le,abs_of_pos hε0] at HB
    have HL := hLS (perturb v ε) (perturb_smooth v hv ε) (perturb_pos hvB heb)
    rw [perturb_energy] at HL
    change entropy μ (perturb v ε)≤(2/K)*(ε^2*A) at HL
    have HC : 2*ε^2*m≤(2/K)*(ε^2*A)+10*B^3*ε^3+(ε^2*m)^2 := by
      nlinarith [HB.1,HL]
    have HD : m*(2*ε^2)≤(K⁻¹*A+5*B^3*ε+(m^2/2)*ε^2)*(2*ε^2) := by
      convert HC using 1 <;> ring
    exact le_of_mul_le_mul_right HD (by positivity : 0<2*ε^2)
  have ht : Tendsto (fun ε : ℝ=>K⁻¹*A+5*B^3*ε+(m^2/2)*ε^2)
      (𝓝[>] (0:ℝ)) (𝓝 (K⁻¹*A)) := by
    have HC : Continuous (fun ε : ℝ=>K⁻¹*A+5*B^3*ε+(m^2/2)*ε^2) := by fun_prop
    have H0 : ContinuousWithinAt (fun ε : ℝ=>K⁻¹*A+5*B^3*ε+(m^2/2)*ε^2) (Ioi 0) 0 :=
      HC.continuousAt.continuousWithinAt
    unfold ContinuousWithinAt at H0
    simpa using H0
  exact ge_of_tendsto ht H

/-- Math Workspace anchor: h-9323d16f8f72bf18
Actual Exercise 49.2 and answer. Compactness of the true manifold gives
the uniform bound on its actual smooth function; the metric-gradient
energy is the actual curve-quotient construction, not an assumed
abstract quadratic form. -/
theorem original_exercise [CompactSpace M] {K : ℝ} (hK : 0<K) (v : M→ℝ)
    (hv : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ v)
    (hmean : (∫ p,v p ∂μ)=0)
    (hLS : ∀ (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u),
      (∀ p,0<u p)→entropy μ u≤(2/K)*energy g μ u hu) :
    (∃ B≥1, (∀ p,|v p|≤B) ∧ ∀ ε : ℝ, |ε| *B≤1/2 →
      mass μ (perturb v ε)=1+ε^2*m2 μ v ∧
      (∀ p,|Real.log ((perturb v ε p)^2)-(2*ε*v p-ε^2*(v p)^2)|≤4*|ε*v p|^3) ∧
      |numeratorEntropy μ (perturb v ε)-3*ε^2*m2 μ v|≤10*B^3*|ε|^3 ∧
      |mass μ (perturb v ε)*Real.log (mass μ (perturb v ε))-ε^2*m2 μ v|≤(ε^2*m2 μ v)^2 ∧
      |entropy μ (perturb v ε)-2*ε^2*m2 μ v|≤10*B^3*|ε|^3+(ε^2*m2 μ v)^2 ∧
      energy g μ (perturb v ε) (perturb_smooth v hv ε)=ε^2*energy g μ v hv) ∧
    m2 μ v≤K⁻¹*energy g μ v hv := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuous.continuousOn
  let B := max 1 b
  have hB : 1≤B := le_max_left _ _
  have hvB : ∀ p,|v p|≤B := fun p=>(hb p (mem_univ p)).trans (le_max_right _ _)
  have hm := hv.continuous.measurable
  refine ⟨⟨B,hB,hvB,?_⟩,poincare_from_log_sobolev g μ hK v hv hmean hB hvB hLS⟩
  intro ε he
  have HS := square_mass_read μ hm hB hvB hmean ε
  refine ⟨HS,?_,numerator_expansion μ hm hB hvB hmean he,?_,
    entropy_expansion μ hm hB hvB hmean he,perturb_energy g μ v hv ε⟩
  · intro p
    have H : |ε*v p|≤1/2 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hvB p) (abs_nonneg _)).trans he
    unfold perturb
    convert logsq_remainder H using 1; ring
  · rw [HS]
    exact normalizer_remainder (mul_nonneg (sq_nonneg ε) (m2_nonneg μ v))

end Geometry
end
end MathLibrary.DifferentialGeometry.EntropyLinearization
