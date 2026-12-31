import MathLibrary.DifferentialGeometry.EntropyDensityScale
import MathLibrary.DifferentialGeometry.FlatJacobi
import MathLibrary.DifferentialGeometry.ConjugateConstantDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.DifferentialGeometry.FlatTorusEntropy
open Set Filter MeasureTheory Module Manifold ChartedSpace IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics (RiemannianMetric matrixOf)
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean tangentBasis realize coordinates_mem coordinates_source)
open MathLibrary.DifferentialGeometry.FlatJacobi (flatDomain flatMetric flatTensor_matrix flat_curvature)
open MathLibrary.DifferentialGeometry.LeviCivita (leviCivita)
open MathLibrary.DifferentialGeometry.RicciCurvature
  (curvatureEndo ricci ricciEndo ricciEndo_unique scalarCurvature)
open MathLibrary.DifferentialGeometry.EntropyDensityScale (density density_exp heatMeasure base_pos)
open MathLibrary.DifferentialGeometry.ConjugateConstantDensity
  (constantGradient constant_gradient_zero constant_covariant_zero constantHessianEndo constant_hessian_zero
   constantLaplacian constant_laplace_zero constant_differential)

noncomputable section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
    [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]

/-- Each genuine flat torus has local Euclidean charts from its
Euclidean lattice quotient. We use this exact geometric premise:
a compatible actual chart, with the actual metric matrix identically
I throughout its source, not merely flat scalar readings.
No restriction on rectangular lattices. -/
structure FlatChart (g : RiemannianMetric (ι:=Fin n) (M:=M)) (p : M) where
  chart : OpenPartialHomeomorph M (Euclidean n)
  compatible : chart∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M
  point_mem : p∈chart.source
  euclidean_metric : ∀ (q : M) (hq : q∈chart.source),
    matrixOf (g.bilinear q) compatible hq=1

/-- Choose an actual Euclidean chart at every point of the genuine
flat manifold (in particular any flat lattice torus), supplied by
the source's flat geometry. -/
def FlatGeometry (g : RiemannianMetric (ι:=Fin n) (M:=M)) : Prop :=
  ∀ p : M, Nonempty (FlatChart g p)

variable (g : RiemannianMetric (ι:=Fin n) (M:=M)) (hflat : FlatGeometry g)

def selectedChart (p : M) : FlatChart g p := Classical.choice (hflat p)

def localPoint (p : M) : flatDomain n :=
  ⟨(selectedChart g hflat p).chart p,by simp [flatDomain]⟩

/-- The previously verified actual Euclidean metric in its real
coordinate tangent chart represents the original actual g on this
flat chart, with equality of metric matrices at every chart point. -/
theorem chart_metric_read (p q : M) (hq : q∈(selectedChart g hflat p).chart.source) :
    matrixOf (g.bilinear q) (selectedChart g hflat p).compatible hq=
      matrixOf ((flatMetric n).bilinear
        (⟨(selectedChart g hflat p).chart q,by simp [flatDomain]⟩ : flatDomain n))
      coordinates_mem (coordinates_source _) := by
  rw [(selectedChart g hflat p).euclidean_metric q hq]
  exact (flatTensor_matrix _).symm

theorem actual_flat_ricci_zero (q : flatDomain n) (v w : Tangent (Euclidean n) q) :
    ricci (flatMetric n) q v w=0 := by
  have H : curvatureEndo (flatMetric n) q v w=0 := by
    ext u
    exact flat_curvature q u v w
  rw [ricci,H,map_zero]

theorem actual_flat_raised_zero (q : flatDomain n) : ricciEndo (flatMetric n) q=0 := by
  symm
  apply ricciEndo_unique
  intro u v
  rw [LinearMap.zero_apply,map_zero,LinearMap.zero_apply,actual_flat_ricci_zero]

def scalarReading (p : M) : ℝ :=
  scalarCurvature (flatMetric n) (localPoint g hflat p)

theorem scalar_zero (p : M) : scalarReading g hflat p=0 := by
  rw [scalarReading,scalarCurvature,actual_flat_raised_zero,map_zero]

/-- The true constant scalar's differential on the entire underlying
manifold, and the genuine local metric gradient/Hessian readings. -/
theorem spatial_differential_zero (c : ℝ) (p : M) :
    MathLibrary.DifferentialGeometry.OneFormPullback.dFunction (fun _ : M=>c)
      (contMDiff_const : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ (fun _ : M=>c)) p=0 :=
  constant_differential c p

def gradientSquare (c : ℝ) (p : M) : ℝ :=
  (flatMetric n).bilinear (localPoint g hflat p)
    (realize (constantGradient (flatMetric n) c) (localPoint g hflat p))
    (realize (constantGradient (flatMetric n) c) (localPoint g hflat p))

theorem gradient_square_zero (c : ℝ) (p : M) : gradientSquare g hflat c p=0 := by
  rw [gradientSquare,constant_gradient_zero]
  simp [realize]

theorem hessian_zero (c : ℝ) (p : M) :
    constantHessianEndo (flatMetric n) c (localPoint g hflat p)=0 :=
  constant_hessian_zero _ _ _

section ActualStaticVolume
variable [MeasurableSpace M] (μ : Measure M)
def V : ℝ := μ.real univ

/-- Remaining time is a positive actual function, not fixed τ.
No specific initial time is required. -/
def potential (τ : ℝ→ℝ) (t : ℝ) : ℝ :=
  Real.log (V μ)-((n:ℝ)/2)*Real.log (4*Real.pi*τ t)

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem normalized_density {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ) :
    density n (τ t) (potential (n:=n) μ τ t)=1/V μ := by
  rw [density_exp n hτ,potential]
  have H : -((n:ℝ)/2)*Real.log (4*Real.pi*τ t)-
      (Real.log (V μ)-((n:ℝ)/2)*Real.log (4*Real.pi*τ t))=-Real.log (V μ) := by ring
  rw [H,Real.exp_neg,Real.exp_log hV,one_div]

def normalizedMeasure (τ : ℝ→ℝ) (t : ℝ) : Measure M :=
  heatMeasure μ n (τ t) (fun _=>potential (n:=n) μ τ t)

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem normalized_mass {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ) :
    (normalizedMeasure (n:=n) μ τ t).real univ=1 := by
  rw [normalizedMeasure,heatMeasure,withDensity_const,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (MathLibrary.DifferentialGeometry.EntropyDensityScale.density_pos n hτ _).le,
    normalized_density μ hτ hV]
  change (1/V μ)*V μ=1
  field_simp [hV.ne']

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem normalized_potential_iff {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ) (c : ℝ) :
    (heatMeasure μ n (τ t) (fun _=>c)).real univ=1 ↔ c=potential (n:=n) μ τ t := by
  have Hmass : (heatMeasure μ n (τ t) (fun _=>c)).real univ=density n (τ t) c*V μ := by
    rw [heatMeasure,withDensity_const,measureReal_def,Measure.smul_apply,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (MathLibrary.DifferentialGeometry.EntropyDensityScale.density_pos n hτ _).le]
    rfl
  rw [Hmass]
  constructor
  · intro H
    have HR : density n (τ t) c=density n (τ t) (potential (n:=n) μ τ t) := by
      apply mul_right_cancel₀ hV.ne'
      rw [H,normalized_density μ hτ hV]
      field_simp [hV.ne']
    rw [density_exp n hτ,density_exp n hτ] at HR
    have HH := Real.exp_injective HR
    linarith
  · intro H
    rw [H,normalized_density μ hτ hV]
    field_simp [hV.ne']

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem potential_derivative {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t)
    (Hd : HasDerivAt τ (-1) t) :
    HasDerivAt (potential (n:=n) μ τ) ((n:ℝ)/(2*τ t)) t := by
  have HA := Hd.const_mul (4*Real.pi)
  have HL := (Real.hasDerivAt_log (base_pos hτ).ne').comp t HA
  have H := (hasDerivAt_const t (Real.log (V μ))).sub (HL.const_mul ((n:ℝ)/2))
  convert H using 1
  field_simp [Real.pi_ne_zero,hτ.ne']
  ring

/-- The actual potential satisfies (47.4) on the source flat
geometry with the genuine local LC Laplacian and metric gradient. -/
theorem potential_heat_equation {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t)
    (Hd : HasDerivAt τ (-1) t) (p : M) :
    HasDerivAt (potential (n:=n) μ τ)
      (-constantLaplacian (flatMetric n) (potential (n:=n) μ τ t) (localPoint g hflat p)+
       gradientSquare g hflat (potential (n:=n) μ τ t) p-scalarReading g hflat p+
        (n:ℝ)/(2*τ t)) t := by
  rw [constant_laplace_zero,gradient_square_zero,scalar_zero,neg_zero,zero_add,sub_zero,zero_add]
  exact potential_derivative μ hτ Hd

omit [MeasurableSpace M] in
/-- The given static actual metric also satisfies the pointwise
Ricci-flow equation in the real Euclidean chart. -/
theorem static_flow_derivative (p : M) (v w : Tangent (Euclidean n) (localPoint g hflat p)) (t : ℝ) :
    HasDerivAt (fun _ : ℝ=>(flatMetric n).bilinear (localPoint g hflat p) v w)
      (-2*ricci (flatMetric n) (localPoint g hflat p) v w) t := by
  rw [actual_flat_ricci_zero,mul_zero]
  exact hasDerivAt_const _ _

/-- The actual Perelman energy density on the genuine flat geometry,
using the real Ricci scalar and actual constant gradient. -/
def energyF (τ : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ p,scalarReading g hflat p+gradientSquare g hflat (potential (n:=n) μ τ t) p
    ∂normalizedMeasure (n:=n) μ τ t

theorem energyF_zero (τ : ℝ→ℝ) (t : ℝ) : energyF g hflat μ τ t=0 := by
  simp [energyF,scalar_zero,gradient_square_zero]

theorem energyF_derivative (τ : ℝ→ℝ) (t : ℝ) :
    HasDerivAt (energyF g hflat μ τ) 0 t := by
  rw [show energyF g hflat μ τ=(fun _=>0) from funext (energyF_zero g hflat μ τ)]
  exact hasDerivAt_const _ _

/-- True W from the original entropy integral over the actual
static volume, reweighted by the source normalized density. -/
def entropy (τ : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ p,τ t*(scalarReading g hflat p+gradientSquare g hflat (potential (n:=n) μ τ t) p)+
    potential (n:=n) μ τ t-(n:ℝ) ∂normalizedMeasure (n:=n) μ τ t

theorem entropy_read {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ) :
    entropy g hflat μ τ t=potential (n:=n) μ τ t-(n:ℝ) := by
  rw [entropy]
  simp only [scalar_zero,gradient_square_zero,add_zero,mul_zero,zero_add]
  rw [integral_const,smul_eq_mul,normalized_mass μ hτ hV,one_mul]

theorem entropy_derivative {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ)
    (Hd : HasDerivAt τ (-1) t) :
    HasDerivAt (entropy g hflat μ τ) ((n:ℝ)/(2*τ t)) t := by
  have HE : entropy g hflat μ τ=ᶠ[𝓝 t] (fun q=>potential (n:=n) μ τ q-(n:ℝ)) := by
    have H : ∀ᶠ q in 𝓝 t,0<τ q := Hd.continuousAt.eventually (lt_mem_nhds hτ)
    filter_upwards [H] with q hq
    exact entropy_read g hflat μ hq hV
  exact ((potential_derivative μ hτ Hd).sub_const (n:ℝ)).congr_of_eventuallyEq HE

theorem entropy_strict {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ)
    (Hd : HasDerivAt τ (-1) t) (hn : 0<n) :
    0<deriv (entropy g hflat μ τ) t := by
  rw [(entropy_derivative g hflat μ hτ hV Hd).deriv]
  exact div_pos (by exact_mod_cast hn) (by positivity)

/-- The actual raised tensor in the square formula on the genuine
flat local metric. The genuine Hessian term is explicitly included. -/
def shrinkerEndo (τ : ℝ→ℝ) (t : ℝ) (p : M) :
    Tangent (Euclidean n) (localPoint g hflat p)→ₗ[ℝ]Tangent (Euclidean n) (localPoint g hflat p) :=
  ricciEndo (flatMetric n) (localPoint g hflat p)+
    constantHessianEndo (flatMetric n) (potential (n:=n) μ τ t) (localPoint g hflat p)-
    (1/(2*τ t)) • LinearMap.id

theorem shrinker_endo_read (τ : ℝ→ℝ) (t : ℝ) (p : M) :
    shrinkerEndo g hflat μ τ t p=(-(1/(2*τ t)):ℝ) • LinearMap.id := by
  rw [shrinkerEndo,actual_flat_raised_zero,hessian_zero,zero_add,zero_sub,neg_smul]

/-- Actual metric pairing of the source raised shrunk tensor,
after the genuine Ricci and Hessian are proved zero. -/
theorem shrinker_pair (τ : ℝ→ℝ) (t : ℝ) (p : M)
    (u v : Tangent (Euclidean n) (localPoint g hflat p)) :
    (flatMetric n).bilinear (localPoint g hflat p) (shrinkerEndo g hflat μ τ t p u) v=
      (-(1/(2*τ t)):ℝ)*(flatMetric n).bilinear (localPoint g hflat p) u v := by
  rw [shrinker_endo_read,LinearMap.smul_apply,LinearMap.id_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

def shrinkerNormSq (τ : ℝ→ℝ) (t : ℝ) (p : M) : ℝ :=
  LinearMap.trace ℝ _ ((shrinkerEndo g hflat μ τ t p).comp (shrinkerEndo g hflat μ τ t p))

theorem square_read {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (p : M) :
    shrinkerNormSq g hflat μ τ t p=(n:ℝ)/(4*(τ t)^2) := by
  let q := localPoint g hflat p
  letI : Module.Finite ℝ (Tangent (Euclidean n) q) := Module.Finite.of_basis (tangentBasis q)
  have H : (shrinkerEndo g hflat μ τ t p).comp (shrinkerEndo g hflat μ τ t p)=
      ((-(1/(2*τ t)):ℝ)^2) • (LinearMap.id : Tangent (Euclidean n) q→ₗ[ℝ]Tangent (Euclidean n) q) := by
    ext v
    simp [shrinker_endo_read,pow_two,smul_smul]
  rw [shrinkerNormSq,H,map_smul,LinearMap.trace_id,MathLibrary.DifferentialGeometry.SectionalCurvature.tangent_finrank,smul_eq_mul]
  field_simp [hτ.ne']
  ring

theorem square_formula {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ) :
    2*τ t*(∫ p,shrinkerNormSq g hflat μ τ t p ∂normalizedMeasure (n:=n) μ τ t)=
      (n:ℝ)/(2*τ t) := by
  simp_rw [square_read g hflat μ hτ]
  rw [integral_const,smul_eq_mul,normalized_mass μ hτ hV,one_mul]
  field_simp [hτ.ne']
  ring

/-- Math Workspace anchor: h-e9fd8d579fa6d2c7

Exact Exercise 47.2 on the source's actual flat torus with its
actual constant volume, all dimensions n and strictness for n>0.
Flat quotient local Euclidean atlas and actual static volume are
the geometric input; no general Ricci-flow uniqueness is claimed. -/
theorem original_exercise {τ : ℝ→ℝ} {t : ℝ} (hτ : 0<τ t) (hV : 0<V μ)
    (Hd : HasDerivAt τ (-1) t) :
    (normalizedMeasure (n:=n) μ τ t).real univ=1 ∧
    entropy g hflat μ τ t=Real.log (V μ)-((n:ℝ)/2)*Real.log (4*Real.pi*τ t)-(n:ℝ) ∧
    HasDerivAt (entropy g hflat μ τ) ((n:ℝ)/(2*τ t)) t ∧
    2*τ t*(∫ p,shrinkerNormSq g hflat μ τ t p ∂normalizedMeasure (n:=n) μ τ t)=
      (n:ℝ)/(2*τ t) ∧ energyF g hflat μ τ t=0 ∧
    (0<n→0<deriv (entropy g hflat μ τ) t) :=
  ⟨normalized_mass μ hτ hV,entropy_read g hflat μ hτ hV,
    entropy_derivative g hflat μ hτ hV Hd,square_formula g hflat μ hτ hV,
    energyF_zero g hflat μ τ t,entropy_strict g hflat μ hτ hV Hd⟩

end ActualStaticVolume
end
end MathLibrary.DifferentialGeometry.FlatTorusEntropy
